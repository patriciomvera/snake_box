import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s27286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490127) (lf 57349) (lf 57349)) (node (lf 6509830173) (lf 756690504405811228) (lf 6509830173) (lf 6509830173)) (node (lf 12249124496039062568972) (lf 1008922871206674508) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16040943823)) (node (node (lf 40133852274697) (lf 3506559) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044928033423917192) (lf 123156577386536) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1098995421161226388) (lf 7453151215494289850380) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2039929)) (node (node (lf 13892722831) (lf 1116999922186387510) (lf 13892722831) (lf 13892722831)) (node (lf 1107986125593821334) (lf 117659958689846) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103053717661) (lf 8707854076080038838292) (lf 139103053717661) (lf 139103053717661)) (lf 1007727)) (node (node (lf 2214797321) (lf 1134992876326060056) (lf 2214797321) (lf 2214797321)) (node (lf 97926681115943859833552900) (lf 864786791067549742) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 134155183489116) (lf 15638257831) (lf 15638257831)) (lf 3490077))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 119857237147676) (lf 352291) (lf 352291)) (node (lf 15034073288) (lf 9150593986731289870426) (lf 15034073288) (lf 15034073288)) (lf 16443662547)) (node (node (lf 900799099506311300) (lf 136352529055768) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1360147563759878182) (lf 8264979106917989695528) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1794139) (lf 129751768203276) (lf 1794139) (lf 1794139)) (lf 8389615707)) (node (node (lf 10805715081) (lf 702640708586242064) (lf 10805715081) (lf 10805715081)) (node (lf 11585104750433446281242) (lf 12885524544) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 876647) (lf 120957285662756) (lf 876647) (lf 876647)) (lf 8658034785)) (node (node (lf 14698373275) (lf 13825064984) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 864791191529979958) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915945) (lf 9002956971651933814852) (lf 136904835915945) (lf 136904835915945)) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 9298023790048298139676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8043744303020015894674) (lf 90169080578056) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13724936101522781798484)) (node (node (lf 13624369291) (lf 11677319203) (lf 13624369291) (lf 13624369291)) (node (lf 12550856883) (lf 92366493548584) (lf 12550856883) (lf 12550856883)) (node (lf 1126020867820175514) (lf 127552744914956) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 68727329366109)) (node (node (lf 46730922074131) (lf 95667175669776) (lf 46730922074131) (lf 46730922074131)) (node (lf 68723570860061) (lf 138551887888456) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 1458226) (lf 1925283) (lf 1925283)) (lf 3260675)) (node (node (lf 121506572230797) (lf 954863182198259736) (lf 121506572230797) (lf 121506572230797)) (node (lf 15638012103) (lf 981886980865081402) (lf 15638012103) (lf 15638012103)) (node (lf 8255266859) (lf 127556905664586) (lf 8255266859) (lf 8255266859)) (lf 3359035))) (node (node (node (lf 10134560903) (lf 3309941) (lf 10134560903) (lf 10134560903)) (node (lf 2751782949) (lf 9150566931048665137180) (lf 2751782949) (lf 2751782949)) (node (lf 12544200348022960848916) (lf 7748515291257270468616) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 9298276040563618513108)) (node (node (lf 702640716170477700) (lf 13825761358) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103366039732372) (lf 9298275998224501112872) (lf 103366039732372) (lf 103366039732372)) (node (lf 53332555702301) (lf 134150351650836) (lf 53332555702301) (lf 53332555702301)) (lf 141304224719037)) (node (node (lf 954848892909928580) (lf 8265006115321614434320) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140750441906336) (lf 136353669906516) (lf 140750441906336) (lf 140750441906336)) (node (lf 15638241477) (lf 1622086) (lf 15638241477) (lf 15638241477)) (lf 3326221)) (node (node (lf 270363) (lf 123151745384472) (lf 270363) (lf 270363)) (node (lf 1053962173398212802) (lf 1135012667535753280) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 13429788193594314408036) (lf 3342661)))) (node (node (node (node (lf 548869) (lf 3293523) (lf 548869) (lf 548869)) (node (lf 4362346513) (lf 756690506821730332) (lf 4362346513) (lf 4362346513)) (node (lf 1504262753983479822) (lf 1117012562409111628) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 16040714415)) (node (node (lf 79791760605864921497911300) (lf 927831143100301328) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994520702000933650442) (lf 7084333443002902364200) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1540278906820018198) (lf 7231862344203410636812) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 8658034805)) (node (node (lf 13892706439) (lf 1116999922857476160) (lf 13892706439) (lf 13892706439)) (node (lf 3691323417) (lf 136351656640566) (lf 3691323417) (lf 3691323417)) (node (lf 1135028616763703452) (lf 93469494558756) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2105591)) (node (node (lf 3959660571) (lf 900812289282998296) (lf 3959660571) (lf 3959660571)) (node (lf 954873085387358340) (lf 9298059828740921819182) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781927) (lf 8707854092572713254962) (lf 16577781927) (lf 16577781927)) (lf 3473695))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 138548935098396) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 1135043453861691504) (lf 1728595) (lf 1728595)) (lf 16846315731)) (node (node (lf 1138699) (lf 10940022812) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 864783492532666408) (lf 131403384971431) (lf 131403384971431)) (node (lf 12765696388745191374874) (lf 9002857861673805905932) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 16980599027)) (node (node (lf 5570453523) (lf 864770297587499024) (lf 5570453523) (lf 5570453523)) (node (lf 103916399583387) (lf 119859653066816) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 8707854084876131860516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8657838145)) (node (node (lf 33537050976269) (lf 15033171992) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 1008906378532192310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474212521) (lf 134153572876356) (lf 128108474212521) (lf 128108474212521)) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 96218610196615) (lf 9298059818845317169180) (lf 96218610196615) (lf 96218610196615)) (node (lf 1744981) (lf 8560036922513145774088) (lf 1744981) (lf 1744981)) (lf 139104664576213)) (node (node (lf 15944059559947) (lf 12215148598) (lf 15944059559947) (lf 15944059559947)) (node (lf 16308986035) (lf 8043708250025619996712) (lf 16308986035) (lf 16308986035)) (node (lf 53332555817037) (lf 8707908114877520871436) (lf 53332555817037) (lf 53332555817037)) (lf 114852675792889672658419804)) (node (node (lf 46730922074117) (lf 109960827043856) (lf 46730922074117) (lf 46730922074117)) (node (lf 12685107357) (lf 15033172044) (lf 12685107357) (lf 12685107357)) (node (lf 7315726437) (lf 115461338054716) (lf 7315726437) (lf 7315726437)) (lf 3326211)) (node (node (lf 103914654638221) (lf 1008908577555300376) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490495625) (lf 900825483691229248) (lf 13490495625) (lf 13490495625)) (node (lf 15906726091) (lf 129756465823826) (lf 15906726091) (lf 15906726091)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 1116978477548830748) (lf 57727112241161) (lf 57727112241161)) (node (lf 134705007206611) (lf 8560181037701221892104) (lf 134705007206611) (lf 134705007206611)) (lf 7986798647)) (node (node (lf 85771370446980) (lf 1597552) (lf 85771370446980) (lf 85771370446980)) (node (lf 1098981675118133396) (lf 11677564974) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 68725718556701) (lf 107762072190996) (lf 68725718556701) (lf 68725718556701)) (lf 139104664527069)) (node (node (lf 3691192343) (lf 1134986279256686608) (lf 3691192343) (lf 3691192343)) (node (lf 581699) (lf 123159932829786) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 127556905664586) (lf 15906676901) (lf 15906676901)) (lf 3490065)) (node (node (lf 1288047087359016974) (lf 1008919572671741976) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 8634058124478159274122) (lf 1116998268758130752) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 138554371817700) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 12953329821) (lf 100066027552796) (lf 12953329821) (lf 12953329821)) (node (lf 13893197967) (lf 136347495825484) (lf 13893197967) (lf 13893197967)) (lf 1657395039200723052)) (node (node (lf 92918464454791) (lf 1335320) (lf 92918464454791) (lf 92918464454791)) (node (lf 129205167055019) (lf 819747496258879528) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211661586583) (lf 97865930522636) (lf 118211661586583) (lf 118211661586583)) (lf 141303956283625)) (node (node (lf 1224988445433233416) (lf 119859854393420) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8120705065) (lf 12482871354) (lf 8120705065) (lf 8120705065)) (node (lf 193520556802080) (lf 120957285662756) (lf 193520556802080) (lf 193520556802080)) (lf 2023663)) (node (node (lf 10537361555) (lf 92366493253656) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 9150539919346505515054) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 127555966140476) (lf 66528037642343) (lf 66528037642343)) (lf 3227941))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 8264961085922410414108) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438020455122562727954) (lf 7231754255613330292744) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2007157)) (node (node (lf 5033517067) (lf 954852741669879836) (lf 5033517067) (lf 5033517067)) (node (lf 130853629149326) (lf 864783494948585512) (lf 130853629149326) (lf 130853629149326)) (node (lf 138003542139091) (lf 8560172032700990390284) (lf 138003542139091) (lf 138003542139091)) (lf 16846315739)) (node (node (lf 14161191059) (lf 6198808649475800924176) (lf 14161191059) (lf 14161191059)) (node (lf 846779546229620890) (lf 138551351017536) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1876163) (lf 108862791794726) (lf 1876163) (lf 1876163)) (lf 17249018081)) (node (node (lf 85835946946058649289785356) (lf 837765192095219736) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 40136939708425) (lf 9150539923744552026166) (lf 40136939708425) (lf 40136939708425)) (node (lf 1049465172316979368) (lf 111063962566726) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3522863))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 127004935774343) (lf 85769423781916) (lf 127004935774343) (lf 127004935774343)) (node (lf 64327135158341) (lf 115457848393736) (lf 64327135158341) (lf 64327135158341)) (lf 139104933028053)) (node (node (lf 42333143965709) (lf 13422362659) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443220147) (lf 9150539916047970631720) (lf 16443220147) (lf 16443220147)) (node (lf 51133398294557) (lf 90169885884436) (lf 51133398294557) (lf 51133398294557)) (lf 139105067245805)) (node (node (lf 10182981044251920580612) (lf 123154966773776) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980123837) (lf 116562057658446) (lf 16980123837) (lf 16980123837)) (node (lf 7852630117) (lf 129754989428796) (lf 7852630117) (lf 7852630117)) (lf 3383707)) (node (node (lf 121508719730837) (lf 105560632983576) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663051) (lf 9298059838636526469184) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 129757136912476) (lf 16846250187) (lf 16846250187)) (lf 3473729))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046766601) (lf 102265856147496) (lf 7046766601) (lf 7046766601)) (node (lf 134704470319253) (lf 127552476479496) (lf 134704470319253) (lf 134704470319253)) (lf 16712130775)) (node (node (lf 1140973575) (lf 16644595832) (lf 1140973575) (lf 1140973575)) (node (lf 100617327796375) (lf 136351119769646) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218715) (lf 108861583835156) (lf 139103322218715) (lf 139103322218715)) (lf 9445872513900345131228)) (node (node (lf 12282159251) (lf 819740897712504856) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 15033303136) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 129756465823826) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277077)) (node (node (lf 1269911) (lf 123152819290136) (lf 1269911) (lf 1269911)) (node (lf 59929625469003) (lf 1135017065582264392) (lf 59929625469003) (lf 59929625469003)) (lf 16913375460) (lf 3195211)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 15101075617) (lf 10469605404) (lf 15101075617) (lf 15101075617)) (node (lf 15101190345) (lf 9298276019115222040654) (lf 15101190345) (lf 15101190345)) (lf 7852679219)) (node (node (lf 110510650499205) (lf 107215269134360) (lf 110510650499205) (lf 110510650499205)) (node (lf 1053944579064422562) (lf 9150404808059149271080) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 118211594469526) (lf 115458116829196) (lf 118211594469526) (lf 118211594469526)) (lf 136905708437736)) (node (node (lf 9731956877) (lf 954876381639639118) (lf 9731956877) (lf 9731956877)) (node (lf 1405189058061467672) (lf 12483166266) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 17248821469) (lf 107763145932836) (lf 17248821469) (lf 17248821469)) (lf 8658067569)) (node (node (lf 12550627475) (lf 12482723864) (lf 12550627475) (lf 12550627475)) (node (lf 118211393167559) (lf 7379562420672666271798) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500509225) (lf 111063828348996) (lf 66527500509225) (lf 66527500509225)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3211625) (lf 2483134469) (lf 2483134469)) (node (lf 15369314469) (lf 864776895462899740) (lf 15369314469) (lf 15369314469)) (node (lf 133605361361107) (lf 7231790284410349322248) (lf 133605361361107) (lf 133605361361107)) (lf 66528306045013)) (node (node (lf 13624254603) (lf 11274838056) (lf 13624254603) (lf 13624254603)) (node (lf 63225878470707) (lf 8265042157312772997160) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003407855819) (lf 8117477196528920117260) (lf 138003407855819) (lf 138003407855819)) (lf 16846119099)) (node (node (lf 14161240211) (lf 7084306408210998558736) (lf 14161240211) (lf 14161240211)) (node (lf 1126002723126591642) (lf 119860189937736) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892547) (lf 129753781469226) (lf 1892547) (lf 1892547)) (lf 3162371)) (node (node (lf 86322065875085) (lf 1135002771930857496) (lf 86322065875085) (lf 86322065875085)) (node (lf 1477237857281687560) (lf 1116992771199991862) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 8255283307) (lf 134153707094086) (lf 8255283307) (lf 8255283307)) (lf 3277107))) (node (node (node (lf 2617319431) (lf 3178869) (lf 2617319431) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 8265096193911231774748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132995510293) (lf 129751499767816) (lf 51132995510293) (lf 51132995510293)) (lf 16712114389)) (node (node (lf 9887797112474035109892) (lf 622627) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12684927125) (lf 9150593959243499175976) (lf 12684927125) (lf 12684927125)) (node (lf 53332555767885) (lf 1212436) (lf 53332555767885) (lf 53332555767885)) (lf 139105067180221)) (node (node (lf 14295408787) (lf 8264925050528321617936) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 138552290541646) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 120959433146436) (lf 7852564517) (lf 7852564517)) (lf 3178765)) (node (node (lf 8117414157133615939732) (lf 954873077803057176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99740291233317385788735498) (lf 981890277923455040) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 9003074085033454960744) (lf 1941613) (lf 1941613)) (lf 3178821))) (node (node (node (lf 13745036271621) (lf 3539325) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104447385737) (lf 113260972589096) (lf 128104447385737) (lf 128104447385737)) (node (lf 134704470204565) (lf 6051198665889813790732) (lf 134704470204565) (lf 134704470204565)) (lf 16577781975)) (node (node (lf 5301985295) (lf 95665028358190) (lf 5301985295) (lf 5301985295)) (node (lf 100617260679318) (lf 109963377180726) (lf 100617260679318) (lf 100617260679318)) (node (lf 139103053766813) (lf 8117513229723985657876) (lf 139103053766813) (lf 139103053766813)) (lf 9335178535360133824700)) (node (node (lf 14429905047) (lf 85767007469592) (lf 14429905047) (lf 14429905047)) (node (lf 46734412161093) (lf 16912449648) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 1933420) (lf 6912794663) (lf 6912794663)) (lf 3375389)) (node (node (lf 1318945) (lf 1135043453861691416) (lf 1318945) (lf 1318945)) (node (lf 51132458639373) (lf 9298167929425630068808) (lf 51132458639373) (lf 51132458639373)) (lf 7584211023) (lf 3359055))))) (node (node (node (node (node (lf 90117) (lf 3539279) (lf 90117) (lf 90117)) (node (lf 2214797329) (lf 7822176177757792567324) (lf 2214797329) (lf 2214797329)) (node (lf 12249124504285601153036) (lf 1117009263874179148) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16040943791)) (node (node (lf 40134926016521) (lf 3539327) (lf 40134926016521) (lf 40134926016521)) (node (lf 127554691580040) (lf 11275206696) (lf 127554691580040) (lf 127554691580040)) (node (lf 9003002017000365523092) (lf 81373255860236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528440393833)) (node (node (lf 11745222795) (lf 107214866579514) (lf 11745222795) (lf 11745222795)) (node (lf 4362526761) (lf 119858981978166) (lf 4362526761) (lf 4362526761)) (node (lf 1135030266232520916) (lf 9003001981259928535060) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 974959)) (node (node (lf 10330320810210796666888) (lf 11274616856) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 125908377215173) (lf 7822284274044454305838) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 129757942218856) (lf 16040911047) (lf 16040911047)) (lf 3522845))) (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 417827) (lf 123155772080156) (lf 417827) (lf 417827)) (node (lf 13826064528) (lf 9298167939321234718810) (lf 13826064528) (lf 13826064528)) (lf 16443662515)) (node (node (lf 900812293645844612) (lf 138551552344088) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1360147563759878158) (lf 837761897184313384) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 51133398278219) (lf 134149814779916) (lf 51133398278219) (lf 51133398278219)) (lf 8389615675)) (node (node (lf 720655664502898824) (lf 756683904919994384) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11585104750433446215706) (lf 113262583201856) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 942183) (lf 127554355527716) (lf 942183) (lf 942183)) (lf 8658034753)) (node (node (lf 8043618171440365453450) (lf 14227767320) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489772093634) (lf 9150449851752004452406) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108608430249) (lf 120959433146436) (lf 128108608430249) (lf 128108608430249)) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3244397) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 900805692481929244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8929188018558074372242) (lf 7231862342004387381256) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139104933028083)) (node (node (lf 13624500363) (lf 11678277678) (lf 13624500363) (lf 13624500363)) (node (lf 12282388627) (lf 1116985074618302504) (lf 12282388627) (lf 12282388627)) (node (lf 1126020317460381850) (lf 129751768203276) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 68727329366077)) (node (node (lf 46731190509587) (lf 100065222246416) (lf 46731190509587) (lf 46731190509587)) (node (lf 68723839311901) (lf 13825065036) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 107764756545596) (lf 1990819) (lf 1990819)) (lf 3285391)) (node (node (lf 88521223348365) (lf 1008906378532012056) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490512009) (lf 9150566947541339553850) (lf 13490512009) (lf 13490512009)) (node (lf 7181262891) (lf 129755928952906) (lf 7181262891) (lf 7181262891)) (lf 3391803))) (node (node (node (lf 11208302727) (lf 3342709) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 9298140883638609985564) (lf 22542605918217) (lf 22542605918217)) (node (lf 12544308434414017740820) (lf 107761266884616) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2023543)) (node (node (lf 702640716170477700) (lf 14362894422) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134153036513444) (lf 100067235512366) (lf 134153036513444) (lf 134153036513444)) (node (lf 68725987057693) (lf 103364025614356) (lf 68725987057693) (lf 68725987057693)) (lf 141304224653533)) (node (node (lf 1237015) (lf 9150449830861283524624) (lf 1237015) (lf 1237015)) (node (lf 140750441906336) (lf 138552693194836) (lf 140750441906336) (lf 140750441906336)) (node (lf 15638241445) (lf 115462277578826) (lf 15638241445) (lf 15638241445)) (lf 3375377)) (node (node (lf 270351) (lf 7516815384) (lf 270351) (lf 270351)) (node (lf 981897982089117834) (lf 9150539929242110165056) (lf 981897982089117834) (lf 981897982089117834)) (lf 13429734148749317144652) (lf 3162439)))) (node (node (node (node (lf 155655) (lf 3375445) (lf 155655) (lf 155655)) (node (lf 6509830161) (lf 9150341751067296202780) (lf 6509830161) (lf 6509830161)) (node (lf 1504262753983447054) (lf 1135026961187029068) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 1076488969238724782)) (node (node (lf 79791760605869319544422404) (lf 954852740864573456) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10994736874783047434250) (lf 8264925063722461151272) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1540295949585891350) (lf 90169349013516) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 8121131113)) (node (node (lf 13892968591) (lf 113262784528460) (lf 13892968591) (lf 13892968591)) (node (lf 8120623145) (lf 138550679928886) (lf 8120623145) (lf 8120623145)) (node (lf 1135030266232471708) (lf 103365099356196) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2105583)) (node (node (lf 6107144219) (lf 92364077334552) (lf 6107144219) (lf 6107144219)) (node (lf 1026930679425286276) (lf 1008901980485681198) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 107764756545596) (lf 15503777959) (lf 15503777959)) (lf 3522847))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 9297942725255005323292) (lf 1466531) (lf 1466531)) (node (lf 50033618231379) (lf 5460866824533992112136) (lf 50033618231379) (lf 50033618231379)) (lf 16846315699)) (node (node (lf 2885787659) (lf 10469531676) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971407) (lf 7822284270745919422504) (lf 131403384971407) (lf 131403384971407)) (node (lf 12765696388745191309338) (lf 7453367388276404027404) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 16980599019)) (node (node (lf 10134659219) (lf 954842291477086224) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393259) (lf 123158187999296) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 1359910) (lf 1892581) (lf 1892581)) (lf 17249050873)) (node (node (lf 51129237020685) (lf 917528) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489704943750) (lf 100063074943030) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835670185) (lf 8707854102468317904964) (lf 136904835670185) (lf 136904835670185)) (lf 3326251))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 954848888547278876) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132995625029) (lf 93467615510536) (lf 51132995625029) (lf 51132995625029)) (lf 16980549875)) (node (node (lf 42332338626571) (lf 12214362166) (lf 42332338626571) (lf 42332338626571)) (node (lf 8929061901273685835922) (lf 8043735271623384268840) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 9003074034455920082956) (lf 68725987057755) (lf 68725987057755)) (lf 114852675792889672658288700)) (node (node (lf 10182728842672787832836) (lf 9664299024) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16980091067) (lf 917580) (lf 16980091067) (lf 16980091067)) (node (lf 7852597349) (lf 1540156) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 121506840682637) (lf 900825483422728216) (lf 121506840682637) (lf 121506840682637)) (node (lf 128106595131529) (lf 7822320312737077985344) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 134154512400466) (lf 15906726059) (lf 15906726059)) (lf 3375425))) (node (node (node (lf 11208417415) (lf 3506553) (lf 11208417415) (lf 11208417415)) (node (lf 2751766537) (lf 9298275991627431346204) (lf 2751766537) (lf 2751766537)) (node (lf 121510330785941) (lf 115457848393736) (lf 121510330785941) (lf 121510330785941)) (lf 7986667575)) (node (node (lf 85771571798148) (lf 16643981347) (lf 85771571798148) (lf 85771571798148)) (node (lf 134153036398740) (lf 116559910174766) (lf 134153036398740) (lf 134153036398740)) (node (lf 68725718491165) (lf 8117450179329202356244) (lf 68725718491165) (lf 68725718491165)) (lf 139104664527037)) (node (node (lf 5838675991) (lf 9150539902853831098384) (lf 5838675991) (lf 5838675991)) (node (lf 614467) (lf 14630649946) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 129755928952906) (lf 16443547845) (lf 16443547845)) (lf 3522833)) (node (node (lf 1319067) (lf 1117005965339246616) (lf 1319067) (lf 1319067)) (node (lf 51132458688581) (lf 1135012667536048192) (lf 51132458688581) (lf 51132458688581)) (lf 15906717924) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 15100813469) (lf 102265050841116) (lf 15100813469) (lf 15100813469)) (node (lf 16040714439) (lf 138546787516492) (lf 16040714439) (lf 16040714439)) (lf 1657395039200723048)) (node (node (lf 110510650499207) (lf 107214597963800) (lf 110510650499207) (lf 110510650499207)) (node (lf 129204361715851) (lf 7822239234749645635624) (lf 129204361715851) (lf 129204361715851)) (node (lf 135804116164759) (lf 103363488743436) (lf 135804116164759) (lf 135804116164759)) (lf 1153058410315284712)) (node (node (lf 1224996691971784716) (lf 123158389325900) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 8120705049) (lf 113262180548666) (lf 8120705049) (lf 8120705049)) (node (lf 1585337444088905760) (lf 127554355527716) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 140754267586798)) (node (node (lf 10537361547) (lf 1116985074618007576) (lf 10537361547) (lf 10537361547)) (node (lf 47834058006599) (lf 9298167915131978907694) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 129754989428796) (lf 66528037642313) (lf 66528037642313)) (lf 3260709))) (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 9150404801462079504412) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438020456222074355730) (lf 76974940848136) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 68727597867123)) (node (node (lf 9597722763) (lf 963859940924637212) (lf 9597722763) (lf 9597722763)) (node (lf 130853629116558) (lf 9150449844055423057960) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510733439131) (lf 8707745985290935238668) (lf 121510733439131) (lf 121510733439131)) (lf 16846315707)) (node (node (lf 12013723795) (lf 85771570872336) (lf 12013723795) (lf 12013723795)) (node (lf 1126003273486450858) (lf 13422395464) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1876131) (lf 107763548586026) (lf 1876131) (lf 1876131)) (lf 17249018049)) (node (node (lf 85837127537679366701088780) (lf 95662612267032) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729259986953) (lf 9298113876334496874550) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129196200) (lf 120959567364166) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3162419))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 1116978477548535836) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734814781461) (lf 1114120) (lf 46734814781461) (lf 46734814781461)) (lf 16980582645)) (node (node (lf 9887580933094851559428) (lf 13423108168) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12013838485) (lf 8043744278822639026216) (lf 12013838485) (lf 12013838485)) (node (lf 68725718605901) (lf 103364025614356) (lf 68725718605901) (lf 68725718605901)) (lf 139105067245789)) (node (node (lf 10182981046450943836164) (lf 9664593936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139101174472861) (lf 123159127523406) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693637) (lf 134153036005436) (lf 7315693637) (lf 7315693637)) (lf 3211529)) (node (node (lf 121508719730829) (lf 1116998268757737496) (lf 121508719730829) (lf 121508719730829)) (node (lf 50033081294923) (lf 927847081589702720) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 134155183489116) (lf 16846250155) (lf 16846250155)) (lf 3506497))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 105564391079976) (lf 92919941079177) (lf 92919941079177)) (node (lf 134705007206597) (lf 129751499767816) (lf 134705007206597) (lf 134705007206597)) (lf 16712130743)) (node (node (lf 3154255887) (lf 16912769148) (lf 3154255887) (lf 3154255887)) (node (lf 135801968418983) (lf 138550143057966) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977949) (lf 111060607123476) (lf 123709890977949) (lf 123709890977949)) (lf 9445872513900345131196)) (node (node (lf 14429642899) (lf 837755296490422296) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 136354475212896) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 134154512400466) (lf 7986815079) (lf 7986815079)) (lf 3293461)) (node (node (lf 1269903) (lf 1117015860944044056) (lf 1269903) (lf 1269903)) (node (lf 51132458688525) (lf 8265096218100487585864) (lf 51132458688525) (lf 51132458688525)) (lf 1957999) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 1008911880453062800) (lf 113260167282716) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13893181585) (lf 8265123246295321624660) (lf 13893181585) (lf 13893181585)) (lf 7718199347)) (node (node (lf 110512261111941) (lf 10939367448) (lf 110512261111941) (lf 110512261111941)) (node (lf 1053937981793255562) (lf 9297978760649094119464) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 135254360342678) (lf 1146892) (lf 135254360342678) (lf 135254360342678)) (lf 140754200477928)) (node (node (lf 9731956873) (lf 963883580894396494) (lf 9731956873) (lf 9731956873)) (node (lf 1405189058732556312) (lf 136351925076026) (lf 1405189058732556312) (lf 1405189058732556312)) (node (lf 15101304993) (lf 108862657576996) (lf 15101304993) (lf 15101304993)) (lf 8658067553)) (node (node (lf 14698111123) (lf 12885426200) (lf 14698111123) (lf 14698111123)) (node (lf 113812943986823) (lf 864791189114060854) (lf 113812943986823) (lf 113812943986823)) (node (lf 108807456308923179341512744) (lf 9002920942854914785348) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211559))) (node (node (node (lf 4630618117) (lf 3260777) (lf 4630618117) (lf 4630618117)) (node (lf 1026913085091496068) (lf 8043645193033766928412) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 120410819158163) (lf 7748299118475156291592) (lf 120410819158163) (lf 120410819158163)) (lf 112434676557187077582389332)) (node (node (lf 11476787339) (lf 13087604776) (lf 11476787339) (lf 11476787339)) (node (lf 11289668611578869858322) (lf 900812291967615016) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1126020867820241098) (lf 8707773006888699510796) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 9298289549712696230074)) (node (node (lf 14161436819) (lf 7822176171160722800656) (lf 14161436819) (lf 14161436819)) (node (lf 1548349) (lf 123158724870216) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 7453367404769078444074) (lf 1892515) (lf 1892515)) (lf 3187075)) (node (node (lf 103914386186389) (lf 864791188308672536) (lf 103914386186389) (lf 103914386186389)) (node (lf 1477237857281671176) (lf 9298276005921082507318) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7315742795) (lf 8707854103567829532742) (lf 7315742795) (lf 7315742795)) (lf 3309875))) (node (node (node (lf 4764803079) (lf 3195253) (lf 4764803079) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 9150539909450900865052) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327672045589) (lf 134149546344456) (lf 64327672045589) (lf 64327672045589)) (lf 16980549861)) (node (node (lf 9887797112474236461060) (lf 1335372) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16443220133) (lf 9298167911833444024360) (lf 16443220133) (lf 16443220133)) (node (lf 68725987057749) (lf 120956211920916) (lf 68725987057749) (lf 68725987057749)) (lf 139105067049149)) (node (node (lf 10537312389) (lf 9297942718657935556624) (lf 10537312389) (lf 10537312389)) (node (lf 1441222253865304096) (lf 119860995244116) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 6778560549) (lf 127556503011396) (lf 6778560549) (lf 6778560549)) (lf 3195149)) (node (node (lf 8117414157133615939724) (lf 109958679560216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129207314800843) (lf 1008911876090331200) (lf 129207314800843) (lf 129207314800843)) (lf 62129722712141) (lf 3195205))) (node (node (node (lf 22541129293829) (lf 3359103) (lf 22541129293829) (lf 22541129293829)) (node (lf 92919873962120) (lf 116559507521576) (lf 92919873962120) (lf 92919873962120)) (node (lf 1098999269653364932) (lf 81373255860236) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16577781943)) (node (node (lf 9731956875) (lf 878307492667850806) (lf 9731956875) (lf 9731956875)) (node (lf 135252212596902) (lf 12214435894) (lf 135252212596902) (lf 135252212596902)) (node (lf 139103322218709) (lf 9002956945263654748180) (lf 139103322218709) (lf 139103322218709)) (lf 9445872510601273245884)) (node (node (lf 963870385950048390) (lf 1008892084880637976) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926090784102505085681668) (lf 138555109113976) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 1998964) (lf 16040927463) (lf 16040927463)) (lf 3391773)) (node (node (lf 2214830105) (lf 92369446043676) (lf 2214830105) (lf 2214830105)) (node (lf 59928551661581) (lf 9298276015816687157320) (lf 59928551661581) (lf 59928551661581)) (lf 7584210991) (lf 3408207))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 155653) (lf 155653)) (node (lf 4362346521) (lf 8043537106642709839900) (lf 4362346521) (lf 4362346521)) (node (lf 12249124504285601103884) (lf 1135023662652096588) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16040911055)) (node (node (lf 40134926082057) (lf 9663963152) (lf 40134926082057) (lf 40134926082057)) (node (lf 127554691563656) (lf 136350717116456) (lf 127554691563656) (lf 127554691563656)) (node (lf 1098999269653250196) (lf 8707529812508821061644) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8121147509)) (node (node (lf 13892706443) (lf 927843788759089210) (lf 13892706443) (lf 13892706443)) (node (lf 4362526745) (lf 123157516910646) (lf 4362526745) (lf 4362526745)) (node (lf 1008927827197329564) (lf 91270471270436) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1720445434587955310)) (node (node (lf 1269787) (lf 819747494782369816) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 864786793483468846) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 134155988795496) (lf 16040911015) (lf 16040911015)) (lf 3359007))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 10469900316) (lf 1351843) (lf 1351843)) (node (lf 15034073232) (lf 1117015860944175200) (lf 15034073232) (lf 15034073232)) (lf 16577880275)) (node (node (lf 900812294115631238) (lf 756694358065217564) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1360147563759845390) (lf 9297996775047603634216) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 67626072694859) (lf 9002812825677532119052) (lf 67626072694859) (lf 67626072694859)) (lf 8255332411)) (node (node (lf 3422724115) (lf 9663873040) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648939) (lf 116561118134336) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 129753378816036) (lf 942187) (lf 942187)) (lf 8657969249)) (node (node (lf 1286173) (lf 14362001432) (lf 1286173) (lf 1286173)) (node (lf 7896134315035445444742) (lf 9150485880549023481910) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899593) (lf 127556503011396) (lf 136904835899593) (lf 136904835899593)) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3309933) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 7822320292945868685340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929206032956583854226) (lf 90169080578056) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 136905641320661)) (node (node (lf 7453250302387237781643) (lf 11677491246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 1134999473396219944) (lf 16308953267) (lf 16308953267)) (node (lf 1810525) (lf 134149814779916) (lf 1810525) (lf 1810525)) (lf 68727329235005)) (node (node (lf 15944596496389) (lf 102264245534736) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953559227) (lf 14227767372) (lf 12953559227) (lf 12953559227)) (node (lf 8929278100447367282850) (lf 108864268189756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293443)) (node (node (lf 103914654638229) (lf 100063074762776) (lf 103914654638229) (lf 103914654638229)) (node (lf 128106595147913) (lf 1116994970223247418) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 8707854105766852788298) (lf 16040960235) (lf 16040960235)) (lf 3506491))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 9150593952646429409308) (lf 57727112241189) (lf 57727112241189)) (node (lf 12544308438262509764628) (lf 9002893888271801679880) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 8121147479)) (node (node (lf 79174300680324) (lf 14631067738) (lf 79174300680324) (lf 79174300680324)) (node (lf 134153036513428) (lf 102266258800686) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725718556749) (lf 7453367392674450538516) (lf 68725718556749) (lf 68725718556749)) (lf 141304224653501)) (node (node (lf 1677910035) (lf 7822320286348798918672) (lf 1677910035) (lf 1677910035)) (node (lf 17181450400) (lf 123159664394326) (lf 17181450400) (lf 17181450400)) (node (lf 16443613413) (lf 1654858) (lf 16443613413) (lf 16443613413)) (lf 3440913)) (node (node (lf 221199) (lf 136347495530520) (lf 221199) (lf 221199)) (node (lf 1053955576127045770) (lf 9298113881832055013440) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 13429788191944845590604) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 9297915703657241051164) (lf 6510092321) (lf 6510092321)) (node (lf 13893198023) (lf 1117015860944044108) (lf 13893198023) (lf 13893198023)) (lf 13577380161132323242088)) (node (node (lf 79791760605869320014209030) (lf 107212852920344) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10994736881380117200906) (lf 7084369471799921393704) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1540295949585793046) (lf 8560027917512914272268) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 13872528070710259515496)) (node (node (lf 7600842263877932630150) (lf 116561319460940) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120623129) (lf 105565599039546) (lf 8120623129) (lf 8120623129)) (node (lf 1843297) (lf 107763145932836) (lf 1843297) (lf 1843297)) (lf 2056439)) (node (node (lf 3959644179) (lf 954855485616750616) (lf 3959644179) (lf 3959644179)) (node (lf 8412670170696942895236) (lf 1135002771931103278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 108864268189756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178789))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 7084369465202851627036) (lf 1351717) (lf 1351717)) (node (lf 63227757748243) (lf 6051162634893771505672) (lf 63227757748243) (lf 63227757748243)) (lf 16309182643)) (node (node (lf 5033271307) (lf 107212853313564) (lf 5033271307) (lf 5033271307)) (node (lf 96218677297294) (lf 8043645199630836695080) (lf 96218677297294) (lf 96218677297294)) (node (lf 12765696388194831515674) (lf 107761535320076) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 16980599003)) (node (node (lf 10403094675) (lf 1008885487810838544) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 12885819456) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 127554489745446) (lf 1925349) (lf 1925349)) (lf 17249050849)) (node (node (lf 51131384569877) (lf 16643981336) (lf 51131384569877) (lf 51131384569877)) (node (lf 1646665) (lf 1116992771199696950) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 9003002007648207601732) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359023))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (node (lf 100616656707719) (lf 981870486714155036) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327672045651) (lf 107761266884616) (lf 64327672045651) (lf 64327672045651)) (lf 16443662549)) (node (node (lf 15944059559941) (lf 12886237248) (lf 15944059559941) (lf 15944059559941)) (node (lf 12685041829) (lf 8265096200508301541416) (lf 12685041829) (lf 12685041829)) (node (lf 53332555816989) (lf 90169885884436) (lf 53332555816989) (lf 53332555816989)) (lf 114852675792889672121417788)) (node (node (lf 83418980732527781374738436) (lf 116557896908816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 139100906021021) (lf 16643981388) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258181) (lf 120958896275516) (lf 7047258181) (lf 7047258181)) (lf 3416479)) (node (node (lf 103914386137229) (lf 105558217064472) (lf 103914386137229) (lf 103914386137229)) (node (lf 15638012041) (lf 8265042170506912530496) (lf 15638012041) (lf 15638012041)) (node (lf 16040943819) (lf 9003002015344788996178) (lf 16040943819) (lf 16040943819)) (lf 3408193))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 7046766629) (lf 95668786282536) (lf 7046766629) (lf 7046766629)) (node (lf 134704470319301) (lf 9002956938666584981512) (lf 134704470319301) (lf 134704470319301)) (lf 16712130803)) (node (node (lf 1171471) (lf 16644333688) (lf 1171471) (lf 1171471)) (node (lf 3691405351) (lf 123156980039726) (lf 3691405351) (lf 3691405351)) (node (lf 105181121531399715726983244) (lf 8707745989688981749780) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 139104664395965)) (node (node (lf 3691175955) (lf 756690501989793816) (lf 3691175955) (lf 3691175955)) (node (lf 680003) (lf 136354072559706) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1720402) (lf 16443547813) (lf 16443547813)) (lf 3178773)) (node (node (lf 1319063) (lf 1117009263874179096) (lf 1319063) (lf 1319063)) (node (lf 59928551710789) (lf 1008916274136842312) (lf 59928551710789) (lf 59928551710789)) (lf 16913375466) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 12953329809) (lf 105563585773596) (lf 12953329809) (lf 12953329809)) (node (lf 13893165199) (lf 1135043453861691468) (lf 13893165199) (lf 13893165199)) (lf 1657395039200706664)) (node (node (lf 110512261111943) (lf 105557411520536) (lf 110512261111943) (lf 110512261111943)) (node (lf 129205167022219) (lf 8043600163634562908200) (lf 129205167022219) (lf 129205167022219)) (node (lf 135804116066455) (lf 107761535320076) (lf 135804116066455) (lf 135804116066455)) (lf 1153058410315284712)) (node (node (lf 1224996691971784712) (lf 136352529055820) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8120508441) (lf 116560715481146) (lf 8120508441) (lf 8120508441)) (node (lf 1585337444088905760) (lf 129753378816036) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 2105473)) (node (node (lf 12550643867) (lf 11677319192) (lf 12550643867) (lf 12550643867)) (node (lf 98531217785703672605851654) (lf 9150422830154240180278) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 134153036005436) (lf 66528037642281) (lf 66528037642281)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 1315106069256880132) (lf 9297978754052024352796) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410953392339) (lf 6051198663690790535176) (lf 120410953392339) (lf 120410953392339)) (lf 66528306159701)) (node (node (lf 10403029131) (lf 11274616867) (lf 10403029131) (lf 10403029131)) (node (lf 1071952929991475342) (lf 9298023796645367906344) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 138003542139083) (lf 108861046964236) (lf 138003542139083) (lf 138003542139083)) (lf 16846250203)) (node (node (lf 14161207443) (lf 7084252365015470014480) (lf 14161207443) (lf 14161207443)) (node (lf 1126003273486450842) (lf 116561655005256) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1925351) (lf 1392682) (lf 1925351) (lf 1925351)) (lf 17248821441)) (node (node (lf 85837127663781805736280084) (lf 95665028186136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259970569) (lf 9150593966940080570422) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020815994978472) (lf 127556637229126) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3195187))) (node (node (node (lf 13221798021) (lf 3506545) (lf 13221798021) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 1134992876326453276) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327135158293) (lf 120955406614536) (lf 64327135158293) (lf 64327135158293)) (lf 136905641205973)) (node (node (lf 9887797105876965343236) (lf 13422362691) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16443138213) (lf 981877085260431400) (lf 16443138213) (lf 16443138213)) (node (lf 51133398229021) (lf 107762072190996) (lf 51133398229021) (lf 51133398229021)) (lf 139105067245757)) (node (node (lf 10182981046451145187332) (lf 136349106503696) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16980091037) (lf 13825343566) (lf 16980091037) (lf 16980091037)) (node (lf 7315693605) (lf 111063828348996) (lf 7315693605) (lf 7315693605)) (lf 3293449)) (node (node (lf 6936696433977169445004) (lf 1135012667535654936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 99740291179273090748661770) (lf 954868679756578880) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 129757942218856) (lf 15772246187) (lf 15772246187)) (lf 3522881))) (node (node (node (lf 13745036271623) (lf 3416479) (lf 13745036271623) (lf 13745036271623)) (node (lf 128104447402149) (lf 109962437656616) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510330671253) (lf 134149546344456) (lf 121510330671253) (lf 121510330671253)) (lf 16577880279)) (node (node (lf 5301739535) (lf 107214061273134) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418967) (lf 102266795671606) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103053766869) (lf 8707773011286746021908) (lf 139103053766869) (lf 139103053766869)) (lf 9445872513900345000124)) (node (node (lf 12282159239) (lf 864776894657298456) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 138553498501216) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1802332) (lf 7047274567) (lf 7047274567)) (lf 3326229)) (node (node (lf 1237135) (lf 1135030259721961496) (lf 1237135) (lf 1237135)) (node (lf 59928551710733) (lf 9150539933640156676168) (lf 59928551710733) (lf 59928551710733)) (lf 7584211051) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 116558702215196) (lf 303139) (lf 303139)) (node (lf 15101190289) (lf 9150593983432754987092) (lf 15101190289) (lf 15101190289)) (lf 16577896691)) (node (node (lf 110512261177481) (lf 13086851096) (lf 110512261177481) (lf 110512261177481)) (node (lf 1053944578863022218) (lf 837761894768394280) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135254360244374) (lf 120955675049996) (lf 135254360244374) (lf 135254360244374)) (lf 140754200461544)) (node (node (lf 9731940489) (lf 1135023667417153620) (lf 9731940489) (lf 9731940489)) (node (lf 33539064487979) (lf 138550948364346) (lf 33539064487979) (lf 33539064487979)) (node (lf 140752589652128) (lf 111061680865316) (lf 140752589652128) (lf 140752589652128)) (lf 8658067521)) (node (node (lf 12550627467) (lf 13422362648) (lf 12550627467) (lf 12550627467)) (node (lf 127008023060679) (lf 7822284278442500816950) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751456828358694338600) (lf 115461874925636) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3309929) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 8265006121918684200988) (lf 1368103) (lf 1368103)) (node (lf 133605361377491) (lf 81372987424776) (lf 133605361377491) (lf 133605361377491)) (lf 13724936103172250681444)) (node (node (lf 13624270987) (lf 878307491728326696) (lf 13624270987) (lf 13624270987)) (node (lf 11289920813158002606098) (lf 9150485872852442087464) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 990912328639266970) (lf 115458116829196) (lf 990912328639266970) (lf 990912328639266970)) (lf 2072701)) (node (node (lf 1220629) (lf 8043537100045640073232) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 13422690376) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 120957688315946) (lf 1990891) (lf 1990891)) (lf 3195139)) (node (node (lf 121506572230805) (lf 900819985864507416) (lf 121506572230805) (lf 121506572230805)) (node (lf 13490512069) (lf 1135009369000869946) (lf 13490512069) (lf 13490512069)) (node (lf 7315742763) (lf 115462277578826) (lf 7315742763) (lf 7315742763)) (lf 3178809))) (node (node (node (lf 4765048839) (lf 3228021) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 9298113862040845713436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135043605) (lf 7748479262460251439112) (lf 64327135043605) (lf 64327135043605)) (lf 16980549845)) (node (node (lf 86321394720907) (lf 622659) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443220117) (lf 1116985074618597416) (lf 16443220117) (lf 16443220117)) (node (lf 53332555767837) (lf 127553281785876) (lf 53332555767837) (lf 53332555767837)) (lf 141304224719085)) (node (node (lf 14295474325) (lf 7084369458605781860368) (lf 14295474325) (lf 14295474325)) (node (lf 12953551008) (lf 123159530176596) (lf 12953551008) (lf 12953551008)) (node (lf 15906709733) (lf 129755526299716) (lf 15906709733) (lf 15906709733)) (lf 3244301)) (node (node (lf 8117414155484147122316) (lf 1117002666804314136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 129206509461643) (lf 105560633081920) (lf 129206509461643) (lf 129206509461643)) (lf 62129722662989) (lf 3227973))) (node (node (node (lf 40133315338245) (lf 3383707) (lf 40133315338245) (lf 40133315338245)) (node (lf 127554691580068) (lf 117659019165736) (lf 127554691580068) (lf 127554691580068)) (node (lf 990909030104334484) (lf 7231790286609372577804) (lf 990909030104334484) (lf 990909030104334484)) (lf 16577650871)) (node (node (lf 9731956871) (lf 927841589735833654) (lf 9731956871) (lf 9731956871)) (node (lf 135252212596886) (lf 113261912113206) (lf 135252212596886) (lf 135252212596886)) (node (lf 123709890928797) (lf 127553281785876) (lf 123709890928797) (lf 123709890928797)) (lf 1056879)) (node (node (lf 1677910037) (lf 85769423388696) (lf 1677910037) (lf 1677910037)) (node (lf 97926681079912863791333380) (lf 819750794793762862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 127558113624156) (lf 16577798375) (lf 16577798375)) (lf 3440925)) (node (node (lf 2214830097) (lf 7084306414808068325404) (lf 2214830097) (lf 2214830097)) (node (lf 59929625468941) (lf 1135020364117164108) (lf 59929625468941) (lf 59929625468941)) (lf 7449927727) (lf 3440975))))) (node (node (node (node (node (lf 286725) (lf 3195219) (lf 286725) (lf 286725)) (node (lf 6509830169) (lf 8264898035527627112476) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 1008926169741606988) (lf 1695823) (lf 1695823)) (lf 16040911023)) (node (node (lf 79790579942186610048679940) (lf 10939924496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 138549740404776) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 90169349013516) (lf 1761367) (lf 1761367)) (lf 8121147497)) (node (node (lf 11745222791) (lf 963872585778118714) (lf 11745222791) (lf 11745222791)) (node (lf 8120705079) (lf 12214730806) (lf 8120705079) (lf 8120705079)) (node (lf 1135030266232520860) (lf 91270471270436) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2105595)) (node (node (lf 1946378259) (lf 864783491727163416) (lf 1946378259) (lf 1946378259)) (node (lf 1026937276696404162) (lf 8265042160611307880494) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781959) (lf 134156257230956) (lf 16577781959) (lf 16577781959)) (lf 3408159))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 136349911810076) (lf 1368227) (lf 1368227)) (node (lf 15034024080) (lf 9298276029010826690656) (lf 15034024080) (lf 15034024080)) (lf 16577880243)) (node (node (lf 900812294115631236) (lf 10469269532) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 96218744414351) (lf 7379562412976084877352) (lf 96218744414351) (lf 96218744414351)) (node (lf 12765561280206010400794) (lf 8707709956493916209164) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 8255135803)) (node (node (lf 5570207763) (lf 819734300642705424) (lf 5570207763) (lf 5570207763)) (node (lf 103916399648923) (lf 117660629778496) (lf 103916399648923) (lf 103916399648923)) (node (lf 942115) (lf 134151425392676) (lf 942115) (lf 942115)) (lf 8657969217)) (node (node (lf 51131384569883) (lf 14630469656) (lf 51131384569883) (lf 51131384569883)) (node (lf 8486430125394151096454) (lf 9298059833138968330294) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899561) (lf 129755526299716) (lf 136904835899561) (lf 136904835899561)) (lf 3260715))) (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (node (lf 100617059377319) (lf 8265042150715703230492) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929206034056095482002) (lf 91268592222216) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712114419)) (node (node (lf 1155085) (lf 12214255651) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 7822347321140702724136) (lf 12550824083) (lf 12550824083)) (node (lf 53332555817045) (lf 8707854071681992327180) (lf 53332555817045) (lf 53332555817045)) (lf 68726792364093)) (node (node (lf 46731190542357) (lf 105562780467216) (lf 46731190542357) (lf 46731190542357)) (node (lf 139101174472891) (lf 14362001484) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 111063291478076) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 121506840682645) (lf 1116992771199516696) (lf 121506840682645) (lf 121506840682645)) (node (lf 15638012101) (lf 9298276008120105762874) (lf 15638012101) (lf 15638012101)) (node (lf 16846266603) (lf 120960372670546) (lf 16846266603) (lf 16846266603)) (lf 3522875))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 2751782921) (lf 9298167905236374257692) (lf 2751782921) (lf 2751782921)) (node (lf 121510330785989) (lf 108860778528776) (lf 121510330785989) (lf 121510330785989)) (lf 8121147447)) (node (node (lf 85771571798154) (lf 1335408) (lf 85771571798154) (lf 85771571798154)) (node (lf 134152365310100) (lf 105564793733166) (lf 134152365310100) (lf 134152365310100)) (node (lf 51132995575837) (lf 7748515297854340235284) (lf 51132995575837) (lf 51132995575837)) (lf 141304224522429)) (node (node (lf 1677910023) (lf 1116971880478769168) (lf 1677910023) (lf 1677910023)) (node (lf 565315) (lf 14362214486) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 120959835799626) (lf 15906676933) (lf 15906676933)) (lf 3457297)) (node (node (lf 188431) (lf 138546787221528) (lf 188431) (lf 188431)) (node (lf 1053962173196812426) (lf 9150593972437638709312) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 138554371817700) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 10805813393) (lf 95667980976156) (lf 10805813393) (lf 10805813393)) (node (lf 16040714443) (lf 1135030259721961548) (lf 16040714443) (lf 16040714443)) (lf 1657386792662171752)) (node (node (lf 79791760605869320014209028) (lf 107213658325016) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 102816082649227) (lf 7379517376979811090472) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804116164807) (lf 91268860657676) (lf 135804116164807) (lf 135804116164807)) (lf 136905775554793)) (node (node (lf 1187857) (lf 117660831105100) (lf 1187857) (lf 1187857)) (node (lf 4362412057) (lf 109963645616186) (lf 4362412057) (lf 4362412057)) (node (lf 193522637217884) (lf 1343524) (lf 193522637217884) (lf 193522637217884)) (lf 2056431)) (node (node (lf 6107389979) (lf 981877083783626776) (lf 6107389979) (lf 6107389979)) (node (lf 1026937276495052932) (lf 8265069182209072152622) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 111063291478076) (lf 1908841) (lf 1908841)) (lf 3195173))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 1315073083908046852) (lf 819740899189112860) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 102158438002440724053245970) (lf 76974940848136) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 9224480056519836713138)) (node (node (lf 2885902347) (lf 927831143905607708) (lf 2885902347) (lf 2885902347)) (node (lf 130853629149350) (lf 8265006128515753967656) (lf 130853629149350) (lf 130853629149350)) (node (lf 121510733439179) (lf 8117450174931155845132) (lf 121510733439179) (lf 121510733439179)) (lf 16980598971)) (node (node (lf 12013707411) (lf 1116971880478343184) (lf 12013707411) (lf 12013707411)) (node (lf 138001260044443) (lf 136352327729216) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 129753513033766) (lf 1990885) (lf 1990885)) (lf 17249050817)) (node (node (lf 51131384569869) (lf 16912449560) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729259987013) (lf 1135007169977614390) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425576) (lf 8707908145663846449220) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3506479))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (node (lf 127005875314855) (lf 1008892084881031196) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132995624981) (lf 111059801817096) (lf 51132995624981) (lf 51132995624981)) (lf 139104933028069)) (node (node (lf 42332338626565) (lf 13087801408) (lf 42332338626565) (lf 42332338626565)) (node (lf 12685041813) (lf 954855487496159272) (lf 12685041813) (lf 12685041813)) (node (lf 51133398294605) (lf 7231862348601457147924) (lf 51133398294605) (lf 51133398294605)) (lf 114852675792886373586534460)) (node (node (lf 10182981046451145187346) (lf 117657408552976) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12953559197) (lf 16912449612) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 127555966140476) (lf 7047258149) (lf 7047258149)) (lf 3482023)) (node (node (lf 121506572181645) (lf 1008911876090232856) (lf 121506572181645) (lf 121506572181645)) (node (lf 1044945627757707400) (lf 9150485886046581620800) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 127558113624156) (lf 16040943787) (lf 16040943787)) (lf 3440961))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 100066832859176) (lf 57727112224777) (lf 57727112224777)) (node (lf 117112149942421) (lf 120955406614536) (lf 117112149942421) (lf 117112149942421)) (lf 16712130791)) (node (node (lf 1140973579) (lf 16643981379) (lf 1140973579) (lf 1140973579)) (node (lf 65424633258007) (lf 11677859886) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709890978005) (lf 9002893894868871446548) (lf 123709890978005) (lf 123709890978005)) (lf 139104127525053)) (node (node (lf 5838921751) (lf 10469212184) (lf 5838921751) (lf 5838921751)) (node (lf 1614019) (lf 138553095848026) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 120960372670546) (lf 15369543845) (lf 15369543845)) (lf 3195157)) (node (node (lf 1319055) (lf 1135023662652096536) (lf 1319055) (lf 1319055)) (node (lf 42336231399437) (lf 1117002666804346952) (lf 42336231399437) (lf 42336231399437)) (lf 138554371817700) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (node (lf 15100813457) (lf 109961632350236) (lf 15100813457) (lf 15100813457)) (node (lf 1071970524325265550) (lf 9150539936938691559502) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7852679251)) (node (node (lf 92918464454789) (lf 105557613084696) (lf 92918464454789) (lf 92918464454789)) (node (lf 837765199679471754) (lf 819747498674798632) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135254360342726) (lf 111060070252556) (lf 135254360342726) (lf 135254360342726)) (lf 140754200477940)) (node (node (lf 1224996691971768328) (lf 138551552344140) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1405158271735889944) (lf 123157785346106) (lf 1405158271735889944) (lf 1405158271735889944)) (node (lf 193522637217824) (lf 97867541135396) (lf 193522637217824) (lf 193522637217824)) (lf 8658067577)) (node (node (lf 14698127515) (lf 12214255640) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821732469624815622) (lf 9297996782744185028662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129453998121) (lf 108864805060676) (lf 62129453998121) (lf 62129453998121)) (lf 3326245))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1409392645) (lf 1409392645)) (node (lf 11342749829) (lf 9297996768450533867548) (lf 11342749829) (lf 11342749829)) (node (lf 133605092925651) (lf 81372987424776) (lf 133605092925651) (lf 133605092925651)) (lf 68727597867093)) (node (node (lf 11476770955) (lf 11275624488) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 7822320299542938452008) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 111060070252556) (lf 121510733373595) (lf 121510733373595)) (lf 16846250171)) (node (node (lf 12013756563) (lf 92368640737296) (lf 12013756563) (lf 12013756563)) (node (lf 1126003273486385306) (lf 117661166649416) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1990887) (lf 127554758180906) (lf 1990887) (lf 1990887)) (lf 1157563659344150720)) (node (node (lf 85837127663781805736280076) (lf 1116988373152940056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1477220814650114056) (lf 9298167919530025418806) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1925227) (lf 129755660517446) (lf 1925227) (lf 1925227)) (lf 3227955))) (node (node (node (lf 1006706695) (lf 3539313) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707362447522) (lf 8043735265026314502172) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327672045637) (lf 127552476479496) (lf 64327672045637) (lf 64327672045637)) (lf 16712114405)) (node (node (lf 9887797112474236461066) (lf 13423370312) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16443138197) (lf 1008898683024703528) (lf 16443138197) (lf 16443138197)) (node (lf 68725718605853) (lf 111060607123476) (lf 68725718605853) (lf 68725718605853)) (lf 139105067180253)) (node (node (lf 10537312403) (lf 138548129792016) (lf 10537312403) (lf 10537312403)) (node (lf 1135012671898730652) (lf 136353267253326) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564549) (lf 1605700) (lf 7852564549) (lf 7852564549)) (lf 3326217)) (node (node (lf 8117288054694580748428) (lf 109956263641112) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99740291233316286277107722) (lf 963875879145537600) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9224444023324234301610) (lf 134156257230956) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3547567))) (node (node (node (lf 22541129293831) (lf 3506557) (lf 22541129293831) (lf 22541129293831)) (node (lf 128104447402121) (lf 11274911784) (lf 128104447402121) (lf 128104447402121)) (node (lf 134705007206549) (lf 8707854069482969071624) (lf 134705007206549) (lf 134705007206549)) (lf 16577880247)) (node (node (lf 3154239495) (lf 95665028186147) (lf 3154239495) (lf 3154239495)) (node (lf 135801968320663) (lf 105565330604086) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733455517) (lf 115458653700116) (lf 121510733455517) (lf 121510733455517)) (lf 9445872513899808129212)) (node (node (lf 14429642887) (lf 900805692213133336) (lf 14429642887) (lf 14429642887)) (node (lf 1613893) (lf 16643981424) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1900648) (lf 7047274535) (lf 7047274535)) (lf 3424537)) (node (node (lf 87971266216078) (lf 136347495825432) (lf 87971266216078) (lf 87971266216078)) (node (lf 59929625468997) (lf 9298113886230101524552) (lf 59929625468997) (lf 59929625468997)) (lf 7584211047) (lf 3391821)))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 117658213859356) (lf 319523) (lf 319523)) (node (lf 15101141137) (lf 1117009263874408532) (lf 15101141137) (lf 15101141137)) (lf 16846332147)) (node (node (lf 756683911430455428) (lf 119859854393368) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433647) (lf 7822257249148155150376) (lf 1433647) (lf 1433647)) (node (lf 1108003719927611542) (lf 127552744914956) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056315)) (node (node (lf 10805715085) (lf 117658683834454) (lf 10805715085) (lf 10805715085)) (node (lf 11584825526706189451290) (lf 109964048269376) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 876645) (lf 115459727441956) (lf 876645) (lf 876645)) (lf 8658034801)) (node (node (lf 14698111115) (lf 622616) (lf 14698111115) (lf 14698111115)) (node (lf 118210990497927) (lf 8265006136212335362102) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835915977) (lf 8117513256112264724548) (lf 136904835915977) (lf 136904835915977)) (lf 3326247))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 9150449837458353291292) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206034056162730178) (lf 9002677715489687502856) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 13724918087124272316500)) (node (node (lf 11476885643) (lf 1116999921246863400) (lf 11476885643) (lf 11476885643)) (node (lf 11289920815357025861650) (lf 1008898681950797864) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1126020867820241050) (lf 120955675049996) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 68727732084845)) (node (node (lf 15944596496403) (lf 9150341744470226436112) (lf 15944596496403) (lf 15944596496403)) (node (lf 68723839311931) (lf 136352864600136) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 107764085456946) (lf 1925315) (lf 1925315)) (lf 3219847)) (node (node (lf 103914386186381) (lf 100060658843672) (lf 103914386186381) (lf 103914386186381)) (node (lf 128106595147973) (lf 9150539925943575281722) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 120959835799626) (lf 7449960491) (lf 7449960491)) (lf 3211577))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 8265123215508996046876) (lf 1384489) (lf 1384489)) (node (lf 12544308438262509879364) (lf 103363220307976) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16443547861)) (node (node (lf 86321394720901) (lf 1597516) (lf 86321394720901) (lf 86321394720901)) (node (lf 16443023509) (lf 1134999473396514856) (lf 16443023509) (lf 16443023509)) (node (lf 68725987057741) (lf 129752305074196) (lf 68725987057741) (lf 68725987057741)) (lf 141304224719069)) (node (node (lf 14295408773) (lf 9150404794865009737744) (lf 14295408773) (lf 14295408773)) (node (lf 17181450428) (lf 14227996756) (lf 17181450428) (lf 17181450428)) (node (lf 16443580645) (lf 134153572876356) (lf 16443580645) (lf 16443580645)) (lf 3293453)) (node (node (lf 8117414157133615890572) (lf 116553870311448) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129207314768011) (lf 1116998268757835840) (lf 129207314768011) (lf 129207314768011)) (lf 68727060930637) (lf 3293509))) (node (node (node (lf 22541666230281) (lf 3408255) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044928033423917192) (lf 119858042454056) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1098999269653364884) (lf 7305577262904345001996) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9150697582724241866934)) (node (node (lf 11745239183) (lf 954863187500105782) (lf 11745239183) (lf 11745239183)) (node (lf 135252212498582) (lf 116560447045686) (lf 135252212498582) (lf 135252212498582)) (node (lf 139103322218653) (lf 129752305074196) (lf 139103322218653) (lf 139103322218653)) (lf 1007735)) (node (node (lf 1677893641) (lf 1116978477548142616) (lf 1677893641) (lf 1677893641)) (node (lf 97926681115941660810297348) (lf 837765195719196718) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 129757136912476) (lf 15638257863) (lf 15638257863)) (lf 3473693)) (node (node (lf 4362346525) (lf 7379454319987958022172) (lf 4362346525) (lf 4362346525)) (node (lf 12249052438445024641036) (lf 981901273039798348) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 7449731119) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p27286 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x65c0c983e29b3717c4015819103ed34fe43e87ac9a7714540d98d33904a337643a877a999b1e6c3fc4cb18d561aa42a2423b8b9a182a075c2250475039e073801101d509661138258995302e41f24ca5844e379a648c73306c9323e2e883e507c2008c3588544991307940894c7f8d5a13e437b49b1831612aa437c5fb0c25216e05c83e688731ac421c84be909b1574421c5c90bd520e63e9882b905a20aa40fc04b001200aa403c4fd0a391fce029838a8fe3194437a41df81fe085409141dd83ba07ac0ef47a38a521e8c2f247ef861e0c245cd42338a9e08ca3f3c57900ba0e5a3f2c2630fc7377c3eec0890ea71e3c34ec86f0ea51a6634e87090d311efe0e780e88f7b1dc43c847b98dde17b23d1c84110da20c211ac21d007208d23cfc21d0469038607087998372070c0fb478786fa17943ee877190ca210a3a7c6c30c811d3633e817905f91d1e3f7886d0f191cfe0128011071508c601d82210ab608c20a9c455024e054a37dc67d02f2126a37cc20103d2144c3c2887d10451a0e42487708c7b07a440d88750f0d16fe3f7886d0eb112b634786910e2510ce027838a814f07bc0f682b30e220bfa052c0a7001e0292144c3730baa030c1f242418d6e0cca004c12d025607da003c0ed0066043c03c80f3001210cc0038d0e80fb125433f40078062001c016856f06de0e3c075815d19b1001e03e80350062335401680e5016e03ac0e781cd1a8634cc6ac82df05a6357c69f854b0d8a1864003868b0c7a1ecc436885883631d343cc407d806a12b41128035006200b466a823b01d6039416982d9037202dc6998d5b1a8634fc13a8331063a0ab44d84009836203cc03e807901ea043c0198031086609046668241051237ec019802d01d603940e780b9133a0ef42df800888f3182420b40099a3a11e400445bf8fe21cfc3f286831a3511e668e83f11a210a261448241005a16fc01985611a250c5e37c87070df50a266fd8241806211e4120874f19b100260048003062d090601a803119aa152401a82df005a03ac07281cf039a02dc05c8d591a86090469982891aa911e6018802d0f3e1d1c2b784790f3e1d3c3a3c0350062335401a87468f3f00c401687a30ade1e7c23cc47919b91e7e3a787a28e971d2c3cf474f805a1d3a3dbc8210fcd1e8e01a803119aa15443188035006200b407580e5039e02dc05c82411aaa32c46ac8d3305130fc414447a18e0a184c43d879b90fa212a3a8c86d0fdd1d3e2b7836f0e9e0e3a39dc73b0fc510ce0178c9a800f001c00284328e9f05744b7474d90da20da0d8c1b1034a043c6fa446386de118a15dc86d0f4106c615d81a5021e37d40d8474785be357a3a1c3f11ab10a26004800700060a2c3d087a90e761d1c42087f30bca0f543618d9a848316f42dd8d3a836306c412082888d07002400085c18aea0e52120c56f06de01ec03c802f006200b463d82df05a60b646518c911926152c30c868b048218fc224838e8483001c00282408a4b167418dc73f1071090642c885b0e761cfc3d987bf057e0cf418d41b1836201f403d8079021e00cc01682410a4a13b468945bf88f237da292c10f00f201ec03e81b11bf609060d2802d01d60902219c31d0c320afa120c035005e090464a8c9f078e2622200c7430f71090664f8275191d06c60d280f300fa01ec03c80f5021e00cc01681b104820aec07180b71a110aee019802f191509060d282411bea15dc0048001000e090c3ce87470fce0e543cd873f0f6a1e6439d88370f7a0a242b7836f005e00c401682bb1be231fa18bc5bb07a90aee2bb82d305be0b642008ca9194a001c00282ed062e0cf415d44018a961a2c2ce4289806a00bc64a4241805a03ac01a8033005e00b464487b6836303cc03e807b03ca078c01a802f0062001c0018001048215dc12187990f361cec39f881f106e1e8c403828b0512147c29285bd0b7e17042e1859b0b3a1c7c308884b109a21443a8874d0e9e206443d877b0fee20344148705036206cc20086650d060d042194241805a09046fc8df708f237ee01a80331a1937e601a80331bee15846864df78066344a6d7c5e50fde21b44204241848237da290c7190c250c66437879a848303cc03d81e503c600bc01880070006000412082430f321e6c39d873f0f7a1e8c144831d03621dec3a687cd063113b62b0847886330c74079807b00f20c62256c5630ade15a46d74241800e000c000852105161e8c39f879b05da090223cc36f078e0e2a231c56b08f20e3a219c4330a2e118c25684ec9bef0694087802f006237d464882d318f537d601680ea9be30ef41c54cb19a860b6466a431983c60bb418c8317191b1c8c1ad4c89996232242b08c8c8633001c00082ed063237c41204df390da1e626f8c79910da1ef23dbcc9506de0e2c1e38cc08f4b1edc43287a4886707940048005086610bc26884aa9963158c2b78cb09bdf045c6f6c8290ecf214c3b345f182e605dc01545ed8be214b42f64deb82ea05c40154de981e604526f3c06f04b5379604880970055378e0f681f103b5071e0de81c703ed37860f781f303b5319e1d783b518cd377e10e82309bbb1c1c6edc195066931e6033806b03ed30b6027838e985730b4615802f006631e2615cc2d186a00e46154c2d806200dc01e8c2c9ba3376c66183f91ba1376e1fd83f7197d) (q (ReplayFast.packedGroup 6 0x44c3088e0d8ed6215a6fbc019013d37a62ab8e809a7715747284cbb8d4226c2647c0f50229271e38d88bf89c6144a45ec8510c21223e19187c78f8e20ba441c6cb0aa21b3237cc2010df122061158e3a81c3012c070487f86e6392a3d5c2210f551e1e1b3878690fb089c743487b844e390243ac2011a751f9601987e490e71c84289486d87ea3852434c3fb1c25219601a8cba90a7223c45f482d917a271a410c2271c1920761b38df68b830da42e04233843a08ca3f8c373191d0f6639587f0845f0874117428d84420a32145c22105150dae1b583d88faf08246f4439786d20e5a122c21f0489090e10f824287ab0dac1ea42bf84460afa1bec36706f90e061b38380885f0db4217439586d20e523c2c7d70f091f563eb87d48f8f1f5c3e347b18fae1ec23b5c7d70ed51e064168780900320b440047c9905a20723b4c82d0ed100363e4800c8f2f1f243cb47618f921d823abc7c90ead1d1641087448ebf20843af480990422022428c85310a11ffe42987fe8fdb214c3f6480f90d2203a40ac86910291fae43487ea90bf21d4439481b90ea206a406c87510191fde43a87f68f8721d43e1483190fa20c23a4c87d0e91206643e8818902321f440847f990fa1fe23e0c87d0f812126424885e8ebb21943ae452990da14a239cc86d0e71201643688048e0b220c382483590fe1c12419c8810e0920c643d87048a5320c4294478b906a14a23c4c8330a5107a63c481e88f0b1e2c0f447498f0a07a2006c74900191d163a2800c8e831d04006473d8e7a003239cc73900193a360298475071d0f5e1b583d688630db42184e7986de39e2736c20d1cd9398613a8e60951b0dbc5464ab384e62aca659c219196538e61138e38985b0dbc6164e4586de3912723c2291c8d390e1ba8e428b87082c70240b18b8602c26f3c3731bcd37f63168dfc90b70dcc42d4e8b8aaa08d2403c213100d32a61b98ca88fcf0da43f347f386de1fca219c36f08650a5e1148296853708a414d429984520a621c6c36f07190e2e1b7838a87130dbc1c4438f86de0e3a1c3c36f070d0fa61b983e887c70dcc1f143e186e60f8221fc375087d096e113825a84af089c12b425d844e097214ec2290539111e1ba844688830dd42204255844e09521d4c37107510b2e11582ca87570dc41d543a786e20e9a1d1c37107450e961b883a487cb0dcc1f243e786e60f9a222c375088939d61b88e749c4f15a46f8477b8452389a1a9c21106a513b602784ec88c7014c23146f98a26209443a877b03121be40db80ed018e048a744c8270eef21a43bb4e87994a096c2c083ce9d0b12cc0fb4e83807e0dfa740c63f06fe1f7c4304e7f824a2a6273ec77310c139ee2c485810d2939e62b3838e9cef018c03783ce9ceb01bc2c583aa9ce708ac35786a9059539c6083810300550dfe1b3837e9cdf005c29880ea9cdb1ca42894e6b89f61472734ccdb1a9a06a464e4e63867a398a732ce6508aa11446744e6599ee11746ce4e2f9cca38bc4c48305151d38be1878e2e9ccf1ab427c86f49ccb272c5cc8309154d110e1ba84429cc7137472a4e61844a16046fc800f04b5397e0ff833d1cbb06240da4d9f88aa367a72dc19f01f607da72cc72109ba261472bc201105e06d43c1c7d70f0539561068e489ca7063c353842b09512b363578332951b01241c649bb9b4a33f422c8dce930f209c433c86910cd261610084dd0a2522f645e89bb130e0c1c4c249bb86260c3454648bd862a0c2c18889ba911f2b34447831311792b3618a831111312a7e0ff8a9f159a0cf47244e518b0216ba707c063008a027a6e6c56f1c1d36b66818dad08a63732708c7090e1a1bc254cc367007e0544708837e888718b422149c79532271a727c37506de12025d1cba3144d393633c839d093935ce6af8ce108a635ca221c13b0885392e1e7840d075522fe45f8909061e2282724c7290a2620e41ad4e4786e617542a24ba3965e0cf458d4ab3808e018c04f47ab8b7a02ac294828b106a1f243d54a9995660c3c1828a9895672acc1848ba29c8b01541c749c7938e264c18189d29c8704c42224e419c6e38e271fc04502c2006c04f4e3d9a3e112c68c4e3b859600ac147819d066d38e6031825a9c6f16242c28712857b088c15e4bbf94b62efc19e8be29c6b0dd409884429c671abc19a4e3186ea110a717c9bd0606272a41ec56901d51d5641e88210ea938b617f817501451eb6113858104ad1e6e3cd87ac9c5703cc1524e298d5e0cda713c5d501860a72712c4ff084d388e108835c9c4315342ce4e1f855e387630386030a890dee1b3837a9c370f3c20983aa9b6b36d46d283b31b2d36d61da83b11b6932e60bf8c8299671cd41b24cab995632cc65783ed198d32ce6558cb907d632ca65dc3b50a9a0dfa65cc3f1195732ec65c83f71955386638687070d35385e38c86ca9c2b0fcc1f78daa9c2700ec70940b1844202c41464e138aa60e023efc8210fbd1dce41087729c231f843bac7c90ee9383e02a80ea8d7714d429b86ba994b162c6524e0d8aba16046584e0b8e6a08641b14e098bf603cc151435386a6381e39783629c0b1c9428a4e038aaa16f411080ab046a0a2c15d878c9c0332c439587128f6721b43d94dff9692177c5ba4dfd8276111a6fdc69d0fb537e62b180ea9bef00d41be4df58ac637c602680ea9bcf) (ReplayFast.packedGroup 6 0x1f163bd8229098602fc0cd829d0a7e00aa24fc6a30bf220c221dc26d1aed0c8e0bc849e83c305a40b58b00827306440ea4135827204d40fb41df83be03fc7d1870b0e6a1ccc38387090e2a08547cd8f9910da3dc41a783450ef60cec07f82b300c60a1c54b8e5b12f210ec26281e10f8a20ac28741e18646267c4dd81e1040225cc7848980937726bc4d58515105221442ef8ec91d250c8e7d48e5b13762a8c191831518510c8e58c86a30646062418a8a6895472a8c56f8f0b141126ee2f689bb14022f04655c5df150d2f066e18f2f198526ee2f689bb0b2a2d346bc8a9d8bbe2dea4ddc5ed198237046ea831507ea2d3221dc229097613041ba843b03e202fc01582fd008a0b4424249798a0e25e410389bb1782145c41187c114c72a7426f84e10992298a5e0c2070bda145441187c1153a2f046e28caa9cb70f2402480a297832f045b78b1d1452062c76f4bc18bbe2f0458c8a2503120c8a4bcc5ed12f2267c6bf8e39935e177c4d54a978ef617b40318e39194a14d420b8e5b0842141c1e489bb152e25e47d84a97862a0c3454b8a9b15222a542658f9e9ee308541ae4e5b8ef60a7401080bf1cb63dc426149799f6a137c27189789f6b279c27089809f67105c2104fb18bda267c4d78f9f13553ebe0ae81d490db21b47d6c34f1c4521b610a80ff1f3621b43bd8dbf868a0d72436c1df1f563e8c39a87331f3221b46df4fab87923d5a436cf991f461cd428581df0e663ea407f8715042a3e6c143835d06760d147d3886c9f530f342d94fa780123e9602281609b7f142c4ddc5ed1f422d32436c5ed10da26ec103851710461f0454ec31514032b1454e8f0b140121b6655886d1b7e297626f84e109b229727d1c21506c926ee4ef89bb13c53e8678f8caa9377262c2ca89ba9f3f32ac2ef8dc590da37125e0c6a30d422f027cec5df16993e6e158870b06c93e661a88e069f2f003c00c80e89f2b065419b4f93848e0ad23e1c7c30f993e4605b85cb05353cce1a68f329d8308347604f69832a38ca7a1cf69036d22f627585df0e3208044e388bd1d253cd60fe871901a23d0a2dac8311e6916ce2d9852b0b693b6e0fe87690f023b6a7c6c0d11f193e3e07a8f8d83fa271c7c5cded0225094e0838253056507a60f481129de7082c77981149f1310d424d4f8780b209127b7c6091edd3e1615681f506013e0e39a851c9f03174c14e4f7f8402271a7bec4e309be294a7bdc04501413de62048f778ffe20a27bac17909393a462898e910d953a4e38d8e929ee739c41594f71886a05ea7b7c10b05653bfe77f87fc9edb1e144014f6b86ca1c243858f669ed31e043e2487983121a8c43c81b6917b20a438088bc9ecf091c15981f505fd3d9621a86fa9d43042c7504f6381aa1d843f04f61851a01647afc7450f513d760278e789eb70114720802a9eb33a442894f5780920e227aac58707513d4e21484809ea333740db4f4f902a209a7a6c81b10493d2e1ad81b71e931e043e94f4781ea044a7a2cef506fd3d0e2ef8f169e83204479fc8230a2d3b0e3968ec29b3706440c98de48e83037c6cd440182ce059415e84010e813cee0c48f3a9e7b06440c9802a9e770d047844e07842a381a0f4c76703d13ce611e82fe9e6f206c3fd4f3590961842799c1951c513cc6384870d0ded211e2f28761108d327664e8c9507d6325a797c3ef1ab919d633a87129e5b0f4c795c5ff0811189e31387129e5317fc1514f278b3a3c9618d878e9e471c2c1594f218fa620ac28b4f1f9e3e0fe41f98d549e3f356478ec3ef1acd3c6e35b83369e331ab427886f69e2f03cc2fd8e129e2b062419e81b69e270d0c38e835a8bc70d042f14f118e361452787c82910a21d9c4118d3f01e617ec4378e2b04d20452786c70f066d3c2e0c48f098d460c8a783c5cb05313c162b5838c9e071c741ad86cd10be1f32780c7ed10513bfe40a848c9dfb020408a475b86361d6a77dceab0c213be602783889dc71c9c7714ef7855a0acc301829c9deb1e5c3f04ef39bda145a778cd3f0ec53bbe278851c9ddb1a9c1e984aa9dd737ac17f484181f2102a334c6b9098517f61c9866b02de12322f1c6a30312138c38d8201104620943e08cdd10be0c8c19081b5036e1b343658883015616f430c812501a2178c42082bb0f6614a414582bd0cd217f44184ebd8bf23af2774c0f31d8d3b9e02580e29d8f0d6c76381129dcb17ec771cecd1d5e184243cc6cd0f071e0c43c4ee1831e3b7e35383229d3306dc74c81129dbb018c12c4edb991206da76cc567070d3b5e0cb84c09dab17e42044ed38b160ea2768c6a109551ef637584848dfb1ef42f24615828e06d2307c6150dfa183a767c2010a293b360ff8ecb8e4e0d6a764c7010c213b1e3b487d29d8b03fc1584ec389fe3aa2760c72906b53afe41587ae9d7b03d42044ebb8bf23ae675586129d6f21443094eb5817203a2759c1b71a661452758c6ad09813abe3ea88569d5b085c28e4eab9d4e145a754c2130a393a9e41588549d4b383408a4ea38ff21d8a750c60905613a7e2ff82a49ae739946b94e9d8ac20e1a74dc1151c1a184a74cc7670efd3a5e413881509153a5642f88349d27144c3668e9190be2092747c5c31d0f37b408a4e8184d2344a725c21106c9390602f806103ed38ee2ae85ae9bdf37bc2e14e1581a2177c38c81fd1c27))) (q (q (ReplayFast.packedGroup 6 0x3fae32d86f29fd303040618336864719f41914fe78a5a14ac20683a71fcb00641f24daf815a16ec1fa8daf07a93d2e0ff8f4a9fc70e043f087970f3d3f7e0948fde9fc3156c020879e9fbf186c2184fdd86862c727edc52d0a7a19823a5c74b0fc13f6629182bc9faf0f042d64fd58042004c0724fd380320392764c0431d913f4601080e89f9f15742d6408780b205fc043474f88aa185c3a74e138bbe384a7e6c4a307ad166e2ba859a9f9718847184fc9860a250a7e3cddf1dea0df25cccb99061a2f3a7e2c55d0bd53f0e01a837f1bf602223c4c7b70f113f06186831315ed3efe29a85e6902f194c2f647ff8ffe205a7dec65d0bd93eee2b286610a7a179a7dcc52b1f6f14d42f54fb5825e0b2a7d8cadf0f3638aa7cfc5c919512f160208bc51bbd3e7601e817f04d628027cdc621026211c47184bc58f1e0c6c5e24f7d9e8a377a7bcc0ab01a93d464f28f2f9e5e2eb27a1c53507c93cbe182830d17bd3c9e2a78f2704653cae0198232924f249c18389289e171d143ca4f098b1601bc12e4a0d82fe283276fc3e107c614d400c825c9d930284071c01901c53b1e7a481b49d2f02b474ac7950ebe0362748c40d051139fe03283a89b1315ac6c44dd586aa28526e2c6210cc136262398c2c9a5304ec31682ca9a2717242f34d0180920e2a614cc1901a92e865f4830d17411ec642586128e0b1ec43824b09965e0c145844c278156036260cc75d0f212f1e05b8296872f0ecc2ba805b072d2f161d785751c412ef62bf83a8976f1e7c31f88490f250f2e02483cb07152e9e024838e972f186431f4a8d8ac22a325b7c6211c852b8622c84531d2e39b256fc5fb0c212a96351883095471c9c1048ec695433bd46ef462b8452089c15746278c56189a54dc6a30d992a5e06881fd036d29ae332868c94c7172c2f34a3781f23caa518c66502d61232517c20b01ea3de428b4a0d806609ac2ac8a0181161d4c6ef437b80b200d40458dfb06f527d639586510d2d27a638d8e90938f1cc434b487981f603f4015487789fa1dfe3988ea88dff062435183208df3082c7a346cf8416145a1b1c2151921061610a80ff030a3e6a0efc16b0cca122a0c2c1df030a3e646598b0083bf32cc0c281df16e1094e275825283bf0d8c3678719030a085464881df0dfe031c659835d069e0d145b98315140e2a840fd825309d62afa367c363030a1bfc10a8c911f3232cc613831515b50d8e0c28cb31351061610a835d068a0d3c19d818510ed0c7e1358d1284a70d0443c418584a60614103821501fe077c05b83630dfe0a1c063836506ba1ccc19d834f068a0a7429685cb1be23944542831f1f3a29a45e284e31e1606247a1431f9a2a09b46c14253830a1c6c10382150dfe0a1c7cc8fad06ba0cec1a285171046209441487c110be214418a8a011546137c2ef8e930d9e1c04345860c830b094c7d6818484a7085438a8364830b081c10a80ff03be02dc1b182a90dfe0a1c11480c71f321dfc648825306ca0d74384870706760d143bd829d0a7e21c4021818505fa058c0f8851710461f0418f89c713d21be426284c114c527a618a8a0c938f0c54552431f94d630545e384e10df1061619d8207056e0bc40fb81850a2e208c41287c119ba0c7c5de8a3709c206da438cdeb00560b0c17e436385661c2c1b183451ded1dfe37f80ff042a21c41b1870b05661ccc0ef80b71f3204743bf80e9001e013c43e49bb8bf218423bfc5b30efd21c637f81df016e03fc1a28ef7053a14d412d800f01d11dfe4388ae117f630a42cb877e90e30c3454d8ba70b321dfe0428c568dff077c05b80c71f3203fc10a8f6b06ca0d7438a870b0e660cec1a7834505660a7412582490a5a14fc4dd89c710e227a4103881f0dfe27c402682850b1e27d45358c29178e306460a8a9d031217e427081b70c1a21443bf49f5840e0c3428b8b97146a2ebc412818909c23d4240fc0b70452207a37fc207016e0a7429e833b13e2004c02682cb050a0b9c2c786310dfe3df428a882510be1b2c3518b1a8dff081c1868517104e2094433885f0d1a1bfc36584e309be28ba4f8c0b701d127a6438821506ba0d141a7833b10ef3e641438a9690e3077c05b821506ca1ccc1ae834f01fe1c2c159824b068a0a7429689bb138e172c29e82490ef60cec383871519663dac0638f9916e621c456f80130096013402782cb08420b9c1d686310cc22c045b784c309760614262887713ea27c44e489c313d21b3c35186670bf23a5243bcbb70d9e21dc3c0830d146207ec0db4b6f889211a45b78d0113ea2ede1868bb69a0334041868a3109d62ea2680c97b09d627825b7cd291b56340463b8d890ab605fc73f4b019bfe2dc256fc29d0a7e08a401581350f8921c610a836506ba32cc1a7834506761c541438f9910e1271e20d80e90b5a01341424871962e2dd45b88a2316d21a9c78584d70f8221c46ff86cc937704740ef488f8402062c2668eb283bf3e6407f82151f36077c7b5836519660d7438a873306760d3c1a2828713762dcc4d68b7b1636289c10389c70d46062444749bb850e25cc4dd8a97933225bc4d781890402271c351888e9377081c28b830d10462bd45088b0b0f823c2a4bcc30d160d077e7d187330e6a077c5b989a9062a2a024b9cb73135221b61868b048997132c5b784cd1451132e26584e31441) (ReplayFast.packedGroup 6 0x44de5a98b49162e2da477fc18f1e6e3bb23c1c0f902de3bfa0dac78303693d667ac8a9a9dff0e4c3358efea26b42f483d827ea2670d0c511513189f23b5a897c7210a2d44b60688a16a2570b043a6512982de122a893d0ad1ded21b64368b72958313845604e579cae145256ec72115b940ae02d839720560222121c7b70485449638d84db0a25448e0f584be9dff3bfc2054bb986260c145dc51218a021bd288fc4fb0909447676185eca23705cc2224caf86f2139c6575119848e09f288bc16b2221445616090028e7b1a7439e511389c23042888c3930cca1232887c7250a2d4436392850ea21713c42604db583ce102a633cdb518cd18362c9860ca2130ca40fb5107801205ea196c32d03ed1836392860d0a2d44165b184df1689440e1c1865f0ae104de09b81f6a2032b9c87fc313132943f60198f2b0766016c3ee50fb82f20bfa87cc3fb1f8d43de6598426a1eb01046ef50f380360282878c65b0ae143be11682849f8f01047e342438af2090a876c3450531369666083fb1b49431e8638122a1d7206c3e650e7826a11127bcc03921ce3de2874c0390006439e60c8dde9b6f31cc6d383b11b6d1d1e10b870b0a390f5e3a383d69fd71c3c3858feaa1cb034453b50e3874e041c1564befa19a01bc304905c93af275c5e4831317dd438619282e6a1bf06646f250dd84b6424286dc06b04b5436682380b721af0d2407450d589de3e0a869c0b901c9434602480a0a19f068419c50cd80de0962865c0591bf542b608190aca1431c3c38590a098cf31c46338c62865307cc19482aca193182421050c7842e1082862c70b0e221a6a861c0110032028a860c721202f081c28b40e3801e038a3f3c3ed0f0d1d2e3a590168f6f1e743db87e6a17f2d042ef8b32a17b104c03783a6a17702d40df80e8a11300448444b3f967e0c4c58f50b996c20c4c59250b7860e265a85ac70b0e22195c2d38694a1671c2c38886570d2d3c067808516988700c46214329865202fc77b50b186520a72857c30d062a29ba856c0b7055942ae2ef8b30a1530e4c24650a787220f3a852c50101cd035e06b90a383ea048a850c4fb0de1427e0e980e6a13b04d422350538e161c4434940db848e0bfa06bc52d0a56421c091905301fe182a001c0db0006035a6fdc0351bf5426e1e28065101142661e680a49bf702246fd881c930f261c28b5097950e177c53b5095965a2cc42ef8b20a127104c210509181fe0ab2306c82910a21832847c2a90c15423605b80e4a1172d3c588833f1641422600c80a0a10f07ac0f98122a10b0cdc7ca819d01d1420e08e90818086039283fc20f03a941f62078ca8a0f701941d350758a5a14ac83a5079841e048a83bca8713f60d0c53950758552096400c829aa0e724cc4a2834112ad054e22a81528f0f154c3c3463b8aa218ea819c03f2065021e13380868e9f15443a74fb18bf63ec25e2c54d17893b963938ee49dd30824774505f8af6417a828c20120a13e2e1058f8a9fc7156c7f1503b899a40ea81bc0391bbd407601d901ca02f153481b4f2d8076405a6eac3511ba93bb607c8f2c831f063c7764e4984163922838c55b20e1415e0ba90569fe709a47f946ff86821bfa789c1ff1e2541563968e6a90d30d9c434486586ce21925b7c04720a911c62388b6ea0e301041be506f8ab611647f1428b815616f4145506d895e0f9a7bac67d1ee941ae2bd857d0e250f2e2b083caa0d31584219506784f6158c1415065816e02cc15850638a2a3ddc205506180da0e921f4c5cd07d1417e2e2855d0a8941762c183a6a0b71c440bb849d20b301a40fb5057849a0bfa18fc271063d415613c8df8a0a704040fb5051899a144a490c1ff04120814490504f8c0215127c5c0f31f16170a826c0f50bf2102a7c1c2191f05412e3118660a093030425b83e69fc701047f15047816e0a72822c70b0e1e1bc2821c72b0d25410635782c106960cd40f882f8a07f13242e1503d8cb21a6281dc18b040206da78ac1ff1e2940e6183830513e53d0630c82bc83bf1c841038f4103bd40de1d78e82911f1c8444750358ad630b2819c453203940c6158825ca05f1a743b744318a7a14bc2f7400b801610c27bec0411ef940b605b829aa0571d5c3f444a388960fac25150298ace10ca813ce75050537be1058dee8c771b0431d47e580b21f92722c56f1c8940962e5829c94a7294c2668c0c9edb3db42044ef381ea3bca811c063014539e60298e78a0433a9c30842358a9e08d273ec26d0465054e30b8e7d02a53efe2958fbea03f159c746501d87de0e0280dc3c91a0140661aa86f2954301045508380a02f0fe41c04e7d9cfa190280ac2fd05fe0b14809c24f0a893ca607c8f28a023403428a500f8e4a170c806cea70c253ade75b87d0a017212441d4dfd86ea37f2804c5c907c1401e03283a49e3f1ae40d08336993b3c7c64e5005844e089413e4ed380de3b4a801c34b1c65090e02e8242a0030c3431f4fcd815a0fcc7e648098afe0e9a3ddc8090f7512ee35684ba8947128c5ff4fff8b9617aa7fec5c907c93fee2ea83e69ff31e5c7454ff7815a0fd406a45038a06142c0cb84c29e5709bc79543d5815a16ec1ea48618aea0ecc02d83948e9f1d3c0d488610ee6054a7fac6af0de53fce2bb8f869fe315d41d9859c9fdf10741d343d587ea0f527f6c70d0e12)) (q (ReplayFast.packedGroup 6 0x46ac8f7810f0e1e1c2c37a82e909e247e46338fc39aae35846bd8c5300b639947e150b586aa1c3c38591209d4f35d46ab8d65094635b2733cd4b24462e8a534d10d0c1b3a9c30742338c1a0d542e2825f0e1e1c2c38885eb0a8e14bc11c91c90cb6159c2ae84131cce1bd4280911b087e35dc6bd8d571a1e35846b6804104660ebc2288f448c1b1c2c7d185c50bb217cc2f591c9216a196c2ae841d0c1a29a4911cd770d1635ea910c12f02c14086113822505013c861a58d9517d208ac8274be986960b246ca4a6993a62fa45f389c5840e25ee3928efa90af40842884839841a1ca428b88391d8118362e285eb2392106c2ec85f30e2248645348723138a46d442b8f210e460d6c18989770c19215e3918b710c22215c3ea835b062625dc4bd49c58bb217142f591c9083629a490c85f3138929a62f9871114d2309280ad0151445487e38587110ca61a528caceaf1d95444e19e8b18a02b0cf458b5013a306405272fd18302f243ec8a59012938b0c4c18389c49b2b2b348ca8e3292fb1c8c189897c9b2336543458d9094d31f44428921f1cbe1ca4308911314d1309690c9221236a2e8c7608ecb1849488658489aca43f1f4c3e8882b10a239b472fcc2513931c9c3084977867a2662306c9770c1a25ea4bec82b0f02144c4e48e5f12f51836306897c938b26f44e1860d1389487688480e8a4370dc41b783cea433477410281ff12f504ee09d8480836b1a8c0c481b48d9b1a840c584d7095106d60da86cca42f28cc182897ea42b04dc1655213826218ba908c64b1c392ed6387870b239a476437947c79efe1f1c79d4901a0722ed2450c9011141483e385851d09e248362e6840f07c1482e27a86f0a413082c90444f389e63aa2904c0d109c23aca903c05d048922fe0ae81dc8c2b13a430a47178e2e22fa902c4290df5480e2ef8a9aa40307b428e51ff89f61bd276bc4f31dad479e387870b09f6479a49ac20503f624d2897c20b225d47f610685168d93217c36451fb87323dd28fcc13b088946ce27886f08d7f219c41886bf0d19257e16091b30669257602180a0924f257c4938313061a25724afc963125e0c144af4db9876236e28fbc13108f547d61cd8070a3e732d41d98cc092e30b14317490992ea0c1c4b8489391320c1c449490192120c1448051f18dd23ab28f7c6ef1d593d662718f58a3db15942f350df85d204de09981369e03067486f43b99e020ee28f5c7811e292f662668bd8a3d304c40b051e78cba1bd28f2c583075533b61f78ceca3c7177c74951e181fa01c25dcc02f0062320a3f1c0330fc527464e2830713a12e865dc8ba0a3bf15547ce47dd80661f741174d3180b6016469851dd841a0804103897490e3415c43851db9b22362c1da8c5ea3b3157c8bb51d78ac245da8eacead0841474e2c183a2a14707b485151c98a5647228e8c01d0032003c1268deb00e136ce037905c98df36cc6e783b318dd37ee1f68dfaa39f273c0fd8a3c9c37386c2c183cea39b15748bb51cb8e1e1c2c8359177239314b43054bc3831606245e1518b89d6135c60345398a72462a8e3c70f0e1646f28e2c5cd07c9470e0808420a21302d405981f685570aa4155910880d301a41d34db58cca0e4c6da848ca29b02d48a651c18b9e0a6a8dfc0bf03ed46f671b825ca3771bc416d86f6a37315ec2c28282a36f06e407451b58582400c8d9c1f105f946c62e68ca8a35f3e5c12e51ad876a30ca8d5c04b01d246a60108160a34f137c2894e6b842e39aa8d2c4fb1f05468e2708874a2a70d248a951a1859a0a128a9c2c91bb53966325862e91f7051c72c489991320c3447d4f85848e454a191c229044e08ac7c243018e2205e48d0832306e23874113822b0601468630186070e220dd47b58e1d044e0c023fec8d711a61512244c39302d621043fe87770fd620540c183b708a6122285ec5832179467e2bd85b0a33b089c112827a887b10f4317519b89fe0d5437b51998a6e14f43054b5b869e382a41ac18f0d4e20d25a8cb51168a0f4c5ad51218cba44828c4c1952311465e17e82fb02ea09628cac19d0535464e3328aa4a32319644e3518f8ca61a5a8c6c21722ce012c04b90c6a31714fc30551898e1e0d247ca918103a9461e2e285e8a30b06541a482c10669428632e90a0a307089c11582faa303173c81651738e1e1c2c8b950198e1e1c2c80c517f87220ddc1e74835903620d28bec2cd0de545ee2bd85aea2f306f40ad887903ed45de2bd85aca2eb00cc3ee8f2aa2e71bcc8b8c5c50bd5413e302904ea2df0b2419a516d944a0d0c5bc516b862632cc5964e8989ba051c2888e89030533c600b802501d130f66748cf1076230f28b4c3051615459e0048160a2cb191c4e35163843232428a9d15305f545861e18284a2b30654801464d848e456221bc70f0e2210dc326862ea2bf091c87d515d809605828adc2470505456616282faa2af126c24b8177074d455658f830515f13f061ba8371092d2c267e08b08a2a70b141608e1d004a3bda7b5c22b06ea18b42a240a79ed6091c05351518b561a6a8a7c35106bd45360e080e8a2970b1417e514987560f3a8a3c229044e42428a2c4370df5450e0688caca27f1c6c89f5141821a07da89fc4df0a1d44f626c84db169d446e24e911b092d44ee05d829aa2732cac5918b211652081c8978f771dd9) (ReplayFast.packedGroup 6 0x421c85184c30a0a1bdc16882fd112510f62b88437078e08cc2b883ad04be10f46bc8d7b1a1e355c64d855121f110f62b88437078208cc1d691ab1af2314c6b08cd91af6343c02d85511f3910de2b881a9228e08cc387871124361a2444786ed234210f459f82391c3a0a0c3178437049225f259fd21b0e1e1c4413f910304923874317843712fb119c70d443d846606a48a385712436223c8d086890dda14e4087850512fa39141418249087925f634485052436223c8d086ed075a097c13f82491aee10f41de8c531ac2343c02d9174887b486c38787110ffa386c21e8e1c911f1c3c38586f31fd648423fec23921e11a268dd82848ae314e486481a88a7306a407f91470c1208cc20f8c8d218e33c429c865b242114e60d4841f0466428407f8609218e3be429c84f1191a3e5c82e8cf10c06463410b91470e16043c38786f30696411c84882470ae245dc13a852f242a0b9a2b8c70f0e161bcc12f85711c3a0a1416688990882121c6338c531aae00d46298d61205635da29cc70f0e161bc48dd91ea83531c2c388918f0a72027404b82330d7a06a485a8c8d0842047420784070ffa326a0d4c539013a1c2c7d182330e1e06a4344865b1a02355c6bc888f0dee46ec6ba82dd1a1e0fdc8378cd8911f1bb4210811d081e3c8491a46898d7a1c3c38586f30de20d2c210840f0d12101c44747fd8712355c6bc8d650aa636ba0d4c539013a025c04882330e1642841c487fd23b23ab4376811b023a10748c6905d1af2355c6b08d771a96326c66c83fb075e06a452148fba3ba2c7a3fec539012e027411990a10712085c387870b0de213c4907811b083a46348cc90e71af635943f3ce6516a114e63858711231e1c2c119853906aa3fac85a820f1f462db4385870f0dee083c35e81010c02106c091907d176a0e1c20981cf1aca35e46298cd91aae319c2dd87e68a731c2c7d182331b6614e41a587fd0cba1bb44be88fa8ffb36cc385870f04661bc42628539067617cc7d1834b1e2a13d447d8e550e222cfc5b887d110a21c9c309858f244648b229ccdb30ffa10848e485390e163e8c11986bd0e1e1bcc37b865d0a0a485c8dc860b047616dc91392359af2352c6b28c9b07ea48ce590922f1431489e1d68d89235635e46298d6519b2355c3f3c0310fcd48666bc8d65244e473e1f68d568ffb36cc3858fa30466106c20987fd239e0b6c8f5d1d90509473e119870b1f4636cc20d84130ffa3c8420784070d7a1c3c3788689111f35e46bd8d650aa236ba344c4c5067617cc388868909ea223c59f8e550fa62c5c8f58a22a39748648e747fd8e1e1c2c37986f71fd62ed432e84c5070e319c3fe4db3883e08cc850841d23920e1c38591cb1f460a0c6d98f6998ce22827a5cf97210d39b618989e08d130cec47d8e551af6288c58b8b730d123d2a5b6c70b0e1e0d5437b84c5191a31fc80c85f31ed22db473651bb8e1e1c2c8dd4b099612266a78ac33b0be63c5444748fb867623ea918c41b0a7148ae392900c9d6f1c9c75b8ecca42f1c3c385834b24561bca5ffc4cd17fd477650b833d161d3d2e0c48f4aa383089411b802a9e4318041a591dd1fd647040128f20a3bb1c3c385834b1e3e1bcc37b91898cba14124bec70f0e161bdc19d897ca16f2c2485b89aca2730d2c19b49099212485a4bec71124322cfc3e9882b12fa44e43948516a2732d2451184e716b925f672a8711167e1f4c90c8a2312fa2dca47dcb2b133637545928b2f161a062447d488f86760d2c1aa91cf16562cbc596871f0a26208c414881910a237545908b0d16521a9c44791390c2125f64d48b5d028e25f278ac711167e1f4442887d30f921e042f98e5514462dc44e48b4916d22c5c3538f1522730fd44d84e6d9cda2cba89bc2071df539b6573913913352db689b8b731cda208c40c8b1b16ae2db40c78b4ca26f1c8c8c491371cda208c414831310a2184c3438831134e1a9c4cc5137a26e2bb28c4c31313553da68c482d71ed1473e8ee91cea45f0cf45884e858df605e4742522d974639545b9522b8c961c3c38587111e3e46d40d09003045247042e782d5209e006430591c720d60a02220c1350881444e8898a2492130c4c484519b802a008c07447fd963e10843fe833b1caa2cea3fec6050c021c3c38586f31fd6192c3fe5039a21e164c8064cf98b26184a2b8c2390ae13236387870b23353096388858322ae474a59fd219191a3092480d03912020c4c4e148a1967e2672449c893114133ae67c845119d548a65e28d0ea19734ac6ab8c531af6155c86552279a1e34ac6ab8c530ab6432a86fcc9b1aee343c69a8e598a9e3de244cc70f0e223962119c5c5046647bc07f91470e1e1c2c44c820f06aa489c04e812301be03742f585310cb6157437a827f039e092486f52278b8a08cc8f788990bd60d54304870f0e16196c37a84ff0841437e86f802aa3df08e42f54fc79936355c6b28d0f07de39ae2ad8fc6913317142f5855d1132027414248998466182421082330c1239ac07f90c7012e02442e285eb0aba446432d85310a5e1c2c10b91ef113148961838313137d44d664f868b1945226638791e722ce0ba409b88809127224c18988989cd739ac04e85c50bd6448611c855d050939ae2e285eb0466182421086070e16097c2a3852f0472196c2b3855d226a39ac08e84210e16)))) (q (q (q (ReplayFast.packedGroup 6 0x2822316c56722e1090e01982430ea608ba29ccfe10ab601047a2445593162b0c1898aa887d3049c2298a9886033f8477a907085d30bac91082e284c709b45e242618e1e1c2c42c830104c21bcc6c486f684c30c041b7853903521c441a882610c96194c1688c3b1891098638587110d2e06a429c830106de0d54385870f10b21bc47cb919b185a119c1f4804f01d202a47468df105d20eb435e810f22f60ef4687826104c6316c6238c57186e31442a5845484c734c43f2862d1a5d098613182608fcb1f943f385590a9e37621f4c70f0e22161412d886312e23872180c2e90e16216429c81a91be20eb4087870f06022a7c379865322f6106c61f8c7f01ba0fa46124c3f879e160c90d870b0e1e1bcc32583ad2336387461f4a9f8a72216418081a90e220d4454f865305a2312617d882c953f0d2c29c885906020ba40d48df1153e15ec1d6810f083604648938c3f8476309254fc35106aa0ba40d4871120860f3c20d8f9723ca43ec4164301835237c4387870b06022a7c37b430185d206a41aa83010c96194c168917b243630ea180c58505d206a4387870b0e221bc418086970b5d0c062c2841f243639dc70d8119023e096c4318e8506024514282426184da09846244c3b8e22089c2c28e1d232e095a3a3c74714e627ec5408e6314e12a7e0d48585153e083c0e781c1023207dc86d8c3985e20b8254fc22719e23e5c44788638b0a096242cc53922e1190601a8de888ab0db410e803d024e1154320885910c61ce43cb805d1bbe0994634481d903a30e461d8451187d207640e845d08a631b240ecc6508aa31823a3ca03153e2aaa29cc81d0cb64064299853105d20eb429c8383009e391467488790e8e047c8b388928e8f0ba41de85398cb6207480c8feb0a5a14ac17481a90a7201342b182cd079e106c7cb80e90c1647943a390ad0e9a436a29cc65b103a14b417483ad021e34b483e8d0f18a609ac29c4d2d85d220741e090f09a0b355c646cd7b08ba336240ec65b03521c3c3858e27103a0d5437a81cf05d521f61318c57191a3102131c2631d023412131c26f04c634b240ec2e90ace15742988f971c360ba42b3855d079e33a47cb81a905d2196c71385671b5e047c07f8531103a21f4248843503ee442407481a300960d2c175487d81fe1bec240887d103e424240ec55d03520ba471385671b5e33a408f852d0c1232a407f852f0a8e0eb46d98491088a07dc88484b301d200b45a88d0f1bbe1e5462987df1aae20746b283eb1ae936ce7cb865b0a5a1bec43e91ab21220bac1a590469b5f0ba420d91c899d3004c7e84c8d84de099462346418c2e19023f3c2630fcd309690c8c1998a634ac1318d0e85d30ba40d486890b652fa66b08d570762314a5dac1a120050ba617481a914ea2db662982711aed1d1e0d487110a5614b47f591c921e20d2c166904705fa4372174c2e90e8e22666b08c53076635da3a3c413084241746468f9685d31d1c21085f303523e642ec848705d20cec1aa91710ace18242958f9704b2104c633889904d3314c6bb82691a551d1e0d4848705d21bbc3a34899954e2aec77189fe890f15ec2ae85b085d3121c21086091f22104c30285c5023e04640d48e270bb21c442f5865b0ace319c1748f9704b2410c2f98c531aee34ac134889885d31c3c385865b0dea14cc298852f1e66037c06e81cf03820ba40fb81331bd60b2a243c70b23e21c3c38586f509fe13c48f382170b8a046420e85eb1eba06a4713810f0a56151c29790e7090e319c8d58fc316a30c7c6294b3f8e4a4042506cad71caa2ac24becabd154e2aec55c8723041a3bea44ccabd15762ae44c48721226d121e1d1905d184a121c259905a908f173c14c8be90a891f9e02c862c8fc715542a48d228d131c2c388918e8c5b15543f1460782fe33422b8c17f19d1121e82e8c250036111221bc62d23f10ca660c822e855700f461c42438066023a119c5bd0156211c06a41a98e161c448c78437013a06a43048233048632342104243886e02740d486090466090c8508420848710dc04e81a90c12181c83d8097228e0e24121865b0c96476470e843d11ad090e21b8097013a0e240d480ff0c1208cc387870b0e221bcc1a5824316de09dc8bb909106523bdc29782890042058417382cb21f6110c6bd8d6509861f9a121c70b0e1e08cc379834b086e025c04e838903521824303907b012203fc14f825f0e22108408e8121241e15c413982cd21223bdc17d82ab004205ec243843d1ac2090c6954571812e02741c486090c0e41ec12f8fc7087b35846ab83af1aed10de3858711231e06a407f914704661c3c3858711086e083c1aa81230dee3fac44781c1003e00a47e081f71f0a05ea21bc571075a06a48a3870b04661c3c21b85a9087a19748b986f10d120dbc2338475077e387444c82cd1127314c6b08d7b1a1e336402d8a0c8d1306a43018609087a1c2c38782330cba1bc427a83e10ae210dc1d6825f021e0f0429c462f9bfa0b9a29ccd7918a635846bd8d571aca016c2a88dfa887b15c421b85a9075a14e40d491470c12180c119825f021e1c3c21e82371c8a46ec13a850521220a24317864b1c3a0dd46789087098518be387870b0de643646bc8d5719360fec865443d8ae210dc2d485390352451c3858fa304661c3c388843d0c9638741ba837319e2) (ReplayFast.packedGroup 6 0xe1a790c053071d066e0cd802a8cd307cc26141a1834219a2358c6b10d6a151278ec0c107cd3c5600a802702c13c2e00891a89df7006c0b04eb5817200aa146c56f071506360e78eb4815f0aec057828d031a1ce215ec61b05793be6397835e8fd31fa43cb8f2a9def443c7a7848c9c93138c1a18e489deb19cc3894ee381863fea2c5c06f0b153ae61aa83168047005401180e49d5731e412e4e9f8a7e14c42f74e85995a32d41d78cc08b17162c1d34e6386563e025dbce63055d15662ac8bb68c4b18a431287129d033ff41448e6582060ac2731c1030539396630f861d0e25392e07c8e9e9c7719bc33685449c1b1c9c3eb8e0d10dd38b63998e4a9c37082407a87270bf23a6a2dfcff70b7e0f52701ceab10dd37c62cf8df0873b1ab4354870d20861944327911b073a32c26fdc65120851b3e39286ce9be316946584dd98e561bc26dcc71f0d9e209c414886710a21a3438186129b6b083c83f86ef03ad023e248806d07510236338849c8003023c000808c9b670d247ca4daf98a635dc1da8d569adf0e8c8e98d698b0e1c4a6afd06b0b59336e66d85b29a9f160413d4d459b5236e463a438d8ade0e3269eced3056618248e94d318e621472696c62b005639c403182b2856b089c15a4d0d84122822684c20906b51e6e2fd82a50f3633e638f8cf88e0b17fc38282a499e317e438f85930c26213c42a8815100236d2670c621087d336e13d85810b5931fe29b85ac91a7234c46b802a80d314dc03447478e8e35646c0845d19b531b617582e10c460b2a634c67f0e2531966ac8d6f08a6336a630c0530711316e2e883e0989f171c2f4469398aa0fc462741558e3e40e20a7c7070e1a1a4a002c155000a053a62bcf0b045d314639282012021312e0f28408835f06ac0d78cd298931c9438d8bea988f165c3074c3f993e0fbc6b440878062021a3a7c0370e9d06062e7818098771abc89c4935840624d261bc6ad221530ae397914e981319dc8a5464d8cee19325f7c67322bd21062ff8840962b155481b46898d66454a2c2c6ad2261100633e90fa8353162c86640d782d21002049c68901263e6406b81a90e22161402480a300c638b44164585835230dc34485851f3235e46ab8c9b07f611524bec30f1641223e915910e8b0b035c0d4870b107a161410b8ead1d86046c27d8fa70ded16160d4809301ae3e643168487243e20f42ec858504ca2ae22c2c5f30b0a2fbc21e897d087710ec687441388264172429c2e10dd60b9a37bc6ef0dd20baa04cc30f062227b2049c0930792035a049c41f0126035c34480991f3206a47d4885301d6196c37b485381ae1a240d48fa9083e024c7cc90f10e2220b48c1885315721bdc3258e1d111e099237bc70f0e161bcc37892230676131437b8e55165d115622a8b1518562f7a58ac311062a2732560c60906e62c548e24a919b463c7465f46f797ce2b6418789f2812717143448a910352024c2bd8e3a8127107c0d480d7107a171437b862d0bd6024c0d48863a446098e1328a8481270b8c11582eb0e1e1c2c37a80d701263e640d4871110f6218c17891b50c122b0485a846b0936488c73a8ba31a8a350c6a782631a151bde06b81a9107a17647cc81a90be635dc687826d0ded294e5298c08986f047406b4c2b861e2792612c0130036028a41ec0471079306e2bd85610b612f162e683e0962b008c70e401d802a00740514acd9cb234f2132cd0f1aee09946954ac18a6203fc06b81211f4e00248bc4abb9c8613e48f44a918cb617aa4e2c5671a01223e031886290af07c425f484789aa138460d47478e8e338422b8cd48e8f116c22c8d5e8a8f03fc09142578b0a095a18fc72510ad09865538abd06262622121ca91060a262a119c2c1159906062c2908e81af1d1c42387470466428410b818104c206a420e80d702460e1c07e80ff20ba218c8cf887d18ce29d2119c2330d1206040d485b316a108ce3448f99030206a42f98a7514e62a0c5428a810e4e164c1068eb883031d1c42386891f3209840d487112146060412182328303098485186891f3206a4388818104670bfc41641818e8e0604344841b1f3206a42c28233239216bc5a88ab88467089c130868921463e640d486bd021e1c4414f8853105a223c17e914b059e38746158547157208cc61789c5188108ce135831f078e08ca55cca7313062a7e1898a8483031d1c0c08847908e3e6413081a90e22428c34482fd1059211e387870b05aa45f2121c2290352161483a82a92462211a0c0c747035217cc1d6810f18b2345420f826b04862a0c540818112f528365378983061a2a123c3c3fb0f0d27167018c4a846734246438d0d07f608ca3a3c261141a27140d48747090e18b48498c66938b098450681a90e8e121c2ec85f31aee314c13889c49533160c209860a938b2ae455d89c51311283610b80d722e128265068eca8b3316642cb89f68e8f45c42b3855d079e1c4432d9043083647240c285690e16107c13081a90e1e428c06b820f105a282437a84c505d60bfc8da8e75093611ac6bb874704da343a504d1710aba15a42ec85f318a628246874a0d9d5e2722504cd7704de1bda4b8d113165921665928a1d067a2c5237bc33b06aa1bdc8e58859141a2b0456b485992f63b8c55747e7826a38c23f2d01516551d4e6ad83f91af91bde4b68a07138a)) (q (ReplayFast.packedGroup 6 0x227a1b9c4a5002e14c41d6801f0146097c050810f11360dbc1b883730a3e156c0208ddf0f2a1d7c45683af1b8204747428c3f22f922b644d83710a62147c020810f094a0dbc1b98db1023a3a143efc3ef22f9147e68d83af1a4500a600b8531075a007c252802901410e062ad8aa0805335d4252853f06de0dcc1ba810f0052346468e8d1f1c7a22b408e8c8b007602b406a87590ec21d443f0851f1e5900a66ba85311136129400b83ad003e028c12f810f00520dd42ad80411bbe1e543ef88ad07021124225845919ee05840d2811d21d232f2456c4a506de0dcc08e8c9c91470dbc1b8843c901b2f044068d9907ea32b228fc51f1f9a348435fc5570d7e349a44fcd1705ae349a35fc5530a9a349469186e90bcd14c644d8d0f094a14c4012853f06de0dcc1ba85391fc21e543ef90710d7e420c548880d178217bc3748d6d08a235ea406c3ed1019226e1b78d56911b024c762480d87f632da25dc2c105f60be4386880c894b12941b7837117d212ea435c3ef193512ee0128029003e005c46944a5894a097c629826b1cde343a252c37106de0f3c45d88e910d612ec252484f8ab6377a35fc37306ea0fac2258dbc897714c429f922b0bd635e2252c5ab0b1e244c48a889f0e3e22342528e9f122e184c6bc884f0d7e212a252c89f097624441b983751ada359425287a090d723a41b8836f079e163c392886b113e226c806872523fa443c467820106a622b244dc8e910d6227c1b8836f079e22ec2d589150e4a14342c78029003e009400b88a32182226a451c917111a0dbc1b98375104e208c433868d0c6218dc486847b1c9e057428381a1154a240a44fc5fb0bf223d46e9890a911b198c3328fc1121d21ae1b8836f079e22ec2d588f111d20dcc471886b105644fc887910d21820804264888d1146161444f48e3923a198c3328fc111c52476474872506e20dbc1e7858f06ea1a3431891cf227e47f4887910d119e07e426284d906ca11ec397891ca4570dbc1b992279aae0fb46b251cf86de48844148851239e0dc41b783cf0b1e183c474522186e6359290fc70d0e0e1a5a8c7c72b231d481e0688c9a8af315e4903521b85b60b7c0ee52198e1a1bca90bc65d062d4846105831e897713c425d4e9b8e3e3a6a907c7671052145274dc0f50bf2165474d520583d60d8279bc769022912ee1b9837509753b562fc897a93633b5479b89b0a4070b0417151f981ea0fbc1fd8ed5199a26ea8f8c341153537be0688dee9ba718241b883730216105a6e3c1f103da07626d1cdc71b4611446e94479821611e27fdc2c11ff5465e33982fb1cf6465a0c8c19102ae0762314c629087d47b62ef831ea3d7438417544b98e2612e48e951e78dc61b5c38951e58cae1a628eec40d1ff9474e3128444a393161c33e8e7e94af132427084d914ad4716398869aa37f161c3388e7e876f0de41db51bb8b8a171c389506381f217fc83151b985820d5a8d4c67313e94686395869aa33317142e58ec48c073dbc8e2919885270a4c3018ec4a33707bc38582b0a3330a24157464f82e6453a05ec621088902ee05d80bd0bad190e321864f0a894636399907c9feb1cbc7fa4cc5997a11446624f6385360a5c2e9833490d321a401d8f62a2fb02b406a517ba0960b828bcc10101f60f92075c04704e603aa7bec55b1ef945d637491eca2e71cc48b7c6710d35457e07f82b2a2a74814254514f8ce2126a7a6c18b1e99380e2e590468b2f165c4a4c7251c0510b62168949126e02144924949810602044c1442d94ea252403f899c872f0b543a6436d80b60db439d8739085a0e5a896d12d1291449e2349126a29715b407544b58ba212d41f351459dc63a841f15139817a10441f14fe78a6e14bc2d64c5b896a316a3d6c25b0f5a019c1584c6188ea31827a1cfe7081a0e2c00780111e860e9a89bc40d074d44c61e38e9ca24f188488dc4af0889444e12382b29e2f07f40688f16a2170cf476641b783120d040db4f4d840213347028f4d095143f613790fc83ab07646c481d48bcf15742f35107868a0d7a87dc6270595384e38c8e12a1f315942f550f188e6439e2b5838ea1bb12541d541e3841e076208bcba113ed044608881e3022d43660b48784901b07c419a45138a2611944068824954703d455144ab8a2a3d34255474387da1d0a866c73306bd432e359916ea16f1c64901460d8c1a170a85acccd1dd942b631290e6a1430a5c849c0bb237d423e3298698a0fb19cc34d4ccb8bf62276392900d0d9d226e44e889b00550af609482bc999333243458ccaa0f717241f350758b42169c2a24dc9a20e07da584cdc9161141be2ae90390bcd416e54e8b76a07314d429685aea05714ec29985aea033150429985e6a02b2c845a68313133d404629a852d0b590ad611482b4a0073dd40d484009ff719cc17e4ff785860be27f5cf3d03a908fe11f8b9a9fa30c144d54dc986b242da63dc04704f2028a496ccff1b4e114c6e44783840a082449641af8bfe1e0a0d6c1af18f606b46494c05949630142718c009bf301446fc428d80aa0a32792c54f04de3cac7928ff093d3138c10089e89f8703cc0f44fa78ce2125a409c81b1025195632a86450a893ace1008eb2833f15fc1d1419b833e066a75ac0431d693e5616a83349f0b1ac42a283db09813e062bf8e7e9e9f157c3304f458ad6) (ReplayFast.packedGroup 6 0x207a303c607188931fe63f86609c2b11cc8984e058c4a4272700cc3f0d2d37de6b383a68c7f152c31f900b0b3930a619282c120611e3e0e780e6846b30a411a459b9d1600e4614431b8f1e0c6c2cd4df1a19615123a5c74b0af1302e2c085b0829b40bc0a64bff90521d9c6b54ba9860a2ea25eccbd91471293626684e31815292e1068a08898f131c26e8bfe898f29342638a4a9bd714f429785ea9bcb159c2f54ddf801e3f4a6d8c4c91c091816388870b0c0a1804466869699774464123864d046e08e40b8891b1975204633591288a8720444af82fd0e0e150a686c0111bed23ce16d8f94919b195c3238544885f049c229842e910f11bc73c434f910e0d3c0b7835106aa36c4473434f91e6221c46d834f119a239a1a7c16f0046239c79a834e919b008c2fd816f0676233468688da9b63233446d8db11151374e2fd8cbc9b830ff46ae4dbd8e32177c56f4db18e4e05bc19d802301a23ba2613c759184d366e33886969ad7082c0894d698e4a184a1b9c4e106e534362ef8d0c869f0d3c4544d6780da41622d2c5a50b3e15126b1c7251d9d35560688eda9a5b1cbc32e83510de9349e06185d505350d360ca834d03c5347e339918e9a3b0424015425b9c6e096a68bc0df20fd34267cb81229a0f062c10084aa9087082c74747898ace210a1cac789072933de02580b5236d1d8626985f90ec133462358e3498af087462b4cc589de14740f68f88997b137c8f6489b840602047528cf88f6f1edc2bc46438b02089c2af8691095a39642e985448b07160c6b44027804e226a00bc0170c8532ee00b8f72996f005c83a4655802e195265ac0171d6932c600b8f848d63005c358419b802e066a64bc0171fd5322e00b8d2c8e83005c3a04c4b802e3cf2624c0171be10e7600b839c987f005c71d4bc1802e3baa560c01720252aee00b8e5e9543005c8e04a91802e3c02535c0171b3526c600b91d090e3005c438491f802e413a48ec01720bd21e600b8878903f005c40f491b802e387248cc0171eb5220600b8880922f005c70f4821802e2082484c0171c01241e00b8cb0920b005c6f545f1802e17c247fc0171bc900ae00b802a8a8b005c2a248fd8b2629aa478c289228a2f1473248918402224215ac71d05690dc62698370894b17ec2524597840e165a472c6ad2415238639491fc9193161c86e4783841a1e0a0b8c1711fed230e3948c4884670d2c11948b3877a3d0a1c6c055071922c600b829f004639c2244c5ff091106d61a081b4915f080472b48918e363d62111c1fb1d11035e11180d6911711ac55d488986b2242230ac1fb0c29211e27388468e2f07ec38b4813821247d2403c66d22c918f626a8efe8c571cb478c416f82de08ac11388910c5604a418288c88c5722440b7831311d905be0b788cc8c3708ac113812882df05bc30d88c882df05bc476830d1121186e115822705f60be4384854383da0d82011c8c3044e08a4848802282df38b4115822505c20b8c32c8f148047230c0b7802308490fbe223847e8647082430d42b5867e34220b7c10b0c120ad2013c8131ca5008e46d8229044e230c156862b03de03b438585f31ede451c2a185331582008c28e802709f605ba013c8c3228e089c7b782290c561c2c15681ef0a8614cc56080230a3a03b42f9802709e205be47388a9110e385447940278a86009c22288e50a66230c8a382271ede08a4315870b0e1e0ab40f981ef0a862b041158339004614742628711064607d407685f30936201c1f7842b1ac60f4c47e8889120a22bc0b781fd031218f472943ef9162222c47f891903fa05bc1f74807920e22cc48f891b0d4e0f4c4d840238e1614cc00a8807071e3aa43878ed709fe406401188e111ca0f4c47849158a66244e2a085ea92231ab437a490f89c23952486c21720a920463868709068a481419a470387261fe4408840b0e0642a2485c0170ca21c346f8904292070cd419885d3205906b60d68e6891eb130c25e86ad0a1523c664b8d5507f635aa474c17f18a5238e2ab837e913719ac44d48df8bf642d44e448ad8bf622b246bc5ab0505234e3eb8ef11c55156630b84510ab1233e1a18e5491771cc48a848ad847a0a92451c67305fd1d0e6bf87431acd227e38686f4906b1c7c41a473d8e7a022a41ac5f91069226e2159128909f024c8af44838a02120a420c72120a11f7e1058e868f8703fc88947b589c639523d2c5fb02a91d8640087c907a6312c76846c98682397235fc6c91049186e2fc8a088053186c014453f8842109c298c101082d147e1c98840894b1c9c30943ef83160f4c7b643759d8e34221b9c0d11f150dc61e98cba86df1a8438e86ca863b1f0c37f4319998a32b215fc55b21e904a633982fa81630bb415e87b5063215e200bc36f1aae488400b83ef11bd00a6094831d057e1e940584025832a0cc200fc2d51a81005e00f8e6f094a00a400b809d11ad005e012801701ca326a014c01f094a09e4451401f913614c41d684a5003e005c1b880a10146043c12f92210052346c020884f0f2a1d7c1b987df19690dce08e84a480530dcc014922086e7129429883ad003e005c050811d193500a625280170a620eb400f80a306e609dc12f80a1021e226c014853f06ea00ec1f780ad01aa1d643b0875f1be61f843ca884f1a3e341c35f90330af2407466882ed08a2))) (q (q (ReplayFast.packedGroup 6 0x19f455d49178a4e245a334c6010cd1040e0818e3a930b1c844c243c5878a3e024e2c3c91389232603688c88a4f451c1a74445895e119c29683e7004214bc22243758136025404e834f00550db60fe83748443149c1b640af844202ba628c4e118a108fe5c0823f1551258e18a8962957347d459747ef80863f4c04f43019a1e0c046ab47bba35a2ae2181c7ef06050af67ef87bb057928e65f084e314713ede17e91831209394e867822705f136866829224889f113c7db8da09c7b0c4c4fe4ad195a22aac6d6c31313192f068c18bc09b2735d464d83f31ac92e7e834828d050924064808b9e97532ea44f04a938abe0b8a52bca9303ed26fe52b898c8607273418189be93830c3c18189c09b1f05bc43c4d8b9b1e364c1f68d8a9b3f0fd47294c05840e273252ecdad1c7a367c6734a558a1a297460284db09ba2952520c4df09c2290235fc71b0d7e145291dc58b0afe10041d15239a47226a2870d0e1080148e65b98313165548de090811b03ed19d633a8712a3db47b44cd48918682224291ac4e10a2144ce8998b2aa4630b9c1a582caa45f32745a68b21143248bc6c8522d81820f8a915c0dd01be00aa912cd571fc6343a5aecbcf16b92d1e1c98b468a73341468785391aad48860bb8740a4170c3c1818996a40b0d0458651fd858236528faca2706862dea7eec33d1fb947ce4d784df133d47b64d7833f133144ce8998b74a3a3055c0ad802aa39f2d041a18a16a3832c7c187899ca36f00e411a51ada35a2cbc18789aca35b0c4418a899aa2a3312c8a8513d808a30940b0510594e6260c1828a6e979f44f488249cb979e272c18889dca2fb05bc0ed81dd008a312a78ec1f1018a2412603cc4b1b9119e626f86789803110c6b94a9383363c72382c0f90e0929162718a4494af2aac1828a9289a3131c6038c0109a2293a263ca57098d19e62758a068b1b19e42c6501d839a40728abc009026a120280ec2cf203945467278356a29714ac29b8660a28b0c541878a3e973317c44828b98979f0c541878bcea27f2fa4717513b8ad60e2a894c01904a9444e14b8f5921412ad656d88391569443655f8839155143d632c8f44a1d30c9425682e6a1c3162c7ba473f85320a5c296873e97db2fb45f88a4309c62fb472a8bc8a1bb0ed462c50d7859a0bf25ccc57d0cfd06c60d88578860f2e644ee89bd060e272a7d7c121023a05bc5358fae9ea319c40bd4b9997320c141898ba49e5f15342a48d5c97373d445cd922513992e6e5cd8f2ea19f3dcc17e50b1817e42c285fd09d04f51ace8dd8fc48b4b1adc35985a4a16b157c36a8d5e86730ce43598f84a15302e420b509d8b023aaa752c55d1d490fae1f58dc29caf395c38950838ce2463a83fc0b721ae2f1a83ac2a904f541c6388870b0d2d417e35986b7196d41660ac802aa0671c3481950518b92105a827d1bb0bd139ee73d86950ce609723a0c0dd0e8140ce2eb8f728d731ae486750318cde09727acc0191eb140be3a68ed2a03b0ce41ab50139fee44240d1500d841e075a373c6db0dcd3fae0f78fea9fef047c08c81f69fd744ec29a8eaa9fc3233434a4293852623327e6c67323413f063958ef49f6f11646734e3d99ce11746d646758cea19e42a24be7a3e630ca5cfcb9f1c7a2f9a7cac20712513e1635b854499eb32e46194ced809a4232642c6250fcd1b9e3738712975b0b642424b9b975a2e6a640cced19e931f663e8c8507da32025cdc30d17350e9e2c183a69ee719ec33b85449edb066c26045d18ba21c4a691c29f00460c9414888cd05cd346e2ea877b119a438268cc53d0cfd0ebe6918d19075e346a7adc5cb0a8930a661482e69eb300840bd463f8aea18fa7aac6d90dca1c4a6c6cd8d1b153d0e8b882b29c7b0c344e74ce380da38f2660cce318e532b666091ad19593c8e1ae835f03de3c8a2f7d1bb23ce17ba79ec67f23cd3cb6843907e866f0cdc35b8df09e333bac38691a0920702dc48182969e2b0a244064f0d8ce61a52780d03d1c89379e76b85e899c705fc67f4c5f99c6317a313c62705e646ec2a243e581720f9407485351bce3bba778ce75079d23d647a850499c705fc6714bab860a2eaa777c1f7120a3aaa775c6531dd31cac3794ecf8ad23b3a773c2911be127c602689f09be305bc11c8df083b307cc0f781d89db7072c0e081f681c302dc77380b701c2070c035881e9daf30fc4844ed1882e1092767d1990bd53b1e72c85449d6b097475581951f2d3aa61af87330b593a967db85ac9d3f44240724e95825e00aa747c6c10d8e354a745c9070de13a264cb8995133a26840d789a49d0f03140154e8386c616ca5d0c13302f5274674a822e822f2e844e881169ce3228c17f857d0b591d3e6a58c9b1af635e43a78d6c9cdf17c424c4e698ce2455a32ac6551c010f5e2dd83d69ccb024c1ab4e5f98360aca72ec33f1425395e3588e049ca702b42cd4e4f833a06660cc802a9c7b12547aa4d8d98be0ec46c64bad860a0c4c5d647b19e3e10da35ac7030f6119a61ed86b50cd2105a2a1c2c1068a150a71dc28f033a3c341584e358e5a3bba209c7131ace104a681c05b04e20ecc0bf8031011533ee200844299df011c8a54ceb8aae3a0a673cceb19de33ec22b8ce699df112c2268cee99d733ac6814e1f8d460d044f44e1da17e2cf225fc3e507c6174425f4c45823e) (ReplayFast.packedGroup 6 0x180c540898315062a1439287ab14ea164c80b8c71104642bc21685431f3206145388a8714da400c2fd919314f91eae5408983040e2a0c39290af0a8629c43d58f99030a2a1c53690030bf629f43328aa51e7d1eae541898315020c0449b86cf104e208c40a87f90f5a0f3c6e68983215e2a0c49b8a810d9e209c40a88230ff21eb47ba8a7d0cca209466e87c10a8629c4103872511720c047d68c2b13f6433c54384e30fc606dc70f8f3b154a18cc2fb85fb0f551eb61c88a31209a29f41cc8a788c070c045b645e38bc63dfa180c60318020c048069071243e32ac132460398020c048069071243e180c2ec8fad18561ccc8668ef5068a1eb413390ce99573f042f64c0198020c061808dd11d0632ac6e68df50ac6428c2d885810afe39c489f4cab8602374474185b304d629cc5418a811af220e419d8a771e0632aa6e8c301174b10b46294301860237e46fa83c711d2114c4cf426798a6099c6954301878e0eb42c7826b13060c0420d8ba4860309ac5408983150624dc6658a6d06022e9447484531ede042c0708ea091d323a466c4ba595022a0c53c82070e4a3aea55ece551641180e80690710aba08a430185cb1ba1161e20083a320c2161c17f4a8fa43e3bd24dec9bd131127761848315174924fe491893f062624e24deca8f061a2af23d6c5810f590c2e4de830b13b9413e7b982fa8c83185c32050338dbe1c4a806c55f0d1e1a44329904e8c0716cc11a860293b7276c2ca89dc8b5f157c2d74fa98b9e174c2564f039dd61c348c74db39e3e36cc2824e9b80fe080c74d4edd883639d2748c00922b93a1e094840105aa28322d2c5a523093a06694847e937726ec666904c9cb7057c82c4e0f856e1d326f3ccbd14ed09ae629826b1a1d374e2fd8c5097e315ac5e4c473070d16262c48ed294b3164c6bb45898df6329424b84990b12436a1b0c5fb12f50a3e10a873306c106661998335051e0662521cbf117920d0c52146bb8d760ea2423c84714b137462ae859f1bcd1aee35d8582894f062c25344b3890a12cc2404ce78336130a0e4c2071ba503a60748f59243906fe0e481bf03ed116e38890328007116c08e800294bb16247aa8fbe8fdf12e42f6445b8fde000a227ca5d19ce116c2274ce58e6241f2640c6af20d513de0cb84f7201931f663e8c8107ea0fec67245e98aca46ec36885e89b8341b429e911a9b3f355c66c84591ae912ce25984469a1b17341f34d0b9ba232546e08d588ba3342c7be8d428b9b17342e84c8b809243c263dc6510d3130964848f5502dd04ee097813a980340e47e2497d9a1e1e567358d56803b19cc8dd400392fa1e5400e80031cb6406c2968061174e35e464d83fd246e41246ba4bb58932127423387091d592e9e6bc8d6507ea326a4bec0a5079200723cac9c5003b000c00e8452813f1c04781401d8006027c4be801d174e479434c879510d52e9e11a855d0c07180c2f3497d8006114c41e800308a6027c2f68c2b12fa16cc21e826092fb027c861800300ca47740518c9d008a1bda131d1cf163d027e1319147013d218e1e18ed0813f098c41e809e8f3f312c743409f813e098e2298002813f000c43585c9013e17b442685eb012614ac2b2841b23ca488c7408edd04c51e563298d128c07194c3958e00813f0f341e18603013e17242f5852b0aca479476e8862813f000c2f68c9d0dee1ee4374809f0f75180e1e18d0d00061e542e48ffd0c0617ac1368ea11c1e15948f54795878617b464e84790dee1ee437486e30dae109402291ff1d860ba23afc2c11769027e022809f00be0184829814f1a1a1cac37a81c71c7e47fc27a842520f6105a25cc09323cd114e6ab8c9b07f635e2181c99f12fa29da136cea10ef611e2132d1b92209090e59689ab047f0c3c541400380060f2c11f91e50d3219645d3423f800601241e584551cb60f2403180a51f461c241368dcd04c9000e001823f1f520d8c84c423f8006300439983630d320d7c05282db2359000e00192431f520f34859919e846b14d429685b08007460c90590c3184a08d47d48003008e31ec8118c8b00c234ac4518303048608fa001cd791aae154c64d803b014a043c6128d0f0f3e3f8c6cf8795089235943af8003034a44f46828cd90d221a3c22984b91ad909b68619023178108d690590c308aa1a6411a843d1c5e19cc180804705aa3eda11ac0a5021e019405180471aee343c13682351d22437a921d0c508a9482e8d68b6f235a11546778698a373482c57b83091335372e17591b905cd292626e84db14912e5e4cf8313164127060f982b090bb112c6e5475d972e03543ae885c937f26fc4e08b9d0612268a920cd7b1aae115c6ba5183a30647d62ae83cd23e9460e8c188170d3148fe6828b44a47b15748fac5b10a6a3f12867d0cf13f546b61d68300a30711548a3cc2b0bd9433e5408a87112229c27f5c537088d3f7e48d82b297ab342c7358d4293970bc41734261939609824efcbd518060c4c4ef46779ee62f02330c2fb0cee198211acd771936355c6b28d0f007602b411a4a5194a2304c1a18bdc9fa7121424084ef088d3e060498f54980335dc5a58a770b2a2d32506c449180109961328a0c90d735944358d56988b04646224d07899a341a64bc16f192d01f62c3807c9c770a9c7f54a4d89c2293247ec71f11f90e76624839c9577)) (q (ReplayFast.packedGroup 6 0xc8a09cc5ed185604e41e382eb027215a47ff85d9138a10947508283047a23a491189d313e624bc4db8da913ed04e62f68c2b084a0bac09c8b6f0ad223a42f585c922e20b946828237069e052468e813b134504e617585690bd617247ff917105ca3ee420a9223084a34144318237069e07cc0f781f51a3a0cdc74f813b02722efa20ac5690bd617247ff91711bd60f3c2128399082a2834241821b05620a0c85482f111d2488c16181f7096627b2241c425079e10541cc85690bd617247ff91710bda16146fe82b10506120c85482f323ce3a9a7a1c5671d1a18a2610c24705f207d47a149118e5a13c44884a6594ca135461050a9884a052443184171e120a0a6f7c3c1082d30764f289f7125e27cc1b989b6977f2efc52d8be3183a243c601481389c237ba0bac095049a05d44094a6189c2132453050979ee62b0283ec2fb05f21c2490043ab879e10641d541038596040c12e507b9ba20be2493c92701a22222607d18b181d064e0c980c49e4b3c9468741c5838a109a0d4cca508f206a2768cec308493906396890723fd368e1a783bd1b4610920e2c3bd1da100a669a8d4b1aca35040148d6c837707140dd8e40a0c3004c879419b83363f926e2cd571a1e33646ba84591ef934f604e8002888f1cb4756406980d23c221d2c47b2092111a034cea100d1041e69e810702160e92034c0690b1614ac871446988d23712611c72d0d5a41aa607cc0f09aa308a7d9c1191f65416636886dd1abd41268fb848497ff1c0418f450f97fe143a603c15b180d3ec638f86109e4b35846bb8f2518a53bee7b7915f08453bb67508ee308f13196632844b9ada112c6ab4c35806a00fc61a4da98e523ec2520cd571efa343a268ced30df63c22263c4c71df6134251cca41147101a6750858b122e01a415648b1855e245c15687110e1e22c4097921284af22c415842559a2239ac6ac41a98352095412b8067082d368e68e8416956b2ad488648338bf620ca55ac679156934760828d1c953346ec54c87128b1b247c2c64bbb923e108a5cac13721f5227e384889e956f4754211458d87421632519d0491dd915f62be91e693b328cc5dd83411729217606285f0908f3b0c2134629920e1bd222bc6ad0c5111366d1884708ae1132423c85d1b511346263884709a125964ec8ab700fe259233ac7090ce940362ca860e90df16544374efb89a2133c2738a5e9b3b003c77d46a181a204422dac6a10b6919d638687110ce911362268d9c8f631ec46944a578b92104452b4bed8b061512521ca4317d90c46188897ea007039c0ad81c31d3d3f9635884c2930f0a0402b468d8e42261c390868c9f930f6c2824fb5920e1bca649cf2911f6324a79fc05b23bd1ae635c8d2703413ca68968b32927f3b7450a43a387460e9429a8fe48fc71f8c49f4f2796423c761898b4c97632ec41828be29e2f0c341898b9c9ddb10440fb4baf935e45a459849e797c22ebc18289e69dbb25bc75fc305142139b673689249d77267c74dcb21060a2bea5d4cba917b539c673889a89d0f26a441c899a9ce32cac1828b049cdb3f244a34d53a2aa2672360cd531aa21b046a64c878b9a216a059c0b321512fd67358c86947f09ec02b4a2d8506015a444c889145a25d41868a3e97972fd44ec8313179537e617d82f91ee607d42e48f1c9ba307d478e437b82fe0dea6e6c94712aa0c4c4924cab9e523afc8604c7196462b9c7768b28981b28540688946980338a478f922c97932f6c7368c0c97430b9409b8aa0865b2e841964ba5a172268a5b6cded0a211ef637787bc95a348c41754a7d83e601c2537c4fb242d0266568809913460c545f149638c4a10fa3f1c7e3061e258a3f1c929062224ba3eec2e31f6a0baa303d2271af1167e17982e0821b043400442438dd217b202bc6070486167c02b424384861dfc91e47ad8ace1fca3bfc0570c0e1dfc2cf47ab8e4e3c5a3bfc0570c0e107c1218cb30aba0d3c2f6917118923f04132460388c6488a2d2cbf11d59167e659859e8487015c1218cb30c06167e67282648487015c121859f0ac216cc2d8857d138e16cc3988e151d5a2e922cfc24300ae32cc5d2841d04ca167c91d8be88b3f470453a4303a12e2a0a121c3c700ae32cc303841f069e167c398824304ca0c0c33989c7231e23342e6880d018e039c20c877f0b4a073c4748925133647b455189a08c0f015c301ccb30f75161e5a58e9b168515ce32c83868a27159c5e4445f883e4474073442d8e5a17b21dbc58b0b0d0c06671841682fb08a47d488cc82930f047684057860210b434c86310cb2194c3018a8113062a0c53d8a870e4a081c26d9125104e1fac02b90f514ea081c6338391029205fc1db8a76829329d4289837914ed015e34c865914f6260c1038653150e449441787d515061c943188e190d021eac3d6826500ae0e5c6e682df1d0e3b741e74057875a081c543912510461fe4413880f102a136c541872500ae0ddc289845f027a05240bf817d0852181c63886fb1e4e29f42ba85730919015e08783ad150e2a0c1e7841b072229dc2f68a790bbe17e42058d2518e6015c3ee47ad94e6194c5438983126e23a415a826505ba29c4339895e8f571a6432c8a7b040e194c5439125104e205426d8631231a38b43998a6f13f61a6c8b78169028e198c53e851322fe1232216c7bb0602) (ReplayFast.packedGroup 6 0x20fe5838afd15c615362528ccd146d1146590899f16962ba45a188db094a2154182880115f628dc1e88d90865313bc3f38ce681a700e419480d286fb0f2c6598231823a3a52061c0a500ad00ee2bf83c1226d002e001825f1aae17242289089018602e41d683cd1a6a326c0058d77007615341be87e10bd61e5c2b482311a1d11462e491dd1ac211446bb800304be355c2f585690aca488c91444519ffa103c2e483e7069e0f342f3855d084e1cb43568c23147a357a005cd57193621ac229803b07f217246ba883f23ba0f9c7fe906d094235b400583cd0bce13c4213400b880e35846ab8d77087a15348ba8d7b08a2185c1bf87d90e76201400585c0907f1724001825f1aae42241d683cd078635dc6b091750aea488c710883f0f2e39f48f78d0e854f13bc21a8cc50a3a1c3489140e1854e0382500c033140132062a28c81208d1ec667d87b09dab010c6ef80a09d6f422c2514e8f887a37f21d0c3a1093938ce776912907cd37f67948c9a9a13039c88e8426836707f406881b28eab03f4684408981121d547f84d998e4236626edd0dd1ab90a5e14d82970ba6376a6e8c4fb062d2d7610781db02ae056c5ae4dc382de1cb47da4d998e4a2dda6c7c3f11b31361e6588dfc9207240c0ca8bc682f737ac165406d80da05ea163c021058e4092638cc9d202929768e38a5d04b92da651188391429145e09c88390a2e3ddc638413995da2d4c5b481391dfe2c5a6c0c41f1fdd29968b68b2c94c329845324ab192e22ac476a87e4898707c426146c58d8a3a3c6c34d519afe1b0c6c04d499aea326c1fe8d789a8f48145984bcf883645225dec5cd22f12d760e88d8f038d2ce66f58fb91e792cde47d8d4a8dfb155437e8b148de71abc39686f28b07160c1d44b13a17e0a12587c04d2439128e6a48d4d1a86128c6a34af995f2137426d8a2895f32dd42748a2294ab2d7452a8bcf16912ac65918a1b067a2c4a554c55d084221348b8841695172dc42c98b72804f2c3c59a8af9166e009c59c4a899c3a354247dc8fb1c66098a53ecbe9177a36ba1f5c3f707d527f653e8e5513fa2a245588dd3155112de25b922c8bd31c3438385e882732da409c8b4894fb281c5458aaf14fa2b5a1f9c3fd07e6370a314c5ed1f7218a26d1d1c302452f665978a27169a243c5b948819ba2461c7df888094fb17ec75b4a618a1a29845294a3b8a1a2f642708a3a8f071e0c6d149618f063b9c10189608987130c53e8ce69dcf1e0c6d189ce9d33080c7e14e9588a6405273cca2316ea0d0458b4c3187ea30c2733c449148138ee3748a669bcb091c7b74dd19f7237ac8b8867f1ea92fd65fa8c949b5347cc4d44da384163e525e7cbcf09ca2dd225ec4bf09792fb68dd8bec94cf1bbc0954921924225d252fc1f5181106d627581b4949f09f41e6827a949b391473c82e0899729342658a4f14ce134c52f4d95a2f60baa51ec5c91dae344a241c483093128ee51e84c9147536466e888a298af16ac34c410d9e1604340b0479f83ba37840ab879e8c7f185c31f4c0f819601d462b4ab38c362aca526ca4d181d30061448c009a37149c7ef4cbb8a4e32ea63fc3471fe931a60f98e3a845708ac74a4c4f84523d6a610c699245d305e1148d1a8d6b17e435a43e5844e0f925dfc11f20252e3e0fe8e98872b0da41ca46e18dc242d2559c6731fc127461138eee866f3b9c19b46278456189a4dbc55f18fd22c61a591fc910310c4627873718d1218e164819890bb3bc414147ab8b4615123bfc3c1093901c61e080708c5b0d7c8cd835c89ff17e45c7448383e207d442e439f835a222210dc03913a1036e06d81f51f2505d60018056825717b4615812a82731354511412b8256000c3bf412b82723ee46f585ed069e04ac2ae891d109a3f141e08fff120e05d410d823704ea22c41cf84250e5a390437a8d9d1e16058428d810c873f106420b81050212347472d81310cd2131c2828d74843717b409c812b069e37ac48e884d02ea039c1e3821a873703444a64175869e0566761815b02ae109468e8148825704e47dc85ed069e0564396841902ea15a41698237120e390437a84ff0a3636747858161025a04ac5848c21228105d60ac841902ea039c2f6891120120d3c7dc81390e5a3d0c10dc25f03270eb47e341758bda3b0c0acc1390bda37ac212815902ea15a416991ef22e23ffc12085c91cce08dc1a7815d02ae161468e8e43082e0e6c5508ea7039e064a0acc0531cf2379431681590b92368a0bac42502723ee42f68deb073e086c0ba8285012a120c13e44b38b9636547834483808a0974171810b001239cc4404175873e086c073842504be04e41d6834f02ea0a14171804504fa0bc452b8fc6873f109409c8fb91bd6055c1cf8483079e02541ba827d02060b8a241c34f02ae10940ad8d1d081a0e641cd817b2006071c20acc9d17350e7e1a7815702b634740ae825f075a47ec1718e3104fa0bc40e38d0f1aae11347be4323892a07da09dcfd501ce3ccc165413985d604e441e877e82733ee41a785ed05d615a44838fff05ca37ac2ec823702723b0c39691ff12220e3c21b8d7302762dbc0cec8e9134504ee7058237071e04ec559891724462f8c52d8c03183e2e443d5896a8277382c1e78419204e0e7c09d8337058e0674550413b827621646c8413b97c6307c4b58c171746))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63c499820301e602041e98a27022a1d943bb87eb102a060c09e8699138e163c33183bb09160ddc7a943d3831e24cc06d8a0f144a0d9607985fb1135063e06d8a0f048a287c0b58365144e063c1ced1110ffe147a1b2ca25042e1cc41b190551d5a285420e8a29143213bc50d85df11be28821a3c17506ca16ac1a38a2686cb0d1c34c8a26868f2894189871f048a287c33280db141e17ec50a8f83234a13bc5148a191442177c2da40db81b60d946598a1506263b74513829d8ce622ea06dc365068e32cc50a805911520c4c76e8a27048e19cc398864d02521c4c06d82c10ba60a7465b90890d2a0b54140436593f632cc1878a14868f32cc50a8347061e27ea1a3ccb3142a01648af82471db9086610c8364848b09145139163048a289c1a38a15061e27ec5f78edc868f28941228a27068e285c3388a0f073a285418788bb13f50e7602c84191436107c49986710e6222a47c1871314320e7451485df0e3236f44dd885507221d8424b84b114410d1e1228a27068e24cc1b183d288130c2450843d3868e24cc20e83ad142a438476e4347810228941a38a1507a6283c2fd88d3047a100476e43d3848a289c1a38a15021e02041d68ebf17de02946294347848a458c51342459966102a0c7c41d143505b639a8fa2819f08f42004059944a25bc0b68933019e289c2f98059142e33e442a87690102080c44d8c8f01e618820b6c0cf144e1ca44b740cf80b2285c0678a1d218a44c450c814186f2355a067c65920e101664b78059019e107c49940cf92de016420c8a1b144a03d41018245143a05b40c78a290c6e1c7c2f988ab0bda286470985df23f2033c6eb8da71f5639142b58f2118e6349467f83150282303a0c7c3471266063c50c434792de107c02c418f92de016420c8a1b144a05b42f9820301ea0c4c50a840910aa3ec42ec83d31d7a1fec401881b0ed6044c1fe85791442063c50983471c1515e602c8dd50c550f4e10c83d2881325bc02c85f30832286c0b68313142a086407a880108120f4e1e98e35144109160b6896f00b2091451491a508170c4c50a424592de016420c8a1b143205b4512871f0be6177c30888550ec22884189824482db289c512816d144e1c444b791c500b1091686a8a1482db25bc02c816d0832286a0b6c96f0b5627ec02c841f126601fc101858f0be603d464787630ed21fe442a84090c1e42641e380e714320fb46184059944601642ce8a2481b305b456f40599446289439c89330d9e20a402c876708161be202cc96f0406286c3048a0f01e6289438f85f30626430450a8ccb104620a478785911a7e1d9c7048e2b1ad6045425280ab005e016406c87591be60c34122440b84161d6c647802f01ea1c842f9912f145e208c0568d3f0ff2102c4b7831300fe285425280d90eb237cc18689fb0be628442bc80a71c56283a3adc767105244ba2cec2070be616744998a19197a024c5144739944a081c392850d0e1e17cc388910f12f620a42ec88510c26163c3948a2706c628545b4833b1dba3c644af8e5d14511ca638583131f4628522cec2070e4a17cc45588a70d9e25ec4118829105e34fc3fc876710a2184c2a4872902da283c3048a1b1de628bc82686f900f20fd40568ff10eb603620b6c549040e03cc7158e091ad6045402c85770b7a00bc05580810b3a20dc6f98739015e3e1c0b687848e5320a43b3807f1e1e323c310ca0f0c12286a2e7cc5700ad12965128c2b1452137c860882510be1c842e785df1ee20cec54d84a48b9f137c38d893304161454412885f0b9e24cc26f871b0416145441488510bbe32f438086bf0c42433451346218d16183a2e7c33b216e12961a28a128773172487c432986521c9456e432995ae1c7c56c431d87822022106c31d1e2505ce0018d3d012e0ca42d3838b06520d8c3108b21041a18840b98b4887274654252420d8b9e0834310800304ee163c3948393202e20a442883b911c235a42f9915f15d10ee63108b4a872734f44ce872900e6278c47089a507720e4c4d08f6f1365173e310800306520d8c0b982770b1e10042e78f6f1752236c48988e1894a215441588e092272eac4f148db96fa0c144d9483f894a3abc760420d8c420ca41b18173041a2f6c10289e0841b0834602462180060ca42d385a102e634f4210883f081e236c68985c90c423b5a46dc11d08a520fe08e880d0bda05cc69e811b06521cac7e28aa9237e46ea310c5a71225173e0b98d3d0841156e59684519fa22c1a1bec16f05d60b8c09788fe865334f48088fc5079604742299015000609dc0b98d3d08423dbc08e90111f8a0f2c13c825f021e3dc47cc83291942357468a855b1ef243b469c43299c3a2c045a6899f16962ba410387a482e734f40b990111f8a0df214ac313166108ee32e88e482e705cc00185a71ffe34f420e85a104760a2411487310796046c08e821704ee024404b8ab708a214f42e985cf1a363bd47d483292226381414a8a91005637248ab854d9ae620345a244518452169c61f9165196d08ee1148e690ce2271c3108fa90a8905ce39880030b4e168420e909b0796047413b80971a7a424455b81730b1e32cc20e909110d611420b9c7311966163c1e887f104763bd40b9854d035f2c8c58f8ae715ee06bc5934173811a05cc7348671224e271a2a6c83f060a26ac4ca854d1341) (ReplayFast.packedGroup 6 0x34f424183cf090637ac37786e30ec605bc36b80c180de38dc69e8bcf018212c45f68ecf0cfa0972241c3bd0ec61b8c2b385eb237645c47ff878908ce11d41c28c7b0dde1b5c71b816f0a02120c59c862705c9120e33e8e6f090641948d747659a7a12c23b1c7630dde140427d84c51a7a1cd446b9067050609ec7ff9171109a14c408bcd3d0eca381c08b87e51a951d9671481eb03e22c3c84341178b1e381c8e585d914d2045c6a5904115611d8e39a8d3d07820a0a39acd3d00ad0cb60b791130e6a393c1968f628ec307ec0ff899a8eb7393c71447398bf2292a39acf5921251ca63088f188e4311ec3f9847e8ceb19d424b47038876160460c46c788ba33aa2a7c27518150c6e0bc80688147018c02180a284df153c1378f2b07660c6a35ac54f04de0ecc02d8a008d2b19cc82146218fd22182308c16f0e5616842d38fb48b6b00ac12682ca8b3b1c2490c451f82de3124775439b8de20bd435586a9196d0c0613e800285eb053c37842c782de48846f1403980723a5c81b412f83ea0c02081c39b1689002e2da851f00160bd406080e70ace15a42b2855d0a6614bc29584b104fa018c16387b90a3217b417182eb0dae04bc022802b020644641798dfd153210f2163c55d0ad212c428f827d00c6002c0608f7b0b6a32cc28f800b01820bd42b385690aca157429785d9090a0bac173833b0b3a44642f68ad108460b1c75045b58016030421345799a3a15e45e0451f8182030c005c1750a3e17b42b2855d0d320304533841905ea039c2b3800b0c220f3c04d85650ace157434c8cb30a5a0f84310852f0d2a0e947ba85b48d2b15942b491e9086e0b9a310c47b089a32744ef46118aba15a4308400b8aba15a40058611878612c2005c51f0bda1cb42b2855d0d320304533851d03d630dc2ae80c10ace002c1e745b58d322c221bec44906f9147e28f85ec8b3b1a64920922317222f8c60f8ee514b5147e2ae856505ea030434c812b06761a641a8922317b10df6718844c818315742b484b10bda15a42ae800304fa159434c80c10f72024404b8d3d02360484299852f0a5a14ac1a586e51f022adc1be825d0cfe223413690b1092a48da1bec2f714ae15e2060c0030122025c08d8121023a0bd42b385690aca1574297852b05d20d7413e837d05c6455c08182c105e20bcc91b80c10bda024c8f38c208973298452942f58bda12e428f85330b3a12e417a851f041e0d540ed44b98a3e15a42ae84b885eb147c2b4855d05ea12e608e84b085eb159428f85ed1d8616d46da86d70dc61ee410785690a66055c0ad809310f212e45ae9079123234f42108ce30a623fa417182f5172916d628f820f0a6607cc2cb81228b3b421c2cbca6b000515e638891c9082d147e2f685650aba1a64761842706aa04aa258c28500ad054e01f855702a512960ee81ad00b1127e18b8e631bb112268e291e5187d095e41e805681cb15a42938e27009a17b412b8e030b9602dc357834b0816213c072440b8492092c431854484af01342b4888d1faa45c412b440999de015a1e9cef51ea10d1e0e78e90856b0eb482e8be8848b12c485640db81e63cda02cc05912dd03662ef8d78813b1d8c3fc8ebc80b301640ba8347144e03643398f6701390366508893f02d20ad450b8175068e289c2d580db144628941228a290e36081c399916f143e19ac8878ef710460e4404e910707a6284c24f8a1a813b036c5118207144a0274499910f105221443b388231a7e20bc1a3817504be0914514871b1156229c50785fb01b2332a1a3c0db14460c4c1a38a14813b036c511809d144e0d1c04e840b144d02760ba82b5142e16ac04e8a25048a28a406d8a23040e286465e85fb0812456c50742b5944a036c51182b5091227ec2cb830f141e061450a448989120ad451280db1446081c1b18185144e1e94507448981b6091451488a9142a2da42058edd06760cfc5138673142612ec4af86b7049e1c1c232d05f15650ad61d682b487a737941368edd220e2852122c059115230ac122418f831e3f021a3c4a514310ad606d8426848b285418789fb0816289c3958edd1dea063e35486ab196e3f3206dccb3142a0d1c1898a27031e24cc398820501b6283c76e830f0ce627ec45d8653142e28a404082450fa61da43eb42458e3a016477a88a906b60ad419d8a130976417c35b824f1565063e1a38a25048a287c20f8a17031e194c5148a1d0c62036c507841d143605ac39380f90d6a17ec10284890e0605fc1da87cb1016212c1ad84650d8e27221a3c245143e0d1c513866501b6283c1898a151c1628941a28dd50bf61c7c5098a29154a212c6de8a18868f0f4c499873100b20d1c0a78ef508110d1e1e98933068e19cc204c363127d0d1e1e9893302e6147c20f8731068e287406d82450af227ec204919708860c3c50a8e0b059e3a7440e4409881227ea2bcc17306c6285476e8a150b42169c50e8a1f00b222a477a890920be1ac45148a1306ae28844b1833f0856317228fc3d31266107c50b8a250e62036c5078059115202144fd8363142a081476e86731dea1a542c785a70b422424514905f14260cfc1c943d387a6122e62b817487a70d1c06d8a0f142e020407982030e62016408a87650fd60f4c1dd858f029e3bd476e916314290f4e50e837914310d1e06d8a0f048a287c0b58347142e)) (q (ReplayFast.packedGroup 6 0x35e2410c43d1c3a24b2366c4290d99202661683ce8f8b062c5c747419ace202239bc4c5088d161e2c3873714f60c3c4d1473795d6161c30f8aff060a268a344c20f23a22082156c20f23a2345c17281370055060607f915f03020ab2129c71904a5174e2f68d788b0f174c2c38363164919360b991728ba7174c0c28aea8ba71a044d18b830132174c30fc0ff048e193465d915f055a346c0b9856320e9174e1868b9c8b0f2f8c0c28b908073343c6bc8c9b1aea00e46b2443589723dea205c24b12410cbe5638acf15562a8c49d429b933e2d342c3894a83e73e2421a885683ab0f2402b4071837247440e18d66804f01c4142807105aa02dc02681f30ffe191c16f82db050631a414d85350ba617544f88297052209246768229189601c410781e30e821f9c0ea84c50a061f145e78d8118ce009a14dc2290536092c46641f380e202dc114914b1fb6411c14d8285047208dc16d8df1065e102c141407180ae08a40388fa90b422332038c9b71e9e187430f855f20963f6c02b87370452411c865868912be07ac0f98e911b2a398411b80708e6f015c7a7861d0c3e3f6c05b82db208e0a6c83a8689068a1c4c39b841f01cd190e2bd88cc85530aa43214935856e18c409e82e49267138c1008f7f1a6606da494c2031df924865db8d1a922701644898d4a92330164489cfdd1a8d2406633826091c3246c76241818c12060483a817304f9236e325865b0a89234e2d5916e8d371a6c2d38654917f19c47c443a3881a0e8a134c5bb04d1075662581d480e30cd472781f103e601c245dcf090df639d2455c2751ca10efe2b0857f077e16c2308c16f0e563f34308801d196d22a60b786730976480c4af824f0cae191c7c248a78dde3be2081c10300b101c61e680709137235c6a9489384ea37d2443c8871e2e268a443cbb113d9220632e81168fcb1f9449a892090fb1a5c2d64879a0c205820a5c1250295218e835869a87671a2c1388ff081130ecc02d808890c31fcc1754483890617b2222c04920450e3e2228467071e00440098dc0907b3eac08e883c909f140427c8436907b0f240ae8ec8906f3ebc00147ff8c361ffa3adc16f0eb500e62aa803889071ba424148018e5a20023f5c4db0fd504be388812e8f072584286878290432e84175432b865643a23a0c20f0e8120760b78fb4833305bc0cc481b904634fc4178785054a058c79c480b8ca23762401c21709de34c2400c6ad23651ffe33988708ff71cc434d8ce520611fe62c782848fd7081c78847e980b2439449b47ab8b521eaa3f2c1fb03fa07fc49447a580163ffa22cc0ff1a3505662ae876502b21bac22c87a50faf097c4be47a587960efc790889288b31bbc3758e4505b21d1c5a241598f4a1d942d58fc50a8215748b88fff109a097c77c812b0fae0904526815904ea11645a241599df20b845ea815924651f5e3b285ab0f4a04ac36e86e91df215748b88fff1f7237ac16b84a50276189c5a287650b561e94095855d1ffe3f1422c82d5149d1166374825f0482293422c923312fa1ba416f8dc705f22e6a22ccbd51a86353416f845919a51e963b28f990b5640523b2d23d079a015a37ec5c50c1516ee12f80028a9f153c393871d1825153e5ee871917c1135e7bd82ea887321f413f8a7487af158c2a740ad887232c201cc3f5015a2c541eb85bb07ea00e426b86fc8adf15bc80d47638086434a39cc3f519e515f62ae91cd0b5a15f47df47359ab20e0468846d98e9a189c20046c5a2563b4c17d43b19b5631dc1d88dba8d83039c16c81cf05be1b0475c815d1c8a49043148b628d830b640e782df0bda227c8c7812b1a1118a636086c51aa116d61d68a7c8a2f394481c904e898338f450544b980c60c02249c56520b11056796908721462d72122c217048a3ab21f7c04f21a50e16083847886470c8c389415f818234f484381178906057c08b841502de03040058fb90c5217ac7ff8e410e5e172478d8eb1117e0e149118ba31a990e1691184b882bf1cd47cc8d3d022e31ec20f841b050a0b6419d85d911d2488c4f989d313ee1ce44f540c182be045c69e80c105b212c2060c15f01820d5467484831bd60e1485d87891d623e041f7847f09263fda060c11702be120c0608d3d090a015c16c827e8183045c0608d3d079d0306113815f1bd6045c37286d9018110560a783d882bf045c63d8e0702de120c2ec8d3d083e106c08c811f1f7237ac7cf87650ad2389c11b80e51ffe18a44838283210a1c540af82e519ee057475891cb202a2ac428b415f826e48542da82f12211045e241815f0e121c1c395872f0dca1cb46f5884d0e6a105469e8fc51f720f041e38119023e12148cc8cf709823fdc1d28177058e3dd412e8b130aba106c7ff8b9b120222242708116882b34f41e083c72146421c24e84c10749057e241815f0aba3f142a086290e6a34f413d82d9078e1ef20afcdeb0aba089c2c085450b92208448e871309061bd420f835106aa0d2c3b184150ce619f47288275049a0b9c0af8f6d078e0e9220ac55d0b02089c2a28d3d082a1dae2d58056882b39842e482270aba2204173919902be297478480191f2e39bc44384148ec716042ae82cf0c4e3a02241cd3d0dae1bbc371816f0ec638dc241855d07823f148b8805704ea16ac8cc82eb05c6057c23586271672097400c8e6e8907) (ReplayFast.packedGroup 6 0x279c5d48db71a8a1b0c071436782e6428c6048cb70b2d0d563858fa302760f5c049870f023e0d547fb909d05e20b9c171918120390d56049834d0e163e8c09d83d71f2e33dc6e591c686a700bc210434d82e604ec1eb802f0af64324210820f020241e406f832381ba274485d892c85ff00bc86485b30af6089c11a86050c1504ee017813b0c02108209dc1730e1e1c2c09d91d9233a190a15ac02f02e6306c8ce8c1b0842180417f41c188921f9c6b9402f856a085c20e857b0e1605cc28e802f20d246c40e0860716650ad638587110d6507065f482b51bee07043aa402f98a6085c20e870f0e161c4408790872146048c64d841301fe2ef40178d61093a1bf46b28d7907ea16fc5a38b3285ff15ec385871123ae1a6c74e41bf96e220e459640e3911e20e45ee406181c601840df42cb879e15ac40442c388f618941d242ab8e1a19c42c141f580be105a0eed21b05b60e7a0ecc36706d2365a0e8c5d71ed5072e4aa897b1285070e00d80e6806700cc15541bf80be06fa0dcc2f304f5055e1e384b08277157c83585b0817b0bcc13e406d822200a66f686ce80470a7c011891a803705d4014801b06a601b437486eb02760b7c0ee804d0ca619748698f5d0b0a055c3748f5d017a319444341578cba1ba41cb8ce11d4d04ee0ec81d102ae00a403686eb0dd2006c76181b91b8e1594325834f10a604ec84b85c50b92072a0dcc1d100da00a432e8f5d0ca60764374801b06a6070c0dc804b03ee434c58481790b0a3e6c75341d983a200a403686eb0dd2006c0fa900303b1074600d834f005201b437486eb0aca07746f181d105ae0d4c329815b1612394c17c85c9049a1e7a0f1c27d050a018c8de41d1805201b437586e903ba0b5c03680290aca1bac36886dd00360d3c8ac84b303a21c4c325891a83a3172c2b287110c3a102c62741cb9faa342421283231bde12c20abc02900da159436e801b069e3e4470185cb22b2188c6278c81049609f2036c0290cba01b4014801b069e0d4c1aa86531e62072c0e881e320ae055c8e880b90c0e40520abc06d06aa3cc48da81571ece2f1c00d90570052196c329825f069e371c17e82ff15820b54161824f0d56175c65a82850b5a0eb46e241e38052194c1a98b0883a3072c014865b1859072e03683551e6200a4329835303ba378c16b82fd161101b61a9802900da194c74a81cb0052074487880490509072e03680291c2a00a432981ca83a31404014806d0ca639140e5c3531d2901b600d80290dda1b4c0e581c102ae13e436f8fd503c601b40e8865b0ca6377c0e78713069e0d4c7128323059601345508e9f21a602cc24a845b1eb10c8e1ba87f501650b2e584859f04f507468468ced00860742036c1c10396042c7768de51db60c8c03641d1978e461458941578052006c1a7815703c502f67ea80bc832f0c044c341578c96196c48f415399aa335c1f68cde805300a434c8353003605d40cb815303a2073c1a6837d02563892014c19706a6006c0ba850102a607440e7834d06fa1b8c0ab84f90aba21348b88deb1ffe474c7998029025615f2014c611059600a21bec7291d290d360a981970a0205d463082c79c8a0ab20a9c1970a020b1c722835505ca213c35e81a51af635b46ab815319b10b1e1aa82ea832f065c75c42ad878e0f24142422b84563eda0cbc35502ea006c44f81970036211a0f1c01b1da1076e395839a832f04ac2d5904283233a84478417b8e9e33620aec0611ef5006e1a9820f03b6047406f80dd0232006c1aa819102de48ac0ae834d03c6065c0bd831705ca227c1758deb242a21c4713417b8ca6197405e90e718ca221c04c824d136217a4141415d83b6037406f835502de06e47fb8905041e006c08c82c7032248ac63c815d023a0d4c02b827b1c8a0b7c18b889f1bd6463c1be888680fb015c2d584b08037076c06e80df03a605bc08c8edb120a140427c81cf03823b0c03e82ad05ca1fbc00d8e730f4a36cc0bd407d812624142f8811d0dbe1b4c72c86530cb61c4c5cc885b00fa20247d947ef86a6076c0e981cf0a02037406f816f02323b6c48287ef09f2083c2f8844103820ab4172801b1ce63bac6b988868fdf047427683dd9c8a12c20edc355041e05bc0ed83dd0a023eac20a43dd936e26cc0e88415136e26cc0e8816f037a0d4c76181731a7a000c0489237084247443f783dd0a4a3c6474a47ef825e1fbc8d08597901a40520edcde103b6165c83c49b3937626cc83c49bb841e000c048835522f926de4db8d3d06aa3cb24dbc20f1d86368c001809701220d5464b49b386aa37824bdc30d12491d0e3a18bf9148e13a45f94743949229145fb43eb87d61d0a4b0c55f1d8d25768178068923b0ef421947f5878601944ae45e98abe15fc7eb44938bd21bac249816f123917a680c8fbf0bd1124e24986d1095917a648e855f1f9e1fd42a242a78abe45c47dc85e9095a3f3a0f9c2a70e1207ca322c6910d1e19142e68cb700ad07ce38381f291c7103403289608feb171c25643d587aa3fe43fa47db8dc617b22abd1a915a1149600585ea8a47155c4718de90fb6148c292496f8e62366a4b1cf5d018240a24b0c42118b614641d3495f84e6000a1f5c3eb1b1e369a49fc3cd084d24b667b82ea924305cc2a3909c919b41c42e28017230d216e42d853510b6346464348578606))) (q (q (ReplayFast.packedGroup 6 0x57e0af8fce835b055c146419d84ea0d320c0c277000504ce18d8ed2823f010461a403d807e00f462140e38fe248b41f18bc5017607da046c08d20aa07b4726841f069e13ec39680950cba29bc16c8e8b1c221dfc881408da0aa07b4726865d083e0d3c27d872d012a0d4c88f401589de07ca009c5e90266004c39883c70ac20e1c1c580151a0213b42d086550a7a038c046811f042e3ab4843892117e22a3a08fc3c70ac20e2c00a813300261cc41c385a10caa14f4071808d001e108c0c0921f0d2e047c77a82ab1c8e11e412e4181878e15842b9813281c70f1c2b0838b002a0ad45dd408d878e0a342b08d0104f5004e0998013078e15841c5801109da163c213842101c6040404683bf046a302c29883e70302397c74181ad0fe60e1c21384f703a206720d6c3c70ac20e2c00a83871a0219120cec1ad033a27f20e8c72b11c906b60ce8ab4830315841e3808d18160a346808c18811b04cc1e3842706c61684210810101c6004c2b0838b001e0e1c1468d010fe613b40468ea10302428c83c817d035a119c8a783a923d609b20d6c38b0022003c14687f3093e16fc1ba408d826616841e3842701c6108400985610716005400784ed011a0ea429881ad092a0d8c1c5801503b60e1c14687f308fe074427b862e83a30e1c3f9847f07160054146837506ae0b9c16483271b0d06b609983c7084e0d8c2d08421020215841c5800f070e0a3468087f309da2fc413d907904ba46a46e5419d86760dd2046c133078e109c1e38561070e16840718013051a34043f984ed21ea0b9c90f819d08ce3dac0d688b3214602320d6c56121ea0dd41c3828d0fe6074439f85d6833b0a346808fa709a209ea0afcd4f0b6505668808af082670f1c09940138bda37ac1e38561070e124c1c58013051a1fcc2ab8133851a15846808cda823f109c21189c70e623a8433991bc80d33c241548068822f47440eb40c1801617b48b880c10782423c09d81570bda030408f800b0bd617240628c9d022d047e1e08d3d00ae106c08f801b145a12c442e8f09009a05e490e41178bda3e6480a40c19a7a17b40ac86eb0266045c0609086826703140ab8d3d02b2057c02b800b0bd617242f6825f075a04cc00d91ab073504ce69e8157079e17b4062815902be015c2d5800b22e237ac7dc813304f5057e2f686eb05b21ef43a3819c82b334f402b8157079e16ac00585eb0b92171c2a085ed1f3237ac7dc87a5018a02540d6801b02b222ac16f82370cba0b540af8f970859057e6fc81dc82b31b7400d8d3d079e34f402b800b22e21e941d6815f02b232748d58f9711c209ec429837d04b906b669e8157079e002c2f585c90bda03141d681ad02be0bac0ac8c9d003646aa0d6c0c50bda055c00585eb0b92171c2a0801b1a7a015c04a8237035a3e5c060842d9eda131c6ba41ad9a7a0f3c1d690871102066e64e815882af002c4e285ed02ae39140cd81570bda391432e83c7211e0ef44e28789012a109409584790c01066e0cd90871101066e4b1865d1859055e4e2815682bf19740af413386963d5437586e510a6189c5688d290cfe04cc24c40c5818a1e943dc845f012a120c2828f1f001617ac2e491710fb617bc0b78deb1f7217b41218d3d00ae06b46ce819b046e10b20cdc88b033510b602b82e303721f720d6c0c508be1ee412185ed035a34f42e78057012a120c00585eb0b923ee421683c10dee1ee43d285eb0b9217b436b8243115605bc28282e5046e1ec426188f4885b34f43ed80950906002c8b885ef079e12c4172842d091e110a216c057046e14140b7800b11ea3d2c0cd41ad8906407c72286f6818b025412185f301371a6449f85ce812b10b40d68699083e0d3c22f85ed0e5a039c25985f30a3a07ac0f7800300161e944e2809b012a17ac91192410b92031464e802b2092300a0d6c1ad08bf006c2f641ad8bda117c20f842d0dd61ba407384b3060206b402c445f8aca107c659842d0bda1cb437480e70a3a1e948b881ef09660ee41588063138a1fec638442d885a1acc1e083cd00ae16ac22f41ad85be06b222fc709083e1c4465983ad0be617b4426851d03d6117c1e38c37193a05645cd865d1eea0b0a259c00b1ffe17b439691710bd646ec25985f30a3a07bc158841900ae0a0c2588605079e391432e812b24460b64305c8e91359181673a848f117512ce02b85ab11ae19c420c8e750965180600d84b105b2488c4748c1d12fd17ce71d85ec8bd30f2c02b432b88b60bea0e8c2e70656074423f431d80620bb40bf81250639126e769827a863b054418e876c892f0edc4d8431d9be61ecc7ec8f8682ef126c24b81770639179e07981151d4628da2e6c4671f5516fe61483568b3f12e405045978786238a249c4930c9210c20e1c1c30bd9125634884948b0b1b74389458386f2450a27cc5ed151112ce1428f01079d125634785cd12c111ee12f8174835338cc0d4441396ae26841898b228817100412786d8873f0824101899a873732744be437d8b0215743134375851a21821b3c6d320650d561a88e0a86a70e0c745434d96de015a17fc86b203e364a09dc7a51d89038e2bd870b0e2204ec17f81730276038c13d90710b650bfe2b1887c81c700bc864835501260d4c30085e7081e00bc38582ff1f460d348e58173027642f411382b50be6163c1b3880d1486) (ReplayFast.packedGroup 6 0x2a0439b84c51f06121c2738041155602b46d68a84815b347c4df4041898a121c27384d5034e07a4056892301a22624052834f0e5a108c0208a850b66197411d849f205244d2056c487034e131427384d503d20cbc1a78423153e0106356804120aa0f640e281eb0cde002c056432f814a24e4553808106fd07a656581e9234a2ab20f4c98f06262a1418291a91529069e26a84e7098a0cbc4c78acb03f64694046841f15aa2ab45698419127a05ac56480d101ea2a8c0d381e8865f107c3968f83012a1064315833b047624ec068832e890f0cf42628a07090e280c2678a0509521cb43298801012a3ab406144a9867a281c2628a8512da3e0c71e449f875a039c2d987e91959121e19e8a07090e46945428e3d12d9121e19e8a07114a121c4ff890b093d121e19e8a07121a24c44b683ad010202941bfc0e70fd230ca19ec4e100b107167aa84871bf5049e0938059150213140e28a731caa0cf483b8a710ebe09920e2c12700b22a0410084c5095224dc25984f514ee1fa453d837f09ee044c0f281c5234513de1008b6c854738ac7b082a2896701645408a871efe20a43b3871b095224dc53b87e91f1a1a840f291a302fe260a254c059150208045418f99150e061453685fb1bcd049e02c8a81040229fc2838127126e2a0c53b8db1105e1f547cc8a7322161eec1328a710ce646d2093c1270a09088e11181e710850dfe0a38982824f043c283805915021fa40738127038b1c945414127950229dc224810f14fe062c10088b51172131490488750a2a0cec4118825105220643fb87670226044437c80ed01e203cc077800714f229b4304837f038a10142548127001a1f84432860d150512a6254870124222a0a0e2c3d10bb229dc0e2880c86ff080428a88250fee208c40c818b10ea112435e8d07094e0ffc201869f0e0216e409385530bb21d1400684b3108a1f8454285e102aa0dfa276cb6f2445131e00d85d28987488c54244b38ca23ba224fc4fb012a202a1b2cb4b12962ccc5748365169906ee0dd8d9c893305cc49f44958e3e21ba249c52711c10ece2a583b2889719bc43141d18a76112a020c65103a100be20f802e80670104019448f8ac622aa086cd9d0219120e815851687a70f4c389447f867623ea236c2c10d890bd639582f4889714ac2c6409f813e282221ac6ad09ea34b21f3c4df23c50efe38d91a6876f26444c9859313110b2e2cc89da83573c4c1a18f490c2905368758f1280c32f2441c8bdf139a2f4c6558b8080ab004c029c055051a018402987f3076e14cc41e814d021e000c08d81210122002401580a91a1e35dc8db8c9a829b018402a828d086a0eda030c055051a0efc1db8d01009214cc2b582e700c2167c0878003023604840488137005602a46878d790b36326a030c2eb023a0184050405587920ef416583b71c8a015422483e708c643c423688e91ada35d46bb8c5319b22ee46b08c9b024e340c0d5814c87cf0f24219922307ce488c1e483b71c8a11241de83bf08de11d46b68d751aee314c6bd8d791ac215241d98617201618ea1dbc433076e180c23f42cb877a0f24219844b1c8a0b2c911847e88970ef41e483ad0892112c231846f2446015c12f8d6d1aee35ec31f8d6088ff0a145a88ac288970f2422540b381661092225c8e9133d10ce21683c900261a6423183b700263c021dbc285076d10b600990f50d310efe2b38013077e02541c3903d077e02541468013138a32cc1428454877f055c1df43e791d227921dfc567051a10cc00983bf04be109c08787a521bd0efe2b3828d0fe6004c4e283b796a223a44c543a7881a108425b8c5b0a3614646b383a684a7177c12943a9889635d21cdc0f319961b3c2c788231a7e22b4140438b81a20c621bec7311e190dd633985a712110d4e38682cf05f90d3655f89e1061e2f6a193c67317810c6e32e8e4485d3002440f88ff02450ad606e86888557194c39442a98e461c7c59641b58e32177c0da427787ee3162136c2890baa28ca0f9c56b03e509062af85ac83eb01940fa41f39a7a34020eec8f11dbd076e2b1857f0b59075e22487471c8611320d7c6d10b0905be02085588277034402c401d8036014409d801d20c201140b084fb084d0076371801d1d4a1ba46cd8deb027633442ae86810dde0dd4028801b01ce05bc2da842709f636720b7cf291946325461783190c82326209dc6e3003a3a943748d9b0aba1bbc1ba80510dee0b9413c8a0d11d2109c27d89a2803b229c00e908f1611007602886ef0dd200742ae856922421a5409581ae803b229c00d80510dde1b8c37485eb0b8a172c8dd85c9003a039c205812b0afa05bc1ba813b211241840d7823704e615e421141af8602093426b413b85060bcc769824118ce324a028c0c50dde381c37186d70dd201448388d9b1dea04ec0d741418bf62b9a028c0c503ae13ec76c86ef1c0e01445cd83070282221a028c0c503ae13ec76c86e3083a1ba437785250b9240448dd852d0036381c1db805105d20bac0228f6880a31e940b781db05ca46ac028907b02c203ac0968c67166d076e33e82d3141a2e920ebc5250b92031480886e32376171429a86ef1c0e2c2433e853f1cfe3b4c51641af803601643b0855b0dde1ba42ec81d71222107474481af060a2bec5718afd11be2c0a0ebce7106c22b9c57183051329)) (q (ReplayFast.packedGroup 6 0x25f202ec3cd04ce0f1c1e0855f0b1e07e41e683c707820eb451f81d90abe089416f82d509060be411b89050152355c6b08d2b18a635044748cd900ba087c01a81250e7907e658481f905b628fa0fcc3ad06be1c241ae81ed093a07ac0fc870718563eb465982671ac234ac1a482d51cce412a1a4cd4b0c620cd46a082ed016227643db8d6d0cca3e6c34688e913850cf62ef84df0c1908ee0ac85fb24723144793823a8283223c41c81408217042c6f7432fa0221aac256403d807a333a188d04b0cc10636025818c8613114c91242bd8ca61abc1a582451dd50a9e270850e848b007437a41778e6219c40bb82450e250a3e0738d050206326a121cdcf1a422b3465f414f8d561aa465b814e810725941218085010624aa121c93b010226320a5d1db09f100fe66d8284803f00fc00f8056807f000c00fc03f0eea052c002879704be0afc6878377027a007c682419b854e03040e182a70b46090c14785ab1f7a03041a783ad1f76236c2e4819a851f090c2af85ed0dd619746168f21094908fe1e2849a8477267c4d48dd3132907d64ba831112d906061e68173211242042118173093232cc0c08f6f03ea0f2c039858f08a603d45908ae91c1a252a0fac499012a47d40b9834f04763a942f6855d1f7230948df82a7109a09e421181f5082e07bc69887b909ad08ee2ae857b119a45da0ffc0131aed07f671f805683bf0d944cf41b399d22efa0d5cb9505cd060e1898c1082d706b44e2828482d317ec504414d913e01442ce40f5847606940ff809b935603d4596823f01ea156c5a5809b029a06cc20f8b3d06f2239c30f816916f2024c0c7416981ea2cb45a5823b0136139c4d5814702d22d9c78981ab0f9e1f2c0c4880f0f822c64230837f06b103d60a680f506c6254a07ac16916ce26ac0b5823b0136051c0fd81b306aa2de45a584e71c160d1458c86c90efa1ddc0c181890ef21d2407a808116aa106459e41b383662d2c11d809b09ce06945b88309029a26ac0a381fb051e3e641a28b7916323c4469986c883672dc45a5823b0136139c4d5814703f606944a981fd0a2220944148cdd0ece32240d9414d969608ec04d84e71356051c0fd8b7706262cb40a68b7110e620941868cdd160e150c58c81890d9206cc5bc8f9912a505365bb916b1355026e11d81a502d22d9c4d5816b029a254c0fe809b16ee0c4c1868315165a2c1c5418543014e2c6457781891d31026e5af823b034a2d2c4d5809b165a0c1458386590ce6271c5b884e10611026e11d814d12a626ac0fd8b4b01362cf404086a10ece20a4659923516e1026e11d81a5029a254c0fe8b5f169626ac04d8b710832382c7c18b550676131427780f50f8a2daa04dc1a501ce07ec28684e1197e144404d882908ee1d9c65c86a0829b08ec0d28b4b029a2dc4270830903be0d8c11d81a51696138418489ab03f605a45b38b771b321994439830d10462c1c0c28f990a86106c5778b7916322d542ff8aa483bf05345b8823b034a2d2c2708309135607ec0b48b67167a14444138823102a1f041978b771b3210ac18681df1462445c1c88b551f32150c7d1810116f22c6438584170d461bfc0c483d109560af2197cb4b047605345b884e1034a0d8c184414d96be08ec5a5832f16f20cf45bb8803083a05b45b58b55165a05341b8433d93560c4c0b68b2c865f24345af423b80b208ec5bb836f04762ddc02c8b4b00362de419784e509be2d7c43b8b70865f016400d8b7911ce08ec5bb89ab061e2a0c1828b07065e2c6419f86a30e3a08141ad87cd10be1b2c31886731caa271c5b8432f869212ec1609185049e377435b8464847701644d5831304750c26596832f1ca907fe4a980e703fa326a0dfd20f0d4105a64d5816904760c240b481ff1c5a2cb40df845122560cf21b7ce2d165907fe0ff8b5b02d107fe0b48ec316f207fc27e801516d62d2c2698d7483ff07fc596430986262dda0ffc1691d862de45af81ff067e121a0ffc1691d862de438e820506b61f3442f81ff06262ddc39884f316d60dbc318896e83ff05a476183a716f105a60b48b2d03fe0c1458341ff87b22de402c8169165a3c4c3e987c902f210d45bb81ff117e0c220ffc3d916f201640b48b2d1e261f3442f87cb0f821f4c3c08b5f225607fa21ac16908690c2637d86cd16d505a665983d916f22dc402c816916be0c245bb871710461f044bc837f0e990c2633886590e661a5a0b4c05907b22de427181fb0fd6051c41388250eee33743648b1900b2051c0fd8543068a2c1c0b4830d03060c245bb828f15061ccc4a9808111a62cf21ecd08307b1121e1828b1922562c1a1ecc3d916e22ddc1aa843586262cb21eccb7700b20f6426e8147130a209466e8313165a0c3458385431f322c644a9818903662d2a1eccb5f061a2c1c1ec882310320c4c5968543086a2c645b581890d4e13348a943d990820f62215cb07061a2dda1eccf6516d50e9e2728b4a83ff01645bc84e9165a1c7453281ff16320d5c35186c90dfe24d4365437f856e0b0437f8b1886b310a421586b916d50cf61ac89711632006c19f8b78865f2cb44b88a65065e4454228432f83e226ac189830516ee3fec583423b9f5a2cb20fec13b169507a682d8b4c838b319c1d3880c834f07f406882528083010400d80ad8bda215a020c041150e13ac02c4041867a) (ReplayFast.packedGroup 6 0xd2c0d940b5804e1604449841d083e163c10b816d016a169c05b8f97243a09740b1817905e22a4c19d809b00b222840ac876107262cbc593839d164502de05a80270abe16044498119042e0c8a05ac0270b02224c017802b233a046410b841f02da107466d8731016a03744e8914d1a6102d62c0858f018e33a47cb921d07a6241c82f86b11232026c02c8761026e0e4c5798ae504a62ba2013c41f00562e7c8ce8119042e05b420e8283050a162c02680270472319c09080b5049e094405b80e922e60c1a05bc2171d8603749158e1d23a204d46c18d5d1982337c6b88f2f07d102d6141858b173e319c142804d042e0f9405a8eab04ba3ad485d914d1f2e0fac00d908b09f102d6141858b173e319c142804d042e0f9411c919d092e05ac43880b701ba02d488482f108fe0ce407282db06ae3994373872d1d1503961428239173e46740728d8b0296194c4eb416b809a116c17980b720fe0a5c4f84121842e17b422f8fb90bd61cb47cb921d23760bdc12e40278056107420f82830b162e7c6338285048e05b411c80270d320c1a072cdc309f20ad4131402798ce039416d83071e32196432380270925005e2d68731103a0cbc00b411d97d20c1a08dc31317ba2f5c6788bd2817b0a145424027804e015a04bc0ab1ebe0a2a01cc0f3108500ae01581730d3200e42f680971af100e669e8f99012e05cc07a80bd0236360c01c8593114100e600d805901ea00e44468f9911da2bc40bd81208237025c05e801b00b203d401c888d1a7a000c7cc802b023a05cc0b5801d122a05ec450811b15e204865d18ee4823744d42c983131ab635f41fc899e817b03d469e80031f3204740b98b2f16422c7c2c98d83193e05ac00e8752812f34f40d78421017a024c0018f990bb200ac04b811d023604840b9844720aa22840d08597071210f20d7c0bd000605cc802817b035e006c02c8f990056107480a922324722e8c48741af9a7a02f47cc80f502e62cbc52c8b1e82f700e40018a91187504de5738b2116522c8c31e8b0c817b34f40398e1d03d202fc05e837701ea02441dd87ed10524304580816d00aa04be2ef8294817b34f407a8091023a05cc64f81e9007200ac69e8173021e03d40488d371b0a356c05583fb017a18dc5a74039805605cc3d280390d3235e491181e8817f38e44cf40919c3a164c0f4408f9f422d1201ccd3d0f4a00ac08e8039026e023c63085cd0e7e0d2c0bd408f803605cc0018d3d0242046c08e809700561e947cc8093007204dc69381a108420244114808f05d2424c09791a122ce11ac29f80bf09a206bc73f86fb161106be29a853703a20a644588dc8811f34f409b8d270126048408d811d0006025c01587a50072068429f8229035e455c27a848111fe424c04784911fd506be406923e8343006c396880109f60e248b390ad0a9904de01581730d32000c65d80d39f322c2201cc02b0f4a0c5c1a5877b02e6000c049825f023a048469e84470a7e034c77d895f0071034e18b834b0ef61cfc85082990ffa3e8429a9241168a023c39040bd87f621a2015c02b026e02f40d08fdb0242034c0d781851b7e0a620d7c0bd03e600ac1184133848e2c22069c0bd026e06840f9802b000605cc802809704be047469e810f035e09f412181a51f5a29ac91b81331612228448283af1d0a02a40694243823a000c12f8173021e08c4659850b14aa342c12141af805604dc05e81a112be15b416d83111ee22c2209bc0bd00060474090801b012e046c32e91671a7a3c14229801b168a267c02c814719b102f60018091012e046c09081730f4a17b404986eb0dba1d6c0d7813705aa02f45ca4137824217b400d8003012e046c32e91670f4a30ac2b2802b02e6401408e885312be37e4584402b902e194c0f983630006024404b825f023a04840b9810f1c3200ac09b845321bd04de16a82df05b6325c19989128057194c32c86470cae000c0488097023a046c090802b12be0b5416f82db08b204a41968c970c9a142c252402b8ca607cc1b1800302e6401408e827d047a04dc123824b052600aa09bc0f5050e0d8c693880d133e153c5748b210bf608141508d3f0f960c141ad8afb067622a4845402b83e6000c0b9827d1a7a099c090811b000605cc8028097012200ac09b800905c204d4323865704fa06840f98d3d053e092c249858722a2398c6918c1718ca48dc7f285030a3217c435d882084cf3c2421e8d52844b0c1451a41a183e6197c32c8225106e06842348267023a342a0d0c225106e07cc0d08d3d1ee205cc6a5843d04c5068611288370cb234f47b881f30006024412f811d034210746c090070a6a00541f0880d04cf34f47b881731a962ae41318a5914a10686210840d04ce068448942678892132c283847d1f420b7c39a422585b611240f9811d0611087e4e281f980260f720a4cf9b08860b8a062c0c5084d01760a4842680b7016c1e383cd075a015c12f819b0b56017424781d988a625f202dc3cd0ed6016c10f81cf00360f1c1e683ad00ba07e4247826b03b1087e02d801b079a0f041d6819d00ba07e42478d611af2314c6878f3f19b106761e6876a80b70f343b5805d00b60674687405b80ba087c1e383cd07820eb4116826b1ac235e46298a4100b615542248f9d2356336210fc19b1a7507e60cd906e83b335e46ab8d7507ee)))) (q (q (q (ReplayFast.packedGroup 6 0x29c458682151922061458d849515c900160008005042a3e8c6488f71030a36fc38a833b005e026c02c8031117a2c4401bcf7f104a217c66e88230f8220ac27182010056043c44887c712661a8c0c486c90dfe031c0558e17006e049409180d501da1d643a482bb0f660a2c7a082ef106500c6100809b1f461c245798b1d135e2dec2fd818921820c340aa8b411616106c40d80f916b100be00282151b7e06140008c911f46008638a8020804f2c046bc4021802a00ac04d8059162e2bb44d48b750bf607ec0108b3b01822c045a48c5902fe06d2010c6a316e62a2c67c87a11096199433387c116ca2c1470786fe800b026c00a8001004244cc00291cb004e106c59585ed002e0054015872706b61f44428860f1bb62cea013c01500020084899800523962cac50485f916a5008600080050136008400a91cb004e00bc5a784e1063e17ec5d7861f15e500be00080152396001404d8021004e00bc1b08a2a805f260430f8224804f01642718343013d008646180152396005c01585ed1472145418f88290e0217e4428860f16623a4c591841b1bb6098a002c09b004e0eb40108005000200548e58017005600bc5798b31135e17ec1898839111e2dec5d789190b1e19cc2368c66805f000402c80310041009e010800100b200bc13180270f6a2c7a017c00100b2008401780318bbe138c4678b20805f02fc20d800100b200844618005002a472c00b802b15e62cc45a78b590626138454e90630b56429a013c021000a000400a8263133a2e245e883131caa20fc5fd87430b1e40f2010c0151601001605f861f0062026a000c01b004e00540158fad0bda001401080df01ba0004026802f1b5235fa017cfad003617b401080df01ba01340158027000a00041078017002a01441328b091ce22ebc74d802f09be33dc03891d1076231e444d405181ba037c00d85ed005624147fb8cf71981013604d801b004e02fc18180310ffe40540978a9c806300c45d7400181ba037c08c809b0036073c76d81630be224145d78001017e00c62ef8e9a80030054738801b0bda009c0d28017005600bc4cd89a5132e31646ae8cdf0cd62b84000402f80563302010c02b004e006c002809b1f5a083c00a9079082a421c07f80fb01fa040419d8117098a00bc0188dff004100c672a899b15ce0724598402f957a2d2200fc0151d0d00168ce88b68003007c3f0810f000a21943b786831b061a743c98001010e0afc1d68d2f07ae3452013c02b04be015a010cb2b004208144d4402182d213fc5044017802e00840138e45077a0304009802b021e11246bc8d7b1aee314c6b092230aa209c41d98089107600c44248cd908ea11bc6ba8d6d0c2e18ea013c46300420304009802b09620c6c0158d7911d202fa010c28d002f004c06740158056107420f8017009a00bc05a802701ca03a405c8051051a015c5f389871eea408408d825d0a5614d41c38675002a119c76f80208237003c0358bb5071103a602880b5004e00bc00b841f0056071468540e5804e02d40178017083e00ac072805118ce0e8c40640e5883e0a3405a80cf805612c205cc41f051a02d420e858b032d009e05a802f083e107401580b90e6210b401340b9933e05b405c818317b902e60b68b9b133e00bc026841d1e3a2e045e98bdf01f2046c067879a816f1c9c1548b2e816b107c009802f002e085c20e802b210e1d045f44027a2e6009c633402f883e2ccc01780518bda0144223402f883e00bc05a802b083a005c05b9011218e45e440640b5805e02d420f816d00560a1413040b7816a00ac0098285005e107c0b68260805f005c20e802b083e431c07e90a30e6202d40b6804d016e2034009802f1cf60a144518e2e816f2ef43398d52816b107c146801708a500861f98c6e8033316c25b83e3241a44e40fb801900420f4a026c017042e00ac2a3402f883e1692013ce191add005e0ba8119042e107c0158027005e013400b87c31df63b1444985810492207c05a9011048247ac82340b5a33a1cc42d3817d1c020a440d5404d804e085c20f85ed1d4a00746984017804e107c0158b9f02da02d48338017202216b42bf804d15760472026c027083e00ac05a9067002e16b42bf901104f62e7c8ce816d009a0b4c827811c809b009c20f802b016a419c00b841d202232a48168fe704f601345cf919d0232085c0b680b719d23e5c074832b05aa3f4c0e085b5179502de2d6857f2022037433b811c802f00ac05a827b009a009c017841f173e046410b841d0e6202e400b82db21760b641668ff702523d64074887703a6321425f844f07d62d1200bc027083e107408c802b016a09ec83380b9033e1684398804d005e2e7c8ce821702da005c05b80e901ba21dc64280e50d1247840f88135068e0b4c25e84bf12060cc41f58eb6826b107c0158b9f17d20486474899c81cb467416f84ad20be039447491ec81cb363427c40b9805e10744b7865902ed02de01385a10e6200ac13d9067009a00bc20f8b9f233a046410b816d064e100477a86730976037405c8e570d62464448c8509094502d6013802f005646740b688930b0202d4007804b01be097405b87310b4e0dd477a905f0d6206cc1ab8c38816f009c2c080b50096224c20f824105d6107c0138581048202d4007825d01be012c449802f023205b42df88011396) (ReplayFast.packedGroup 6 0x342c5a2402b933e00a62fd80f30416443c0308361199600a4411882f00ea01e469f8e091c5616f4055802b015e0324613402ba1b21d247f9802b0f3903260798189030e0a8a04bc6651dee079c014403d89c6170c412885f19ba208c3e0882f0e3647c437f8189036e1a8c3e380c90d96186406b803d012e1d220b4c6530d320eb400d816903520474329872b1b3607240c08d9d0b690476329872b20aa13ec0f5921f08961a5c6cd9071018619b4161809b0b4e04720d4c3ad011105a6009908e812f03c404b411181ea3b343e987690206044208dc6530e561bc408d82f4829f05a4329872b0e52053c084824482d3194c395908f02d208d4781855d035d068616583b682d3042428f410b8c12042a04ac05d012a1eb2071c5c901c5052e65281a8826313146cf412b808a06ca014c0291ad5042604a805c820b06ec0be40618fbe1b3a02ec0610bda19740eb8089034205a40308485016a041400585eb0b9245c405a812b0262022402e9161082d04160848105029505a60ab8088825702240ab80610bda19742f681d7011205a40308bad0255075e09880610112315c32885ec826317b4098865d00c104c63b282570d3210ec26140c590ea07942874061811203140ab845f00c20ea49208d9f02620b7c7d28057033612c2030c45f00c2040c64d411f823e3c2408f840b1da5047e13e8051050500f607987848067047c019803c83a73df46ab41cb8d263162000c0010395074600090a4810f0004043409f80023a3a017c001005d00c604f8030806f027c01b40c58002031202ec00100b90726000828e838b000476a414f813e053a059c0010165070e04f88da838300040fe41b58002077a0d9c00110f106be04f8e00835700041f741a1800217ca0aec00102b9067e000829a8107000404141038002040a0cbc0010fd1063e00087e4830b027c8e84183813e1eaa0bec0011ef505ee00086c082f300043b14177813e12220b9c09f1d15038600080e081870004061416d80021e3a0b5c0010f0505a60008a6682cf00048394165813e425a095c0010255058e000906082ab0004493414d813e301a0a5c09f1cb505060008c0c827b00046e64139800239b209bc0010fc504d60008cec825f027c7b94123813e242a08ec09f1961046e04f8c488233027c61f4117813e21c2087c001213d039e00080e6821b00044424101800224da07fc001129903f6000895681f700044a840f980022492076c001128d03a6000895481cb00044a240df813e151206ec00112810356000895a81a700044ac40cf800225aa060c00112cd02fe000894e8173000449740b580021092052c001129502860008968813f00041a74005800a2d12032c001008a0432021c1810cb24314032800f0002029439890612112014404d80431a62027c13e87fb22e60e1204fc411096a0f4c77a826d0562078a021c0650092010c022851b1b3e2d1464e83b91a15026e000842280cb060400080a100c6029413e80518136000402380a100ca029413c80510879026e04f809b1141027e0238001011232cc844895f064e354a04dc00121ed024e2af8cda811300042134087a1a60faa042c04b0f7d01c64de89dd0615018600081c280a30a34017404d83ea451426040379c9e23ca018c23905a6413a017c4b921a100ae0b281670e89009e785822a80430e347ab8284803f2ffc35f401783ae2d1200acc5504ee3132002c99f028e0162000c175000200c43d2802b1612187c69380172029000601887a5050e08a40108001002a00ac8e58005012600bc013918f0b4e420c01b82ab0cc630fc19d809b1ce2354c00f81e11072443c41187c1104e20545868af7164e3b8477b85fd10222ca41c88b23085219a200bc0170c0d00de39582bc806300140498ec50002005401591cb006200bc3298027231e163c0a6833b013605047384031800a024c76280210002005401591cb0136016458488a124720564119910f0bf620bc3ea81551636442c597402f8c36063a010c005012600bc76280210b56163c0158001002a026c11d8058805f00842d5802b1612187c80a841b0182000400b805b1e2a3e5c5e389f1188a47aa015cc2b0009009e8478004804300ac1418005211e005c0608021000200540028f99083600ac017861f004e0a1c4f88289210e4454406923300c1009e01780170182009c01080050ffa106c01580310e9a2172018c0050466089c12789070c3e08dc7cc841b0182024c0008015058a0bcc166854510e20c5c2eb84c507be016480a8137027239545d1831312ed00be0698004804f00840028f990836005c015865305aa21743a68b08804300ac1424005813600bc0028001004e00c410a8c91030a3dc47d18345004100c600a9133239600ac2f68b01069a00c455789cf179a021462c40318e4e0d6c3e888511676311c56d8679013d009e060802f002a009a017c0050002026c02c8201005e2a1c0188b31042a32440c28b7b15e616544a44031861e26ba017c02f000a000402c8f7f105e1f54789803114e62c8402c8f7f105e1f54789882910a2080404d8cbd117a177c2fc8c471646106c1314031842a36fa017c005000201647bf882f0faa3c4c4148851104a217c66e88230f82138c100809b0e4a00bc1a086a30d921bfc45e8e17027a0adc31882e506ae085401b402f8136)) (q (ReplayFast.packedGroup 6 0x221c7618b9b111205540738cae801f000c00886530daa1b84046872d04b6003c782887b0ca63294633807080231cb437886ab1002000c0a5809a80071cb4900808d0e5a000c17e82d10de2200435586a906a610dc00889c70df60304126824f0306011c16383aa8023000c17e82d10e5a1bc41a9808d100210dc058808f002a0e1c04d83890a56003c00882591a1a162423c401585fa0b442278083002a435c6268fe3188102c600182fd05a21cb43788353011a200421b8021089e02345a28ec30147039c6a44021811a3a74010408f9002023439690c301461114686844f011d000e70886730cf619f405885af000602340ea8f4480073b0c0018419017d030620c8ec3017f039c06140039da6000c7c189008163384432d82471c2218c433e86730cc608f419d812f06a20d2c16e82db0b6e35e407a80b71d86063c0588ecb0f9e1f2c40a88671a7e05642fd83931c560a9472588310a92043407480e5017e079c07b86a511fa16441ca848c816303d47618059011a2c940768ae7165e17ec079879b1c5622843d782ad164204c46aa408d8cba13ec39680c10de21aa435588e51d86039c28e8f8303da02c420c808d02460e941c180c302ca2c22061cd49033e29da058c09b0e5a13ec76180c11f0614740f686f1208a3844472831713ea05d4061802f0e5a13ec06090451c2223943fe80b102e5030e04d80e7002612141618353093a10347d08b9a81830304084869900260472060cfb909f61cb428e81090f4a030c00581ef01363f3c75085eb22e2047c82840b18a3a0b0c0f683a0814b1bc422b844e81433b0c03a8c5702d22cca03acb45133e01640a38b2124660c4c60880c1178601d204fc5fb09c6403a023c039075a00bc29c4039808e00e42b6840904be03ac16a8b6f0ade0eb46ab8d2b1aee35041e185771c420bb40d88d60808f00e42b680eb05aa2dbc2b783c30d02102412f82df0ada355c6958d771ac233646a082ed01621d2c6b684491b3e011c2348c2b1611011e20081711f9500e62768b6f0d3203a407a80390ade04240398d79008e2dcc0f4801b00b2204c5a64047821235e4023911f03d1011e02382d91ba1011e0f48d7880732dbc34c856f0212027c01c8cb302ea09cc6828d79008e3b0c0f4404796de1a64023816102e22c2201cc039013e2dbc34c807301ea03a45b989ad00b213741114039813e2dbc34c8073000609cc00d80f501d22dec5b984db00722bc47b780b4813f2dbc34c8b6080ff11dc09540798a1a022202ad0951af1006600c8b5b003601545cb8c1480ab006c2f68055003626bc6bc8b5b00360c4c8558bea80ab35e400c801b20b500665ad821300361a0443b873100f2042428e84f30832006405280c700aa027c4cf80a100fe2b1414e89e680ab009402a40c780e6031c1de83c71c8a3c92063c607017b05fc4cf40a580f21cc427982130a3a106400c810916b6006c05280250c0d029659080a118262ff470d858f19ca279a04fc80d039e054a03cc01b00be3874263405f80be01e400d89ae80f3006c04080fc80bf027c629887716b6006c03c804300be2f941828bb303020df203cc05100f1027e43b801b13de027c021805f151a00ba02fc04312de014443b8d05020a05f40ae805f038e0524226409f803621dc4f7899f004a0de4626409d9dc60642027c09f013a006c02780a504d209f4093409f80820d9c278851b2272027c20688c9096e07da04fc04f013a1bb42788ee3014a006c0738e0b00820abc05e8c8b013e01cc05282690036063c1e8827d035d02f6134889904fe10e453b8025079d02960c08a3e813b006c027804106ce198c36f8e5907a21bb432984c50ada027404d8289016a12dc600891709e2146c70582df063603d489c81f7031e23240528b6f11d2267c4d68999134e20d44d040a5879e01cc209813d0bce056204ec04106ce027433d80a4813f106404f40a58dbe1bb4329835f161102762b6801b0dbe010472c80df07b60c6c8c4801b01ce103432984190139013e36f804106ce1b4c37686e91c6e3fb432e81c30036013c278851b014a077417b80e2814b1b7c3698e370cba070c00d804f01ce194c206841917e20276120809e809f3f2405a4041881e483427880b4805b15ac7464025804a35e44e280950026055c0d6802f16a20a147a28513008223a46be865903410096009802f004a004c0278c9b004a43c4016856b08e60e1c7228c8b002607fc2a483f5077a343c5a88c5301ae35946b0821d162a176c1c783690aea43f43c685291ada032c110404f9b1200ba012c0131aee0294012802f0ad6247404e8d60804b00bc027913b0792118c16d813511d20c6c07382d5004a388c05cd1ed1a95027668785d9014a00bc027913b079206ac0e580c71aea43f435a826f0c420fc4101809d1e8d02960528c9a80a718dc6bd402f80a602e4116802f079202e6029822d0d32488c5a880bc80a7343c72281ad1af21a6491181bb1936014c05280530d3206ec0d68d790ade11d447489f70172177c0d9801b240e25fa0ddc56f02f6182a052c3fd1ae900ae07a8b4915d2029446c802a836723a4911869913f106be0808a790bce29b20d4c4e1037d04560788114830f03f4072833f01d9035e6298d0f04de3582064cc830e7233fa057c769125101e61e5802e80eb1c9c1b64061889a) (ReplayFast.packedGroup 6 0x7e00f803d800601d200fc03d003e2bb201ec03d00da01e201ec03d00da01ec07a807701aa2e4c5a08b8d04123b2c3e989b90ed20204350805f145501ee0018169170d01de19d814f15e501b603a806d14da16ac847407595e600f607a804700e9001e4ca800718562bca003ccb3007a2bb41088c91000d00f602c8ae5196603d401e80d3034e2e2a01ec341118a230400580dc803f007c0068ae6803f43fc578400d98562bcc003c0dd15e2001c00689b506262e12006c00715ce082c189899f09be177c19e868b003d001e7d68059001a001c7248b20801b003401e8995118a230457280558682002a01ec8f711f2178c5bf400d8a862bc40068994800f01b407a871b00aa3e3400380f101de03447c784e3018a082c1df88250fee209c40a85df067a484400f8405080600f438085f50d8e11743ec87e10a461cec3a888050eae18cc2e0836b011628c42178f4c80db097c036407581b22ba2038c20b040e03e2036c47b14d9009e339802680cb000c0f4406181f203d44d48995013e0162028c5df1681013e695831d1a810096012843280572c2c4d7830d16f500361868ae280132374015400581da0144027801b23960024030800516421324032400580c21284002804f00a2053c00d91cb067600240f28b2114760032030c051009e001400d91cb00120174030865316521ab45908dd9098a019628888290ece05040894061800a013c028801b2396002402e81e5029e0cec3298b290d5a2c846ec84c5001b14444128cdd152e0162004c051165500160288b2b14e6001418a8b2e800b03d4392806100a229cc0b589d301f2225444b89a30d9e1654414889d1b721d9c42885f50bee18d431b8639001240343c587a313aa136400d8975000a204c06880ef00f603140a1800c80c32cbc0288b2b009e2c84028805d00c213d40324061809e2c84028805d00c2019600d80a280c303d45398595009e0144262850123962cfc2fd81d11642014402e8ba7013a2b9a02ac20b03510146001804f8bda0152005c1890e32138c005404d827a2c2407a80b7197600740ac404780ba00442f640419f5a039a01fc52f007d00f61da806c8073267c016c0f5005a26a400185ed007100b6286805d005a00e606c89ae805b006c28680f90276039c01680390bbe26bc02c89a706e613846b18995104a1fdc02089ad007a0f441ff8377008e13d465f404780ba268c68584af009e0c62020c14f067620e41a8899a807303e4073813b0a1a0174661402d80b203e481f88250fee337409d84c91f16143404483ad0e4a062c43a903b067600b42ef89af132a053c4d6803d07a200e41ff403d8a1a03e409d8089016a082c23c83910732025c4d240398bba40fc411881909920fb41f484a6805b03e409d903f104a337481d833b09921fdc25080e70a1a01742018cc707a21414283814f01f204ec7c5850d01ce022405a805d0cba26b44ca810b199100860bd81cd05c5002e005813f115d00762fd87af10aa38ac309823d0b1e005e13e800f050500562e1882510be337441187c104161c9435181b723e21b243e386ff0682220c70b80cd024a0a2c15c87a90f4e1dcc424900102a1002e2e1882519ba082c01e81450d91002603b8114800b03441534003800600240028653002a3b0c32d82df001601fc01f400b800a0024001851b05be0b5c761808d1b3a05b43768e0b09e211c401686d3009e194c00a8011098a1064005804500ca06644068074801709ec00588bb00b60f3a005c27b0ca604ca004c003011a00140048e45002a0ab46304009803a008400186db0e5a0104046851b09e244e40028009031a005c1aa8015098a3b0c7858d9d01420f8c0d1841903ee0f4c00588a080430044002800309e202343968ec30b3a3c2c686401d800a02347618f0b002e0d5400a8011000a000c27884c5011a021440680a0802f00441a586f2802b00140468ec303810046002800309e2146c0468ec30dde04243749147012a053c0b6801d08aa20b404c8137009a00841c54005811a000c28d8355000a00442788ec3002e00846b9801505ca0bac160800f10b2317c4d14021886e1d342208a5f087d005e046800306aa001400884f1002e35cc584896f100e10fa00bc08d06aa00540a78886802b0234001800506aa3b0c19d810f0206268c67a8cb90302423c89a8a5b019e04445f140119f5607e2002c08d0cb600147d58387058e015a002c0110006013c374808d1d860014073880c8023000c02786530dd2004400a8d8901910056329800300223b0c02786e901ce31f2008c3552029003e01c805080073b0c0738003001e0044705814f1a164052008c003001e0c5c32d808d1e4240d4252400f811a087c007400b811a3b0c005400f80063b0c0738e0b029e023408488a1202a002e02c8ba50b0604f2001c0030dd60cec0468ec31f06042400583872482016459289a3166a03fc04081108007000c0468ec3001e3eac7228013050200441a880e71a921152008c65305e9003e0078003011a1cb4761835101ce00445848401002a0b4483e4015814a35245a240119d86039c046865312de376422b8060801f000c1a882dd059e384417d918f1611000e001800f02360d44584400f801e0044400872d0de21aa4010808d1d86039c6a48016802302347a2872d000608643298307011a))) (q (q (ReplayFast.packedGroup 6 0x76c5f440178b1e005c91c401b801203d40128003004e066c6bc802b00362eba015c01104ea0b5409440278e62000c0ce801320e2487c4b78ef51aa604e45d7802b004e2fa40078010805703d438c80f3003a1da44948038804b00240ce8088802f2c2409e80f5016e007c44e803b0bf2104a004c00901ea02dc09e8b090056005c11e803f006e010491c8003244609340128d7708321a7c34387050825010600f80f4806f04246bc8065027a03d405b8074801300fc847800919ca2ebc07a81091af2006e2ef8eba801338648478699002e002400d80258022003c11b82df05b600dc47480b88013009400b803f1cee423c34c8109008200441278397001e21fc3038008808303d409c8baf1ce21c6400f403f807e40f434c8011001e0e3416f8daf024100fe00b823d161200ac07a88a1016e04f400e80f30ed21e6c49489ac805332f4014403d853e0182004c29f0011001e31680068077379400340339e46001a017c337000d00ae65d8006804f041c0034023814e001a010c2b3000d006e12480068033092c00340119a1e01240158019045a006c011819b05ce0044017802101cd004600d805d0022006411680230aba298c013810912ba09ea017c01b00ba00641168023033615741738073138e04642e482ff0046009c0098be90065006e6bc802f003600ec01e804b02da021a01ec03b0036114a01dc03d005e0064013822d075a00fc011857f04f608fc037895d0b161d3412e80e10076101c6b283d5193500fe00d802717d100f600d8033845a1f5a017c02f02fe00b405e802f804e08b400c82e704f600bc019803f007a008c02d8046807b00f46bb403f84be08b4013827b19fa00f47358cd4807b08b400c82e7004e0eb461e80191da61d34013822d00d2024a019c01319f900be013822d0ff100ae0138c52803300ac0268019002600ba015c0190037004c01140198032097c0244019800a00cc00c803d004e08b413d824b0492091c01582d70abe006c6368d29007e016c754403f845a009c584807d0c9e16d46a9402b803208b4013827b048e092c01e802b00ba0044218912100361f72015c033007a08b400c802704f6091c125803f0036169c6bc8d4b1af62c243618ef9005500fe00c822d004e09ec123803d0fba010c31690cd008200fc3bd819280870064116802704f6091c694803d0fba00cc021819d1611010e0138fe71aa61a040a78d4b23da061c040806318c500ce013822d0961008e01390ee80370b2406f80230522270478d4019804e015c019803d004e08b400d805105ae017c00c821300862c4c0ca81bd0fba10c431440438066017c109801900a203d40ad82d7045a009c13d828504be06940dc811705e2271c054910900e601146bc83ad0085017e0198051045a009c142827b0b02097c02e805f1e1209745f4806700d61e640e38d4912f9017e019803d1c46014407a82d7045a009c00d80072406017c6a58187073648e202fc5cf0111014601388e9007100ce0198049804e015a019c03d004e08b412f828504f6160402882d70c46157c01990cd1df23aa47a78039075a11247be80488067009c02882d7045a0a1413d80331e1223a45f48b09033a2672019c25f045a009c02882d7006608bc3c88771050a09ec2c086230abe037c2db819b056e0b0402c8d7911d215544cd802d133208342f24051807a08b4013828500da451c02f803d00da3be465980070a8601446a5406d807a08b41758027050a09ec2c0806d04ba36742248b09045a009c13d82851e1200f412f819d029e2fa413185d080db00f41168007240601b407a80770006244a03bc0b7027a01d600f923880e7009c116810902bd01b601e814f1225017e70590cd0b1e001c02f8c7f00da0a1c866858f01ea00042fd8e091a7e212c290802a80db3c7c07a8001099617ec807897280bf382c866858f000e08b43ee85370a5e017c01c80f500b20004015809f10d9018e0138c7502de31aa02fc72f1039014607a8027045a059c1cd8e78807b0b3c168803c809b009c116800518322d44381855f1ca206742d8403d807a009c02b825f009a23a4016404d9a0a0e02024c57118c5011e07a80891af2000c028403d804e00f46318571005900f61168da0804f00f4013818108c600ba013c5bb045a011c0138c2b1f5a32cc0208089075a074c2248af90a160122022c22d1af2177c10d8bf4804f06042dd800500e608b40138b09027a44641cf800701b60132013c03d0b7600140c0801700c605f41d68047008a08b481e908f0916431470c82dd05ae009c0c283c300be05dc8b9829d042602ec0a6405f808e02cc0ec402781ea00e402380e702c2009c0968139175e3a6c19a813b0bbe246465340499a160952021c5df036900f601e83c9007a0eb42dd87950212181c0bc8452807b060401e8049227600ba01ec5bb030208b40448003038a0014659803d008632ec584404381ea17b46bc81b50122369201ec30100c6058c398804305d60b9c01e8e7b064a3a8404d403d85ce414c398837d21f50016056801b130600140018a81032e01641a88003029e0ca402e81270202485c02f8a7a800b000c002801b007a0cec53b8a81121e016201ec14f0f75007e367882b0039003679a8b48800f00f400f8ae7000e0d1400f8ae7219a003202fc4dd028e0312006c00d15d9) (ReplayFast.packedGroup 4 0x1a1441840078006433419d8e2d00b21ccc340800501f6441c61580e501fa1a8c4f488910aa203d400280fb00e21a8c1f384e3031203e43928f7f1d6627a441188250f8233741908f3b0d92185405581450eb900160ba80f500060014615800716ea26bc5bd8725002d001e0018011001e0d740f5800d0046001c0198287003200bc0018fad00b2001400589730f8e0022006c0f50e320032007c003000a00447d68059001e0d1416c82db0016005401180031f5a0164002800b12e6014c0094015a44623a42c7803c8017002c1a08b1a801b007c00180f51f5a003402c401381ea138c0098997002a2662009c0f5061a2bd446588c700a9001600180f51f5a016461590cd06760d140028b75163a1c940c49209169d0016001801108f6001464881ef219a0b6c00785cf0d3241c41eb802101ea1c6400f89a901ea1c6400e80f3015e004a00bc30d003e008c585400b81ea23ac4778b1b16e6002c4d6401381ea17ec59d88d111aa26740388028801326641868af4800705d400d80091612005c0018025075a16a40848d790026097c0088d57001e09d4629802705be0b541888cd90892013a013cd2b0022003c629825f1af6009c66c88e9191a00b41bd40278022003c629803505b205ec0188d4b193616dc3618786804b22840088013001e)) (q (ReplayFast.packedGroup 1 0x32cc0014001800a03e400380e900020c540804001800603d400280070002008c2fd80f901f603a43928fad1856150c02c80fd01ca1c5c3518e1f1046) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27286 : (runProg 6 (evenMask 217) (s27286,get4 s27286 0) p27286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h40 h44 h76 h86 h88 h90 h92 h102 h108 h120
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u28 := (R (R (R (R (R Z7507 u24 24) u44 44) u88 88) u92 92) u108 108)
  have u104 := (R (R (R (R (R Z7547 u24 24) u40 40) u44 44) u88 88) u108 108)
  have good : Claims4 f s27286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3686,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),(R Z5064 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1947 u40 40),(R Z5798 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u127 Z2846 127)⟩,⟨⟨Z159,Z3885,Z159,Z159⟩,⟨(R Z1020 u92 92),(R (R Z5204 u22 22) u86 86),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z2186 u108 108),Z6893,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3071⟩,⟨⟨(R u79 Z335 79),Z4464,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1393 u95 95),(R (R Z5346 u22 22) u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2393,Z7168,Z2393,Z2393⟩,(R u63 Z3238 63)⟩,⟨⟨(R u28 Z582 28),(R Z4920 u76 76),(R u28 Z582 28),(R u28 Z582 28)⟩,⟨Z1737,(R Z5455 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2624 113),(R (R Z7563 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5083 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),Z5864,(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,(R u113 Z2946 113)⟩,⟨⟨(R Z189 u76 76),(R Z4116 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1151 u24 24) u31 31),Z5254,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2295,(R (R Z6957 u24 24) u88 88),Z2295,Z2295⟩,(R u63 Z3127 63)⟩,⟨⟨(R u104 Z397 104),(R Z4733 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1470 u31 31),(R (R (R Z5364 u22 22) u86 86) u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2514 49),(R (R Z7283 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,(R Z5605 u120 120),Z1808,Z1808⟩,⟨Z2682,Z7758,Z2682,Z2682⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z938,Z5147,Z938,Z938⟩,⟨Z2131,(R (R Z6750 u24 24) u88 88),Z2131,Z2131⟩,(R Z2990 u26 26)⟩,⟨⟨(R u65 Z238 65),(R (R Z4253 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1262 90),(R (R Z5282 u102 102) u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2345 u111 111),(R (R Z7028 u44 44) u108 108),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3194⟩,⟨⟨Z463,(R (R Z4784 u22 22) u86 86),Z463,Z463⟩,⟨Z1510,(R (R Z5381 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u113 Z2536 113),(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3323⟩,⟨⟨Z706,(R Z4984 u76 76),Z706,Z706⟩,⟨(R u104 Z1850 104),(R Z5699 u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2718 49),(R (R Z7809 u44 44) u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 Z972 28),Z5185,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2158 u44 44),Z6842,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3012⟩,⟨⟨(R Z294 u86 86),(R (R Z4282 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5312,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2363,(R (R Z7094 u24 24) u88 88),Z2363,Z2363⟩,Z3216⟩,⟨⟨(R Z507 u76 76),Z4855,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1655 u92 92) u95 95),(R (R Z5401 u22 22) u86 86),(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨(R u113 Z2570 113),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3380⟩,⟨⟨(R u15 Z726 15),(R (R Z5025 u76 76) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1918 u102 102),(R Z5724 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R Z2775 u22 22),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3704,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z766 15),(R Z5070 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5809 u102 102),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u127 Z2852 127)⟩,⟨⟨Z164,Z4018,Z164,Z164⟩,⟨(R Z1044 u22 22),Z5211,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2211 u44 44) u47 47),Z6907,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,(R u28 Z3084 28)⟩,⟨⟨(R u79 Z344 79),Z4548,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u28 Z1402 28),(R (R Z5350 u22 22) u86 86),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R Z2399 u102 102),(R (R Z7188 u24 24) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z621 15),(R Z4927 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1760 u102 102),Z5472,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2635 113),Z7628,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5087 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2083,(R Z5872 u120 120),Z2083,Z2083⟩,(R u113 Z2955 113)⟩,⟨⟨Z194,(R (R Z4126 u22 22) u86 86),Z194,Z194⟩,⟨Z1168,(R Z5259 u102 102),Z1168,Z1168⟩,⟨(R Z2318 u47 47),Z6991,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z426 1),(R Z4740 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1481,(R (R Z5368 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u49 Z2524 49),Z7288,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3274 63)⟩,⟨⟨Z688,(R (R (R Z4948 u22 22) u76 76) u86 86),Z688,Z688⟩,⟨Z1815,(R Z5621 u102 102),Z1815,Z1815⟩,⟨Z2689,(R (R Z7762 u44 44) u108 108),Z2689,Z2689⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z949,Z5156,Z949,Z949⟩,⟨Z2136,Z6776,Z2136,Z2136⟩,Z2997⟩,⟨⟨Z249,(R (R Z4262 u22 22) u86 86),Z249,Z249⟩,⟨(R u90 Z1268 90),Z5287,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2350,Z7034,Z2350,Z2350⟩,Z3198⟩,⟨⟨Z474,(R (R Z4789 u22 22) u86 86),Z474,Z474⟩,⟨(R u90 Z1532 90),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2542 49),(R (R Z7516 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3327⟩,⟨⟨Z711,(R Z4998 u76 76),Z711,Z711⟩,⟨(R u104 Z1857 104),(R Z5708 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2732 113),(R (R Z7835 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,(R Z5190 u120 120),Z980,Z980⟩,⟨Z2168,Z6853,Z2168,Z2168⟩,(R u63 Z3036 63)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z4304 u22 22) u86 86) u120 120),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1339 90),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2367,(R (R Z7132 u44 44) u108 108),Z2367,Z2367⟩,Z3220⟩,⟨⟨(R u15 Z518 15),(R Z4875 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5408 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2574 113),(R (R Z7543 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3397⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z5032 u76 76),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1923,(R Z5750 u120 120),Z1923,Z1923⟩,(R (R Z2801 u86 86) u120 120),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),(R (R Z5075 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2007 104),(R (R Z5814 u102 102) u120 120),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R (R Z2883 u24 24) u40 40)⟩,⟨⟨Z173,(R (R (R Z4058 u22 22) u76 76) u86 86),Z173,Z173⟩,⟨Z1064,(R Z5238 u102 102),Z1064,Z1064⟩,⟨Z2230,(R (R Z6946 u24 24) u88 88),Z2230,Z2230⟩,Z3108⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4604 u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u28 Z1412 28),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u47 47),(R (R Z7211 u24 24) u88 88),(R (R (R Z2476 u40 40) u44 44) u47 47),(R (R (R Z2476 u40 40) u44 44) u47 47)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z4934 u76 76) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,Z5492,Z1765,Z1765⟩,⟨Z2652,(R (R Z7724 u44 44) u108 108),Z2652,Z2652⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z887 u22 22),Z5123,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2108,Z6721,Z2108,Z2108⟩,Z2965⟩,⟨⟨(R u1 Z213 1),Z4162,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5265 u120 120),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2327,Z6998,Z2327,Z2327⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z441 65),Z4751,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1494 u95 95),(R (R Z5372 u22 22) u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2528 113),(R (R Z7365 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3296 127)⟩,⟨⟨Z692,(R Z4954 u76 76),Z692,Z692⟩,⟨Z1822,Z5636,Z1822,Z1822⟩,⟨(R Z2696 u120 120),(R (R Z7771 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z953,(R (R Z5162 u102 102) u120 120),Z953,Z953⟩,⟨Z2144,(R (R Z6800 u24 24) u88 88),Z2144,Z2144⟩,Z3003⟩,⟨⟨Z262,(R (R Z4273 u22 22) u86 86),Z262,Z262⟩,⟨(R u90 Z1321 90),Z5296,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2355,(R (R Z7048 u44 44) u108 108),Z2355,Z2355⟩,Z3208⟩,⟨⟨(R Z483 u26 26),(R (R Z4795 u22 22) u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1539 90),(R (R Z5390 u22 22) u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2546 49),(R (R Z7520 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3341⟩,⟨⟨Z716,(R (R Z5009 u76 76) u120 120),Z716,Z716⟩,⟨Z1871,Z5716,Z1871,Z1871⟩,⟨(R u113 Z2743 113),(R (R Z7844 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3617⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨(R u28 Z990 28),(R (R Z5196 u22 22) u86 86),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2172,(R (R Z6875 u44 44) u108 108),Z2172,Z2172⟩,(R u127 Z3050 127)⟩,⟨⟨(R u15 Z305 15),(R (R Z4308 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1381,(R (R Z5325 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2377,(R (R Z7140 u44 44) u108 108),Z2377,Z2377⟩,Z3224⟩,⟨⟨(R u79 Z550 79),(R Z4908 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5412 u22 22) u86 86) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2593,(R (R Z7555 u24 24) u88 88),Z2593,Z2593⟩,Z3417⟩,⟨⟨(R u79 Z747 79),(R (R Z5051 u76 76) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1932,(R Z5760 u102 102),Z1932,Z1932⟩,(R (R (R Z2805 u86 86) u102 102) u120 120),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z794 79),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2061 104),Z5837,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u49 Z2921 49)⟩,⟨⟨Z180,(R Z4080 u76 76),Z180,Z180⟩,⟨(R Z1071 u86 86),Z5245,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z6953 u24 24) u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R (R Z3121 u92 92) u108 108)⟩,⟨⟨(R u104 Z383 104),Z4622,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u28 (R Z1418 u26 26) 28),(R (R (R Z5360 u22 22) u86 86) u120 120),(R u28 (R Z1418 u26 26) 28),(R u28 (R Z1418 u26 26) 28)⟩,⟨(R u104 Z2494 104),(R (R Z7252 u44 44) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1796,Z5598,Z1796,Z1796⟩,⟨Z2667,(R (R Z7743 u44 44) u108 108),Z2667,Z2667⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z905 90),(R Z5139 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2115,Z6738,Z2115,Z2115⟩,Z2979⟩,⟨⟨(R u65 Z227 65),(R (R Z4191 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1248,Z5273,Z1248,Z1248⟩,⟨Z2338,Z7012,Z2338,Z2338⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z450 65),Z4773,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1499 u95 95),(R (R Z5377 u22 22) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2532 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3317⟩,⟨⟨Z702,(R Z4965 u76 76),Z702,Z702⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5650 u120 120),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2705 49),(R (R Z7790 u44 44) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z966,Z5174,Z966,Z966⟩,⟨Z2154,(R (R Z6804 u24 24) u88 88),Z2154,Z2154⟩,(R u90 Z3007 90)⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4277 u22 22) u86 86) u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 Z1331 90),Z5308,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2359,(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),Z2359,Z2359⟩,Z3212⟩,⟨⟨(R u90 Z495 90),Z4809,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1606,(R (R Z5396 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u49 Z2550 49),(R (R Z7527 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3372⟩,⟨⟨Z720,(R Z5014 u76 76),Z720,Z720⟩,⟨Z1897,(R Z5720 u102 102),Z1897,Z1897⟩,⟨Z2753,Z7852,Z2753,Z2753⟩,Z3632⟩⟩,⟨⟨⟨Z152,Z3879,Z152,Z152⟩,⟨Z1012,(R (R Z5200 u22 22) u86 86),Z1012,Z1012⟩,⟨Z2182,Z6884,Z2182,Z2182⟩,(R u127 Z3061 127)⟩,⟨⟨(R u15 Z320 15),(R Z4359 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z5342 u22 22) u86 86),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2384,Z7159,Z2384,Z2384⟩,Z3228⟩,⟨⟨(R u79 Z557 79),(R (R Z4912 u76 76) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1723,(R (R (R Z5416 u22 22) u86 86) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2610 49),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3451⟩,⟨⟨Z758,(R Z5056 u76 76),Z758,Z758⟩,⟨Z1942,Z5785,Z1942,Z1942⟩,(R u63 Z2814 63),Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z5066,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1948 u40 40),(R Z5800 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u127 Z2847 127)⟩,⟨⟨Z160,Z3886,Z160,Z160⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R (R Z5205 u22 22) u86 86) u120 120),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2187,(R (R Z6896 u44 44) u108 108),Z2187,Z2187⟩,Z3073⟩,⟨⟨(R u79 Z340 79),(R Z4480 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u28 Z1399 28),(R (R Z5347 u22 22) u86 86),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R Z2395 u102 102),Z7169,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4921 u22 22) u76 76) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1752,Z5457,Z1752,Z1752⟩,⟨(R u113 Z2632 113),(R (R Z7564 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5084 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),Z5865,(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,(R u113 Z2947 113)⟩,⟨⟨(R Z191 u76 76),(R Z4120 u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5255 u120 120),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2300,(R (R Z6958 u24 24) u88 88),Z2300,Z2300⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z400 u88 88),(R Z4734 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1471 u31 31),(R (R Z5365 u22 22) u86 86),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2515 49),(R (R Z7284 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3271 63)⟩,⟨⟨Z669,(R (R (R Z4945 u22 22) u76 76) u86 86),Z669,Z669⟩,⟨Z1812,Z5606,Z1812,Z1812⟩,⟨Z2683,(R (R Z7759 u44 44) u108 108),Z2683,Z2683⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z940,(R Z5148 u102 102),Z940,Z940⟩,⟨Z2133,Z6754,Z2133,Z2133⟩,Z2992⟩,⟨⟨(R u65 Z239 65),(R (R Z4254 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1264 90),(R Z5283 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2347 u111 111),(R (R Z7029 u44 44) u108 108),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3195⟩,⟨⟨Z466,(R (R Z4786 u22 22) u86 86),Z466,Z466⟩,⟨Z1516,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2538 113),(R (R Z7512 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3324⟩,⟨⟨Z708,(R Z4987 u76 76),Z708,Z708⟩,⟨(R u104 Z1851 104),Z5700,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2719 49),(R (R Z7810 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3849,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z973,Z5186,Z973,Z973⟩,⟨(R Z2160 u44 44),(R (R Z6843 u44 44) u108 108),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3018⟩,⟨⟨(R Z295 u102 102),(R (R Z4292 u22 22) u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R u90 Z1336 90) u92 92),(R (R Z5314 u22 22) u86 86),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2364,(R (R Z7123 u44 44) u108 108),Z2364,Z2364⟩,Z3217⟩,⟨⟨Z512,Z4857,Z512,Z512⟩,⟨(R (R Z1656 u88 88) u95 95),(R (R Z5402 u22 22) u86 86),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u113 Z2571 113),(R (R Z7540 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3392⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1919 u102 102),Z5736,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z2776 u22 22),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3707,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z5071,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5810 u102 102),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R Z2855 u120 120)⟩,⟨⟨Z165,Z4022,Z165,Z165⟩,⟨(R Z1046 u22 22),Z5218,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6912 u44 44) u108 108),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u28 Z3086 28)⟩,⟨⟨(R u79 Z346 79),(R Z4592 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u28 Z1403 28),(R (R Z5351 u22 22) u86 86),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2400 u102 102),(R (R Z7204 u24 24) u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z4928 u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1761 u102 102),(R Z5477 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2636 113),(R (R Z7692 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5101,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2084,Z6713,Z2084,Z2084⟩,(R u113 Z2956 113)⟩,⟨⟨(R u1 Z200 1),(R (R Z4127 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1171,Z5261,Z1171,Z1171⟩,⟨(R Z2319 u47 47),Z6993,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z434 65),(R Z4744 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1482,(R (R Z5369 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u113 Z2525 113),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3291 127)⟩,⟨⟨Z689,(R (R (R (R Z4949 u22 22) u76 76) u86 86) u120 120),Z689,Z689⟩,⟨Z1817,(R (R Z5622 u102 102) u120 120),Z1817,Z1817⟩,⟨Z2693,Z7764,Z2693,Z2693⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z950,(R Z5158 u102 102),Z950,Z950⟩,⟨Z2141,(R (R Z6779 u24 24) u88 88),Z2141,Z2141⟩,(R u90 Z2998 90)⟩,⟨⟨Z251,(R (R Z4263 u22 22) u86 86),Z251,Z251⟩,⟨Z1287,Z5293,Z1287,Z1287⟩,⟨Z2351,Z7036,Z2351,Z2351⟩,Z3200⟩,⟨⟨(R Z480 u26 26),(R (R (R Z4790 u22 22) u86 86) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1533 90),(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2543 49),(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3328⟩,⟨⟨Z712,(R Z5002 u76 76),Z712,Z712⟩,⟨Z1860,Z5710,Z1860,Z1860⟩,⟨(R u113 Z2733 113),(R (R Z7836 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 Z984 28),Z5192,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2169,(R (R Z6869 u44 44) u108 108),Z2169,Z2169⟩,(R u63 Z3037 63)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4305 u22 22) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R u90 Z1340 90) u92 92),(R (R Z5320 u22 22) u86 86),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2368,Z7133,Z2368,Z2368⟩,Z3221⟩,⟨⟨(R u15 Z519 15),Z4887,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5409 u22 22) u86 86) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),(R (R Z7544 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3399⟩,⟨⟨(R u79 Z742 79),(R Z5034 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1929,(R Z5751 u120 120),Z1929,Z1929⟩,(R (R (R Z2802 u86 86) u102 102) u120 120),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),(R (R Z5076 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2009 104),(R (R Z5815 u102 102) u120 120),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R (R Z2884 u24 24) u40 40)⟩,⟨⟨Z174,(R Z4072 u76 76),Z174,Z174⟩,⟨Z1065,Z5240,Z1065,Z1065⟩,⟨Z2231,(R (R Z6948 u24 24) u88 88),Z2231,Z2231⟩,(R Z3118 u108 108)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4608 u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u28 Z1413 28),(R (R Z5355 u22 22) u86 86),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R (R Z2477 u44 44) u47 47),(R (R Z7212 u24 24) u88 88),(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u79 Z646 79),(R Z4935 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1770,Z5505,Z1770,Z1770⟩,⟨Z2664,(R (R Z7725 u44 44) u108 108),Z2664,Z2664⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z888 u26 26),Z5125,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2109,(R (R Z6726 u44 44) u108 108),Z2109,Z2109⟩,Z2966⟩,⟨⟨(R u65 Z221 65),Z4166,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5266,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2328,Z6999,Z2328,Z2328⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z4752 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1495 u95 95),(R (R (R Z5373 u22 22) u86 86) u102 102),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2529 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3297 127)⟩,⟨⟨Z693,(R (R Z4957 u76 76) u102 102),Z693,Z693⟩,⟨Z1828,Z5637,Z1828,Z1828⟩,⟨(R Z2698 u120 120),(R (R Z7787 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,(R Z5163 u102 102),Z960,Z960⟩,⟨Z2145,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z2145,Z2145⟩,(R u90 Z3004 90)⟩,⟨⟨(R Z268 u22 22),(R (R Z4274 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1322 90),Z5298,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2356,(R (R Z7084 u24 24) u88 88),Z2356,Z2356⟩,Z3209⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4796 u22 22) u86 86) u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1542,(R (R Z5393 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u49 Z2547 49),(R (R Z7521 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3352⟩,⟨⟨Z717,(R Z5010 u76 76),Z717,Z717⟩,⟨Z1873,(R Z5717 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2744 113),(R (R Z7845 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3618⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z999,(R (R Z5197 u22 22) u86 86),Z999,Z999⟩,⟨Z2179,(R (R Z6876 u44 44) u108 108),Z2179,Z2179⟩,(R u127 Z3051 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z4310 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1382,(R (R Z5326 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2378,(R (R Z7147 u44 44) u108 108),Z2378,Z2378⟩,Z3225⟩,⟨⟨(R u79 Z551 79),(R Z4909 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5413 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2596 49),(R (R Z7556 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3418⟩,⟨⟨(R u79 Z748 79),(R Z5052 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1933,Z5770,Z1933,Z1933⟩,Z2806,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z810 u76 76),(R (R Z5080 u22 22) u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 Z2063 104),Z5843,(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R u49 Z2932 49)⟩,⟨⟨Z183,(R (R Z4086 u76 76) u102 102),Z183,Z183⟩,⟨(R Z1072 u86 86),Z5246,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R (R Z3122 u92 92) u108 108)⟩,⟨⟨(R u104 Z386 104),Z4626,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u28 (R Z1420 u26 26) 28),(R (R Z5361 u22 22) u86 86),(R u28 (R Z1420 u26 26) 28),(R u28 (R Z1420 u26 26) 28)⟩,⟨(R u104 Z2495 104),(R (R Z7260 u44 44) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1798,(R Z5599 u102 102),Z1798,Z1798⟩,⟨Z2670,Z7747,Z2670,Z2670⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3797,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z913 u86 86),Z5143,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2116,Z6742,Z2116,Z2116⟩,Z2986⟩,⟨⟨(R u65 Z232 65),(R (R Z4192 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1256 u26 26),(R Z5274 u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2342 u111 111),Z7014,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3175⟩,⟨⟨(R u65 Z452 65),Z4777,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1500,(R (R Z5378 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u113 Z2533 113),Z7445,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3318⟩,⟨⟨Z703,(R Z4980 u76 76),Z703,Z703⟩,⟨(R (R Z1844 u40 40) u44 44),Z5652,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2706 49),Z7792,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3843,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z967,Z5176,Z967,Z967⟩,⟨Z2155,(R (R Z6805 u24 24) u88 88),Z2155,Z2155⟩,(R u90 Z3009 90)⟩,⟨⟨(R Z273 u22 22),(R (R (R Z4278 u22 22) u86 86) u102 102),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u90 Z1332 90),Z5309,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2360,(R (R Z7091 u24 24) u88 88),Z2360,Z2360⟩,Z3213⟩,⟨⟨(R u90 Z502 90),Z4812,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R Z5398 u22 22) u86 86),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u49 Z2551 49),(R (R Z7528 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3373⟩,⟨⟨Z721,(R (R Z5018 u76 76) u120 120),Z721,Z721⟩,⟨Z1911,(R Z5721 u102 102),Z1911,Z1911⟩,Z2756,Z3633⟩⟩,⟨⟨⟨Z153,Z3880,Z153,Z153⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z5201 u22 22) u86 86),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R Z2183 u108 108),(R (R Z6887 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z328 79),Z4428,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R (R Z5343 u22 22) u86 86) u102 102),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2386,Z7162,Z2386,Z2386⟩,Z3229⟩,⟨⟨(R Z562 u76 76),(R Z4917 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1734,(R (R Z5417 u22 22) u86 86),Z1734,Z1734⟩,⟨(R u113 Z2621 113),(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3452⟩,⟨⟨(R u15 Z759 15),(R (R Z5057 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1943,Z5788,Z1943,Z1943⟩,(R u63 Z2815 63),Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z5068,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1950 u40 40),(R Z5801 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u127 Z2849 127)⟩,⟨⟨Z161,(R (R Z3985 u22 22) u86 86),Z161,Z161⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R Z5206 u22 22) u86 86),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R Z2188 u108 108),Z6899,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u28 Z3075 28)⟩,⟨⟨(R u79 Z341 79),Z4482,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u28 Z1400 28),(R (R Z5348 u22 22) u86 86),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2396 u102 102),(R (R Z7174 u24 24) u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨Z618,(R Z4924 u76 76),Z618,Z618⟩,⟨Z1753,(R Z5461 u120 120),Z1753,Z1753⟩,⟨(R u113 Z2633 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R Z5869 u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,(R u113 Z2952 113)⟩,⟨⟨(R Z192 u76 76),Z4122,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5257,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2312,Z6970,Z2312,Z2312⟩,(R u63 Z3137 63)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1478,(R (R Z5366 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u49 Z2518 49),(R (R Z7285 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3272 63)⟩,⟨⟨Z671,(R (R (R Z4946 u22 22) u76 76) u86 86),Z671,Z671⟩,⟨Z1813,Z5615,Z1813,Z1813⟩,⟨Z2687,(R (R Z7760 u44 44) u108 108),Z2687,Z2687⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z941,Z5150,Z941,Z941⟩,⟨Z2134,(R (R Z6759 u44 44) u108 108),Z2134,Z2134⟩,Z2994⟩,⟨⟨Z244,(R (R Z4255 u22 22) u86 86),Z244,Z244⟩,⟨(R u90 Z1265 90),(R Z5284 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2348,(R (R Z7030 u44 44) u108 108),Z2348,Z2348⟩,Z3196⟩,⟨⟨Z470,(R (R Z4787 u22 22) u86 86),Z470,Z470⟩,⟨(R u90 Z1527 90),(R (R (R Z5383 u22 22) u86 86) u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2540 113),(R (R Z7513 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3325⟩,⟨⟨Z709,(R (R Z4988 u76 76) u120 120),Z709,Z709⟩,⟨Z1854,(R Z5705 u120 120),Z1854,Z1854⟩,⟨(R u113 Z2727 113),Z7813,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z974,Z5188,Z974,Z974⟩,⟨(R Z2162 u44 44),Z6847,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u63 Z3024 63)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4294 u22 22) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z5315 u22 22) u86 86),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2365,Z7129,Z2365,Z2365⟩,Z3218⟩,⟨⟨(R u15 Z513 15),Z4861,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u95 95),(R (R Z5404 u22 22) u86 86),(R (R (R Z1657 u88 88) u92 92) u95 95),(R (R (R Z1657 u88 88) u92 92) u95 95)⟩,⟨(R u113 Z2572 113),(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3394⟩,⟨⟨(R u15 Z732 15),(R (R Z5027 u76 76) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1920 u102 102),Z5737,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R Z2778 u22 22),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),Z5072,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2004 104),(R Z5812 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R Z2880 u40 40)⟩,⟨⟨Z166,(R Z4052 u76 76),Z166,Z166⟩,⟨(R Z1048 u22 22),Z5236,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2214 u44 44) u47 47),Z6914,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R Z3092 u44 44)⟩,⟨⟨Z349,(R Z4596 u102 102),Z349,Z349⟩,⟨(R u28 Z1404 28),(R (R Z5352 u22 22) u86 86),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2454,(R (R Z7205 u24 24) u88 88),Z2454,Z2454⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z630 15),(R Z4930 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1762,(R Z5480 u102 102),Z1762,Z1762⟩,⟨Z2645,(R (R Z7700 u44 44) u108 108),Z2645,Z2645⟩,Z3488⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z864,Z5116,Z864,Z864⟩,⟨Z2099,Z6714,Z2099,Z2099⟩,(R u113 Z2958 113)⟩,⟨⟨(R u1 Z201 1),(R Z4156 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5263,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2321 u47 47),(R (R Z6996 u44 44) u108 108),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z437 65),(R Z4747 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1490,(R (R (R Z5370 u22 22) u86 86) u120 120),Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3293 127)⟩,⟨⟨Z690,(R (R (R Z4950 u22 22) u76 76) u86 86),Z690,Z690⟩,⟨Z1818,(R Z5623 u102 102),Z1818,Z1818⟩,⟨(R Z2694 u120 120),Z7765,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z951,(R Z5160 u102 102),Z951,Z951⟩,⟨Z2142,(R (R Z6796 u24 24) u88 88),Z2142,Z2142⟩,(R u90 Z3001 90)⟩,⟨⟨Z258,(R (R Z4270 u22 22) u86 86),Z258,Z258⟩,⟨(R u90 Z1319 90),Z5294,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2352,(R (R Z7039 u24 24) u88 88),Z2352,Z2352⟩,Z3201⟩,⟨⟨Z481,(R (R Z4792 u22 22) u86 86),Z481,Z481⟩,⟨Z1536,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1536,Z1536⟩,⟨(R u49 Z2544 49),(R (R Z7518 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3331⟩,⟨⟨Z714,(R (R Z5003 u76 76) u102 102),Z714,Z714⟩,⟨(R u104 Z1863 104),Z5713,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2738 113),Z7839,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u28 Z985 28),(R (R Z5193 u22 22) u86 86),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2170,Z6873,Z2170,Z2170⟩,(R u127 Z3045 127)⟩,⟨⟨Z300,(R (R Z4306 u22 22) u86 86),Z300,Z300⟩,⟨(R u28 Z1343 28),(R (R Z5323 u22 22) u86 86),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2369,Z7135,Z2369,Z2369⟩,Z3222⟩,⟨⟨(R u15 Z524 15),(R Z4904 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5410 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2576 113),(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3412⟩,⟨⟨(R u79 Z743 79),(R Z5040 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1930,(R Z5757 u102 102),Z1930,Z1930⟩,(R (R (R Z2803 u86 86) u102 102) u120 120),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z792 79),(R (R Z5077 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2010 104),(R Z5816 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R (R Z2885 u24 24) u40 40)⟩,⟨⟨Z177,(R Z4077 u76 76),Z177,Z177⟩,⟨Z1069,Z5242,Z1069,Z1069⟩,⟨Z2235,(R (R Z6949 u24 24) u88 88),Z2235,Z2235⟩,(R Z3119 u92 92)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4616 u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u28 Z1414 28),(R (R Z5356 u22 22) u86 86),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R Z2478 u40 40) u47 47),(R (R Z7213 u24 24) u88 88),(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,Z3264⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1788,Z5596,Z1788,Z1788⟩,⟨Z2665,(R (R Z7726 u44 44) u108 108),Z2665,Z2665⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z5126,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2110,Z6731,Z2110,Z2110⟩,Z2968⟩,⟨⟨(R u65 Z225 65),(R (R Z4189 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1181 u95 95),Z5267,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2329,(R (R Z7004 u44 44) u108 108),Z2329,Z2329⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z447 65),Z4757,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1496 u95 95),(R (R Z5375 u22 22) u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2530 113),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3300 127)⟩,⟨⟨Z694,(R (R Z4963 u76 76) u120 120),Z694,Z694⟩,⟨Z1834,Z5648,Z1834,Z1834⟩,⟨(R Z2699 u120 120),(R (R Z7788 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z964,(R Z5164 u102 102),Z964,Z964⟩,⟨Z2146,(R (R Z6802 u24 24) u88 88),Z2146,Z2146⟩,Z3005⟩,⟨⟨(R Z270 u22 22),(R (R Z4275 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u90 Z1323 90),(R Z5304 u120 120),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2357,(R (R Z7085 u24 24) u88 88),Z2357,Z2357⟩,Z3210⟩,⟨⟨(R Z485 u26 26),(R (R Z4797 u22 22) u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1545 90),(R (R (R Z5394 u22 22) u86 86) u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2548 49),(R (R Z7523 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3357⟩,⟨⟨Z718,(R Z5011 u76 76),Z718,Z718⟩,⟨Z1894,(R Z5718 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2745 113),(R (R Z7846 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3619⟩⟩,⟨⟨⟨Z146,Z3875,Z146,Z146⟩,⟨Z1000,(R (R Z5198 u22 22) u86 86),Z1000,Z1000⟩,⟨Z2180,(R (R Z6877 u44 44) u108 108),Z2180,Z2180⟩,(R u127 Z3056 127)⟩,⟨⟨(R u15 Z309 15),(R Z4336 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1383,(R (R Z5340 u22 22) u86 86),Z1383,Z1383⟩,⟨Z2380,Z7150,Z2380,Z2380⟩,Z3226⟩,⟨⟨(R u79 Z555 79),(R Z4910 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5414 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3420⟩,⟨⟨(R u79 Z751 79),(R Z5053 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1934,Z5772,Z1934,Z1934⟩,(R u63 Z2808 63),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5081 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2065 104),Z5848,(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u113 Z2940 113)⟩,⟨⟨Z186,(R (R Z4088 u76 76) u102 102),Z186,Z186⟩,⟨(R Z1074 u86 86),(R Z5249 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z6955 u24 24) u88 88),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R (R Z3123 u92 92) u108 108)⟩,⟨⟨(R u104 Z392 104),Z4672,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1452,(R (R Z5362 u22 22) u86 86),Z1452,Z1452⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R Z7267 u44 44) u108 108),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4942 u22 22) u76 76) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1799,Z5601,Z1799,Z1799⟩,⟨Z2671,(R (R Z7754 u44 44) u108 108),Z2671,Z2671⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,Z5144,Z917,Z917⟩,⟨Z2121,(R (R Z6743 u44 44) u108 108),Z2121,Z2121⟩,(R Z2987 u26 26)⟩,⟨⟨(R u65 Z233 65),Z4212,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1259 u26 26),Z5275,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2343 u111 111),(R (R Z7022 u44 44) u108 108),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3177⟩,⟨⟨Z459,Z4779,Z459,Z459⟩,⟨Z1503,(R (R (R Z5379 u22 22) u86 86) u120 120),Z1503,Z1503⟩,⟨(R u113 Z2534 113),(R (R Z7479 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3319⟩,⟨⟨Z704,(R Z4981 u76 76),Z704,Z704⟩,⟨(R u104 Z1845 104),(R Z5679 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2707 49),(R (R Z7803 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3845,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z969,Z5177,Z969,Z969⟩,⟨Z2156,Z6833,Z2156,Z2156⟩,(R u90 Z3010 90)⟩,⟨⟨Z275,(R (R (R Z4279 u22 22) u86 86) u102 102),Z275,Z275⟩,⟨(R u90 Z1333 90),(R Z5310 u120 120),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2361,(R (R Z7092 u24 24) u88 88),Z2361,Z2361⟩,Z3214⟩,⟨⟨(R u90 Z504 90),Z4827,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u95 95),(R (R Z5399 u22 22) u86 86),(R (R (R Z1653 u88 88) u92 92) u95 95),(R (R (R Z1653 u88 88) u92 92) u95 95)⟩,⟨(R u113 Z2568 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3375⟩,⟨⟨Z722,(R Z5019 u76 76),Z722,Z722⟩,⟨Z1913,(R (R Z5722 u102 102) u120 120),Z1913,Z1913⟩,Z2765,Z3635⟩⟩,⟨⟨⟨Z154,Z3881,Z154,Z154⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z5202 u22 22) u86 86),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R Z2184 u108 108),Z6891,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u79 Z331 79),Z4438,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z5344 u22 22) u86 86),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2387,(R (R Z7164 u44 44) u108 108),Z2387,Z2387⟩,(R u63 Z3234 63)⟩,⟨⟨(R u28 Z568 28),(R (R Z4918 u76 76) u120 120),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1735,(R Z5434 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2622 113),(R (R Z7561 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3454⟩,⟨⟨(R u15 Z760 15),Z5062,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1944,(R Z5795 u102 102),Z1944,Z1944⟩,(R u63 Z2824 63),Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3699,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z765 15),Z5069,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1977,(R Z5807 u102 102),Z1977,Z1977⟩,(R u127 Z2850 127)⟩,⟨⟨Z162,(R (R Z3986 u22 22) u86 86),Z162,Z162⟩,⟨Z1023,(R (R Z5207 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2189,(R (R Z6903 u24 24) u88 88),Z2189,Z2189⟩,(R u28 Z3080 28)⟩,⟨⟨(R u79 Z343 79),Z4490,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u28 Z1401 28),(R (R (R Z5349 u22 22) u86 86) u120 120),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2398 u102 102),(R (R Z7183 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z619 15),(R Z4926 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1759 u102 102),Z5469,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2634 113),(R (R Z7566 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5086 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),Z5871,(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,(R u113 Z2953 113)⟩,⟨⟨(R Z193 u76 76),(R (R Z4125 u22 22) u86 86),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1167,Z5258,Z1167,Z1167⟩,⟨(R Z2317 u47 47),Z6990,(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u1 Z415 1),(R Z4738 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1479,(R (R Z5367 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u49 Z2522 49),(R (R Z7286 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u63 Z3273 63)⟩,⟨⟨Z681,(R (R (R Z4947 u22 22) u76 76) u86 86),Z681,Z681⟩,⟨Z1814,Z5616,Z1814,Z1814⟩,⟨Z2688,(R (R Z7761 u44 44) u108 108),Z2688,Z2688⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z948,Z5153,Z948,Z948⟩,⟨Z2135,(R (R Z6765 u24 24) u88 88),Z2135,Z2135⟩,(R u90 Z2995 90)⟩,⟨⟨Z247,(R (R Z4261 u22 22) u86 86),Z247,Z247⟩,⟨(R u90 Z1267 90),Z5285,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2349,Z7032,Z2349,Z2349⟩,Z3197⟩,⟨⟨Z472,(R (R Z4788 u22 22) u86 86),Z472,Z472⟩,⟨Z1530,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1530,Z1530⟩,⟨Z2541,(R (R Z7514 u24 24) u88 88),Z2541,Z2541⟩,Z3326⟩,⟨⟨Z710,(R Z4989 u76 76),Z710,Z710⟩,⟨(R u104 Z1856 104),Z5707,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2731 113),(R (R Z7833 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 Z978 28),Z5189,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2167,(R (R Z6851 u44 44) u108 108),Z2167,Z2167⟩,(R u63 Z3025 63)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z4302 u22 22) u86 86) u120 120),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R Z5316 u22 22) u86 86),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2366,Z7131,Z2366,Z2366⟩,Z3219⟩,⟨⟨(R u15 Z517 15),(R Z4874 u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5405 u22 22) u86 86) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),(R (R Z7542 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3395⟩,⟨⟨(R u15 Z735 15),(R (R Z5028 u76 76) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1922 u102 102),Z5748,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R (R Z2800 u102 102) u120 120),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R (R Z5073 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2006 104),(R Z5813 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R (R Z2882 u24 24) u40 40)⟩,⟨⟨Z167,(R Z4056 u76 76),Z167,Z167⟩,⟨Z1063,Z5237,Z1063,Z1063⟩,⟨Z2229,(R (R Z6918 u24 24) u88 88),Z2229,Z2229⟩,Z3099⟩,⟨⟨Z353,(R Z4600 u102 102),Z353,Z353⟩,⟨(R u28 Z1411 28),(R (R Z5353 u22 22) u86 86),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u47 47),(R (R (R (R Z7210 u24 24) u44 44) u88 88) u108 108),(R (R (R Z2475 u40 40) u44 44) u47 47),(R (R (R Z2475 u40 40) u44 44) u47 47)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z634 15),(R Z4932 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1763 u102 102),Z5484,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2647,(R (R Z7707 u44 44) u108 108),Z2647,Z2647⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5118 u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2107,(R (R Z6717 u24 24) u88 88),Z2107,Z2107⟩,Z2961⟩,⟨⟨(R u1 Z211 1),Z4158,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5264,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2326,Z6997,Z2326,Z2326⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z440 65),(R Z4749 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1493,(R (R Z5371 u22 22) u86 86),Z1493,Z1493⟩,⟨(R u113 Z2527 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3294 127)⟩,⟨⟨Z691,(R (R (R Z4951 u22 22) u76 76) u86 86),Z691,Z691⟩,⟨Z1821,(R Z5624 u102 102),Z1821,Z1821⟩,⟨(R Z2695 u120 120),Z7766,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z952,(R Z5161 u102 102),Z952,Z952⟩,⟨Z2143,(R (R Z6798 u24 24) u88 88),Z2143,Z2143⟩,Z3002⟩,⟨⟨Z260,(R (R Z4272 u22 22) u86 86),Z260,Z260⟩,⟨(R u90 Z1320 90),(R Z5295 u120 120),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2353,Z7043,Z2353,Z2353⟩,Z3203⟩,⟨⟨(R Z482 u26 26),(R (R Z4793 u22 22) u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1538 90),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2545 49),(R (R Z7519 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3335⟩,⟨⟨Z715,(R Z5008 u76 76),Z715,Z715⟩,⟨(R Z1868 u108 108),Z5715,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2739 113),(R (R Z7843 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z986,(R (R Z5195 u22 22) u86 86),Z986,Z986⟩,⟨Z2171,(R (R Z6874 u44 44) u108 108),Z2171,Z2171⟩,(R u127 Z3049 127)⟩,⟨⟨(R u15 Z302 15),(R (R Z4307 u22 22) u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1357,(R (R (R Z5324 u22 22) u86 86) u120 120),Z1357,Z1357⟩,⟨Z2375,Z7136,Z2375,Z2375⟩,Z3223⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5411 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2577 113),(R (R Z7553 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3413⟩,⟨⟨(R u79 Z744 79),(R Z5041 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1931,(R Z5759 u102 102),Z1931,Z1931⟩,(R (R Z2804 u86 86) u102 102),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z793 79),(R (R Z5078 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2029 u111 111),Z5821,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u49 Z2920 49)⟩,⟨⟨Z179,(R Z4079 u76 76),Z179,Z179⟩,⟨(R Z1070 u86 86),(R Z5244 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z6951 u24 24) u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R (R Z3120 u92 92) u108 108)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4620 u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u28 (R Z1415 u26 26) 28),(R (R Z5359 u22 22) u86 86),(R u28 (R Z1415 u26 26) 28),(R u28 (R Z1415 u26 26) 28)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u47 47),(R (R Z7222 u44 44) u108 108),(R (R (R Z2479 u40 40) u44 44) u47 47),(R (R (R Z2479 u40 40) u44 44) u47 47)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1789,Z5597,Z1789,Z1789⟩,⟨Z2666,(R (R Z7736 u44 44) u108 108),Z2666,Z2666⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z904 90),Z5137,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2112,(R (R Z6734 u24 24) u88 88),Z2112,Z2112⟩,Z2977⟩,⟨⟨(R u65 Z226 65),(R (R Z4190 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,Z5270,Z1235,Z1235⟩,⟨Z2330,(R (R Z7011 u44 44) u108 108),Z2330,Z2330⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z4768 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1497 u95 95),(R (R Z5376 u22 22) u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2531 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R Z3316 u120 120)⟩,⟨⟨Z695,(R Z4964 u76 76),Z695,Z695⟩,⟨(R (R Z1840 u40 40) u44 44),Z5649,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2700,(R (R Z7789 u44 44) u108 108),Z2700,Z2700⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3832,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z965,Z5173,Z965,Z965⟩,⟨Z2153,(R (R Z6803 u24 24) u88 88),Z2153,Z2153⟩,(R u90 Z3006 90)⟩,⟨⟨(R Z271 u22 22),(R (R Z4276 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u90 Z1324 90),(R Z5307 u120 120),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2358,(R (R Z7087 u24 24) u88 88),Z2358,Z2358⟩,Z3211⟩,⟨⟨(R u90 Z491 90),(R (R Z4798 u22 22) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1550 u86 86),(R (R Z5395 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2549 49),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3359⟩,⟨⟨Z719,(R (R Z5012 u76 76) u102 102),Z719,Z719⟩,⟨Z1896,(R Z5719 u102 102),Z1896,Z1896⟩,⟨Z2750,(R (R Z7848 u44 44) u108 108),Z2750,Z2750⟩,Z3620⟩⟩,⟨⟨⟨Z147,Z3878,Z147,Z147⟩,⟨Z1006,(R (R (R Z5199 u22 22) u86 86) u102 102),Z1006,Z1006⟩,⟨Z2181,Z6879,Z2181,Z2181⟩,(R u127 Z3057 127)⟩,⟨⟨(R u15 Z317 15),(R Z4357 u120 120),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1387,(R (R Z5341 u22 22) u86 86),Z1387,Z1387⟩,⟨Z2381,(R (R Z7158 u44 44) u108 108),Z2381,Z2381⟩,Z3227⟩,⟨⟨(R u79 Z556 79),(R Z4911 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1712,(R (R (R Z5415 u22 22) u86 86) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2598 49),(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3434⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z5054 u76 76) u120 120),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1941,Z5773,Z1941,Z1941⟩,(R u63 Z2811 63),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5082 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2074 104),(R Z5850 u120 120),(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u113 Z2943 113)⟩,⟨⟨(R Z188 u76 76),(R Z4104 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1129,Z5251,Z1129,Z1129⟩,⟨(R Z2241 u111 111),(R (R Z6956 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3124⟩,⟨⟨(R u104 Z394 104),(R Z4682 u120 120),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1468 u31 31),(R (R Z5363 u22 22) u86 86),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2510 49),(R (R Z7278 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1800,Z5604,Z1800,Z1800⟩,⟨Z2681,Z7755,Z2681,Z2681⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z922,Z5146,Z922,Z922⟩,⟨Z2130,Z6747,Z2130,Z2130⟩,(R Z2989 u26 26)⟩,⟨⟨(R u65 Z237 65),Z4248,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1260 u26 26),(R Z5281 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2344 u111 111),(R (R Z7027 u44 44) u108 108),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3182⟩,⟨⟨Z460,Z4782,Z460,Z460⟩,⟨Z1504,(R (R Z5380 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u113 Z2535 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3320⟩,⟨⟨Z705,(R (R Z4982 u76 76) u102 102),Z705,Z705⟩,⟨Z1847,Z5691,Z1847,Z1847⟩,⟨(R u49 Z2713 49),(R (R Z7808 u44 44) u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z970,Z5183,Z970,Z970⟩,⟨(R Z2157 u44 44),(R (R Z6834 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u90 Z3011 90)⟩,⟨⟨Z284,(R (R (R Z4280 u22 22) u86 86) u102 102),Z284,Z284⟩,⟨(R u90 Z1334 90),(R Z5311 u120 120),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2362,(R (R Z7093 u24 24) u88 88),Z2362,Z2362⟩,Z3215⟩,⟨⟨(R u90 Z505 90),Z4836,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u95 95),(R (R (R Z5400 u22 22) u86 86) u120 120),(R (R (R Z1654 u88 88) u92 92) u95 95),(R (R (R Z1654 u88 88) u92 92) u95 95)⟩,⟨(R u113 Z2569 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3378⟩,⟨⟨Z723,(R (R Z5022 u76 76) u102 102),Z723,Z723⟩,⟨Z1917,(R Z5723 u102 102),Z1917,Z1917⟩,Z2767,Z3639⟩⟩,⟨⟨⟨Z158,Z3882,Z158,Z158⟩,⟨(R Z1019 u88 88),(R (R Z5203 u22 22) u86 86),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2185 u108 108),Z6892,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3068⟩,⟨⟨(R u79 Z334 79),Z4442,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R Z5345 u22 22) u86 86),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2390,(R (R Z7165 u44 44) u108 108),Z2390,Z2390⟩,(R u63 Z3237 63)⟩,⟨⟨(R u28 Z579 28),(R Z4919 u76 76),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1736,(R Z5451 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2623 113),(R (R Z7562 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3455⟩,⟨⟨(R u15 Z761 15),Z5063,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1946 u40 40),(R Z5797 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u63 Z2826 63),Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27286 ok27286)
