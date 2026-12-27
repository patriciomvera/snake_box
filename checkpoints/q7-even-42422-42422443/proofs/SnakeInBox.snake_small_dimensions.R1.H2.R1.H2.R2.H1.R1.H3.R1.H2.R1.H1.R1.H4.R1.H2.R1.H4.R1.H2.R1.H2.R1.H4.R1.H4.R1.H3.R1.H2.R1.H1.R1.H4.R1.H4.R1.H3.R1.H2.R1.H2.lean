import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s22082 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008908582051905594) (lf 57349) (lf 57349)) (node (lf 1071961176664260750) (lf 8043735274921919152174) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1876069) (lf 107761535320076) (lf 1876069) (lf 1876069)) (lf 3506479)) (node (node (lf 1155085) (lf 6420169578360718196752) (lf 1155085) (lf 1155085)) (node (lf 47834057990151) (lf 1135039055815180400) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104396091621) (lf 108856349163556) (lf 139104396091621) (lf 139104396091621)) (lf 3490139)) (node (node (lf 13745439023113) (lf 138546786959384) (lf 13745439023113) (lf 13745439023113)) (node (lf 118211795902611) (lf 1004411579695415334) (lf 118211795902611) (lf 118211795902611)) (node (lf 70926621122665) (lf 950320) (lf 70926621122665) (lf 70926621122665)) (lf 878287698908119056)) (node (node (lf 6510092321) (lf 954858784151683116) (lf 6510092321) (lf 6510092321)) (node (lf 68725718605853) (lf 15570821224) (lf 68725718605853) (lf 68725718605853)) (lf 8657838145) (lf 107212853674012))) (node (node (node (lf 1409359877) (lf 131954482479168) (lf 1409359877) (lf 1409359877)) (node (lf 32439284424723) (lf 131948912050230) (lf 32439284424723) (lf 32439284424723)) (node (lf 7449944167) (lf 8117513225325939146764) (lf 7449944167) (lf 7449944167)) (lf 3359035)) (node (node (lf 3154239499) (lf 1134986279256424464) (lf 3154239499) (lf 3154239499)) (node (lf 1908873) (lf 945860934235734024) (lf 1908873) (lf 1908873)) (node (lf 16175194319) (lf 15570108452) (lf 16175194319) (lf 16175194319)) (lf 3211625)) (node (node (lf 12550643867) (lf 1080980466318344216) (lf 12550643867) (lf 12550643867)) (node (lf 64327135158293) (lf 516144) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315739) (lf 111063828348996) (lf 16846315739) (lf 16846315739)) (lf 954870333050617872)) (node (node (lf 10773348923200854310916) (lf 1080966172666970156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 139103053766813) (lf 630578715964833800) (lf 139103053766813) (lf 139103053766813)) (lf 3211529) (lf 123151745122339))) (node (node (node (lf 4764803079) (lf 1008922877850550356) (lf 4764803079) (lf 4764803079)) (node (lf 12550758555) (lf 116556286296128) (lf 12550758555) (lf 12550758555)) (node (lf 1621361844068098150) (lf 1062942977795899412) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3342661)) (node (node (lf 10035172900632860393480) (lf 963849490866372624) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7315628107) (lf 12818939916) (lf 7315628107) (lf 7315628107)) (node (lf 132507124990184) (lf 108862791794726) (lf 132507124990184) (lf 132507124990184)) (lf 3375481)) (node (node (lf 10805813389) (lf 963856087935975452) (lf 10805813389) (lf 10805813389)) (node (lf 16577650899) (lf 12818743346) (lf 16577650899) (lf 16577650899)) (node (lf 16980484317) (lf 1044942873474957380) (lf 16980484317) (lf 16980484317)) (lf 10939269144)) (node (node (lf 102816082649227) (lf 1008922871206674476) (lf 102816082649227) (lf 102816082649227)) (node (lf 1843423) (lf 882780301540491272) (lf 1843423) (lf 1843423)) (lf 3244315) (lf 927848737299611694))) (node (node (node (lf 1122439) (lf 1080987068958376032) (lf 1122439) (lf 1122439)) (node (lf 11806492703664705503264) (lf 8265096221399022469198) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16040943819) (lf 14093533204) (lf 16040943819) (lf 16040943819)) (lf 3490127)) (node (node (lf 15944596496403) (lf 85766202163224) (lf 15944596496403) (lf 15944596496403)) (node (lf 12322920488879339913230) (lf 127556167467028) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528306159701) (lf 891820483057057840) (lf 66528306159701) (lf 66528306159701)) (lf 3408255)) (node (node (lf 1269903) (lf 1134992876326273052) (lf 1269903) (lf 1269903)) (node (lf 121510733439179) (lf 13288333382) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056383) (lf 127557442535506) (lf 2056383) (lf 2056383)) (lf 837759151358033948)) (node (node (lf 59926403915789) (lf 95661807026222) (lf 59926403915789) (lf 59926403915789)) (node (lf 942183) (lf 91268860657676) (lf 942183) (lf 942183)) (lf 3260709) (lf 113262784528438)))) (node (node (node (node (lf 1138821) (lf 107214866939962) (lf 1138821) (lf 1138821)) (node (lf 26941189365777) (lf 8265123225404600696878) (lf 26941189365777) (lf 26941189365777)) (node (lf 7047258149) (lf 882782500563746828) (lf 7047258149) (lf 7047258149)) (lf 3244337)) (node (node (lf 3020136461) (lf 9297861653864642740240) (lf 3020136461) (lf 3020136461)) (node (lf 12027736550504384708614) (lf 860264503768612872) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 138554573168874) (lf 7785021476) (lf 138554573168874) (lf 138554573168874)) (lf 3408225)) (node (node (lf 1261025489527685128) (lf 131948911968280) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 133605361377491) (lf 105014769352746) (lf 133605361377491) (lf 133605361377491)) (node (lf 1693423836756607080) (lf 120954064437296) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 107212047745040)) (node (node (lf 123156108116112) (lf 95665565057068) (lf 123156108116112) (lf 123156108116112)) (node (lf 8389402717) (lf 15838576735) (lf 8389402717) (lf 8389402717)) (lf 141304157569248) (lf 10939187244))) (node (node (node (lf 2483134469) (lf 138551552344128) (lf 2483134469) (lf 2483134469)) (node (lf 30239992635415) (lf 1008923970718318646) (lf 30239992635415) (lf 30239992635415)) (node (lf 6912794663) (lf 93461307228180) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 5301985295) (lf 7822203192758487072784) (lf 5301985295) (lf 5301985295)) (node (lf 7181295691) (lf 105012488208392) (lf 7181295691) (lf 7181295691)) (node (lf 16040911055) (lf 115456506216484) (lf 16040911055) (lf 16040911055)) (lf 3285391)) (node (node (lf 12550627467) (lf 1008926169741606936) (lf 12550627467) (lf 12550627467)) (node (lf 64327135043605) (lf 120959097602096) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846119099) (lf 8707773037675025088580) (lf 16846119099) (lf 16846119099)) (lf 1008895936393117712)) (node (node (lf 10847144912192639614982) (lf 117653516058668) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 139103053717661) (lf 8707493781512778776584) (lf 139103053717661) (lf 139103053717661)) (lf 3457297) (lf 131948911886371))) (node (node (node (lf 9597689991) (lf 981902379597906006) (lf 9597689991) (lf 9597689991)) (node (lf 2072763) (lf 117655797940288) (lf 2072763) (lf 2072763)) (node (lf 16175145189) (lf 120952453464084) (lf 16175145189) (lf 16175145189)) (lf 3293511)) (node (node (lf 79724123619464) (lf 79172890787856) (lf 79724123619464) (lf 79724123619464)) (node (lf 6241689613) (lf 105012756643852) (lf 6241689613) (lf 6241689613)) (node (lf 1990771) (lf 129753513033766) (lf 1990771) (lf 1990771)) (lf 3506553)) (node (node (lf 270359) (lf 85769960390684) (lf 270359) (lf 270359)) (node (lf 1761493) (lf 1004413780731969604) (lf 1761493) (lf 1761493)) (node (lf 1007735) (lf 127556637229126) (lf 1007735) (lf 1007735)) (lf 117660831105048)) (node (node (lf 1053937981793255562) (lf 1008923970718318636) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1843297) (lf 129751499767816) (lf 1843297) (lf 1843297)) (lf 3473693) (lf 981880382318559267))) (node (node (node (lf 2885787659) (lf 1135030264486920288) (lf 2885787659) (lf 2885787659)) (node (lf 581699) (lf 981901275053113428) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 990907372917112852) (lf 15772246187) (lf 15772246187)) (lf 3227987)) (node (node (lf 46730922074117) (lf 1080949679992307736) (lf 46730922074117) (lf 46730922074117)) (node (lf 1071978770998018190) (lf 107764957872164) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724918087124272316500) (lf 990899676335603760) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3539327)) (node (node (lf 1826959) (lf 85769960554524) (lf 1826959) (lf 1826959)) (node (lf 9224371956933029675162) (lf 122608835002438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958079) (lf 129757136912476) (lf 1958079) (lf 1958079)) (lf 85766403784732)) (node (node (lf 1433647) (lf 7822257252446690033710) (lf 1433647) (lf 1433647)) (node (lf 1990885) (lf 93467883945996) (lf 1990885) (lf 1990885)) (lf 3211559) (lf 123156241842230)))) (node (node (node (node (lf 1138823) (lf 113262784528448) (lf 1138823) (lf 1138823)) (node (lf 62125695688721) (lf 1008901982096457774) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852564549) (lf 8117477196528920117260) (lf 7852564549) (lf 7852564549)) (lf 3195187)) (node (node (lf 702640716170477700) (lf 79169132527632) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8486466157489704943750) (lf 105012487667720) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211051) (lf 945863679390810148) (lf 7584211051) (lf 7584211051)) (lf 3514795)) (node (node (lf 3959660571) (lf 117653516058648) (lf 3959660571) (lf 3959660571)) (node (lf 8929188018558074372242) (lf 11409285162) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389615707) (lf 1044942872669356082) (lf 8389615707) (lf 8389615707)) (lf 107212047826960)) (node (node (lf 352291) (lf 116553870131244) (lf 352291) (lf 352291)) (node (lf 6241820701) (lf 1826932) (lf 6241820701) (lf 6241820701)) (lf 3227907) (lf 10939269164))) (node (node (node (lf 4630814725) (lf 1008919577168183374) (lf 4630814725) (lf 4630814725)) (node (lf 11437512784544503578646) (lf 1080966172667019322) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16040911015) (lf 115454224138260) (lf 16040911015) (lf 16040911015)) (lf 3473729)) (node (node (lf 11745222795) (lf 783705508053106704) (lf 11745222795) (lf 11745222795)) (node (lf 1053962173398212802) (lf 860280996711710732) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 93469628776486) (lf 1974385) (lf 1974385)) (lf 3457393)) (node (node (lf 51129237020685) (lf 1135030259721961496) (lf 51129237020685) (lf 51129237020685)) (node (lf 14832804037) (lf 122608700391474) (lf 14832804037) (lf 14832804037)) (node (lf 14020102025499227619436) (lf 13154287684) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 107212048367632)) (node (node (lf 1368201) (lf 8053588012) (lf 1368201) (lf 1368201)) (node (lf 1135030266232520860) (lf 74774575480840) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3277077) (lf 10939727916))) (node (node (node (lf 13355835527) (lf 1135024766928781398) (lf 13355835527) (lf 13355835527)) (node (lf 532543) (lf 119854821228608) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 945863679390810132) (lf 7315742795) (lf 7315742795)) (lf 3391821)) (node (node (lf 1812111379) (lf 8265105194513416765456) (lf 1812111379) (lf 1812111379)) (node (lf 1495245658788495372) (lf 107764957872148) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 7852679219) (lf 11408916522) (lf 7852679219) (lf 7852679219)) (lf 3375485)) (node (node (lf 188431) (lf 7600842270470639566876) (lf 188431) (lf 188431)) (node (lf 1794139) (lf 990899682979577924) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 127556905664586) (lf 909407) (lf 909407)) (lf 13087211544)) (node (node (lf 26941055131661) (lf 119854821228588) (lf 26941055131661) (lf 26941055131661)) (node (lf 12987084341976450695200) (lf 9395404812) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3408159) (lf 1008913530592428078))) (node (node (node (lf 9597722763) (lf 138551552344184) (lf 9597722763) (lf 9597722763)) (node (lf 1630403) (lf 8855446079352376918102) (lf 1630403) (lf 1630403)) (node (lf 8389501035) (lf 127551134302228) (lf 8389501035) (lf 8389501035)) (lf 3359063)) (node (node (lf 1677910035) (lf 102258474057752) (lf 1677910035) (lf 1677910035)) (node (lf 47834460741651) (lf 778276) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121147495) (lf 1044943972181000240) (lf 8121147495) (lf 8121147495)) (lf 107212852977692)) (node (node (lf 2214830097) (lf 8855446047466539712540) (lf 2214830097) (lf 2214830097)) (node (lf 53332555817045) (lf 1062960575552520266) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067569) (lf 15838642284) (lf 8658067569) (lf 8658067569)) (lf 954870333855924252)) (node (node (lf 91276186993368266130636814) (lf 954858784151830574) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1990887) (lf 765688910251900940) (lf 1990887) (lf 1990887)) (lf 3195179) (lf 138551552344118)))) (node (node (node (node (lf 1597579) (lf 119859854393408) (lf 1597579) (lf 1597579)) (node (lf 62126769446929) (lf 116553870213174) (lf 62126769446929) (lf 62126769446929)) (node (lf 15638241477) (lf 120955675049996) (lf 15638241477) (lf 15638241477)) (lf 3359031)) (node (node (lf 85771571798148) (lf 981863889644126224) (lf 85771571798148) (lf 85771571798148)) (node (lf 1630345) (lf 909832137216704520) (lf 1630345) (lf 1630345)) (node (lf 7449960495) (lf 107759924707364) (lf 7449960495) (lf 7449960495)) (lf 3260771)) (node (node (lf 6107389979) (lf 8053587992) (lf 6107389979) (lf 6107389979)) (node (lf 64327672045651) (lf 107764957872176) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255266907) (lf 7453376426261984362564) (lf 8255266907) (lf 8255266907)) (lf 89619861864464)) (node (node (lf 1315075282931302404) (lf 8053506092) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 139103322218715) (lf 120959097798748) (lf 139103322218715) (lf 139103322218715)) (lf 3326211) (lf 116559171977260))) (node (node (node (lf 107761535877253) (lf 113262784872526) (lf 107761535877253) (lf 107761535877253)) (node (lf 67623924949035) (lf 1080977167783411776) (lf 67623924949035) (lf 67623924949035)) (node (lf 66528037642343) (lf 882796790993436692) (lf 66528037642343) (lf 66528037642343)) (lf 3178821)) (node (node (lf 13892968591) (lf 1080943082922754064) (lf 13892968591) (lf 13892968591)) (node (lf 8634058124478159274122) (lf 882810539720867852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242032) (lf 1044926379994775590) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3178869)) (node (node (lf 10478164982626875817996) (lf 837755296490553372) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12618104422856248672326) (lf 1826866) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980599021) (lf 945863681672626244) (lf 16980599021) (lf 16980599021)) (lf 10939105304)) (node (node (lf 1400875) (lf 1080977167783411756) (lf 1400875) (lf 1400875)) (node (lf 794719) (lf 9127198728) (lf 794719) (lf 794719)) (lf 3408153) (lf 107214061092910))) (node (node (node (lf 1188959098322862084) (lf 119859854639194) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1564859) (lf 131949449314368) (lf 1564859) (lf 1564859)) (node (lf 16040960235) (lf 107759924707348) (lf 16040960235) (lf 16040960235)) (lf 3359055)) (node (node (lf 5570453523) (lf 1080943083460100112) (lf 5570453523) (lf 5570453523)) (node (lf 61028197556295) (lf 778260) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 129753781469226) (lf 16577880275) (lf 16577880275)) (lf 3506557)) (node (node (lf 1319063) (lf 783712105122873372) (lf 1319063) (lf 1319063)) (node (lf 104575551798932480008470554) (lf 107764958265412) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105583) (lf 945866980207509578) (lf 2105583) (lf 2105583)) (lf 107212853051420)) (node (node (lf 59926403964941) (lf 1135030259721961516) (lf 59926403964941) (lf 59926403964941)) (node (lf 1153045214564941984) (lf 990868890009763852) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522847) (lf 1135002774548742190))) (node (node (node (lf 11476787339) (lf 954842291477086224) (lf 11476787339) (lf 11476787339)) (node (lf 15369674949) (lf 1135026961187274842) (lf 15369674949) (lf 15369674949)) (node (lf 7584194605) (lf 990885382684229668) (lf 7584194605) (lf 7584194605)) (lf 3359067)) (node (node (lf 5838921751) (lf 119852807585816) (lf 5838921751) (lf 5838921751)) (node (lf 102158438002440724053245970) (lf 12818743332) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 14093533232) (lf 16577880279) (lf 16577880279)) (lf 138549404860483)) (node (node (lf 4362346521) (lf 95661135872044) (lf 4362346521) (lf 4362346521)) (node (lf 6241869909) (lf 14966997074) (lf 6241869909) (lf 6241869909)) (node (lf 8658034785) (lf 1062970466124005468) (lf 8658034785) (lf 8658034785)) (lf 1008913529384468508)) (node (node (lf 131403384971431) (lf 1080959575597252654) (lf 131403384971431) (lf 131403384971431)) (node (lf 1925283) (lf 945832893065068556) (lf 1925283) (lf 1925283)) (lf 3457325) (lf 927848738104918074))))) (node (node (node (node (node (lf 90119) (lf 1008913531397734458) (lf 90119) (lf 90119)) (node (lf 1071961176664227982) (lf 8265096203806836424750) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7315726437) (lf 8117450174931155845132) (lf 7315726437) (lf 7315726437)) (lf 3522863)) (node (node (lf 24740957921293) (lf 702640711002193936) (lf 24740957921293) (lf 24740957921293)) (node (lf 12027736550504854511682) (lf 122606687084582) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1135039063399416036) (lf 393252) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539291)) (node (node (lf 18143619751945) (lf 95661806960664) (lf 18143619751945) (lf 18143619751945)) (node (lf 133605361361107) (lf 12819152934) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070710259515496) (lf 1062964968028782640) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 79167790276624)) (node (node (lf 10805813393) (lf 981880382318559276) (lf 10805813393) (lf 10805813393)) (node (lf 6510321749) (lf 15570108511) (lf 6510321749) (lf 6510321749)) (lf 17249050865) (lf 1134996726765027356))) (node (node (node (lf 2483101701) (lf 10939727936) (lf 2483101701) (lf 2483101701)) (node (lf 63225878470707) (lf 8053588022) (lf 63225878470707) (lf 63225878470707)) (node (lf 7986815079) (lf 945832895347048460) (lf 7986815079) (lf 7986815079)) (lf 3391803)) (node (node (lf 5301723147) (lf 6862972500923845558288) (lf 5301723147) (lf 5301723147)) (node (lf 127556637982856) (lf 990896930509520904) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175194287) (lf 15838576676) (lf 16175194287) (lf 16175194287)) (lf 3309929)) (node (node (lf 14698127515) (lf 1135023662652096536) (lf 14698127515) (lf 14698127515)) (node (lf 64327672045637) (lf 1564720) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315707) (lf 7748542345840383574084) (lf 16846315707) (lf 16846315707)) (lf 963877532305375248)) (node (node (lf 1368103) (lf 102262634922028) (lf 1368103) (lf 1368103)) (node (lf 139103322218709) (lf 630578717038575624) (lf 139103322218709) (lf 139103322218709)) (lf 3293449) (lf 123156241842220))) (node (node (node (lf 4764852231) (lf 1080980471888609364) (lf 4764852231) (lf 4764852231)) (node (lf 16845856939) (lf 1135023662652096576) (lf 16845856939) (lf 16845856939)) (node (lf 1621361844068098148) (lf 107756703318036) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3162439)) (node (node (lf 10035244966473436872716) (lf 981863889644290064) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 6241738765) (lf 9396019212) (lf 6241738765) (lf 6241738765)) (node (lf 140753663541484) (lf 111061815083046) (lf 140753663541484) (lf 140753663541484)) (lf 3408249)) (node (node (lf 14832378013) (lf 981870486713892892) (lf 14832378013) (lf 14832378013)) (node (lf 16577650887) (lf 891820491177246788) (lf 16577650887) (lf 16577650887)) (node (lf 1153060609606910172) (lf 1062957271984472132) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 13086752792)) (node (node (lf 129205167055019) (lf 1080980466318344236) (lf 129205167055019) (lf 129205167055019)) (node (lf 1827035) (lf 111059801817096) (lf 1827035) (lf 1827035)) (lf 3375389) (lf 954858789453594670))) (node (node (node (lf 1122437) (lf 123156242038880) (lf 1122437) (lf 1122437)) (node (lf 11806492703664705503264) (lf 954876378753957966) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16040943787) (lf 14764703764) (lf 16040943787) (lf 16040943787)) (lf 3539279)) (node (node (lf 46730922074131) (lf 963856087935844376) (lf 46730922074131) (lf 46730922074131)) (node (lf 1071978770998051014) (lf 12818743316) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867109) (lf 909834881834975280) (lf 68727597867109) (lf 68727597867109)) (lf 3441023)) (node (node (lf 1564827) (lf 954848888547180572) (lf 1564827) (lf 1564827)) (node (lf 121510733439131) (lf 14966898758) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023663) (lf 129756465823826) (lf 2023663) (lf 2023663)) (lf 878304192388087836)) (node (node (lf 11068262641749675245580) (lf 954858784151748654) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 106994141370981130044981282) (lf 8707610877302113878028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309861) (lf 116561319460918)))) (node (node (node (node (lf 1204357) (lf 1135009371618508858) (lf 1204357) (lf 1204357)) (node (lf 62125695688749) (lf 8855419035764380090414) (lf 62125695688749) (lf 62125695688749)) (node (lf 7852630117) (lf 108861046964236) (lf 7852630117) (lf 7852630117)) (lf 3309873)) (node (node (lf 86321394720907) (lf 783705503087034384) (lf 86321394720907) (lf 86321394720907)) (node (lf 98531217821735768159698950) (lf 105012487553032) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 138554371817700) (lf 107756703334436) (lf 138554371817700) (lf 138554371817700)) (lf 3440993)) (node (node (lf 1261025489527668744) (lf 102258876825624) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 120410953375891) (lf 105014769369130) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056315) (lf 1062977062656868400) (lf 2056315) (lf 2056315)) (lf 783715955024183312)) (node (node (lf 1335331) (lf 1135002771930857516) (lf 1335331) (lf 1335331)) (node (lf 6510321693) (lf 15839518828) (lf 6510321693) (lf 6510321693)) (lf 3162371) (lf 102265520603180))) (node (node (node (lf 4630618117) (lf 954876383787122766) (lf 4630618117) (lf 4630618117)) (node (lf 65424633258023) (lf 1135024762163740726) (lf 65424633258023) (lf 65424633258023)) (node (lf 16040927463) (lf 3221520404) (lf 16040927463) (lf 16040927463)) (lf 3375425)) (node (node (lf 9731956871) (lf 8043564121643404345360) (lf 9731956871) (lf 9731956871)) (node (lf 5302214667) (lf 105012755857420) (lf 5302214667) (lf 5302214667)) (node (lf 16040911023) (lf 1062970465587003428) (lf 16040911023) (lf 16040911023)) (lf 3375473)) (node (node (lf 14698111115) (lf 1080983764853276696) (lf 14698111115) (lf 14698111115)) (node (lf 14832804051) (lf 127556167467056) (lf 14832804051) (lf 14832804051)) (node (lf 2072701) (lf 120959433146436) (lf 2072701) (lf 2072701)) (lf 1008913528579162128)) (node (node (lf 11745419399) (lf 119852807749676) (lf 11745419399) (lf 11745419399)) (node (lf 1135030266232520916) (lf 74769206771720) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3490065) (lf 131952334995500))) (node (node (node (lf 10134560903) (lf 1008923977362178134) (lf 10134560903) (lf 10134560903)) (node (lf 16980074653) (lf 1135024762163740736) (lf 16980074653) (lf 16980074653)) (node (lf 1908965) (lf 7785021460) (lf 1908965) (lf 1908965)) (lf 3342663)) (node (node (lf 87970662170764) (lf 1134986279256588304) (lf 87970662170764) (lf 87970662170764)) (node (lf 7315431437) (lf 122604942688268) (lf 7315431437) (lf 7315431437)) (node (lf 7986913395) (lf 945847188998209574) (lf 7986913395) (lf 7986913395)) (lf 3539321)) (node (node (lf 270351) (lf 1134992876326191132) (lf 270351) (lf 270351)) (node (lf 1843415) (lf 13154115652) (lf 1843415) (lf 1843415)) (node (lf 1007727) (lf 129755660517446) (lf 1007727) (lf 1007727)) (lf 119859854393368)) (node (node (lf 1053944578863022218) (lf 1080981565829988396) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1585337444088922204) (lf 945830696323792904) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3490077) (lf 981880387217866798))) (node (node (node (lf 5033271307) (lf 131954482544752) (lf 5033271307) (lf 5033271307)) (node (lf 614467) (lf 8855446078252865290324) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 115456506216468) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277139)) (node (node (lf 10182981044251920580612) (lf 1134992876326060056) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8781650092016033906830) (lf 122608834625572) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101522781798484) (lf 1044942872669356080) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 107212047671312)) (node (node (lf 8191210140627507527822) (lf 1134992876326354972) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 9224371956933029609626) (lf 13557555274) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 14764900444) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 107212853215260)) (node (node (lf 26941189349415) (lf 8264979110216524578862) (lf 26941189349415) (lf 26941189349415)) (node (lf 1876163) (lf 8117333081340843999244) (lf 1876163) (lf 1876163)) (lf 3260711) (lf 123158389325878)))) (node (node (node (node (lf 1204359) (lf 116561319460928) (lf 1204359) (lf 1204359)) (node (lf 35737416605713) (lf 1080959576134516782) (lf 35737416605713) (lf 35737416605713)) (node (lf 7852564517) (lf 8560199054298754662412) (lf 7852564517) (lf 7852564517)) (lf 3277107)) (node (node (lf 79174300680324) (lf 927820693310373904) (lf 79174300680324) (lf 79174300680324)) (node (lf 1630405) (lf 882810539452432392) (lf 1630405) (lf 1630405)) (node (lf 7584211023) (lf 990899676335603748) (lf 7584211023) (lf 7584211023)) (lf 3539297)) (node (node (lf 6107144219) (lf 119852807749656) (lf 6107144219) (lf 6107144219)) (node (lf 8929206032956583854226) (lf 1062954526829281322) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615675) (lf 1062957271447273522) (lf 8389615675) (lf 8389615675)) (lf 837759150552727568)) (node (node (lf 417827) (lf 117653515976748) (lf 417827) (lf 417827)) (node (lf 68725718556701) (lf 1062964973599031378) (lf 68725718556701) (lf 68725718556701)) (lf 3260675) (lf 4496818220))) (node (node (node (lf 9463472261) (lf 1008919579315667022) (lf 9463472261) (lf 9463472261)) (node (lf 11437512784544503480342) (lf 102262634971194) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577781927) (lf 120952453365780) (lf 16577781927) (lf 16577781927)) (lf 3506497)) (node (node (lf 13892706443) (lf 9297942718657935556624) (lf 13892706443) (lf 13892706443)) (node (lf 981897982089117834) (lf 765688908842614796) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856913457) (lf 882796790993518630) (lf 62129856913457) (lf 62129856913457)) (lf 3482023)) (node (node (lf 10477894764999764770828) (lf 131949449314328) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 120960574963908) (lf 108864469516338) (lf 120960574963908) (lf 120960574963908)) (node (lf 14020102025499227619420) (lf 8117513256112264724548) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 1134996725959720976)) (node (node (lf 1908903) (lf 138546787123244) (lf 1908903) (lf 1908903)) (node (lf 1135028616763703452) (lf 74770012209160) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3293461) (lf 13087211564))) (node (node (node (lf 11208417415) (lf 1008926174237950042) (lf 11208417415) (lf 11208417415)) (node (lf 516155) (lf 1080987063388209216) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 990899676335603732) (lf 7315742763) (lf 7315742763)) (lf 3440973)) (node (node (lf 3422724115) (lf 8855401004873196158992) (lf 3422724115) (lf 3422724115)) (node (lf 1495254456089526284) (lf 108864469516308) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7986896979) (lf 107763548586026) (lf 7986896979) (lf 7986896979)) (lf 3391869)) (node (node (lf 516119) (lf 8043564128240474112028) (lf 516119) (lf 516119)) (node (lf 51133398278219) (lf 1044942878508122180) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 129755928952906) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 138549404860440)) (node (node (lf 59926672416811) (lf 1135026961187029036) (lf 59926672416811) (lf 59926672416811)) (node (lf 1585337444088922144) (lf 765688905285795852) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3440927) (lf 1080959579020197934))) (node (node (node (lf 10403029131) (lf 79167790186512) (lf 10403029131) (lf 10403029131)) (node (lf 1663171) (lf 8855446081551400173658) (lf 1663171) (lf 1663171)) (node (lf 7584194661) (lf 91262686642212) (lf 7584194661) (lf 7584194661)) (lf 3424599)) (node (node (lf 3691192343) (lf 4295327768) (lf 3691192343) (lf 3691192343)) (node (lf 63228026216531) (lf 1826852) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 13556596784) (lf 8121147479) (lf 8121147479)) (lf 13086670883)) (node (node (lf 4362346525) (lf 1008892086491807772) (lf 4362346525) (lf 4362346525)) (node (lf 6510321755) (lf 111063493148746) (lf 6510321755) (lf 6510321755)) (node (lf 8658067553) (lf 8707854110164899299410) (lf 8658067553) (lf 8658067553)) (lf 963877533110681628)) (node (node (lf 91277957943850287122169870) (lf 963865983540789294) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1892547) (lf 882782497342357516) (lf 1892547) (lf 1892547)) (lf 3375405) (lf 102265520652346)))) (node (node (node (node (lf 7158066364012550996100) (lf 123156241842240) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11215908654132681342992) (lf 117653516058678) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15906676933) (lf 127552744914956) (lf 15906676933) (lf 15906676933)) (lf 3424567)) (node (node (lf 1171471) (lf 1008885487811002384) (lf 1171471) (lf 1171471)) (node (lf 15637995657) (lf 12818907144) (lf 15637995657) (lf 15637995657)) (node (lf 7449731119) (lf 990902974870536228) (lf 7449731119) (lf 7449731119)) (lf 3309923)) (node (node (lf 85232590957988797898440714) (lf 138546787123224) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 51132995624981) (lf 122608700391472) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 108864805060676) (lf 8255135803) (lf 8255135803)) (lf 79169334018064)) (node (node (lf 1315106069726666786) (lf 138546787041324) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 123709890977949) (lf 127556167565416) (lf 123709890977949) (lf 123709890977949)) (lf 3482023) (lf 116561319460908))) (node (node (node (lf 1105927) (lf 1135020366734786638) (lf 1105927) (lf 1105927)) (node (lf 67623924949019) (lf 981901273039798336) (lf 67623924949019) (lf 67623924949019)) (node (lf 66528037642341) (lf 945847186716147732) (lf 66528037642341) (lf 66528037642341)) (lf 3195205)) (node (node (lf 1187857) (lf 837748699823554576) (lf 1187857) (lf 1187857)) (node (lf 6241738821) (lf 1004410478438940684) (lf 6241738821) (lf 6241738821)) (node (lf 13577380161132323209264) (lf 107763280150566) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3277173)) (node (node (lf 10478164980977407000588) (lf 85766202294300) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12618104422856248672278) (lf 115461539381298) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599005) (lf 8707854102468317904964) (lf 16980599005) (lf 16980599005)) (lf 13086588952)) (node (node (lf 32438747504683) (lf 113257751363628) (lf 32438747504683) (lf 32438747504683)) (node (lf 778331) (lf 882780298319118344) (lf 778331) (lf 778331)) (lf 3424537) (lf 878304193596047406))) (node (node (node (lf 1188963496369373188) (lf 1135026963804553306) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1564847) (lf 1135039055815114816) (lf 1564847) (lf 1564847)) (node (lf 16846266603) (lf 13288128532) (lf 16846266603) (lf 16846266603)) (lf 3408207)) (node (node (lf 14161207443) (lf 9298239956233342550032) (lf 14161207443) (lf 14161207443)) (node (lf 43435743043599) (lf 1826836) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 11409457194) (lf 16846315731) (lf 16846315731)) (lf 3539325)) (node (node (lf 1319055) (lf 85766202376220) (lf 1319055) (lf 1319055)) (node (lf 104576584825608357357961242) (lf 122608700784708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 8707854105766852788298) (lf 2105535) (lf 2105535)) (lf 783715955829489692)) (node (node (lf 26941055082509) (lf 131949449314348) (lf 26941055082509) (lf 26941055082509)) (node (lf 843877) (lf 1044912086343516172) (lf 843877) (lf 843877)) (lf 3178789) (lf 1135014320159031342))) (node (node (node (lf 13624270987) (lf 1008885487810838544) (lf 13624270987) (lf 13624270987)) (node (lf 1026937276495052932) (lf 1080987063925211232) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8389500973) (lf 1062942977795899428) (lf 8389500973) (lf 8389500973)) (lf 3391835)) (node (node (lf 14429642899) (lf 123151745122328) (lf 14429642899) (lf 14429642899)) (node (lf 102158438020455122562727954) (lf 122606686961702) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 14764703792) (lf 16577781975) (lf 16577781975)) (lf 89619861536784)) (node (node (lf 6509830169) (lf 837765192095219756) (lf 6509830169) (lf 6509830169)) (node (lf 51133398294557) (lf 14765514844) (lf 51133398294557) (lf 51133398294557)) (lf 8658034753) (lf 1080953531236483100)) (node (node (lf 131403384938639) (lf 95665565204526) (lf 131403384938639) (lf 131403384938639)) (node (lf 1990851) (lf 990868890009862156) (lf 1990851) (lf 1990851)) (lf 3506477) (lf 954870335869190202))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080966176089964602) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959233624260750) (lf 8855392014166615818286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852597349) (lf 8560172032700990390284) (lf 7852597349) (lf 7852597349)) (lf 3178801)) (node (node (lf 1946296333) (lf 7822122127965194256400) (lf 1946296333) (lf 1946296333)) (node (lf 12027664488512300269574) (lf 122608834625599) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1135039063399416036) (lf 127550328537124) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3318163)) (node (node (lf 1261025489527685140) (lf 1080959575597105176) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 120410819158163) (lf 1004418176765280294) (lf 120410819158163) (lf 120410819158163)) (node (lf 1693423836756623476) (lf 115456506216496) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 89619861700624)) (node (node (lf 15100813469) (lf 1008901980485435436) (lf 15100813469) (lf 15100813469)) (node (lf 68725987057749) (lf 15571083368) (lf 68725987057749) (lf 68725987057749)) (lf 17249050849) (lf 1135014318951071772))) (node (node (node (lf 4630585349) (lf 13087211584) (lf 4630585349) (lf 4630585349)) (node (lf 11289920813158002606098) (lf 138546787123254) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7047274567) (lf 8707854071681992327180) (lf 7047274567) (lf 7047274567)) (lf 3506491)) (node (node (lf 3154239495) (lf 783705504295010320) (lf 3154239495) (lf 3154239495)) (node (lf 1663051) (lf 1044940126038065160) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 950308) (lf 16040943823) (lf 16040943823)) (lf 3342697)) (node (node (lf 12550627475) (lf 1008923970718318616) (lf 12550627475) (lf 12550627475)) (node (lf 51132995510293) (lf 778288) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250203) (lf 8117477227315245695044) (lf 16846250203) (lf 16846250203)) (lf 981874338628845584)) (node (node (lf 56628540203047) (lf 113254932676652) (lf 56628540203047) (lf 56628540203047)) (node (lf 123709890928797) (lf 76974940848136) (lf 123709890928797) (lf 123709890928797)) (lf 3326217) (lf 123151745310764))) (node (node (node (lf 2617434119) (lf 116561319755860) (lf 2617434119) (lf 2617434119)) (node (lf 1126004372998013082) (lf 1008923970718318656) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1908967) (lf 393236) (lf 1908967) (lf 1908967)) (lf 3211591)) (node (node (lf 10035244966473436872712) (lf 1008885487811166224) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 7315480589) (lf 14966423564) (lf 7315480589) (lf 7315480589)) (node (lf 140753663541480) (lf 120957419880486) (lf 140753663541480) (lf 140753663541480)) (lf 3424633)) (node (node (lf 14832345229) (lf 1008892084880769052) (lf 14832345229) (lf 14832345229)) (node (lf 14430036119) (lf 1004411581708681284) (lf 14430036119) (lf 14430036119)) (node (lf 1056891) (lf 111063962566726) (lf 1056891) (lf 1056891)) (lf 113262784528408)) (node (node (lf 837765199679471754) (lf 116556286296108) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1827031) (lf 120955406614536) (lf 1827031) (lf 1827031)) (lf 3391773) (lf 954870335063883822))) (node (node (node (lf 1187977) (lf 123158389522528) (lf 1187977) (lf 1187977)) (node (lf 1597507) (lf 8265105231896812109908) (lf 1597507) (lf 1597507)) (node (lf 16846250187) (lf 15838576660) (lf 16846250187) (lf 16846250187)) (lf 3162451)) (node (node (lf 15944596496389) (lf 981870486713761816) (lf 15944596496389) (lf 15944596496389)) (node (lf 999912930287337614) (lf 122606686879780) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867093) (lf 13153894448) (lf 68727597867093) (lf 68727597867093)) (lf 3473791)) (node (node (lf 1237135) (lf 1008892084880932892) (lf 1237135) (lf 1237135)) (node (lf 9224371956933029675210) (lf 1004418178912763974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023615) (lf 14093811794) (lf 2023615) (lf 2023615)) (lf 85766202220572)) (node (node (lf 11068532859376786292748) (lf 1080959575597170734) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1892581) (lf 765688905688498188) (lf 1892581) (lf 1892581)) (lf 3326245) (lf 117660831105078)))) (node (node (node (node (lf 1335429) (lf 1135014320964337722) (lf 1335429) (lf 1335429)) (node (lf 35737416622097) (lf 981880384332185646) (lf 35737416622097) (lf 35737416622097)) (node (lf 7315693637) (lf 8707754992490189996044) (lf 7315693637) (lf 7315693637)) (lf 3326257)) (node (node (lf 86321394720901) (lf 79168461438992) (lf 86321394720901) (lf 86321394720901)) (node (lf 14430101703) (lf 1004393985495842824) (lf 14430101703) (lf 14430101703)) (node (lf 138554573168868) (lf 909834881834975268) (lf 138554573168868) (lf 138554573168868)) (lf 3473761)) (node (node (lf 1269787) (lf 113254932676632) (lf 1269787) (lf 1269787)) (node (lf 8929206034056162730178) (lf 882810541734133802) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389615731) (lf 13153894450) (lf 8389615731) (lf 8389615731)) (lf 878297594512916496)) (node (node (lf 303139) (lf 4295409708) (lf 303139) (lf 303139)) (node (lf 68725987057693) (lf 1564788) (lf 68725987057693) (lf 68725987057693)) (lf 3187075) (lf 107214866432044))) (node (node (node (lf 2483200005) (lf 963883583041880142) (lf 2483200005) (lf 2483200005)) (node (lf 65424633159703) (lf 1080987063388209206) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577798375) (lf 107756703219732) (lf 16577798375) (lf 16577798375)) (lf 3408193)) (node (node (lf 11745239183) (lf 8264925050528321617936) (lf 11745239183) (lf 11745239183)) (node (lf 7181393995) (lf 122604941901836) (lf 7181393995) (lf 7181393995)) (node (lf 16040714415) (lf 1062977062656868388) (lf 16040714415) (lf 16040714415)) (lf 3408241)) (node (node (lf 14698373275) (lf 1135026961187029016) (lf 14698373275) (lf 14698373275)) (node (lf 14295916741) (lf 12818743344) (lf 14295916741) (lf 14295916741)) (node (lf 68727329366109) (lf 127556503011396) (lf 68727329366109) (lf 68727329366109)) (lf 1080953530431176720)) (node (node (lf 15503581351) (lf 123151745286188) (lf 15503581351) (lf 15503581351)) (node (lf 1008927827197329564) (lf 882780298318872584) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3522833) (lf 131948912074796))) (node (node (node (lf 11208302727) (lf 1080981571400237142) (lf 11208302727) (lf 11208302727)) (node (lf 2072733) (lf 1008926169741606976) (lf 2072733) (lf 2072733)) (node (lf 1974505) (lf 107756703334420) (lf 1974505) (lf 1974505)) (lf 3244363)) (node (node (lf 87970662170760) (lf 8265096187314162008080) (lf 87970662170760) (lf 87970662170760)) (node (lf 7315628045) (lf 105014769303572) (lf 7315628045) (lf 7315628045)) (node (lf 8255348851) (lf 11408900138) (lf 8255348851) (lf 8255348851)) (lf 3187075)) (node (node (lf 221207) (lf 6862972507520915324956) (lf 221207) (lf 221207)) (node (lf 1843413) (lf 14966882372) (lf 1843413) (lf 1843413)) (node (lf 974959) (lf 115462277578826) (lf 974959) (lf 974959)) (lf 123158389325848)) (node (node (lf 8633913991695749628042) (lf 1008926169741606956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1585320401457348640) (lf 76968230027276) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522845) (lf 981891932828155950))) (node (node (node (lf 5033385995) (lf 1135039058432458864) (lf 5033385995) (lf 5033385995)) (node (lf 680003) (lf 1080980466855444564) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 1044956066809085972) (lf 1941613) (lf 1941613)) (lf 3293523)) (node (node (lf 10182981046450943836164) (lf 95660598984728) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1728595) (lf 111063492804644) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 107759924707376) (lf 2023543) (lf 2023543)) (lf 89619861889040)) (node (node (lf 1318945) (lf 8265123215508996046876) (lf 1318945) (lf 1318945)) (node (lf 9224371956382669815962) (lf 13556768842) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 129757942218856) (lf 2105473) (lf 2105473)) (lf 927831143905607708)) (node (node (lf 26941189316623) (lf 837765196256067630) (lf 26941189316623) (lf 26941189316623)) (node (lf 1876131) (lf 8560054939110678544396) (lf 1876131) (lf 1876131)) (lf 3309863) (lf 131954482479158)))) (node (node (node (node (lf 1204363) (lf 117660831105088) (lf 1204363) (lf 1204363)) (node (lf 62126769446957) (lf 9298239972726016966702) (lf 62126769446957) (lf 62126769446957)) (node (lf 6778560549) (lf 8707773006888699510796) (lf 6778560549) (lf 6778560549)) (lf 3309875)) (node (node (lf 85771571798154) (lf 954842291477250064) (lf 85771571798154) (lf 85771571798154)) (node (lf 13356277897) (lf 891817738707189768) (lf 13356277897) (lf 13356277897)) (node (lf 7584210991) (lf 1044942872669356068) (lf 7584210991) (lf 7584210991)) (lf 3162467)) (node (node (lf 3959644179) (lf 123151745286168) (lf 3959644179) (lf 3959644179)) (node (lf 1744981) (lf 105014769909802) (lf 1744981) (lf 1744981)) (node (lf 8255332443) (lf 107759924707378) (lf 8255332443) (lf 8255332443)) (lf 878304191582781456)) (node (node (lf 1368227) (lf 123151745204268) (lf 1368227) (lf 1368227)) (node (lf 8389369885) (lf 115461539659858) (lf 8389369885) (lf 8389369885)) (lf 3285391) (lf 13086752812))) (node (node (node (lf 13221568645) (lf 1080977171206242382) (lf 13221568645) (lf 13221568645)) (node (lf 1531963) (lf 954876376337989696) (lf 1531963) (lf 1531963)) (node (lf 15503777959) (lf 129749620129812) (lf 15503777959) (lf 15503777959)) (lf 3522881)) (node (node (lf 11745222791) (lf 79169132609552) (lf 11745222791) (lf 11745222791)) (node (lf 1053955576127045770) (lf 105012756086796) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722695729) (lf 891803990382477350) (lf 62129722695729) (lf 62129722695729)) (lf 3506545)) (node (node (lf 85837127537679366701088780) (lf 783712100156801052) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1761367) (lf 122608834625586) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227553884) (lf 8560235113882099269700) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 1135014318145765392)) (node (node (lf 1908873) (lf 954876376337989676) (lf 1908873) (lf 1908873)) (node (lf 1135030266232471708) (lf 9127100424) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3326229) (lf 138549404860460))) (node (node (node (lf 13356032135) (lf 1008926176385433690) (lf 13356032135) (lf 13356032135)) (node (lf 516151) (lf 123153356161088) (lf 516151) (lf 516151)) (node (lf 8255266891) (lf 1044942872669356052) (lf 8255266891) (lf 8255266891)) (lf 3457357)) (node (node (lf 5570207763) (lf 8855446040869469945872) (lf 5570207763) (lf 5570207763)) (node (lf 1495254456089477132) (lf 111063492804628) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 8255332403) (lf 8560172049193664806954) (lf 8255332403) (lf 8255332403)) (lf 3416479)) (node (node (lf 86441664369572614215221262) (lf 8264925057125391384604) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51133398212635) (lf 1062957277017636932) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105595) (lf 13556940874) (lf 2105595) (lf 2105595)) (lf 138551552344088)) (node (node (lf 24741897609229) (lf 1080987063388209196) (lf 24741897609229) (lf 24741897609229)) (node (lf 17248821469) (lf 76969035464716) (lf 17248821469) (lf 17248821469)) (lf 3473695) (lf 1080971124630487086))) (node (node (node (lf 11476770955) (lf 783705503086870544) (lf 11476770955) (lf 11476770955)) (node (lf 1728707) (lf 9298167939321234718810) (lf 1728707) (lf 1728707)) (node (lf 8389533805) (lf 93461709930532) (lf 8389533805) (lf 8389533805)) (lf 3473751)) (node (node (lf 5838675991) (lf 113254932512792) (lf 5838675991) (lf 5838675991)) (node (lf 50033618214931) (lf 127556167467044) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 990902974870536240) (lf 8121147447) (lf 8121147447)) (lf 117660831105059)) (node (node (lf 6509830173) (lf 9298167905236374257692) (lf 6509830173) (lf 6509830173)) (node (lf 68725987057755) (lf 14094426194) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067521) (lf 990907374527807570) (lf 8658067521) (lf 8658067521)) (lf 981891931620196380)) (node (node (lf 91277957943850287122137102) (lf 981880382318706734) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1990891) (lf 909804095509233676) (lf 1990891) (lf 1990891)) (lf 3391789) (lf 107214866481210)))) (node (node (node (node (lf 1089541) (lf 123158389325888) (lf 1089541) (lf 1089541)) (node (lf 11216124835161333678124) (lf 119852807749686) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 129757943210180) (lf 129751768203276) (lf 129757943210180) (lf 129757943210180)) (lf 3506487)) (node (node (lf 3154255887) (lf 1080943082922672144) (lf 3154255887) (lf 3154255887)) (node (lf 1908933) (lf 9127583752) (lf 1908933) (lf 1908933)) (node (lf 16175194347) (lf 1062960569982205988) (lf 16175194347) (lf 16175194347)) (lf 3342691)) (node (node (lf 10537361555) (lf 954876376337989656) (lf 10537361555) (lf 10537361555)) (node (lf 64327135158341) (lf 122608834625584) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599003) (lf 7748524331441874059332) (lf 16980599003) (lf 16980599003)) (lf 107212047908880)) (node (node (lf 10773348923200854310916) (lf 102258876825644) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 139103053766869) (lf 129755190820972) (lf 139103053766869) (lf 139103053766869)) (lf 3383707) (lf 119857706909740))) (node (node (node (lf 1006706695) (lf 1135020368882270286) (lf 1006706695) (lf 1006706695)) (node (lf 11585104751532957909018) (lf 1008922871206674496) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1621357445551800420) (lf 91267250044948) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3260741)) (node (node (lf 26939175837705) (lf 927820693310537744) (lf 26939175837705) (lf 26939175837705)) (node (lf 7315480645) (lf 891817738975625228) (lf 7315480645) (lf 7315480645)) (node (lf 132507192107241) (lf 7748515307749944885286) (lf 132507192107241) (lf 132507192107241)) (lf 3309941)) (node (node (lf 10478164982626875768844) (lf 927827290380140572) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12618104422856248573974) (lf 127556167467058) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249050861) (lf 990899677946413124) (lf 17249050861) (lf 17249050861)) (lf 107214061027352)) (node (node (lf 90067113590792198824411146) (lf 963886874261880876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 778327) (lf 107761266884616) (lf 778327) (lf 778327)) (lf 3473689) (lf 95668450885678))) (node (node (node (lf 1188963496839159814) (lf 1135026965952036954) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1441187619047604256) (lf 138546787582016) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15906726091) (lf 13556596756) (lf 15906726091) (lf 15906726091)) (lf 3440975)) (node (node (lf 14161240211) (lf 85764859985944) (lf 14161240211) (lf 14161240211)) (node (lf 12322920488879339946054) (lf 115461539381268) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 137455464243410) (lf 107756703334448) (lf 137455464243410) (lf 137455464243410)) (lf 3359103)) (node (node (lf 1564833) (lf 963856087936057372) (lf 1564833) (lf 1564833)) (node (lf 104576584825608357357895706) (lf 909835989198389318) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 1062960570519355466) (lf 2056439) (lf 2056439)) (lf 878297595318222876)) (node (node (lf 59926672416805) (lf 1135039055815114796) (lf 59926672416805) (lf 59926672416805)) (node (lf 876645) (lf 1062926485121433612) (lf 876645) (lf 876645)) (lf 3195173) (lf 10939269174))) (node (node (node (lf 11476885643) (lf 1080943082922508304) (lf 11476885643) (lf 11476885643)) (node (lf 1630279) (lf 9298240000213807661152) (lf 1630279) (lf 1630279)) (node (lf 110016824881924623630630956) (lf 3355836452) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3440987)) (node (node (lf 14429642887) (lf 131948911886360) (lf 14429642887) (lf 14429642887)) (node (lf 120410953392339) (lf 122606686978086) (lf 120410953392339) (lf 120410953392339)) (node (lf 135805928259798) (lf 15570108464) (lf 135805928259798) (lf 135805928259798)) (lf 107212047581200)) (node (node (lf 4362346513) (lf 95661806960684) (lf 4362346513) (lf 4362346513)) (node (lf 8389369947) (lf 14764728412) (lf 8389369947) (lf 8389369947)) (lf 8657969249) (lf 1080971123422527516)) (node (node (lf 855780147877691534) (lf 1135002771931004974) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1990819) (lf 1044912086343614476) (lf 1990819) (lf 1990819)) (lf 3359023) (lf 981886984287633466))))) (node (node (node (node (node (lf 1106053) (lf 1080971125435793466) (lf 1106053) (lf 1106053)) (node (lf 35737416622125) (lf 954858786567913518) (lf 35737416622125) (lf 35737416622125)) (node (lf 7047258181) (lf 8707745985290935238668) (lf 7047258181) (lf 7047258181)) (lf 3211569)) (node (node (lf 3020038157) (lf 8264843985735028801552) (lf 3020038157) (lf 3020038157)) (node (lf 12027736546106338197510) (lf 1826879) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131957302051044) (lf 129749620228132) (lf 131957302051044) (lf 131957302051044)) (lf 3375457)) (node (node (lf 1261021641035644936) (lf 4295409688) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 133604958691475) (lf 122606687518758) (lf 133604958691475) (lf 133604958691475)) (node (lf 1693423836756623464) (lf 1062970465587003440) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 79169333854224)) (node (node (lf 15100813457) (lf 1080959575597105196) (lf 15100813457) (lf 15100813457)) (node (lf 53332555767837) (lf 15839256684) (lf 53332555767837) (lf 53332555767837)) (lf 17248952545) (lf 95668450738220))) (node (node (node (lf 1409392645) (lf 138549404860480) (lf 1409392645) (lf 1409392645)) (node (lf 11289920815357025861650) (lf 1008922871206674486) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7047274535) (lf 8707908114877520871436) (lf 7047274535) (lf 7047274535)) (lf 3522875)) (node (node (lf 5301723143) (lf 7600842263873569800208) (lf 5301723143) (lf 5301723143)) (node (lf 6107553867) (lf 1062954524547579912) (lf 6107553867) (lf 6107553867)) (node (lf 16040943791) (lf 990907372917112868) (lf 16040943791) (lf 16040943791)) (lf 3244397)) (node (node (lf 14698111123) (lf 1135024762163740696) (lf 14698111123) (lf 14698111123)) (node (lf 64327672045589) (lf 115461539381296) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250171) (lf 8560199085085080240196) (lf 16846250171) (lf 16846250171)) (lf 981891930814890000)) (node (node (lf 10847144907794593103878) (lf 116553870213164) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 139103322218653) (lf 8559919828922833928200) (lf 139103322218653) (lf 139103322218653)) (lf 3375377) (lf 123158389325868))) (node (node (node (lf 4765048839) (lf 1135023667417153620) (lf 4765048839) (lf 4765048839)) (node (lf 1532061) (lf 1080981565829988416) (lf 1532061) (lf 1532061)) (node (lf 16175145189) (lf 115454224236564) (lf 16175145189) (lf 16175145189)) (lf 3260743)) (node (node (lf 720655664502898824) (lf 1080943082922835984) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7315628101) (lf 1044940126306500620) (lf 7315628101) (lf 7315628101)) (node (lf 140753663525096) (lf 127554489745446) (lf 140753663525096) (lf 140753663525096)) (lf 3449251)) (node (node (lf 270363) (lf 1080949679992438812) (lf 270363) (lf 270363)) (node (lf 9076798001593970114710) (lf 909834889686761540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 120959567364166) (lf 1056879) (lf 1056879)) (lf 117658683621400)) (node (node (lf 1053944579064422562) (lf 1135023662652096556) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1827023) (lf 127552476479496) (lf 1827023) (lf 1827023)) (lf 3440925) (lf 963877534318641198))) (node (node (node (lf 1138699) (lf 1135030262339436640) (lf 1138699) (lf 1138699)) (node (lf 565315) (lf 8265123246295321624660) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 950292) (lf 16846250155) (lf 16846250155)) (lf 3195219)) (node (node (lf 46731190542357) (lf 1008892084880637976) (lf 46731190542357) (lf 46731190542357)) (node (lf 1071978770998050958) (lf 12818202660) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306045013) (lf 945863679390810160) (lf 66528306045013) (lf 66528306045013)) (lf 3506559)) (node (node (lf 1564815) (lf 1080949679992602652) (lf 1564815) (lf 1564815)) (node (lf 8191345281055680184474) (lf 108864469893190) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 127558113624156) (lf 1958111) (lf 1958111)) (lf 89620667170844)) (node (node (lf 11068532857727317475340) (lf 837765192497971246) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1925349) (lf 765688905822715916) (lf 1925349) (lf 1925349)) (lf 3162407) (lf 119859854393398)))) (node (node (node (node (lf 1597573) (lf 113260637044800) (lf 1597573) (lf 1597573)) (node (lf 62126769446959) (lf 8855446057362144362542) (lf 62126769446959) (lf 62126769446959)) (node (lf 7315693605) (lf 111060070252556) (lf 7315693605) (lf 7315693605)) (lf 3162419)) (node (node (lf 702640716170477700) (lf 837748699420786704) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 13893165191) (lf 860280996443275272) (lf 13893165191) (lf 13893165191)) (node (lf 1957999) (lf 13153894436) (lf 1957999) (lf 1957999)) (lf 3490145)) (node (node (lf 1946378259) (lf 116553870213144) (lf 1946378259) (lf 1946378259)) (node (lf 8043744303020015894674) (lf 909832139498405930) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615723) (lf 945863679390810162) (lf 8389615723) (lf 8389615723)) (lf 89619861782544)) (node (node (lf 319523) (lf 113254932594732) (lf 319523) (lf 319523)) (node (lf 8389369941) (lf 950367) (lf 8389369941) (lf 8389369941)) (lf 3219847) (lf 4295327779))) (node (node (node (lf 4630683653) (lf 981897981551394894) (lf 4630683653) (lf 4630683653)) (node (lf 11437260579116744491030) (lf 131949449314358) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16040911047) (lf 294932) (lf 16040911047) (lf 16040911047)) (lf 3440961)) (node (node (lf 13892722831) (lf 8855220860888101011472) (lf 13892722831) (lf 13892722831)) (node (lf 99740291233317385788735498) (lf 105012755988492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 127551134302244) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3441009)) (node (node (lf 1286173) (lf 1080987063388209176) (lf 1286173) (lf 1286173)) (node (lf 121510330785989) (lf 107764957872178) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792889672658419804) (lf 129755526299716) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 1080971122617221136)) (node (node (lf 1035923583015338118) (lf 131948912050220) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9298167940976811344028) (lf 945830694041583624) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3178773) (lf 131954482479148))) (node (node (node (lf 11208351879) (lf 117660831383638) (lf 11208351879) (lf 11208351879)) (node (lf 16912957596) (lf 1080983764853276736) (lf 16912957596) (lf 16912957596)) (node (lf 1925227) (lf 13153894420) (lf 1925227) (lf 1925227)) (lf 3375437)) (node (node (lf 87970662154376) (lf 8855391997673941401616) (lf 87970662154376) (lf 87970662154376)) (node (lf 1495254456089526340) (lf 12818202644) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 7852679251) (lf 1062942977795948586) (lf 7852679251) (lf 7852679251)) (lf 3219847)) (node (node (lf 221199) (lf 783712101364776988) (lf 221199) (lf 221199)) (node (lf 15034138836) (lf 1004418178778546244) (lf 15034138836) (lf 15034138836)) (node (lf 974911) (lf 120959835799626) (lf 974911) (lf 974911)) (lf 131954482479128)) (node (node (lf 26941055131685) (lf 1080983764853276716) (lf 26941055131685) (lf 26941055131685)) (node (lf 12987084341976450695200) (lf 765688905285664780) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3359007) (lf 1008901984982138926))) (node (node (node (lf 5033517067) (lf 1135039060579942512) (lf 5033517067) (lf 5033517067)) (node (lf 1614019) (lf 1135023662652391508) (lf 1614019) (lf 1614019)) (node (lf 7584194667) (lf 120954064437268) (lf 7584194667) (lf 7584194667)) (lf 3342675)) (node (node (lf 1237015) (lf 3624239128) (lf 1237015) (lf 1237015)) (node (lf 50033618231379) (lf 1564708) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147507) (lf 13288128560) (lf 8121147507) (lf 8121147507)) (lf 13086515224)) (node (node (lf 2214830105) (lf 9298140883638609985564) (lf 2214830105) (lf 2214830105)) (node (lf 1810525) (lf 14966931530) (lf 1810525) (lf 1810525)) (node (lf 8658067577) (lf 15570206824) (lf 8658067577) (lf 8658067577)) (lf 927848736091652124)) (node (node (lf 61026049777679) (lf 927837185984954414) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925351) (lf 8707628891700623392780) (lf 1925351) (lf 1925351)) (lf 3162411) (lf 138549404860470)))) (node (node (node (node (lf 1335435) (lf 119857706909760) (lf 1335435) (lf 1335435)) (node (lf 62125695672337) (lf 113254932676662) (lf 62125695672337) (lf 62125695672337)) (node (lf 15906709733) (lf 115458116829196) (lf 15906709733) (lf 15906709733)) (lf 3326259)) (node (node (lf 85771370446980) (lf 963849490866208784) (lf 85771370446980) (lf 85771370446980)) (node (lf 1908935) (lf 1004411577682149384) (lf 1908935) (lf 1908935)) (node (lf 7449960527) (lf 1062957271447273508) (lf 7449960527) (lf 7449960527)) (lf 3195235)) (node (node (lf 3959644171) (lf 131948912050200) (lf 3959644171) (lf 3959644171)) (node (lf 51132995625029) (lf 12818202672) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332411) (lf 15838576690) (lf 8255332411) (lf 8255332411)) (lf 79169132453904)) (node (node (lf 1400995) (lf 131948911968300) (lf 1400995) (lf 1400995)) (node (lf 123709890978005) (lf 1062970471157170268) (lf 123709890978005) (lf 123709890978005)) (lf 3293443) (lf 113260637044780))) (node (node (node (lf 13221601413) (lf 1080977173353726030) (lf 13221601413) (lf 13221601413)) (node (lf 32439015923739) (lf 1008919572671742016) (lf 32439015923739) (lf 32439015923739)) (node (lf 1908841) (lf 7784923156) (lf 1908841) (lf 1908841)) (lf 3547567)) (node (node (lf 13892706439) (lf 1008885487811084304) (lf 13892706439) (lf 13892706439)) (node (lf 1053962173196812426) (lf 105012756103180) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242088) (lf 11140464678) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539313)) (node (node (lf 10478164982626875818004) (lf 85765531205660) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 47834326425623) (lf 111063492804658) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020102025498824900700) (lf 8707809066472044118084) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 107212852920344)) (node (node (lf 15570616456) (lf 1008919572671741996) (lf 15570616456) (lf 15570616456)) (node (lf 1826911) (lf 882780298319101960) (lf 1826911) (lf 1826911)) (lf 3375385) (lf 138551552344108))) (node (node (node (lf 1122313) (lf 1080983770423492698) (lf 1122313) (lf 1122313)) (node (lf 516143) (lf 1135030259721961536) (lf 516143) (lf 516143)) (node (lf 7181262891) (lf 1062957271447273492) (lf 7181262891) (lf 7181262891)) (lf 3490125)) (node (node (lf 3422773267) (lf 1008885489422041104) (lf 3422773267) (lf 3422773267)) (node (lf 1695823) (lf 1564692) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 127554758180906) (lf 7718199347) (lf 7718199347)) (lf 3441021)) (node (node (lf 1319067) (lf 8855220867485170778140) (lf 1319067) (lf 1319067)) (node (lf 67626072629275) (lf 1062972120760156228) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105591) (lf 8117513259410799607882) (lf 2105591) (lf 2105591)) (lf 89620667007004)) (node (node (lf 59926403964965) (lf 123153356161068) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101304993) (lf 9395535884) (lf 15101304993) (lf 15101304993)) (lf 3490079) (lf 107214061633582))) (node (node (node (lf 13624254603) (lf 79169132363792) (lf 13624254603) (lf 13624254603)) (node (lf 11953940565910645915652) (lf 1080983765390327898) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930605) (lf 11408850980) (lf 68727060930605) (lf 68727060930605)) (lf 3490135)) (node (node (lf 5838659603) (lf 116553870049304) (lf 5838659603) (lf 5838659603)) (node (lf 102158438020456222141603906) (lf 129755190755364) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986667575) (lf 1062960569982206000) (lf 7986667575) (lf 7986667575)) (lf 138551552344099)) (node (node (lf 2214797329) (lf 1080949680529866780) (lf 2214797329) (lf 2214797329)) (node (lf 53332555816989) (lf 14093639762) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034801) (lf 1044950570056351826) (lf 8658034801) (lf 8658034801)) (lf 1008895937198424092)) (node (node (lf 96218744414351) (lf 1008901980485582894) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925315) (lf 9395634188) (lf 1925315) (lf 1925315)) (lf 3440941) (lf 927843788759089210)))) (node (node (node (node (lf 872488965) (lf 131952334995520) (lf 872488965) (lf 872488965)) (node (lf 11216124835161333678096) (lf 123151745286198) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1892455) (lf 9396191244) (lf 1892455) (lf 1892455)) (lf 3522871)) (node (node (lf 5301739535) (lf 79172890624016) (lf 5301739535) (lf 5301739535)) (node (lf 1613961) (lf 14966390792) (lf 1613961) (lf 1613961)) (node (lf 16175194343) (lf 14764703780) (lf 16175194343) (lf 16175194343)) (lf 3178857)) (node (node (lf 10537361547) (lf 981901273039798296) (lf 10537361547) (lf 10537361547)) (node (lf 46734814781461) (lf 111063492804656) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598971) (lf 891820486144081988) (lf 16980598971) (lf 16980598971)) (lf 927831143100301328)) (node (node (lf 1315106069256880132) (lf 1008908577555300396) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 121510733455517) (lf 129750157590623) (lf 121510733455517) (lf 121510733455517)) (lf 3178761) (lf 119859854393388))) (node (node (node (lf 2617319431) (lf 981901280086278228) (lf 2617319431) (lf 2617319431)) (node (lf 11585104751532957843482) (lf 1080980466318344256) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1621361843598311524) (lf 990885382684229652) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3293509)) (node (node (lf 82208726765350394861289480) (lf 954842291477413904) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 5033730061) (lf 909832137485139980) (lf 5033730061) (lf 5033730061)) (node (lf 1153054011731837160) (lf 882796794214907942) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3252619)) (node (node (lf 10537361549) (lf 954848888547016732) (lf 10537361549) (lf 10537361549)) (node (lf 14430134471) (lf 129755190755378) (lf 14430134471) (lf 14430134471)) (node (lf 17249050845) (lf 8707908145663846449220) (lf 17249050845) (lf 17249050845)) (lf 107214866432024)) (node (node (lf 90068884478223274941366282) (lf 981901273039798316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 778319) (lf 7748515291257270468616) (lf 778319) (lf 778319)) (lf 3490073) (lf 107214061174830))) (node (node (node (lf 1188963496839159812) (lf 1080987066810892384) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1441222253865320480) (lf 7896161339924160348238) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15906726059) (lf 945866977925742612) (lf 15906726059) (lf 15906726059)) (lf 3457359)) (node (node (lf 115459056910483) (lf 85765531074584) (lf 115459056910483) (lf 115459056910483)) (node (lf 12322920488879339945998) (lf 120959097602068) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867123) (lf 409648) (lf 68727597867123) (lf 68727597867123)) (lf 3383707)) (node (node (lf 1826977) (lf 1008892084880850972) (lf 1826977) (lf 1826977)) (node (lf 104576584825607806998102042) (lf 13289119814) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056431) (lf 120960372670546) (lf 2056431) (lf 2056431)) (lf 107212853133340)) (node (node (lf 59926672416781) (lf 138546787581996) (lf 59926672416781) (lf 59926672416781)) (node (lf 876647) (lf 6272640659568023879692) (lf 876647) (lf 876647)) (lf 3227941) (lf 13086752822))) (node (node (node (lf 13624500363) (lf 702640709660016656) (lf 13624500363) (lf 13624500363)) (node (lf 56630687948871) (lf 1135030259722158176) (lf 56630687948871) (lf 56630687948871)) (node (lf 139104396091627) (lf 107756703318052) (lf 139104396091627) (lf 139104396091627)) (lf 3473755)) (node (node (lf 117657878806662) (lf 8053424152) (lf 117657878806662) (lf 117657878806662)) (node (lf 133605092925651) (lf 1004410480183771174) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528440393833) (lf 15838576688) (lf 66528440393833) (lf 66528440393833)) (lf 734172510832263184)) (node (node (lf 6509830161) (lf 927837185984806956) (lf 6509830161) (lf 6509830161)) (node (lf 6241869853) (lf 14967079004) (lf 6241869853) (lf 6241869853)) (lf 8657969217) (lf 89620667629596)) (node (node (lf 1071961176664260774) (lf 927837188803641390) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929278100447367282850) (lf 7453367388276404027404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408175) (lf 981891933633462330))))))
set_option maxRecDepth 524288 in
private def p22082 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ac232fc6b30cbd17e635985f88ce71b1c33946bb8daa1b4a33dc6d50cf5194636a86508c471b5431145f58daa17d234bc6df0d2d166636f85988cf31b7c33c46718dbe19c232cc6df0cb1188636f86208c331b7c30c46a98d521aea08dc6bf0235193635f864c8c131afc30446078d9e181a2ecc6cd0bb1162e366858a8ccb1b3433245538dca154a36ec6e90aa51a7637085528d371b9c2a946998dc6154a34bc6dd0aa50f8e34c83e28d2b1a5c1f145d98d2a0f8a2ebc69d07c5175634d83e282ab175c0aa45d38baa05522e7c5d902a917062e981548b33173c0aa411b8b82046a002c5990009165e2cb80048b27164c00245918b2200122c5c58b000908f6129823c847f094c11f435f87760d7a1adc3bb06b50ce61de833886770ef419d433d877a0cf216ec3bf05b90b861df82e085f709b417d4e0187720f3a1e5c3b907950f361dc83cc9b0709bc6c1412b878604aa65ec18119792e8e1378ba29bc7065c6f143d182fe0f42131c58104c5372e1398dca9b6b09cc6da4dff881e06826dfc2731b7d36961348da49b2b00dc6ca4db3878636ca6c3c25b1b0d321e1d08c8683ff096c0ff420584b60812175c3c705d507160cb81c48393065c0e441c7832e071a1b2c3c306c909ee137827a857309cc15c42b384e60aca158c27305610b961e382e485c70f1c17142e9878e0ba2186c2750619091612c8244835f06540d741cb832e072a187c275061d0d1e1e28346839b065c0e6429184e20a4215ac27305690ade13982b6862709d4189436d87860db21b4c3c306d10d9e1e1836686d70f0c1b543d987820f626fac2711be9329e13a8ca69bbb065c6ee4dfd894613126fdc1051bf31a2c2ddc6c70b7517462e881549bef00bc13b46778d2219da30dc6c70c3512fe25184be997f13a413b863f0d7930f60698cbe987330e461e4d83883609ea095c12b1b0537d602a8435052102d605a80b1003509de1338276997b0ee42c083ce987716041c380e71a7a37146f84c39987230ec1948cbc98730c8418e8c389be7096c0568d869be305cc08881369bdf0c846994d3586520c8469a4ded8af20e1c69e8deb82ea1a4c09b85cd8c6e17326f3c1811bcd190e3218c91185a0c6c64943d387720f4a6f4c49f093a0ffa281c3b90af20f3c2818d758d161b1636386c49a7b0ee40ba8387079d332e6378d3d063e35d265fc267005e03ac6ec8276987b30f4665831f197d34166768c4b063e34126f3c3b90b020f3c6f2cdab04c1378e139846907fd37861e283c1069d329e1e183c5061930ce21984310ad508960c982248c87190c61883171865190e192831f194d0c4613a83108b471a142d145fd8c8617f20fac09d03e93776234807f0395080e12d8202984b101c21f4c078956129c1ff4bff97fe301c60182bd1849301e5ff8ddd0576301a6efc40704ed37761608bff982a30441638bfe9bb70b0c15f8d3a8c7f1a1431f45b38d0a16ca6ecc6410b6b18a42da4dd7892a095c108809d03e51ab636986d50d59375624a84770971374e2ba825e87a30ee42be83d09ba3103c229819100d206840df85ef0bb5373e13883c7078a0a426e0c1871b81183e03781be819f1b3430740c9819e056c0644dcd9b9a104c2078d429b9b325c2058c988c7718ec69784111ae118ee205840d1a6108c612a82308b43168431d426384a2098a028c27100a202e41484dcb80ee0aca6e4c6df0bf9371e1dc83d1026a371634485c58daa17126e1c6430cb1370605680cc813311842574095812a002404c4dbf80ee0ad26deccff057a33ca6ddcdbb1a5e36dc6904dbb9b760afc15e8c1c9b77354c1658c0e97872ef45e482bd178536e6089835c9b6f0b1415e8c0085cf0f1c05c82e69b6b01dc15b4db38a420c0c1b44db19b6234bc1648c1c9b630b1c1668c009b5f30646b482cb1a5536b620b845d090d36ae319868f8d221a3a131c18104c536a619480d301d9369e204819e9b4b10a402382889b4706746d0c0590bba168636785a09b3f128c2614d9d831a176c0cf4d9b828a025a6ccc58d0c71365e0e7819c8a5b14b419384ea8343063401481e103411a9e35f86a68b2b165435d84ea9b2b0fec1f4827a9b270c8406a80ec9b2305d40aa83cf0b9e1b7c3434d8f81da36362f085b18d5216c26c5c5bf0d221b226c4c4a10985361e25182029b0b095407984f50466141c30c86df0d81360e28e83689b0301d404744c784e63602260c4c10ab2131a6c0c46900fe0ad2173c4ad05cd080612d82009aff0f1c17346498d0a1922321c6df0d5516362c686429afb172432ac6b30ca917be36685ee8d430b04674466b8b2a19aa322c425050d163e2c786a08c27165430945f18b1e19122f4c5e90d9e18420fec25b03f9179e2f486cf0be116a636685e6891b1a3407ec6b30b5103ee07d80fd0035122624683e70911321e28e812306d131d623d808705a52fbe26184170989167631086df0da1098612882608b3712542be83bb013a05fc1e886870d1a16742cd86790b521ac41ae80c3058a12e25f2cbd517ca07846674bd583ba076c0e78bee979b2f5464381d918e906760c6819c97572eac410871d04221efa5d5cbab0faa08343974bab841e0864386404f809e014c0b54ba3806e09ea5d0cba31742007c0118bcc97432e8c5d5802917412e8e0108027005a2e8a6bdc18104bd) (ReplayFast.packedGroup 6 0x3b4275852b1e253c5630e85bf02093c4e0978259049d3c46126893a9e1f096412d8f0c9cf3096412d8e789e1b01d40e24d8d81d636343484f0b884a01041444f099b1a067a783c42518493c1635485e09e0713442744ec3892a3b0a780c2530a261a5a77fc6190c553bf62bf817d0432387277dc197032a07fa77cc5130a693bde01681988b3708442cd4ef5810a05c409c4ef38b0e381a746c0a91d190f8e33583e29de313cc07a833c9ddf1a3c3148e01028e0d7275fc17f013e3afc1e94eed886e0a8a75cc5731d713bae2b983751c013ba61b98ee7854e353a74fc17f1d3d39f60dd8e7c9dcb03d4279833a8c3f0f4c5fe861f0d253b8e0ba811306ee3832756c1751d59189e08881751af6144c3134d0b932e2ff607984f504652f6e5ed81e103be32125edcbfd03ba2f6a613ccad1a16076c613450389ca140a117c61b045d274e77189d306ee252a771c375071a250a475c37511d53b862888e3a9dbf05ec0844edd89e6141276dc0f301ea264a76cc0f31da934965ff86cf1a4a0b2c6ad40dd81ba036c0b54e3d8a2638f276bc47908ea277a4b7c38907160dcc4b74ed58af237e60bd8df89da7001c00880969da30964090816a9d9f1554291852717de0ffa70cc1810c563862766c4ad01720ba2721c1bb1c853b2e03a845f03913b260e4807900ea032a2f9c1bb03ca17cc2fc8dc90c6207cc2a382609d5b044428d8377047e3ab409c4ec782e215c40428e828d571a5c355448d891a030a2e9c5d301853ace2568eb288cf119c0e54ec58a2214d2761c21109713b0608485bf0c39171e2e3813c92e70e241ca89729d7f0b7c75ec65f0d193aee1c2817b1d7338046d885329c7715cc71d4eb7816a080a75ac27504e60d9a759c0b904053ac61738ddd1ba5198e2e786629d5f173409c4ead8b961892726c1110a26393409c4eab9832076c64f4e7b8b1e1a526e9c0b91ba5393e07a8e4e830b061473d4ea9806e360a753cdb11c013a960b080cc9b7b36f46724ea38cf61a22750c2610272172c3194e9f813e030a733ce6704ed3a0e23a8e829d3b161c72d4e9b80ae0a8a74cc6710d0e0f4a74bc065018d047e02b8108823b047408f801a8ba703f42e94e958cf6196a355c6ab09713a4e5fd8bf305762fd2748c65905bd13e627c856a9d1f0a9c746c49b05bd3a2e24d81f29d1310fc743c58f0bb933d667a82c90586338a67acce9057e33d2742c58b0bb60672741c09d092a16b2740c57504c139fe04e820d018539f60888513047d39ee2c383d89cf3117c0e34e7783b62fa273ac2610a6a39ce35d862c9ce305f410980871c3939be2368e489cdb06ec11f4e6b8d3219cc19e4e398b0a38e26fcc3d31bf20422734c1110272171434483cc9ccf17943204e659b92169a731c51b054e0d72730c25f1c06042272fc52906d939762518e5b889a1312723c0651c8d396627b80f90679384e2498e129caf2f5c5f481cf17ed3956106809d1c3b098470e80c29ca312541078e509ca701946e04e519c4a1adc25c4e2f88ea15c41ca81130a220a9c29a8e2f06b9171e2e385bb0209393e2e285d09c9b14d42e6c5cd0db5365e2268d969c9701940644e49889a1302723c0af019939160f08be89c87046428d823e9c8304e42e480c29c7f04641ae429b815e0ba4262829b019938f62b9838908f638ee6dc8e009c7306141d383d89c6f048c1b54e3589260b7a719c113070238c6288835c9c5f18a436c4e2d82fe124c702ce05097138ae14682e49c53039c09b4e27847e06e41004e2582e6387a711ce191c4318cc34783d29c3f15fc1304e1d8b5618ca70dc0ad040138662c082609c2f044c09c4e15815a3752709c09f05bd384608881389c1f01dc04b4e0d827237147004e0b8a3a0daa704c54504c11ade31a86b69c0f061c1ec4e059bb60f4a701c5bf0c65377e0a280c89bb71a3c35a4dd5894608026e9c4ad0401172607e85c89ba319ac31e45938d52164a1adc51106b51ab635685349b8f1aec34e4db98a6a36c635d8688809718fc2ea40498092012c0b54daf8b2e17526d4c1550d35369e04284750ae205c42d6c0c3097216b435b4da389420ba265fc411197d367628886b29b2f12842624d9198fe10446444d7b8ae60e3470046e9863a310a373c4a303fd189e11f86270d251b962088d9c8dc70ee46c8459b86e6166a370c1751b8d1b7e0118da2879f15e41e746d58ae23752296c40b0a591b4e6d88dae8d9f0b146ed46cd804a377a0fac25703e91b1e1288dd28d7f07846e8460f88ae183a359c3bb1b71191613486448d2306346d34685805e36a2340c4091b2d06660c6819883e7095c0f941bf832206fa157c26b055d0a0e1348282851309a4144423384aa08ca0d4c18f0351069e0c781a683e3095c0f8422f84aa08ba0cfc18d033d066e0c6819a837b06440de42278326089a31bc2511af5097e128825e84bb094412e42f984da0be2142c26905090a1e1348286851709a414542f784da0bda1acc3bb06b10d761dd835c85bf0efc16f45cf8c6e173a31ac6370c69189e31b86268c3f18dc30f46038c6e180a2d6c6370b59055634881548b971a442e546578d22195a330c6910cc118a634886808b571a442d545bf8d2216fa002c62900091836314860c8bcb18a42f245a58c52169230bc6290c2d165e34285968cdb1a1433646b18d66)) (q (ReplayFast.packedGroup 6 0x99e5778267155611f41948ac888fb2b2455b80d3082a00c4552444f9d02166431542678556099c56783291681099e1558267064a1a9a133c2ab154e11f4227832917320ca418f80d3154e10540188267000a063c2b48167033e176c5cd8b95036a2aa401f858b00de2dcc1b08f171b960fd4186833f05d1113e5708adf15c600142278429052e2b4a23ec005084e11f43538adf15c6113e20a803104ce00140c784d1063a067c56e85db0bb2113c22b8f1715a91a9e1918ae288fb0c94194847d028a2e6223ec4150062067c2ef86a708f92abe0b98ea088fb0964127852b173215045ce81d708a611f425a8b2c954f3c3c566832916292a962688aa39e26067a155c41505552a8678480ec8d9703643654a9b882a00c40ce46cb89ae0bea30bc6350d95175e11386170bad2a562d481a6951f00c40cf46cd8022024a323c00b002a02422fecb0d0b4307ac58c45958412084c4fc44e1884a10f2248c0d51b2613ac1c082fa800b2c0c0d98004839b01a40358b0d039a2d1a012c02504ee168402c441f8b2a191a16bc1111bd90ace1f7848a809b168c02d4005800a01341598409080e2ba2159cb53082a2bd2026c04d17010a262b4855b098903de1f78482809b2c0c0028aef031a0acc07b85fd04ce00c40cf85db0bc617742c685a30c7e163c02686cd06520c7416b8c25087a13842ec8491083e010402d828705120164154809f1dca0b7c33ac65f0ce9107e5818f1f15a50b5e78f842515a501361598aef0062067c2ee858f04b6107c558804d035e0f941f782d7087917f600285fd033639e458681cf163117f65818f1f000a2d0c21285dd0b1e10f42ee858f16063c7c0028b43084a10fc2f185a30bb616345818f1f16861094236825b0a0206c454980230082016414384930bfa2c6410b821912f90b5e2588486855700c454440f7800a2bbc07b86a50bca067c0188b5881ef03dc0028b5881ef2c0c78f8b6716062bbc018819f0bc618fc13b85db0b1a099c0c6842505ae10f456b831f036203dc0208aa881ef15dc1438289092613cc76e86c90cee198419d815101ee0b7c15585968f930f941f784868dcb03d476e866b9b1604122fec2111d8617f40fa466788ba36fa235c32918790b5e01882d7033d016e020805a85673c7c1598b4316a62ba45aa842503622a4c011866b033d0ace235866715822e043728af7056606c455342d78bba163c78342b380621094268819304ce010455287c90b1a176413b828706460c7416b82a9172e2e4c5b8836105651b965c086e515dd199e3338b3c88e311c42ec4a899cce067a372c031031a1094133819f0dca178c2ee863f0b1e09dc783843d09c211bc2ec446b88d6199c5cd466b8bba163c21e84b51631199e78f8b2f16662b9c59f80310d2210942ee858f087a12d458b446b97022af457c8b59170e00c420f82bd08d60734335844f08a62b1c58484b50cce0672335c2bd08d619ac26484d7151111ae018841f08d62a6a544c1cd0062096c54a8a8f1542075c0ce85e30c7e09dc16382cb062a2a8c5578a88952b00c420f825b009a06bc1f78ac7033a17742c7843d096a2c9c16382cb16523c5c55a466b8062099c20f81930cd6175a20fcf1f04b6107c21281af009a2a52235c56104b215a412d8ac707de11ac0d7801103892b1e12c825b03ba075c0e38b0895833c7c5af4abd80ae2ac678f82a2955f0d8403b8313056e004c1f781ae8f93008c3e44aa58046176c34841cd84b2096c234807f03992a6e0ce85dd163e163c25a843c8f931904335c5e50d2100165818f1f04b2096c00283e508020f9c1f48419083606bc01d8011002601340e6866b04f21f245b38b9b16822be45ce8b1504d210940c9802308a6075c0ce85db0b1a176414484d7066a0c445ca47c984b2096c0e687c916662b9c59e8b0b167e09a4212818d0046114c0eb819d0bb616342ec8289099e2af2548caaf05f11f265af8b8104d213440c9825904b607342128a910b1a17643e4864516260b5c22882b5161d2a462ed8aef1517008c34847c9884a09a42c685d90c8a115c22982d7056a2dc2335caa9154e2a545528a8b151e2a442298269084a06340eb84d10bb2176c0cd46679d0e10f22d6c00704f500d6005827a800b2c0c01a8ab1053e00122cdc66b0c8d058e2048e890d21040e08c851b0b35001678f8b5f1536010413481670ad20ba4560831504b60a74196833102c62e045ba8ad716f62e346e5842501aa133c010840516d60d4c16082fb0cde199c2d285f10b1e016c02c8645087a10fc081809f05560b642bb80050b5a08443e44ab196062ac401a4abf877e02a40aa4ab19e3e15a40b3833102c60ba45bd82b305862daa54cc0d31b1900d678f82590ad2059c12d827b000e0024005801d006a00dc0d783ef07e2107c22281cd15320ba415a4aaf8cda178a54ccaaf153209ac0358ad715362d7c5778041031a2ac42c6858b051203540698abd866a0c4459d4ab18b3e176c02c80871ded2a6656a8b5d161e2a645768b3704d206440ea80690082034c7908ef6955f2b1c5558abd156e2afc5448aaf156209a40c980d3008201bc3488f218b2e178a0b1c56102c60cb419883689e3f096c78ec43500ab01540d742b384b60ac415983ef1e3700440d74f1988ba36d2141c42505053c5e1b08db49e27178c2f085b30d52) (q (ReplayFast.packedGroup 6 0x294c51c8a5902fe027c2bc82e11d7a0f4a08dc11b0b2122be5298207141d16562ca88c7040e22ba60ac47901120a9c60a4f0780422c5a782cd6f096a35c277fc59f00b1315625a8d2e963b315458e8c709def025c0644e759cea0a845cb4ee18af205ec1e94e759cea3b3e75d89ae9d87032406682e503062cea75dc9db132e23f42bd84f502f2097c317861b0d8a2ff40d181b7086e141a750c13f011d3a660798df89d273c0436045e78bce069a747c5ed0c923692745c073027e025a744c8f3041e23b2743c111152d39fe73f89b09d032ff477f825e9cff083c4c44e758896398a701c18707ce0f946e08e028d5f26c4357898c9cd724b435c4e63994212d4651492984be24a43174dcf82f2373a033c0670569395603a81fc9ca3060c0c389449c4f37ec1e94e2191e608644394e1d8302373a707c8950432269a701c0cd015e12ba6edccbd1b5618da6e7c5811c4218da6c7c3a30a8536366df8d529b1726c46bdc219113d33d660e80bd1791171e0b785c69117222c108820f1121222e4be82191115330e0a28094994f26cc64dc2191141324e1be82a71ab5323627a8506990f321c64982c11919321e15e82c7193531b66ba83d28d5f15dc27a84b7896e141c36286ae987b02b40fe4c278d1a1ac425b4c2597b629641038a1297b7085410589fa973b02b40c180cc973324d4107893a972f0a7c20e4b17807e2a3c58b8058972b00cc0494b9389a2034c1134b8d8b522a3a5c3c183018d2e0634b86c10a09036613680d8956f00a455b45f3840e17ca5bdc55f1d9d2dd60be8e1c91d715bc475437586ea3b825b9cbdb184d2dc62b98eba96d715fc7284b6982fa39523a4c1750e910f460bf83d095330ddc54c4b67805a067a5b2c4071bed2afe12b8abe96bf02a47474b5d8232398a5acc17d1cfd0f3e1dc83ce8dab082c36a4b3783b22cda583c023160d2d4e0ba8d7a8c1f064430746378b0218da5a8c0af1b452d0e1e18c869683055c0b080ca967f10942138cc0967b10f421284271986330414a82bf197504860908244967700dc7074b3780d2114c0df4b3586c20ada599c4f504612cbe1cd8184965b01d403882009653380475e82e086d3048c1b44b278ac6157c26e8de8963f060c055816a963b0c8c1948c6c87e3034c1f84b1b884e069a580c3c7015e05aa57fc17902091d261bb8e008e8f1d1c3a483fe95fb13140db849f035d123625283fe87a3084404e848d07a12bee04f849305c12bde03a81ca95db15642af854295cb061c0654aa1821a05847134a9982262a5e0ba8138951b05cc7084a89842a086444d4a858af23b7201ac035061d2a0e134858d0bb20aa414344e98af205ec74c8ee4887f1b1428243f1805a2a82112c5791dc503ae32485e28027004c1e283c715c9004e57b8a8d004610240cf8013152e2bb4267822515ee2a34011840915062a141db85db0bc617842ee86650b661aa42c7843d087e12cc27f80eb15b508961e283c7163a37d457d401395da0f141e18a8915b6089418a830f194e004c1f88dcf16c5089657b8a8d15161784354802315fe08942ee858f0bb6033c268840915062a141e283b7078e13a42758a9915fa140427f8bfd158237d430d8b1d0d3212cc21e4aff81a62a2257ecb0115ee2a340118409033e178c31f827705262bfa57bc29916c52bae126809495130f141e38afc81d7035419082f901d60bec27484eb01ea14042888e6a950b109457b8425084e2b6c542832915d92a1656d802f15122baa541c3c5078e2a146fa8a8295130f6c5444b059e0a067a57ecb351bea2bf254bc3c5078e2c146fa8b64951b0f141e38a971bea2a3257bcaf705262d8a58bc5a90b3d2c561fa83e909152bae1e283c715d52c4e03a81c88b4b16943254b0f8d3e16346d24a79820a380c12f44d786e629e206cc0d909ae175a585c0290812076c0ce4b0981b2089a583c40903392c0e22f81ca95d7109c2128ae595ca37d45754af986622b3a331c66305bd2bde1e283c7084e109457f8df516892bb61e283c7160e37d45b44ae783b62c6a571cddb09712b7e6ba850695af13ac0978ad695bb03d40bd85731bf638022c5c03f0b1500d61f4803485670f941594ad78a560ec2498c5471c0124b605180a70b1524a6362850691cb23944988929071a24b2498c377070224c256ac0a91d1512ee6ed84ba95970ca45654ad387860f1c568c45d05612b3e1e083c30a820eaa566c5730a6d2b262ba85111ce92b1e67a8e9295831354289822691d70ee41c284e5079e35d428248e591ca23ac4734abd808e069a55bcd8f1bfd19b633686148b37166c17b4ab58a3a0d92558c45f09152aae22f84869553117415a4aa788d20ada552c3ab02460ed2551c3ab076a2a46091836c951f109c01f81a693d3133c06c8a9115150a1e2128041050d1a9e212843e88fb005404b426788fa099c57786a713c7105454746a7882a00c418a8e6688fb099c18a8aef165e2b440698b5909a21a9a133c26708fa2b422d0c0150125089620984d1033e089406785da88fb2bbc23e8ab90b422d647878b0d064e2d440a2832716a2096412d824f0a822d540eb85fd926a039c47645a1800a2ae478785fc88fb2ae42d08b2f157211f4069825904b627a411186a716b116867878b0d0b420012353c02d08262a8a23ecf0f161a001412d85a113c5) (ReplayFast.packedGroup 6 0x24160798b32851f0dac1b28127062107ee0018417036e24140fd8b73172e068c792828f04263a0443e428f83f624145b9828f0006105c0db84ad08362e9c5d4c2a3069637d25d3c417036e2e5c0d18b3c972f22e41098a2096e707ec0018e03082e06dc0d18909167a38744978e8114f52cf652c891714a62ca62bc8a96921328844848dcf145907ee001828f095a105c0db890503f6085410b88b508362ca47984b378d761b0a594c57703460a8c6fa88770696231454bc17b0c3d2a562be83d2942f15f41e5461d8716383225bc577096d07ee001841708360a3c25681b703f6241410a861c8467380434586890c361714119814d152d261e1c58e8685af039c16b461d8346123c0648e03019a02040b68183054609f46fa8349142e187448c8a5512d22904079857d121b0f4c0738dfa8c3b15dc27a861d121a238448a890f070e261c1e9461d8aee03cc5fe861d0b7e187c082896501ce28f250bc907142e288c4ad8a1f143215dc1c380e70dc2053c59449059d9e0a3c0018417036e241479e841b1b162a5410c8577034612b415188731bea2ff430e868f02f20d2c1e9889a952b0a3c0018417036e106c54a4b0b87320daa54ac1a3095a0a8c6fa834b0d3d24164828ece931f37d4151498796521a2c0a8861b04651a7e4d688f302f61a7a482c28f0006105c0db81fb019a05b470181a3095a106c151827d0d3e15fc247825f0c5e18cc30d8661120a261c70e89d6930f13d45fe823311ea054417049059c3a265234fc8f3135a26344d8857d0c3d1a063638e731d89198e2ca888b130e2272147c3e707ca12bc001841b082e06dc151828f035d11be47988ed041e23f201dc03b04160854481403b922e081c4824003972e00ec0ee800300ca112c0db81cf0cc611ba0b1c42502c511be001806508960f9c1f28caa837b15f461383d28077000c032803b1d7626bc01dc00300ca00ec0de8e031c3a23ea14ac38f0a6d00ee0de81790006019422581b70346380c01d8e1d13ae1a044ca427984f2107201dcb970046000c05d8401033a178c2d18059008200f40de820f00ca112c0db81a31c06123c01d89d7130a12b44db899517fa3cfc30e403b972e008c00180bb080206742f185a300b2010401e803b037a05e42bf8065089606dc0d183e5091e06bc25683d30d161a1c30d865905c211bc4dd41bd91e606f414a800300ca380c4d642958afa37e4079898c837b2e5c0018065089606dc05d840107ca008c0ce85e30bbe168c3048059043600ec0f481ae834326b4107898480072e5c0de81a103ba076c001844b16e62f5414a840103622f8c213843d0d3e16a44c781e90b29263e0ed81dd157a0a646064295836e07e42ca41a1972e06f4001889d131e2a5458583e707ca12bc0f489b911fa05dc22581b100ae10042478295174e06842ed85dd0bde163c59b8b3d087a109c2638cb0974f027c0608be10b4e109c32c843d05c21a7c2d48abc9617112c2008c1d1ada2c2c2ee858f087a109c0d88cc8952b12b44c3c987041a26ba4c7cb97037a000c767468197fa03cc76042958802306c0d085db0bde16a459b8cc719ae2af42638d491aa20a546db446f97fa263a001c00300cf07740ed8c1c8007000c14f844b111612b40f4840100ce00a40ce85db0bde11bc25a8b37058a0b2c69384c719a911be14c888b0896019c200802903d206c40ce85db0b52352c6b68f291991019e225888b095a07a41f38401183a12d43408c050bb617bc23782bd00ce304c2638bec8d0306740d080311809183e54a85da8007000c5ea859503f2112c0db400387ce100444581e9095a112c0db81f9000612d4237860f0bb617bc0338cd68c1f06740d08023174d019e59b860f037e019c6094003911612b411781e9089606dc79e81a3077e10042478cf5175206742ed85e30bde168c5e480030d012ea601180291751000e001805e845f269410c8892837b2e5c0de81dd039e08bc0de8595172e073c0ee844b0d0306dc331c1f919b108be0198f3b012506f60de8663135e2274106822f130d198e445822f8066024c0d88e54837b2e5c767844b036e222c0f484ad03f21a02001c60f01e60954448889300b205e4001803d037a198c16f8237045e1972340cd8d0d0233626c6c3e7080212d45e38cd7004606742ed85ef0c1e36fc6a8468187ce2f246b680230d02176c2f7860f1b192af62148abc9e7f19841704f3d931a08644464b1780462c5a757c1131d5e3b1279dc07519b13ce61c581111c193b460888249133903ee07d8ed0829319e45ae413b8276051c09e410b8a221a62083c10b0292041a79bc14d026d3cd66fa805103f93cce10a8217117d3cc610a821711913cbe2bd80f31cc13cb62bd8e608b2b165410a821704162292793ca5312ce08945274c9d848e025a5eecf2717b92e5e64e82a1172d3cae23d83749cc305e47304f29808e2c6a750c0731d4101de03b80929e4b23641098a58972f2e5c64e4ec39946077c5eb4c9d8896327273ac38d1bb5327673a8c9d036d32ae25780af083a0a4c7614c9d87ce3c92643c12d048931ee6438c9d192e0aec6554bdd98f607445ee4e5581623952793c1df03a62f4a792cca31e46077c0fc8b1317ad3a062bd81791d013c8e65181d318ed3c7e0bc89289e2728fc70e8a6a9b1f157c2ac8d8e9e1313d447545918426)))) (q (q (ReplayFast.packedGroup 6 0x1c1e18183648437086c38388fa951310ec23984b68e0f015410d89ad0afe1c1c4e489ad02f212ac2538cf5132a22b627b88ac8e0f086c1a489c1135a2a244ca80f302f20194056857f019a3944309c0e714f117ae1d089d08437086c19ece1d11e5086e6e28abd02f62a5434586c51db612b40f4848f043605ec54a868b0d8a186c33986870afa389c1dc8f3d0e0e095454b84f5191a2ccc2748edd1a920cf434b843b1e52034c26785eb0d52184c56084ea957b2af46e2ce1d13612af60bd8a950d161b1424781e9095a0cd4383821b8176373c10d469f81e63b6454b8abd1919086e2be821b131a1a7c3028ed9171a3232383c17b0afa0ee46c5822f1e7a13d476c825501e62a5454b8e270d161a1c0c781fb007e008436286590d2e2bec16e8059191a141426684550e0e167c21d84390bb1363639c873b07fd35b63d887b307fd33d63d187a707fd1e663cc879b07fd13de27b80f90abe158c3398cf4921b05ec4864d4981ea13a476e83211c4d349e0cb8195187933d619d8cd585da1372606c4f30a0d301625184a700aa121a2e6c5cd13f92f8644f820d13112cde59b889a889311247914bdd89de08244fb4ba98ae62ea25eac51309ca14ca57ecafd13e92ea61c483ca938f0e241c189c695fb05d41e686890112171454c497f80f20722459c17b07060ca4602489996ba224e74a8b5e8893077422446d982f603cc60245cd93f613944f8450981ea3982224ccd9039e328a055c0c915fa02ac0038011088f060c04b443f80ca041e0db82a3069237d2055c0cd01562bf2060cec51dde1b6202ac0c10006128c1f28447020e106c03282a300aa06da211c6bb0529041e22384c08183030408380030946108c21f8207116110fe06084231191030608384230006112425180c1087e081c60688b2887f030421180030892303446540c1820e000c25184230a1203042b780030892128c260846d087e05e4103825f0c5a1aec14a834d11510a562b784e5052910fe00184c108da0d3445f838f069610fc46045378112039c2e6443f89ca15bc29b8edc820f108c0018449020e303445041078846000c25084a30a12030444f844907d20f9c260846d083610fc02b834d020d135635d8ec4820f224c44a84e5020e21fc597834b0562226444b830d054e0bbc6ac410789ca039c26a8106887f2ea40db44238006030425183e70abe15642118213041227ec21f89fd090209242a18cc3038e21d65ea8bdc887f128c043843f09ca0d344f8443f887e025460f443f87d20d2c597834d13e60c344fa89f105de3592211c00308920304251843f041a335443a84a1094625fc247809f089212c42008423069a2602456c62f04bd10fe00184a3089210fc43acc0d198d10fe00180c119aa12844d2848f013e1124258840108460d344d344238ade13946b78ca5033617742c784e1087a0b84211843f0cb9030600184a3018221d4277889a90eb000c25180c10a12373c00180c10892130400184a1117a128c45280a9091e14240bd88c918261a1c32c82e104fa112420d88c90546015c5f0450984f221ca278c17b11d613942a48b7089df2314154c207115909e643a820710ed030600184490942128c13c82130412240c4fb89ef02ee027c4fd857918261a3407e80870182015c0db81a3152e278213cc0030892128c2af8559166e32c40bf8cd518261a242e282a9198e120466b820d04f2150c78889a706de0214073813a8553335400184a3166e335c106809d094226940bf8c130d0e196424782df05520b843c9878f0d161b142bc84490962100467a8279134e1394475850909de13c473d84e099eb12844d2817f18261a1c32c848f05c209f4224841b1d363b644c64cd79b9e25f266ac0030946262410689b087430e8471b4cc9934a08344bf4cc7931608344d94cb191da08344794b37935a08344c24537966e14da335c66b0a0932ae27a8f008b9b11ec1ca813b0b9a14da609c57907a5303624084c0980b37ec1e64acd82de15bc1c68ea715992fb61c58be3810a30625d3cdc51d0d2dce07c833a957b3c1c71346af80ae06da2d2cdeb1c0114c60208f0b0b4a016226ac56f0b7216fc35d86c90a62152428241fb9d1e2af2001c4d503f62dcc03280030b7b21f4109891680072dcc0fd806509aa015c7928003042616f41a58f2d01ea234a2dec21300ca235402b8ed91171000e26a8b7303f6019402b8003174e1abc4b38065118e020c2ca84ad147205dc04f80570696291c07a81090b7a03f40604ba79e4a294c76c8a2096e713540fd89af11fa015c4ed8f2f132d06f60bd81bc89ab2dcc26a82151b16135410a8b7303f6015c79e82151e5e3882357ce39091113565b981fb09aa085c43b8ba70006122445a80f3042e21dc02b82171c72220c1a6816f01123ccc084839101ce16e42e2813a89ab2dcc6c581fb1c42222c256822f00062e9c5f1848881af13d407982550aee0efc3c9878f0d5e042421c85b70c3219642cc869716660b7c11d80d708aa13542eb4be39122015c2478be3069626a25f1c177013e03d427981090b6e16f432c867101fa0b7c19d80c1054e0bb404289ab168624ea445c59511152e9e0fd8ba716e63cc410b8215118a015c43b8217042a2f8676c88b4974f07ec5b98ba71512373c7104ba79c42015c4d68d8b1db23cf25b9c06503f5) (q (ReplayFast.packedGroup 6 0x15ec3d044e782de139c12f47a181ce05bc12f862f0c6616ec2e58105029a0e4409b473b82de25f44d2898d04ae02a41df80f3020a16dc7688598895f12bc43f46c18abe01b408784a9093a1284247873b095e24ec49a893d129624fc43f82510af605e405483bf09ca061c764893701e613d428286c90d820554780810d048a24e239dc55f00da043c254849d0e76061c7798ec9049e091409683b28e7705bc335856f0e0e039c27285eb06d22632383c9a71302083444a466b998e2282254c18f135e251c4e1857b02f2039c2f589dd0722092412f84a9134118660bc857b01e629e22f5c0e702f20e4c36384e78c5e18cc2dd85cb0c310da607984f50cd5043e0c7806d00aa043c47e88ed11fe23ec24e84e706d22374126878e86d3128447a88f3030215e439c873b1bd2157c1b487ad1201139e25088f511f623cc0c088ff11da157c47b84e70bd624041c183cf0d0e19647468b5f054a0e8447c45eb91e606042bc8385079e1a2435d8bd5048e23c2273c8f711f623cc46e83871bb50da673a88f2821f063c0368055021e276c1b48949094226ec4eb89b10b0205ec4c4855f11160f4c34386591d1a2d7c15285ea86d3262425089bb13ae26c42c0817b0f621ecc6f4855f06d2277c273838b1c021a1c32c8e8d16be0a9438389d089cf275c4e28c3b0492268a1b4c9d71cea26c2087c18f00da043c1b487a113a90d7e15381190a36139c1af47a1935a26143d0824d12891e8625089b702f215ec4ca80f30492097c4cf863302222afa273c2ed164d0da6087824d031e01546e7857902f626bc49d836909ce1a2c1c58e00834b0e2c6ed410f831e01b402a848f11d627544d687a30f4e2764250857b02f237a44db83bf021e091c4cf825f0c563c0427a8994821f0efc26489ad02f215ec12889d9130a1e843d2848f128a097c31786330c56186c362899501e613d47408b33157e3c0434b81a5021e143c2eb84e30a0923ae0c78055111626bc4ee889d8712376a445c49d0f1d1ebe73a89368f5b0e2c70086870cb22d7c74688f9054a1c1e1ce870684ff09fc6d747a982ca03323c9c3891c011e3e2458e488e073a4c76e46e5996221ca2dccbe11361042e27b810a8a1b13dc0fd44e78f221e544c68de909ee0bfc4d44369934e0da44c644b7960e03ac78544af9276083449a436981e624320c7c06d031e3a220f6c3f7095d06862af85590752150a0c7c06d1cfe1b940c781a103da38e40368e7f0dca063c0d0834d00da39fc372818f034207b4273847500aa12c41ab84f504aa15dc247836909ca0e3c0748b9f1af21b0434b839b0a22260c10789aa83db01b473f86e5031e068407984b100aa2e640f684e706ae363c02a84b106ae01b40b7857706d20e4407381050b7216ec2e2862f15da0e6412f8137022626aa0f6c06d031e068427a80f3069a05bc2bb836909ca039c335418f80da063c27381ed049a2e620f6c06d031e139c12484b7022205ec07982550aee0e2c30f8dcf0dc607b44be418f82f60ee427a80f304aa15dc036848f1826389c30f868b0d0e063c30d86c51e021a5c5998cd70a0a143428780d3041e069427187930bad18560bd83b909ea03cc12a8577071a380434586870b76186c7808697020a2ccc5fe850d01c20084113803f00b2168c30a46e592f2083c4c6469988b2121232ec51316e1195e0b78e010d161a242dd85c50c333cdc08245339e02144c36885328c2719ec34e44e79366083c4c544b7933a083c4bd44a98c66172c6f8448d841e24d21b4c981041e269a1abc459090d0b56254848c81af12c4445406d80aa035c036835709460da425188fd0946276c2bc87ab0f5e301c0bd834913960b544cb43578946035c47e84a301ae270c036835706d3394c4ea435793b615e40bd899701e613d448688eb128e08ee12689dc80db128c06b805500da08ec47e42d587a613dc345423b894608ec1a689d48477128c44e81770f561ebc60389db18261a2c1a489cb09ee265a08dcdcf135d01b625180d7113a270c036823a81d315bc272850480db128c06b88fd0946035c4ed84ad1372027c02a87ab0f5e301c0bb834b139603d403689dd132e26bc2bd825509e60efc2af848f09ee19742e0869905be04341ab82a51616273a036c0550946035c3d587af180e13942b784f301ea05dc25684a31372027c1df87ad0f52123c4cb825509ee1b9432e85c10d32034407380e905c20b7c03685110a260a0408d423b81ae12b425189b913aa227404f848f13b605fc2bc83d30d0e1964170868b0c3623f44ed81e9069e0cd40fd8d0a845f003c00c809684370c0c1b440d99ce6097a06bc21b1ca6388410d80d70432362c55e88971a9212b411783bf04321c0c02a84a70afe094410d84a3091e3cf4243823b10fe0b542798a8901ea139423a8505096e1b2436084390cee186434b8f011dca2ccc28780d8847703cc0bc857f0c25035e10d8d49157a01542538d8b13523cf4448878f095a08bc10d84a3091e08ec073893b090e035c16acca7074e2bb206bc4f315121e3c11d809f02ee15dc2728475071e141406b86c9017a19dc32b82d5063e3b9211dc25509e603d404f81770aee0efc08286e50b6e139c30c86590ce21a5c2cc8b3315f60b7c7728455047609fc06c4d49869a383a55ec34b04350bfe2af856305fe137254bc30309b9) (ReplayFast.packedGroup 6 0x294c10988d481f703ec72980fb0946031c0368f250216084c46d81790d8e18bc36282ff069a233a17fc57b09ca3b741a588d2821703ec1a684ad0946031c51c83bf14b601b479280fb091e28fc08582ff0696291a17fc4e50ade13cc12387031461042e25180c7147e296c0368f2512ce111c51040fb818e0164251805514f6218442f8a7d14a615bc603817904be18bc36280fb094628b427b82ff14e103ee53580e909ea28b2063c10b1ca603ec036821500b212b451b8c05018e0684576896506de0e740b78a4d02260a9c23c8089027235f416940c7980a042c036821500b212b451b80ad01f6129c2af8a3d08f201942878183018e36fc1d08a4d06f20a9c0a28d5a8a1f28f44b280e701120e4450f82b181e6171a10dc3571b1d042e0368215042e016446280fb0216220c1d38c0515d9042e0368215042e12b445e84a7180a2bb41cc8cc311860ac460a40fb81f6042c02a806d00b20854729821a8a1b0a9c6a9421b8306349c05684ad0abe295440e8a3714ae15dc60384770a1a086c526851106fa0a9c74b84ad146e0efc2478081143e095427a86970c9e0b4a286ca55147a287c27a80e908461b0a085c06d042e085402c88c5069a03ec0368215042e22fc4658477095a22f41df8f310aee123c14a86d1048e22d465588ba81f701b410a805900aa042c69380fb069a12b42af856314aa259440e8a3714ae15dc60383bf08ee287c28785110a19143e27a82550abe123c2b186970da214d41c0850d952e293207dc06d00b208540858e5314aa259452b80fb1479042e02a84a300da085c10a84ad0abe123c2b18f31021e063c45e88cb110615dc60383bf01f63ccc45a825509ea137417f83031182042c46140fb8aee03ea257c56f01f5111e2b7836982de039c272836881f7139429b40598946111c02c80ad01f612bc4998579122e019406680c902ae060c04088e91dc6376c495836f070e36cc49044af81f6016405684470946129c256855f095e29642c08065145e03cc06680c902ae060c0408977121a18dc53686330b962a6453b83031b7e0db2257c0fb00b202ec25181e9079224240bd8c130d161b142bc869e81f701b410a80fb123212bc036821501f605ec2be824d12d2092451980891e7112be036821501f6158c2238a2302f6157c52e850d095e25a2286c2471c7a28ca257c47701e605ec2be890d06ea290454b8a50837b07740e78c4081f7016403681bd042a01942be80ad088e03ec12688e102ea0f4c34485c5071602241248e87121503ee483857d0abe158c48d84af11c2060c063808b011a0e2427a83fd07f60ee42b3848f07961a2c34384f71e02244407d890a895f11dc0ba83751e12244c54b890e846705d41194439886e32320dec05903d202ec03682150afa111c0de824d093e10e44ad449f82f6304c34586c50afa1a7a21cc43b0872286221dc90d029a0b8221cc49f05fe286a0dec06500da05ec60986890bea1a2c362857d042a02b405d84c903d2157c24784af0872060c0638081037a289476c861f191a11e40d18b17187a06e40f341bd82f6304c345861b0d0e15f410a83b908ee13c41ba81bd0876095427a80f31db2187c59986971c4e2a3c06985e9158110ee50c8a1d04370e7c10d443982f6304c34586c50c361a1c2be83b912b61da43b2896b04aa13d40798c8d16661a5c7808e27087210ec069850f0bad12be0bd8c130d1615f410a84af144a03cc27b890d14960bfc52144af82f60854247847709e20dd425786151db112be2af856314322a5c50e449f8abe158c66a84e885c3039c6f64059894601b402c8f2500b2111c251806d172e127c1e484a3095a07a4247821302fe2cf4609868b0a1a164202cc06d1e6215f40368217042a111c25681e9091e21dc45a8717117a1c6c0bd80f31db2304c30f8e27007e1a2c34380210c3613dc32c8059166607ec170859f01a624b224fce1d118d111e24f806500aa349c6038019001e02b40668447019112a660984f315bd127e251806d00aa063c0878c06831f063c3968213103d063e10a82170e31043e087882104261cba087c215042e1c7206cc17f07a501b6087834d01b2063c47e849d021e01b402a86e51de612a424f88dc89533bcc1b788ff11e615ec47b84a111ea23b412b848f11de13d42548901073223e42e0824911e112a60b986c70c2e03a211dc56f09ca14ca06cc10f069a01b406c8989031e276c25089bb0152015424e8257021e16e4779823b1292127e1d3878e847726c40bc89c5077e039c4cc85eb01e6277c08283990b6e2744089859881b3043c1a6810f093e12a406c8055093a3bcc1d3848b047512a624f80d90942091c126806d0e0e123c335856f09ca12a466483bf071e12bc128820d12f225ec27a85131b8e2f52257c56f12fa26744c682570a2613d45c044a98ade2244447838f17aa1b6c31a817904bd08ee0a284c10542032206cc18f138626bc11d81790af60e3c12389a101b22f5224fc10f069a1b0408784a9094201b402a848f095e3bcc1b78399093e24ec49e8943126e09442bd84f50b82092449c45c1877e2d7428d8612893f3bcc1cc836f0942127c07387a70e75127e0b7849f094212744d38981136a1e644c889bf04a202a41df80f30226170427b834b13791e9e2bd84e6895f12a4250806d0e0e12bc073873b0f4b))) (q (ReplayFast.packedGroup 6 0x14de75e83cc8a6b021430e4533854e303a0d4c34d0765011e02381a887270e4c714450f88ea3be227bc3790b81047e0798d85191a068c364811f036d13be0bf8c1289af06041e944af8d7614ba254c57909510c2627a8308823f16fc08f449f82ae0f62231c72d041e1c62218c00d002e0242217c4d1161110ae215842e818f09c4063442f92e629fa215c97309ad0e3623a8d7885230a8c217829085fb0bf41b64387978e12d45e440c784e6031c1bdc0af05c90d7e2bc857b14a50c262bd892885fb0dac18283b485af15ec78f4199804636840cc423f830208fa158ca531d0228b211fc17502f623820f6ca3d06f629320acc57d0cad04f60ac87a8821f24540b7896481f710ac21881b6818f0fcc0f640ab8ad2157c2b38559015501ce23082b480e301cc038816a815730cc0d7405980da016406380ab0075031e07d824d01f602ac036810f040e031c52c825700aa296c2b7813d048e28c41a68a5302f60e2423d813b1b623be209eca5914b61a6451f84e5027a294c32e8247146104f652c8a5b147e13942b7847b071e08fc52785110a5e04f4368423f873635e209ec56f091e0eec288869709ea288207dc0ab00da043c10380c70612296402c805512ce03ec529813d147e08fc52d8249146206ec1ab8aed01120e747568a4e847f01b41038a53027a28fc2bc816f0abe0e342318e0114621a2c34486730ca21aec1588a4f025a08fc1b682a5011211ec169423f85da0bf47728a46827b04f452d824905ae28c209ec5791a7a1a242e2838701ce05bc2728acd03be04f207dc06d040e15644b3816f00aa061c07d83571b1e022452d856f072a11ec7578a4f072e0f6207dc06d040e259c51f84af14b601b41038967147e0e4404480e702de092409e80fb1462170c0dd81110c4208fc28d8c3f0732293a14aced3035d086e24e848a81570c2402c855900ca113405541a182ae3a92095c197102e321c3f9410f818e0164036810f0256255c0d0821b1c7222ba10dcdcf13f1068602c810f018e284c0368a1508f627e40bc86c70c6618b434786bb052a281409d834d115d04ee2b787928257031c02c810f00da01540958a1502760d5c4fc81a51b1e22ba09dc10f018e01645098a050f4a27e2095c0c700b2043c509806d025612bc1a68a048257031c02c810f141e39d44fc410f89420c2402c806d06be043c4ff89fb093e2844779821b02560dbc1cc8a0712b2283407380890276170c33c8b5d0341127e24f824d12b1127e2c081790716022470086890b8a2a340d0c24913d9043e1af830900b2043c0d084ef02f215ec12f86330c520934250895112aa3bcc1b7839912a62d7424f44ef9b9e068224fc2491299068608781a082570e9c779410f80da01540b7810f0af6097c31985cb034a127c10d87cf0fa204ac6f4421b87463bca095c49d0942157c044812b151a09244f5412b86de0dfc50483030256086a24fc57b02de097c31985cb093e3bcc1b7839909ce039c50080891c2d127e2bd87a11405043e0b784a100da27bc044849f13ee3bcc1b783a3073227c44fa80e7022604d42e1867916ba043a24fc08902de0e2c60986890b8a092474389e686130164036830904f1118e1c68e7d08c618940ef85cb1d0d09e613c82090426240a231ce7d0b3a3be2184c059061201b42ca835f893a01543c7430980b201b402a855f091e1654250843b08c6127c10989ef06122f742bc80d91d7e1a242e2824913ce0a9404382a713ea0e844c3894e861312844f7809f02ee021c0d087bd0f7e37a412489e704a612844f783bf0abe123c0978111012a13bc4f880e70266170c32c86790b320d7c16f80f513ea0a944f9839906120d92277c55907460f6460c815706fe36cc4fa449f88c601b402c843b0b2a0154452849f1b9e13ba24fc57b02f21c2c3868de90942229c2ac82491146097c319862906be22ac1cc824d11020f640ab8db30f4222a2231c06d00b210ec2ca8209040e118c4628249117603ec0dd849f00aa1c6438e8de900da15640978095011213dc45f83a317d60dfc1ec88c302ae36ca27bc08901ce2f3a231c06d040e082412488bb08c6127e126888288c705ec1c58089174e304a21dc43b1162084c4fd443b8412081c46442e186ee044c37142b1871a15e411281df1d89063e0c78c2884370ad41b2418f83a630d206bc5790875031e036820b00b2085406380d7069a27c44f082b11c72253a06bc06d042a016410589fb0962031c02a89f7031e27c4126835701ae253a0c7c06d042a082c0c781a1849a253a0c7c2e10222043e12489e681af2bb41c5839d15f9031e02c806d17b6031c1a6806d0416016410a855901ae031c4fe857713e2173429b894f030e01946ef83d881f7118c0e340c780b201b4105821513ee085c1058215093e278202cc06d0946016406380fb122e24bc1098e5310f903ee063805900da085410b89151ca621da063c10f1ca603ec0638059094601b402a8a7b14a615ec0bc84a3031e097c31985cb06ae0684576897106de0e740448139022629ca0c7c4a314d628b430c80e7049a25c2087c0fb018e0164251806d1e4a042c2518055043601b42518055031e043c60384f7042605e42bd834b11a622b45cb42b181ce0e4404482b089ef01b425188c7147e021c1a58a4701ea0bfc126896685ff039c1c885c68217) (q (ReplayFast.packedGroup 6 0x1c743ca82090f7d22a613782730b21229674f8e6515a9136e26d830c9117277c73a89488d8315e429a469f89b20c4a34ac1110716022446f46759a62319c18f8d648be303cc76f45d58ce63bc22cdc4a30405116660383ff08be0802229c2490911103622c845f1c3501ce7598073098e07fa201c69f0d82325c2018c948677315469642dd911622947988d7a85a3049c1d8407988be01e2113c4d1044d09fe26080590916080e2c184c4838f2cb404b40799606071c03c8202826b02b410140a7815e22a2051c2a702261acc04483590a96145428c82d1026a0b4c17a82df05ba103401780a3014e09fa178c0ef1bf109b622f8af6832313cc07a8493013e0b7c33a833a80d30a34174401f80821094136801f0806064403484530d2a17542f8859705e23c2a238c59b1e15102e20584cf08e217a2026c04d0bc523ae1b0831289f30f1427c48e9871238ea309c2190c250d760448aae82970a9c28d811916ba0d7433f814b0cbe0b7a2e7c25501e6173a363c373054e0d767008ea306b91a8615e86a0847b152411e450f8412027406144bb8ae2143a06cc211092a15f425d80d88d7f0bbc772429b82f20a6a1eec3f907da122a12cc4070d8d081676b89db08f62a020f5c3f907da120a0e6c3f707d6120a0dfc1970409011612c804516aa06fc6ee8f0f15720b145a341bf808a2c6458681eb16aa2ba435f8266808b2c6473c8b0d008a073c5744045963200140228a93007e39e40f58b0d15d2008c1ee8266808b015c1338b191cf207ac12d8b0d03a225f40e6800515d200a40df804511da3cb44c441bf961a00140df81eb800a07ac58645ef82f205f443d45e788262c142f443df899e0bea1eec069037f0f7c1ee83db0bce06fa1efc19d0c1e176c1ef85ef037d183e307819c91cf37a426248df82ea383246cc085155d1b5e36b86c501d1235617182e50ac605941a348d38a3a0db23d3c12d1cbd14962f280fa893f16141cc849f0f4d1486290852507fd22a62508d7e85d302bc1744457882222a2157c33f06560d8459a83f5061901be1df83bb00de115c15748cf81d60a0a454c31d04ee374417bc3bb077a133c17b4283877e0ef4141428580820a123ccc5871c2a22a46cf8bef1b822cb43cc8ab0919301fc55345a180161682463c00d002e024a027c04f035d119e12184669177131c45d82b489b3136c26c856a91832aa426388bb81620802458c46d1b3d09860be821304c122b624984b89157161c262429b81ea13cc2bd82610c5e16ec33986c515fe3b94190850481b315f406c405f851a3b3202ec4a10b06060c14d400180be000402e48a9815a2b9215cc45d0571197632e8d35163908160ca8204914f05f430948a382fa0982447c8a3111e086410989c29147228c45f48a591b2084c4ed48a3919e085444a488f934e3ccc51f465d8cba3502445c9b11e6229623b2c76519d234241948c4881ef0f9407b488182e2020c757487d86de0f3a3d9cad51d1a1984300414f829e0b7a3d8c0d501a6343a3d6c3290d9d1ea61088ec68d83105436042fd8b0a0bf21afc57706bd1e9e28e8b0a874314741d047a5884a2a0a3ccc0331c72025a3b4c4ad04e61da4039473b815202242f941d783ae1cec60e81d519451e3e426885705de210a3b4c017180d19766bb831f18e1187630e865d186d187618e83291861185e30e86171a091d963b28c4b0646310a3b2c327064a33b239dc1d719b11c6e0738717854e1c1e1778c5e8b9b15f42e647038afa309c70046e9865a09ea0ebc6e903ae3912374cbd703b231da371c40900820a42273c0e709cd1b6e5e681d717c91ade19f80de8c27387c35b86128d9f2a6c20a80311ccd1b1e2088cae8d8310342038cac8d3f102420784151a7d1a666c88413082a33b2335c66b175a2ebc18e8bb08cd719ac194831f179519ae5e08321177d197618f8ca88c3b3414190832919cd11f6005847c8bd3133c2754531992230b41908c98894f33fc0eb8ccc894b12946da837a85fb0e8c1ec4291804636840cf410f808200fc65a40fb881e067a04cc041007e3302001c0990006392204cc0650131019e0338ec28133093407d8059013212b42538003017603240d08ed31b7e043c14e8dbc821f12b4576810f06920cc4148410f80b2157c1a78335075a0db419f8bb9190633bc67e80230a6103ee729809980ca0262063c2fd021d02661268003018e01642f480fb053a02646de40c7818e032430f84a5015e000c2af85590ac6150c2f4844b052e0b541728f1709b908fe2be861c821f08fc087465785de358a31bc4f31325187e0068017012d187623c8e048c3306ec56a41ed92ca28f448a81ed1996039c25ecc69063a314a21fc55f0ac61372001c24d1c9612f422c84ad1b7e128c24380030836105c21f44ab97fa286a21fc065036e07e472984ad0956157c0d0843f05463cd419f836d075a18566798ce5057633ea309c57f097112f61268615097a184a30bc6e9188d18561268459090e105c309c0650bd306dc0648ed30155175e2be8e048b9b2b8c1e645c78302160471145bf8042041219cc4f3067103e630d85bf11be238c07c8b328b7f186c33989051de2257217ec23f02f205cc4734127824e0bf22cfc57918da2a1229ac17f0a6916761628ef8870b13941c28eb88b232ffc69286cf059a0b24694456796be) (ReplayFast.packedGroup 6 0xdbc13982750f4e2d0c3fa876b010a39a2261c1471052189c2998810897f12fc16cc0c104de09cc4768ac6828f051c23d87948477189c408418584e20b8a0a3c185028e2ea440e4185828e20741c4857305b236e20a3c14704761dac48988190a56061441081cd08ea130c410857101821efc137827104e636ec1bd80810e3a2eac74144c3839a09cc2868810830b08ec3b58185074a204c489881904e609d43138811054e0d2c40a882505de13946ac414784761dac4898819028e0df40c283a51026130c3138811054e38c433e834b0ce61d0c40a86bf1049130e11d876b030a0e944098913103214ac138827304ea20840e684750a1a204446a86571029061611d876b122620641be852b030a20840e684751ad10e5e3ef80f30e850b6613982750a26240a11dc8250b2214ac16c81cd0c4e2044261859d0e3a3bcc1cb881304ea09cc3d387f501821efc24d83bf072a14dc11d459d84ea09cc29582d9039a189c40884c30f4e1fd4236839502e20214726856f1049164629582d9039a09c413988f50b390b6613882d90b2216743278b511041167640e81750ae60e5406087bf04e609d44088e010d0e1a2432c85c50d762d7c74688190f4e1fd42ce8e108b230b6440e81750ae60e54097852b003209bc007827304ea1c7404885911c020ec434487a70b8a24c43fa464f81821efc13882730f520dec38e44c390320e5406087bf054e224c6ce42d9825e14ac00c826f001e09cc16c88210b0e36ec0488ef30982130c00c800f04e609bc6dd80910c9e06a2368c26f04e209cc6a28d1b057a352a327c55f04e609d41b682a10341189e138827311e90b6606087bf04e209cc3d4871d05b20dec40842d981821efc24a8571072a09cc13a83bf1c5e20643d3864f0fe9030647c80c10e0e20443b58829077e0b6441084930ae2189c3fa83950c9f12ec32786d08c4f1c1c060882905b2208447c88110ed609cc13a87a71c5e206216cc0c105b21c1c3b588ad103a05d470a81b9105209cc13a86270fea1e9c40c8f2b0f2922b625187988e0f1c1c40c85030a8222b2383c8ad0a821c1c40e88f91022242e1398ee88e0f0b642c28e0711f220444588819054e03043b5827304ea0e8c409834b0e862054073870691630e6428148ad81820064137800f04e6195604b8dba81830b643ca88f9102200641fb827304ea19540e587a7049620644148511115a128c3cc881d08f60df41538573018122b616c88290f2a23e44088183015a0fac1fb8821090a11dc45681451d2d22b61398c928cab0b643ca8e150caa0fac1fb814503ae1504242465585b209cc13a8e1b0abe2a4440c8e1510421e541f583f7000620a4242847700b2195235ac08f03ad1a863a587a70e7d17262e48a988cff15e41e5465f8cbe21942be886a8cbf15dc2bc88608cab33dc68183531a0d170e15e8d4e8a0709cc13a8ab485bf124c2eb42d985b2128c35042d991f2204438e827304ea0b643fa87a710320a9c25f890b05bd12fe00c800f01250b7e1398c0e85b30b6440e88f910220b7c299882885bf0b7c16c881d0e3a23e440886a10032003c1398513030a1dac0488171010a0e544988c110b860a9c3108aa11d6a206216fc2d9103a1c7447c88110d4214cc414892906de094c47c8811013e0efc138827304ea144c16f876b022224c42e186210cf216645ae80ef10322a841b6855d068e205407a874285bf144c1b7858711f2204404f8913074a206440982a716ba19fc33c86550cbe1b4416f85471162248216cc71d11f22044137827104e609d40bf86b506de22b440c87a70fea12fc28188290ae6144c70086890b8a1aec49582d9104a24c43b5839f1026139429782bd1a3d24c60428e1092571ad41b7871d11f220440bf8503105215cc700868704ea09cc45688190f4e1fd41df864f9e02209429bc4f50fbd140e13a8273115a20643d387f516861dac41285790d2a1e5225fc6b506de1c740bf88f91022027c25f85470a6e0b7a25fc71d11f2204435a836f013e05fc327892b05a611b445688190d42380434386890cb2171416f854d097e20a42c18d9e897f09d413987a70fea0dbc708876b073e2a444098555097e10dc2818824925723e4408871d013e05fc35a836f0c9e22b440c826f04e609d404080850ed60e841cf8a911052204c28585731c021a2435d892108da36ea490c27304ea0b3c297890d863a3532485c0870f29193e32786550cb21a3449882de915b23e440882a70d6a0dbc38e817f013e22b470086870d12196433c865105be2d743ca8c750a961fd441486b31213092c3b548ad8af2209235ac8f910221c7400c800f04e63ba440c88f10ed602445f646a190421c7435082170f2914ce38e8019001e09cc71c849f0ed6024440c80850a651a8648488f910222084249871d04de09cc48588ad1252243435a84b908ea20a46718921074e1a82490c71d003209bc007876b012202145f9490d813e16ac33080c31c6a021415389210ed522b604f890d115a030c494c1770e85248640c8913873623c2456c09f057e0b2c71a8dc31159243624985a70b56196435a8e35057a12e2485c5771049242638e88f9102220841378273103a15f4716846d1b7923e625688f892071fd428887a7103123e6138827301720baa47ac4a105c523c60918eb491df0e3c1bc885c91db))))) (q (q (q (ReplayFast.packedGroup 6 0x28c32b874481471bbc1fd83eb07ee09941f980a31b19054e39b86fd010a0d1c3a582250e6d041601e83470e9609bc13a868701ca1d341d1833281cb15e43a440d1859e00f41a3826f04ea03443ba816f01ca1a1c199834706de0e8c1e7885481cb00f41a382cf01a21dd43388ee5068e03941a6885481cb14ac18a857902de03d4713859f095203841ef84050cca1ae42f440d181ea0344796814681a3015c068803d01ea0b3c1de80e5028e0ab4137827504a20ccc1b783a30ef21cac08981530ba2171477a40e5859e00640078ef681a313cc137827104ea15e40bd80e500ca0342072c2cf007a05ec07a83bd04de09d4199836f079e03943438701020a0b842cc809f013a1dbc47c875c85c304641248762820b094412b80c10eb903960bd826f04ea0ccc1b783cf0d1619cc77282f505e615e407a811301ca0b84128814681cb05ec137827506660dbc1e7868b0ce63bc429586c10dd6010c0bd80f5062a0994082859f09520394202835b1cd613aa1adc405083e19121a3c39d0a050b3e01e83a90e390416137827502f604142dd83330d1621f2156c16f02ee1c02140c083044904ee0bd813a807b00f40a6834d0ef20a0442a839f11e10a0601e834d10d221942b7874d07f60fac1fb83f306a214cc140814704be33d4316847b09a90a060bc8146834f0d24425419389ea1faa0a9c09f013a175a0a7c27304ea1a820a6c12f01e30fac1fb826f04e6122c069c22f1b7500f6140803d1cea051a01ec2810ae609bc13a803d0e6e0ccc1b7839f0e961444069874507961a1c33c8b5d048e1cfa069c75107720fec1f583f707e609c413988f90e7a095c1a482d90e8e1bf4279817f1c020534343403d850209bc13a803d0f020ccc1b7839f10b2034c1a4884e81a705ec2b98e010d0e196428880f501e215342a780d310721b1c153814e81a705ec1dc88f905b21f5c398809d0b32046406940f18ae638042888687077209c413980f1107223e43eb8257029b1a5c24782e281e315cc70086870cf22d74069c247101100f601e85bb0d163b8201ec03d05010346199836f1c021a2c3628eed0a0d00f60bd857307720c54132826f04e209d4199836f1c021a2c34386c5007a19e42f881090ebe1bcc077814d02a603d4078839f0fca1f9c1a385111c620d6c2768697055a069c282850708420be427183e2807b05ec2b983b904ca09bc13a861b007a069c06880f309ea24146468bfd020a14140c980d3080a109c01f80211b260ccc2d7836f0b52033c2ec8e01163607bc34384991e0103462b9803d034e19cc0bd831504ca09bc13a86f306660dbc70086890ca2034406a802101da16bc2d885b30cca18f435e82f91de22a14606842516ca138c20587a5059d069e26984df0a09034656e8702807b186c339817b1dca00f408280f30e0500f60bd857307720c54137827500420ccc1b78e010d0e1a4c01e80d101da16bc06781a70b4a046438181ef89ea24141138504834f099413982750f4e0e7c3b186f10ebe045c2c58bfc807b19e41b78021062a09cc13a835b0b4a1e9c1cf87630db61d7c7808507120a173c5fe81ef0842034c01e81a701da16cc2f645a586922122140c75510e205ec2bc871d06de380434586870b7619cc2d28785073e217435f83490eaa1c6c0bd887110a23b9417a82810b7e3b7a35fc7850232091c40645a584e609d42d28113022221743d3880c8b4b1d540bd88710af21c741b78e010d1619cc2dd86870b4a0384072834905031d5438d887102f61bdc1dc826510a23bc435f87db11f2030441e82510502166476f809f125a3bfa35fc2570b32027405486be8b4b05ec2bc836f0b491c76137827506651c6e07987f08e0f13d43f8470386921f9236dc4f50ebd12be25786888d7f1cd416c883c8c27124c309465b87a21c8a32bc0af05d5193e24984950baf20cc47c87d08907189c24145d389261c0a2cec2a71b39164604285d28acf084c0418aae8a6f0634014806b1d0914ce434837d10a914362088024897f244c04840478852011a1d3c0590189077e0ef8081072f11b436d423b86e622620a3c23b028e0b66138827306f5051e16c881d0772051c41480c10f7e095c13a881101520e9c40c8b430a06130c3b5836f021a05d41e68687072e16621d3c2d9102220740a3882901821efc1b982a716be226432d86590fea19ec34389090d6615143a442d98476051c414827104e609d44588819069a0d2c409837b1c721d0c40a88110e361daa11dc23b103a0b640a388290032003c71c80908477051c41483a70a06206416c8081018208ec41087bf0e3a0dcc1e843a785b2020411d88210e3a03043df836f0a660f4440e42d98e3a051c41484bf103a14dc16c83a70a1914de0a38829097e20744588819018208ec5d5827304ea14dc5fa835317f114de25f881d0a66030411d8bab17f514ce0a3882911622064060823b17561efc38e809d06de0e9c3b581710226390225fc23b10421c7406087bf097e0dbc1e8871d028e20a413a853310322d0c28645338e3a14cc1a880c10f7e08ec410871d0792051c41483ad0206092c3fa4533828e20a41d4850d810a1daa25fc71d02fe03043df823b104212545d588a908da175a11dc4bf0475130e139827511a512fe38e84c3103a05fc25f836f01821efc2868567103114360a3882902fe) (q (ReplayFast.packedGroup 6 0x15e4281836f1c021a4c31a8579028e09843ac40d1814603442bd814681a3051c00f850306de130c08688b101a21cac34a870881a30fec1f583f707e614d42b38cf4803f034400f8585007a0064007827104e638e408183d91c0e056c04882e5020a1dc43b783791dcd041601e837f020a2f8c390410586fe041209bc57b09cd04160a38173014615ec08c825f0c66172c314813716ba039c3a240a9814600f40544103803e38e41378273045e03662a08dba81a3007c00c826f001e09cc71c865501a2215c00f8e390b0a028c2bb8775007a20fc1c885410222381c0a3872704322362068c03d107e007c051879f04de09cc71c8775022208bc1c88dbb0a82051c779857b0ace1c9a00fc0a3007a007c068883f10aa1e7c2bc838301b21c9c0bf810307a61f3434980c10c6a098206cc23500320fdc0e58e15028e1f341038de681a3034406c8146820705fc27780870d1a03f428740d986e6376a068c01f028e028c2bd803d10820de411a83fb07d600641fb83f30c4e20cc5ae814b0d06126c31a87d119ea072c1308e150e5503161778b72815313d43f1401f82a6028c06880a911f2007c43088570faa1cbc1dc8119013a05fc27786930fda173c3a7401f81a202a447c865f04a6028c01e801f0776146c062819310821f44327872b0aa61a741bc809d042203f4358867b097238fc16280c302ee1d32062c1190a360eec47c865f04a6028c138827306e60f2c349868f018a1a6c247849505d61c3404d817f0f72173c39e40c589ea1ee40818710803f094c051803d04de09c41398275107e21543e681a70e4e0e0c1dc83cb013a084406c849502fe0f44343868d0b9a372434b80fd058a0b2c0f98517018a346400f8d2281a3197c01e826f01a2030411d8493029620fc42a87cd0e4e0e0c108817f1d7e0f442e680811b6d034632f803d020a052c41f885510ae1c9c1c183cb0302086475f868d0b9a03f4068423b90c2215c11d87d482a70b640548153047e124c24d87d4847f197c01e814b107e215442b87cd0706051c1078de6834f13d43f3415381820b64054865f020a052c42a88570302054c11f879e82a7215c06082150f3d052e0a983730295054e12980a3007a064c27b8840820b152c249886110ae060408c86c68153197c12980a3007a20ac4198837105e0ee41b8851b0fc20f2c27a868b0d1e1a6c36284950f82030464684b31bcd028e01e8273108a02a44328383020a054c0d3886b142e1a1c34486790d76028c40484bb04c9028e0d380a9007a09cc13a87a7055a0eac05142ad8496054a132c871074221645ae82d91071069e0a980a910ca00f4422838304e609d40d388590f4e2d0c40488710ae62ea434486bb1df2054c13a81a710b22d0c43883fb07d60fdc1f9847b1ad9069e054886504e204145a8883902a6060c01e884507060d440d383ab028e32f4343865916be1f5c056859b054203320d3c271020a2d4441c80a9121621920a9c1050152219401e827104e6069c1d6885902a62d44774883882a71e040d388590226054c0548865007a21141c18264834f09cc13a87a7034d099632f88de834f20240a980a910ca1e040ba803d108a0e0c73441538f020fec1f583f707e602246b641058e620fdc1f583fb07e635b40548865007a21141c1817f079a1a3407e80870a1e1f5c47c80c11072084c74f40e584e609d41b68aa506c903461628e9e815303443138839007a211413982750696213c054891310b20a9c1778d4c8153034401e88450696213c3a88627107209cc13a878101ce02a4458871710b102a6068803d0ea21e040b780e51de609cc13a887107661e9c404811101a2189c41c88ad0fae02a412b83bf007a21141a58751109e393c1c940e581a2189c41c8019001e09cc13a810501ca353415382bf10b212fc60b410581a2189c41c8731003209bc00782731a420a9c42c89130f0202440428c0081cb00f4422831d063e319a068c03d108a0064137800f04ea03444388e390f0203943988091010a305c600831d183d039606888711162216401e884504e209cc13a837b10720a9c6a682ef0696213a068c86b007a211413782750a5611d40e68d711a5e0c746b140a390d600f4422826f04ea21c40e6838f08ea012e6b98d3b063a35e201ec03d069a219402587d71c3a0302025c03d07f60fac1fb83f31ada00f43a8817b028e160426b82071bc900f61a4834d01a215e4051803d068e0c541fd83eb07ee09bc1f982710e8e21240bd804b109a0394151843706e63b84344865102a620b424982a71d7e041423685d2820b09bc1398271054610dc0a9882d054e34846dd86d117860204020810508e600920a9c27104e623e41bd87c701b21c8a082c37305a60a9c41688f905b2196c3e340e580ae028c025884d069a03441fb83f307d60fec3a3817b007a0d1c424827104e63b8476c868d01fa03943f0837b05ca0b8c391809b074d039677086870cb20a9c71a81511da9012e1a680d107ee0fcc05183eb07f61d1c0bd803d068e212437a8579062a0994137827104e60394313882d06e63ba41538e010752351469086870ee60a8433c86b31aa2317428c8515080e2d94212804a81cb09bc138844d054503460d380a3807a0d1c1388273059e03443a58737020a196433c834d0e9a0ddc0ba80e50d12171432881530006) (ReplayFast.packedGroup 6 0x2a41ec84310136123c06c839900db07ac0eb87ab0eae1c140368da70f69036600683ed04f601746938195032e1b9c77d855903fa056c1fe876901520f6421880d90765034e1dd811302e21642054c55907da003471c83d903d60e9413d81451b7501761f683f90f7a1e1c02e87d3090e085423c80e30f9e034c30f814501e21f64683838f0151034e3c3805d07f20fb424380d281e3093430f40e587f20fb42438197118e075a071c7870f7a01743e982150b8d01763c3805d0e16021c07280e317ed01760718787032e01743e78ef303ae15041ee405d81ca1ef400b83f91bce0e2c1c4837300ba1d6a072c0e30f0e1ef40cb821310ea1c2c1ee85411de61f3c072875b01120e2c5f581cf17b103963c3819701c621d412683dc81c71e1c3de81970c3e231c0a28ef30f9e038c6f3824d07ba1122071c61f028a231c77987cf002e0fe41c4837300bb1f643e5805d056a0e82069c19703ad03461c58de6818b08f411840c187ba075a048c12d012102a61a687c2814710542038c848123065c294824480970db41b3851d076900f62088276803f0944089844e80330e246f3400f801e02a41398d5504de09cc13a890d1a41003e054801f014609bc13982750032003c3d388b1101a139433a400f801e189c05480a3007a012c272826f04ea19d2025c85d054e20f201ec01f001e189c12487ff054e1fe200cc0a9007a00641b780c50a06034200cc01f04e609d400c87a71006012c13a82730f4e007c5a1876302ea130c08680a30af20f2c34485c504ea09cc3d387630f1a022409c404b8146007c13a827300321e9c4018579015200f413780e5101a142c27281491a610066007801f0c4e00643a282a7029d00660078627009600643f382a70fc1012e42a82a71065006605184f5001e12c4054801f04de09c413a857907961b6434580e30c361b140f78c8d0a0a184420283210652163c2708d1c801f02a400f80a3007a09cc13a804b100e1e9c42b80190cbe2184007878f06f209bc138827304ea235441b82a71a420f2c6ba87ed09ea1d3c07988b30a09003e05180a90096007c403800f01221394125886e812309d46b24019801e09d4139801f0096201c3d380a9014600f400c878f1c7221bc2728d648033012c00c80f1106d0066025827504e6007c40387a710ae00f415380d304ea09cc6a6400f8152012c13a8273003e201c3d3885706f2028c01e877d02260304430800f106e0a9c1a5878f109a0d6433e86731dca1d3a007c04b04ea09cc00f88070f4e00f416c877d0032003c13a80910e5e0214078878f182d03c6138827304ea2352069c34b0f1d0306025827504e6007c40387a710ae1df408980a906f2028c01e801904de003c1e485791a7a0eb4343865901a61f545af883705b2024439780c1010a300c18f86e081a709d413987a710ae23e4774883681a3040c1c781050f090306137827304ea355c69982bf1841012e0258275015209bc30b404b803e012c0608215028d03161c1837910a90306124878c8097030405180a9007a09cc13a81cd018a1e9c47783ab01a2012c23c87b6809709bc13a804a81a313941c640c5807a028c2bb80a9003e09bc1398803101a0e2427284751aba350c6bc81490756142c07240c1818207340a38219041e02a405180c509ca11d46b840c58fb6394c39a40c1803e031406880c10f76082c3c640d1803e086410787151ca61eea062c3eb07ee09bc139824b090e034a054c01f014600f43fd80a9108e0344421857704961dc40628147042a1e6a062c27504e61e9c41f8147018a1e6a068c0a3028e15ec01e827504e6007c3fd87a7107e1e6c068877102260dfc04480c50ace237c10380590e4221043cc87c481a300f40548847003e092c3fd40c582260dfc1ae40a9815214ac0a640a9807a007c3fd82470ee1007e051803d04a60344062856f01e21dc4054814b122620fc1be801f08da11d442185870c4e20ac2e0849b1b3e1f1200fc0c501e200f4068814b003e1dc4489883f06fa0fac1fb8153091635a20a9c1a70ee1052e01e80c5014615bc07888410712052c23d879a829721040a38ef91b6232f20a4c389057a12bc5d440f1814603141c780f1028e05240c9815281e3028c00f80c501e2244c0a58184834f0fac1fb826f04e605142458dba8297139413784f5029506161c781538ade1b5c5ea414b834e34c41398d5507d60fdc15382bd0fc2120c6b841498a2606041c2410586de23c447740c581a2007c3c2803d108e0524434891311de007c0688785029221a4489885d0146094c01e884702961fc4062883d0e0e2d7433e8673020903161dd870704e209cc13a88f90c4e1f6c437822f0aee1a6c33b80c511aa21420a4c01f01a21e140a580a30e0e00f4423825304e209cc1dc8579030a21741b881530d0e1a5c247814905c620f20a4c37102a605243434185814615e41dc801f0fe203443c2814b0e0e094c1398275152223c40c285550abe0dbc41e83cb0d161a1c3628697092621bc64684370989061600f80d10f0a09cc13a8a910abe0612117c49b092a20f4313886e820b03140824153879e05ec3aa414b84e609d4285851b15222172082c34b10a1040e1ca8391108d034609780f1003f007c13a8b430032003c04b80d1003e2d0426140d181a209d400f8b430e0222c43bc817f0146))) (q (ReplayFast.packedGroup 6 0x46408a878310b6209c060809f0b4e03f46e4863103e6151c13040c181ca1ed204fc82700ba06ec37c8105013a062c597886704c618ac3168dc90bea07c404385f3017e078c011803f01a501b602e81bb013a065c04d8b1100ba095c0aa806d0fdd026e02e81bb0c0218940f9854b1cd901b607987528033017404d8019013e1cb4295805d07da0fe40cb8705090a11dc0368ccf048e06ec389409f8a56007c06187190aea1ca40868389030218b435d8e6f01b10066295801f0032030c04f80c081870f742c38d88803300643c8881b024211ec0bf88e8803301742ba8b690032030a04fc05d092a039404f879081a7165c2f180fa8187021c3d140c181ca1eaa04fc475114d007e00f809f0182030c3cb87b5039a1e42061c4b101c9027e02e80c1013a007c1088495032e027c40788a71dfa077c3cb409f80ba030404e801f0422027c24a80d301861d9a069c52b00ba027400f8211092a03c4061c57f114e3bf445186330cc20b1470940c1803e12c40728704813f007c04f80c10e3e1c4c382805d041606ec56a8dc90c56389438c40c1803e027c060817100ba027410880850186169c6e48dd70f2206ec3f940c180ba0274069404781e603d4023409f80ba007c060809d013e1e44069c0851df9027e00f809f018205c402e80910106143c2d38659049220ec5af885a818304bc258805d002e065c006808f0e0a053438c839716d5027e048801f013e01743d4801e813f15c402e87250e0a14441c084770d5a1b5200fc05d0296027406980c1003e027c09587570ece1604738412b82fe01740ab81750412020c28780fd0d1a18c45a98263104e1fcc28f812a82af01741bb81570f2208346f3409f90621e8c400881b0122027c42941758f1602443ce415782fe017404185c90a1d052e06980c1003e1bfc394871301221c941bb8705028e379c38c40d38182005c0cb800d011e034c08281d10e090416129805c81a7034c060801f00ba1bfc38f87290e0a05d408881bb15aa18042ff868f0c4639b42a283d281a7030400f805d01a620c43d18777037605c40418ad51cca143a069c05d013a0304069876d101e1e5c2c0823e81a7034c2e3879081a701740dd88a515aa020c6e48e190ecd0306060801f01a61ca42e3871881a7017406980f10b8e219c418824b10021e8c0dd87b315aa0a942ff83a10c46390c42940f180ba203c413824b0fe61e440dd87b315aa0a942ff83a10c46390c40b40d381a61fa400c87dc81a7017412b80d3103620c42ba83bf09362da445186330c5618b43308dc90d763a3456a814b100203c404887a30a16214c0ec86971d8a0d54082414b9e0213d443140d38b8e05fc02e880f01a61fcc0488791102e3bac1ba86870d1a372407e8ad503b23a7a069c82300ba126c09085730772095c27a86dd0c0618643c840c180ba026e0a3809a803f030400f80d310da1cb43bd805d013a207c2ba823f0f55034e00f872d01821dec0b8883500ba1eac10480830a1e169c6e48ad503760924402401f8182007c0cb8017001a023c06981d70eae1c140f5808517ed034e00b800d011e07ac2c383f9032e11b429c8541056a0f6424f816d02ae0914069805d02961bfc38f87130e761c620a5c05d032e021c5f481bb0fee1fcc04f87fc81a7017412b87050eae1e7404e814b01a507ae00b800d011e01740cb81d10137026c382401f8182007c127809103d5007e02e801f04a7082404dc20d0f21007e0608017001a023c127809100ba02740ca8197164a32dc6668cdf19062fdc0ea879d0eae1ed43c8809b02e2007a0f5c05d0dfe1c7c3998725112607aa060c197118e094c71c80c084a71c143cb8791039a38e43da41cd80ba08342ba8b69114618cc31686610d762d7c746879d058a0b0c04881cd0f1509461c08880847f020c1098b74839301fc23481c8813f027c109817d010e39c415380c30a8e3a442d340b7816e006a11ec57508f61a0211dc0d505f508e66df87a6808f3a3c023423788860f6c220400f801e1162118c00f1d6d08be0078520845b003c473411d801e0472115c00f05a907f60078b7a83eb003c6f4401b801e006a0f7c00f07fd0316317862b0c36188406241d183a2073c73b41d198ee07445eb41ed8abe13120f5c37d0b3907362ba8ef8837f105412c41a7830217ba0c9c07508cd02d600781e900ba02d20c2c33303d9056e25282e882a7374c79a414f894e320a0a6c05d029a0834108881e829b118c02e40af815e35fa0a5c78901e61ce20a4c7f302221d9a0a3c05d040e082438c412d9e422a2a090c50b0a22144c095410d84c6228c39441058c5637243198257013a05f40fa822d02a902a622681b680db005c0cb800d0d69017605487dd00ba01b40548197032a1b9c40f857d032a1d044118ed91dc2015c3458103836e1b1421c40a99c3a01b204dc2290f1101b6036805d015220c4081885f09260efc0ca81971a4e3bec0fe87290abe026c0b082450fd2200440d8255032a065c10c857f02fa337c6668cb7046e08e4114822b1b51040e0ca81970dcd036677c8ac901b103c60cb812081c705f430940d98e4a024438940a9817212b40df406d832e065402e81fd1df6056c04d8559091e1b9c69383fd07da1da4054843107b203641d1806c81b301746938195032e1b9c77d855903fa056c1fe83ed0ed2) (q (ReplayFast.packedGroup 6 0x92401c8117010222b406380bb036e068c25881e905460ed41a7828d067e08e4088816b02d2247c472890f047a248a0b5ca69148210ac11e8a6e82d30ed40b4896f1bb628ec112896282d3289c74081848223190c052866b0cba2a2c2f185df0bba168c304858f0002044411b80e712c213c44af41678a4e07ba0afc31f0652308a0abc53f008505460a183d70311051e120813f049d042e0858213042a236a089c883042e259a084c1bd031d02d62d0809301fe01c204bc465008500e601c806700b202d404b8112816b00e403381b7012e016459682dd034604640848095048e093408080b48217232c10b8a5a816b0a8c7588df506960d2405a888e815f042c10a8146812f019402c80c9165a02bc01b8096815f00e420e8b2d036e06ac0d681e900ba394c0a8801b0546023400e8e1b032610742018e1b034602ec12d81e90342055c0348eb1015e0d3c11a8de311920c5426483511b660c0c1b7815f03ba067c15585db18ae350c3d88d13019e089a0afce63194a057c6458c910d9619b4217415f997e00f4320860d043e376c158892e82af37d42638343067e012c02185890a5631ec0ee815702be0aac2f38d3682bf055405241579a86357415d8d7882ab0ca41938d3a82a30a8c70d81a1027a037c19f8df5069e02bc1838de2829f13f4021414d80f207fa0a5c25b03ee01f4581801f002a03fa0a4c8b5042e288201cc059007206c40ff845300f1051e10b88c480ab0c9c6014039807201540a380d28213084c10a8108828f106c555407d848201f4581412d8426085400c88b8816b02d410b8a5309e2296a05ac8cb09e2231201cc055007206dc0d682a3025a01460b08165016a1adc028412d854601640a381b7035a096c100814900da04b41a58df508a63ac2096c1890546052c29c853d025a010a0a5c589049e0904121801f0086048427e4149849a12220a3c0c900ab01540828138826714e429e804280ab0154099813995d61222099cb2d1c36114c581412d868613f2095ca2104162782094c15d02ce0332092c20712ad04861a282a28233046410a85bc823321dc10b891680970d2419f804b0759013e0d18005009d045e01b84a3165a025a08aca3d146a3ba451d409781262e7404b4113965a2e52088c21f1d0208da086c0ff003d042674088b8820b10342434101806e024a07ec44d0cc503ee032859481eb105c55540f193f6082c52c40cb82ba059c06540e583ba074c63c40dd88262d9a06cc449029d034e72b808103a2320c0ea8ccc818b08bc1b540c38252049400d409b81363b4a060cee11b56098a05fc4111bed02e619486851bb200f2052c0a5017231ac1918c5081730c5c18c8c58814b12f463740a18172368a009c0130d3d01c60098070813b004c26c404f8026013a04dc013163d023e00980dc8093004c024406b802630ca021c0130ad5007e0b5801380d6004c1508b85080e0a645b18a8700ae007c5bf83c1078a0edc56d802f01360d3c18a832b04ee2e445bc86390c8218f426780d50b1a19942da86a905f20f7c07685e9066e044c0b781090b6e19e42cc8e3300860b6c322406b969a0a7c009caf3003e2dfc009806b05960aac18a8acf171501ae0508013155a2b2c155401395b62a7c011818d0142007c5bf83c3078e023c56880a515762d24135806b013a0cac5ad8b4f0826035405f8b85002604b205fc3c707862b445a4826b052e2d140208ae70a6d0276050809d011d029600f8af916fd023e00f8b7f07820f0c6f0831506620cac55d8b5716b637345a78dff011e03542f08ab70d522b5a04dcb9101362ce2050c01f16fe05a40af80cd1985027e19482aa813b007c5678b7e81371044235406d87ea0fa4243401f803e2dbc15d8b4d053a007c5b782bb169a01b414f8a9e80db2b6c5c2806d003e2dbc161809d01360c545c88b7906a603541ef866f0bca2a2c579409d865a026e7548ac4803f2b4c00f4013807e01040094091800e1b32047c4d1166101b600f8b8b05822dba00fc3c3078e372c5c582cd158900660bc8e81061203cc0d184370d5e3cb200bc3991c0d003602e8019003e1ccc124824d0e321c4c37f870502e604440a3800d0c4a18cc7048e6c801b172c02e806d014202940a8801f00321ccc3828147049a1bfc1248713022206ec38c8173002e003404786ed0316065c12e870f0c5a03142fa8221044602445e9813902662fc40f2802d0b2614b2048c01f00321ccc382824d01121bfa036c01f00321ccc3828147049a1bfc1248713022201740dd871902e6095c04d825d0df61c3c31580f31b9205542a881f2803f041402e809d003e005c006806d049209340478091013e02fc3ab876103760304451862b1b92375c3bd8583010e17cc2368d88818309342bd877e817f01b4124824d002e0034047809f0122041406080bf0c66097205fc2490f1604441268091002e003404780850b56172c02e809d04ae04cc05f8ac302aa040439c40c180da09241268017001a023c04f8091020a0974319808300ba16ac5ac409f8122041402e809d04ae06540cb879102921d9c3f980830376026c5598be717be055411487dc812305f40b8876680db0064036817d104d01b600c810500da202c048824710b61e0c08987b50106209c12e86330b960dfc09c406d80321ed4082805d013a06ec0368111022e) (ReplayFast.packedGroup 6 0x17dc2fd85f90ce61a3c31880650366045c45680ad0002166c0668b9d1bfa05b42b6825d054600e413e801d0cce017c3c9891514aa3bc4522401d8002023c30a400180020164038801d0b2a014c0d981fe80a7014c000807101e9019e0798f1517f901760f784f901f20d3a029c06700ba01c400e8001023211141a5834d111e014c02c8001036607fc0c98071003a0b7402e825b086e04b40a484f500f22bdc1fa84fd008615b42c2850702161b0c23d842280f3007412382490216111c089405d803a01c416e80af02320d7c00e8001086e04b40a48c8d0d921a3c770405380e20074331403b848a093a00fc2450a46059a00ec06501920074000841700e204140328071003a0204000841700ba0164222829703420ba433384890a7a150470380c5049a014a00ec06501920194000801d00b206cc09a401d80f20004038803b053a30941a680b1003e00ec040812b01e60bfc07f8145011a01f400e810880f301c40948c2506be01e401d8001086e036477081931e1a1a2c362850709da092408a407d80ea32747864071889a000202ec05d041601c203cc8af042a082c4fb407180ba081c40f406b8a52321a029c0e501e2081c035401f840e085400c89e48003000426080fa8003016400f853d00a600042628594809f050405a401f809e0004029848900b206c413c806100c622ac09f843b098a156c092805700e2007c123807901a5007e006824f0222062403e845f12fe007c0778ed48223030c122407180a600042448059115604fc027827900c613142ad856d024a015c7658ea1048a093c0a0809305e201c207dc04f000203ea029c065009f014c260805300b2080c00081b71e3a013c151811103a1013e0a18aeb009d04fe5ee82130551013e0008143012a0acc0a0813f009d050e02984c10192050c1268183000204fc159804f809e06da0a1c0530286093c0a3c583000613120a1c0c90002014c7698e49049206dc093c2b3035d04962aa81ec82430d041a740f1941e255c50582251425039610a820b01ca03c44fb822513e9045602c85890085014e000859500a60322058c0b1147e081c50240ff81ca04944b340e5842a082c4a7406b9e4e03c2029c001036e014c2ca80e501b2068c00280010a7214f40358295030604fc02740e58912014c06c40e19e3a0a8a06bc53b02ad014e00085950192014c000807504920712029c0010b2a03240db800116260fbc0a38f0f0b2a06bc029809a8163085410589f0811f093c1da83b106561e9a039cbd70556300201cc2a304fa031c4b5891b14ba295c06b838b148638041a4868b0baa292a000c0390002130200ec01d064e0c946a181dd1931007607281551af1000601c80010dce06c400e4055864a0292028c0a50652332a00ec0390b3600040698039000237540588e151ba604043338055049e051401c84a3115600046ea86e7035a058470a8dd3098a0a8c07f8555067e01441a4836b003a023c127812f0c8602940e78cd119a602e466d40558072000437381ad1baa05840f4805d03fa0912000c0010b3600e2007c4f909f607ba000c039098200040328063001e01f42368039094622ac030805703d201740d88eb31b0e01e411881650162091c06f805506020c1415c82b3076203842b680730426048452b896504a22932039c3b100e6029c43d850911a101ce45e88c31dd2231202ac07d007200040d88d8702ca07a402e8063094608c406f80790486091c0588065001e117c4558055091601cc09383e9061901560f4805d00c600e4251823100ca0c2c25188ab018e13142b6811500aa05ac109896314760a0451e4115822a084c053887b0f42221a08ac3af022a04864b78eaa822b245452b8965143e111c52a400f84da091c6c0400180721304000824d001e044620d8ab0801f0004123826d00fa06dc0fb8ddd16060024007834901ff0a8c7588df4801f360c0078038819f05ec43b400f894622ac5c3825b098a0a8c7588555069e0cfc0908a91003e050c007808f80aa084c08a405590f222fc6e788cc801f190c05281db02be0154604400180721304000841b08be09fc01c40018072128c455807d04b606dc0fb80010312007c0b4831502de04445d081ab0692052c07f82350492023c199836f001d020e46082d0801f031c0db81ad034600e425184b103d2017426282a30ada155c13e8df509ba0b9c00782a50802033c0b8821302ea24644708911122a241c04184f3046505d610981750ce605cc5248e59144505d610986530d16380463a8a5682e719cc30d8ef1095505c610f8ddb10f6235c00c88b682d300040db81f70072128c455818902d105be29c8243049d05a603e825b003e04841a74111812a000601c8e490002032207cc09d066503860f4805d04b60704121801b0086037c180830709f9000622f81b904da000408840a792de376a000c315049208d401c8117010211b445680c7017606dc25184b103d237f41a482a304fe071c2b6827d1bea100400e80a71e320d44067821f04be18bc31686730bea079c155819f0bb6178c2f085dd0cca168c354858f02de05a43658d151776313407c83df01c200020b4c33902d2238c4938e75124905be11b8d411e0634420b4c0191dca28a45158e7512b9033e302860b0c0e033c31f85dd04ee067c64c8c8b172630b2088c26d08be)))) (q (q (ReplayFast.packedGroup 6 0x114c0ab4043801e06d403480610362009c25883350532010a030c0a318fe1024675404380f201844f185db0bba16342c7804319e2369465c406180c2321203ccce11966369432486a309c233aa039ccb719ca320c67780eb13c501a6007805900d206d44558001098a160c2b68125004e0cd403181b100ae0a64039817b00b211b403c81e9019a05340b282470142020a03cc00100922cdc33f868b0d121b1435d807909ca0384074407992023a644cd4073800223dc4e08e99132101a61a4802680c332046398b0f09c1012600085b8804f0124013800f069e018c0d880610b0a15041ec815d0492055c02780ac80c31224024c049004e003c0da834f1c7222ac02c809500e50126013800f036a0d3c45584a100b212742b4806300c2003403c804f015a01a40a88048804f009c1a6808f0a820934199854100f5023e013800f036a120423f827f02e201ce2a080ac804f0d340138488808710f427080f6804f003c0da829900c606c418a80af022e009c02780ad000202dc039812701f604c404d83f11a19009e08b831519860cac01380e5025e023c078812a804f12c40008117023a009c59f843d0d461a9431f85e504ee066c647403980b2198c12d8042804b043c012400f801e04ec12481530a7a150407183d902ba0d2c01c824d029500e62a085390a7a223c331805900723ac404e40e38276003c0a9854108da00341a7813302ea1d9414b844b020a038a099c66304b61504447805900720d0409941538276003c126834d06921504199807b80f6052a082c06d1b5a04120a5c095015901ee176807a8277003c24440e381c6069c0678a3c81c73c4c0b58e1d02da038c466407b80020b7409d807b043226b44d484e911e504ee00082dd135e265c083c01911f903862a48172819f05fc06740af808a0aac577409d813a02ba03dc897113e21cc274889a801f01ec240847f089a003407081b70346001408388ab069e003c0994107889a128c0a940e180f6160c6cb844d020d01ee226817d0aaa15642c3807b05460acc1a7828d067e03840db817915461852070c2b3000206dc0d18179154601fe01c814a80f70d2418a844d02fa161c0db80e100f6014422f807f039604ec089410982122eda09dc315048e025400080730276024e049810d113a22820bec44d054613142518f1d036d05ee4e3838f13b105e6460845d1e360ad20a5c14b11ed03960728c7f18860fc466e40e585560394644417585460d3c19a833f0c2e34046418bb919f2337c4f48cfc825701ac1d840e585560394615407b82ce04ac151404980f60ad400a804882e715bc2974153836202ac2d680e0827f04fc4b7897506fa25b2095c15301c1026e0958c9e8123026c048413f871604fa025c34b009505c600e8aea82df27644e68381128905b648e8a610182298a0b5ca35147e0b7c51e41699366326c4ee4167888a0a8c21a81b681c303840db4165998a07ec6a3416186fe25120afc0851129055e02c814d0cc5055644d89d5043226b20a5c9c113222ca44e24147933223fc36c89d6823b34b4650811d0d9d003e2ab800e827f0e5409f402d828e0c9c18c8c6080530a7c0db40278052009c0168bd6805330bc0148bd08293051c6af832118c5051e6338d65063635aa0a1cbb9190633bc25b8cfc822f045c0df8c99080a32520a0c5851c0d04fe1bf8a74817302e4647850d1949014602882a2827704b405e807280f701ec554412d976a1b3c5de40b7989e1b3c61740b3816602da095cc8f05922f5a093cd2b0d9e327a057c30d062202bc1474123899e11c208ecd2d1ac20c746b741198a3a136a08bc1bf082610246a0411582460d9a007c55d0ac615940074093913602144a2404f812a024c008804e8227320c1558ce4822326944be8b5f1355043649d80851121033625180cc82170224043888482130aac5d9410584560b8a07fc61d0a6103ee3678bd70592327a052c06b075d01461738df4807300e4052832700a103e659a83f511d503de2138cb4812f118404b40f586c20c3a079c13301ed03c607881c881d703ac6d240f19d9a131a077c55f000600ea072c02f18f902e60008198805f00bc05c40cd9df608c2062c0010439005e2c28016814f349c006408d86c20cbc1f382b7002a0fa4189406999ca33cc15f8bf680ab0b1c67d40518636015469c4039999601446f780a4801f003c021401d81ca00e400e81b3028d00e60c3834d069606c40d98e491c8e0324754898e803b039400e81b10366392406481a1024a00e42518b9d022e0a8c13e80cd011a03bc03486671bea0d2419f836d014d01a607281a3003a01a406289b302e61a2c09d40c59d020312077c88b136100e607281b1027a068406480391c91039622680e4819b033447d40e580ca06da066c8f3120239d446e40c58f5e266a046c9ad13ae00644ca408b8116023400d40c3938e270205ac0c5016a271c06140c5816a376c06140b1816223ca03cc11d00f1029e05a80a70187276447d89c10bd6251205ac9ad136223cc4d984f1134d02c6073893a815f0054554404980920432056cbf719ca0b2467d407d852231fa03cc0c3049d01ae035824e80e310b427e40538a72116c245401d80ca392c00e8e15089a06dc0d0813d0982051c01cc1a3000a026c093401d800206e4724846d1c96020476581e51be6) (q (ReplayFast.packedGroup 6 0x7d2004c0090d550096004869a803f33fc02a8ce48017306c25a8c1c80132e3c004807b00ba2d2a004c03d00562b0c5c7800b169600dc0048b7705ee19a43268065028a2c440378b3b16d9002601e802b1586002c5a58037077e0eec1de83b900120cbc06183ed003e29845338a650616009200fc00b169600f40158ac3065e0efc1de801f0696297a00fc32f1b2a0d2c01a831100b60d8c06d818700ed002e01e8b8f003e2e240158ac315e200c45bb800b028a0af45b68f1707ea191c039400b857a2db41b08dcb0016056a018c03100c20bda01ec01f17122df401e82c7169500f65be803d003e2e245c7802b15860efc1de803715b2017c13d8af108322e0c14f8293153a2d84545804100cd017e14e829f17060eec1de8a9d065a0a4c5bb812316c100f600f8b89171e0c8c5a58af1007a0a7c54e403d853a2e0c011829316c20a0c292864a8057007c5c482cb16960a7414f8b83153a2bc4149802b119e2d82015c1e1160d007e5c7801f00f62d2c5618ad90056115c5bb82bf16da011c19486390b1a00f45c182a1052e017a01ec02b007a2d8400582c916f901ee14e829f05262e0c54e8b610506192c2f28a8b15e100f601e8d990505017e5b0807b1539007e025801e80bb0ca456c401f82722c9400f858700b2396a00fcb25003e000400e83bf077226dc6e98b36803f2c94765805f00ba007a02fcecb00020efc1de83b9136e017c4e4407b877e0ef4142405b861a0c441cd8646806b00d4186404d9516008c0264005800a016a001c0050005013e002804e80f3001404b4077800a2c02039c32b11d5004e0098d53057635a2022c10b02be006a01cccfd084a33ba002c045000a00e2022c29d00732c8c01c808104cd00e62b0855b0aca01140658038808b011421b8288808b2c8c022825b04ce020406580fc808b2cac000804515c22bd43d68b9a802b02f460e400b867e0cac07a8015055d0026046832f04f6002400580f880c3103c33786650bca1ae4030819c80cf176c2f0858d0d520a2c1f0852c80cb01d46cd406188f617a202ec4a31d39009e01383c900c1007e00f848880b716141a5814e806700cc03b40298a82160c0148171089a131402c80ac80531134240832d0b060074006822d087e1312002c005034600a2028c5871bf9012e02580650251012e0328002808f0ca405f403b8d4e13841438f0b0322016a012c0b31c55007e124826c8037237400d89451b9e24ea00dc34b1282006c49d89491d3a00944a3893b01460864729887e8037237400d834b003d006e4a4801b1289007e01d8945003e237201dc9411292237402c893b004b0a6c1a6893e803f252400dc059018224ea00bcd2f1a420b046954013858e170a001c0c9003606840d9801f053a000c09a82491e1a093423e808101760a5c0098699002e009418a86170242027200bc2e90282005c2a08dcb1b79004e09a801d0176000405b80a30026029402882ff01ce019c0238c5a802702ec0c3814105fa005c2c28541015e004c31d803a803f007c06440258212043c012807c803f006c222844b003a122414e863b00960a5c00f812f028a1d94072401f83420074244824f0c3e007c0788dbc8097006c0d9829d000200742448445089610dc05d829700e60514025805100ba0c54047404b80b204d405b8001069a0d2c057801d0176017404d838f040a012c4d9407380b2068409a8001003a122431d80bb049e11f430f801f16260fd403980b5062a0142039c0bb069a0d2c0578311007501765e28c9f0132020a028c12d013202e2025c2d7003218da01dcc390cd600fc07f82910cd500b601681488037006c0db803b0192051409e81a1012202ac0d783ef08662c4c06b806b035204aa01dc01b0075010e0288cfc807706dc78e813d0342032400e80bb012202ac0d780cf05d20fbc6df8b1301b200ec12682490282382c03980a100f60e2c051403b819206dc0d783ef16263c7405582e91b7e0f940ca813d034202ec0b3803704f61ba41a6807901be022c09f80a0803700ec0db81ab035a2e740d080c9014e11f400d80370086092400180d71d62386c2638af707ea13f402582a2808737045ce83b5062a044c00e84890002010c4d78947034a275201dc0c9003a033401d405199062ee43718cee807706dc0d581ad173a0324053847d003600dc20e803b0492000c7588e1b098e18540d18dc100020a8c028833f00fd00ee06480b11b822e740d080a7003a093c01d8589038607e402e40c3865e09ea039c0c7003a01cc1af80c2819b033424440cf815606bc21980f2819b0924001826d1c35030e03d85c707a63af4088407b930a26dc4e6807b1132267a03cc11500f1006e745808b0036071c03a80ee80ff0ccc03f40b18abe064c70d4067818e02c41c8814700ce05644ca40a38002028c49d40af803a02ba05bc001003a11ba058c0010162083c2fe40af800201644d389c3026a083c4c040a5803a23f408d89d4813b1d94077809c814712344a340a19ace2f146a386e3193d027606b80a4813731941938d70811f05ec06140838dbe020c2078d788107104c36f407b82c2273203ccab500d501ce4d8894901a2275a034c9d302dd01860d380ce804f069c01381771189010e73182ab0675009e0d380cf1229003e013800f0532010c0d8833500e5010e00780430362) (ReplayFast.packedGroup 5 0x252010c04b1129007e0258872803b012c44f4019800a007a00bc0051c91002e5eb800b17a2027c60f400b97ae300414e8c1b17a2300400b86910bba163c20484370032302c2708005001500661498c00802f008414f8ba4801f15fc01b89b08017002c0044007800e06cc00480011976001c647800f03d200140da863b177a00fc011860f08520a5c68d400f8012001c226800d8096198a003c007000a34ba003c46d001234b42608040800b001c1268005009a2ac2002c005000e093458a800f0836003400c8e9d0086034c004801d002e012401e81a30051010e008800e80330014226805100320022014c29f0151001e00280291d3a003c003801d012a106c558804701a6010c03580688087010c60c4029801e001c002841b0435001e0078005083600a42c1827b000e018c0548e5b1cba02aa002c0050096009c0044005800a013620d800e800b0d5c02984890f9201b4002404786620ed2021c02b0086022404940439106221c44e8888801f012c0074041896a000401dc997135e041c4ed403987ea01c403c4003800600ea00bc0170007000c05b40278072198a00cc001003237144eb401980721134258800303d2016426280270ada00040208019067a23ea020c9951c3a263200cc0010032047c4d680c500822ca45c68604807b00f44ca8e81135900f6594803c80833b6401ecdcf131900e600182dd000200dc0018039004e00ec01a8019135e2a545948ed90d16068c02b8102806b000401a888c8077000471088fc807300040aa400380b204d40d88002806f15ec2bb89ae806b263410c8996806300040b440258002002662280371a02320c01a8bb9004200c41768b21082603742ed85dd0b1a163c14e8cfd052633bc0048025009900de6228c8319ca278c2f1863f008e3402012c1631e160a1c27084cd0996140477284930049002601a8bb919fa320c54585dd0b1e178c2d185db0b1a1024011818d00620bb45908cef0072010c13486a7050e13842ec803b09fe140424b845108aa0022018cd010062320c06e8c448063320c01b8031188900de20980351772008c2f086a90bc616cc2ed866519f2133c01b8315066231142488cfa806f33e401a8bb91a02133c64180230826311406a8321006e176c2f185e10cca16cc354823b01da17a41a8812f070214ac1d98cfa806f311464180dd1a0100d614f8113053e339462283291a0100c667c8ce519060c7c155402b810a021c00d4011853e000c0088037009d0046080807500220cd414e81b705260d245d18ea907ca06bc06c814300b22cb2012c6770049005e00086e4802b005467f40138026005a006c01d001a))) (q (ReplayFast.packedGroup 3 0xba005c005049a008c01483a306de009400d800b008200ac01f801f026e0072014c34b049a16141a685430232008c005802d0081004e0098299053e00140048dbb00b2003407881b103fd004e14f8005006600a400940278012093400c4017802e009a018c0170075000e00b8002805f005c01a4019802e00c2006c0170019004600b803c801f005c01b40078962003a000c0170046093400c8001025e00140088031007611d468b80071ae200bc6324019804600440a28018804f012c0134035809600d2018c04b0061010602580448067012c019403f8096043201ec04b05b900de025888e8053012c66140238096) (q (ReplayFast.packedGroup 1 0x1c0018387004e11d400a8021003a13947824007800a00041a5829d052e1b4c6dd8ecd07aa00e445d40038062002c00d800700220064007800306d2) (ReplayFast.packedGroup 0 0x4800d002e00940188001069a004c002800900b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22082 : (runProg 6 (evenMask 217) (s22082,get4 s22082 0) p22082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h84 h86 h88 h90 h92 h94 h100 h102 h104 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u122 := (R u94 (R u92 (R u90 Z1327 90) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22082 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4498,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1179 u88 88),Z5489,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2541,(R (R Z6994 u40 40) u104 104),Z2541,Z2541⟩,Z3542⟩,⟨⟨Z247,Z4753,Z247,Z247⟩,⟨Z1783,(R Z5872 u124 124),Z1783,Z1783⟩,⟨Z2790,(R (R Z7206 u82 82) u88 88),Z2790,Z2790⟩,Z3739⟩,⟨⟨Z567,(R (R Z4951 u76 76) u86 86),Z567,Z567⟩,⟨Z2113,Z6260,Z2113,Z2113⟩,⟨Z3082,(R (R (R (R Z7551 u40 40) u88 88) u104 104) u122 122),Z3082,Z3082⟩,Z3980⟩,⟨⟨(R u15 Z768 15),(R Z5320 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2358,(R (R Z6642 u40 40) u104 104),Z2358,Z2358⟩,(R u63 Z3274 63),(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4544 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1247,(R (R Z5605 u91 91) u96 96),Z1247,Z1247⟩,⟨(R u49 Z2595 49),Z7023,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3589⟩,⟨⟨(R u15 Z314 15),(R Z4798 u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6006,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u127 Z2840 127),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3794⟩,⟨⟨(R u79 Z647 79),(R Z5039 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2146,(R (R (R Z6373 u40 40) u88 88) u104 104),Z2146,Z2146⟩,⟨(R u127 Z3162 127),(R (R Z7741 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4024⟩,⟨⟨(R Z889 u26 26),(R Z5360 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2384,(R Z6713 u74 74),Z2384,Z2384⟩,Z3352,(R Z4297 u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4660,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1481 94),(R (R Z5736 u96 96) u124 124),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z7080 u74 74),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3641⟩,⟨⟨(R Z375 u40 40),(R Z4853 u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u38 Z1932 38),(R (R Z6074 u40 40) u104 104),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7363 u40 40) u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3858⟩,⟨⟨(R u94 Z711 94),(R Z5082 u86 86),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u108 Z2218 108),(R (R Z6446 u89 89) u122 122),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u94 Z3223 94),(R Z7767 u122 122),(R u94 Z3223 94),(R u94 Z3223 94)⟩,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨Z1063,(R Z5399 u86 86),Z1063,Z1063⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6847 u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3445,Z4340⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z4712,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R Z1630 u30 30),Z5819,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2738 113),(R (R (R Z7152 u40 40) u74 74) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3686⟩,⟨⟨Z460,(R (R Z4910 u76 76) u96 96),Z460,Z460⟩,⟨(R Z2002 u40 40),(R Z6158 u74 74),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2968,(R Z7522 u88 88),Z2968,Z2968⟩,Z3882⟩,⟨⟨(R u79 Z748 79),(R Z5126 u91 91),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2326,(R (R Z6575 u40 40) u104 104),Z2326,Z2326⟩,⟨(R u127 Z3256 127),(R (R Z7820 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4142⟩,⟨⟨Z1095,(R (R Z5432 u91 91) u96 96),Z1095,Z1095⟩,⟨(R u49 Z2515 49),(R (R Z6925 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3493,(R Z4440 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4508 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1185,Z5499,Z1185,Z1185⟩,⟨(R u49 Z2545 49),(R Z7000 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3547⟩,⟨⟨(R u38 Z267 38),Z4767,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1789 u36 36),Z5954,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R (R Z7214 u82 82) u88 88) u122 122),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3759⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4988 u76 76) u91 91),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z2121,(R Z6294 u88 88),Z2121,Z2121⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z7563 u88 88) u122 122),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R Z3988 u86 86)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5325 u86 86) u124 124),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u38 Z2362 38),(R (R Z6647 u40 40) u104 104),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R (R Z3316 u96 96) u124 124),(R (R Z4262 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4552 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1355,(R Z5639 u91 91),Z1355,Z1355⟩,⟨(R u49 Z2610 49),(R (R Z7038 u74 74) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3613⟩,⟨⟨(R u15 Z320 15),Z4806,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u38 Z1874 38),(R Z6026 u122 122),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2849 127),(R (R Z7282 u82 82) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3823⟩,⟨⟨(R u79 Z658 79),(R Z5047 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2156,(R Z6386 u88 88),Z2156,Z2156⟩,⟨(R u127 Z3166 127),Z7746,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4034⟩,⟨⟨(R Z941 u20 20),(R (R Z5367 u86 86) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2393,Z6729,Z2393,Z2393⟩,Z3395,(R Z4301 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4676,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z5741 u96 96) u124 124),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u84 Z2686 84),(R (R Z7091 u74 74) u88 88),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3649⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4857 u96 96) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u38 Z1942 38),(R Z6098 u122 122),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2912,(R (R Z7381 u40 40) u104 104),Z2912,Z2912⟩,Z3863⟩,⟨⟨(R u15 Z727 15),(R (R Z5086 u86 86) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6540,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u63 Z3237 63),(R (R Z7779 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4100 u76 76)⟩,⟨⟨(R Z1072 u86 86),(R Z5404 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2454,(R (R Z6867 u40 40) u104 104),Z2454,Z2454⟩,Z3455,Z4349⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4720,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5845 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),(R Z7159 u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3701⟩,⟨⟨Z474,(R Z4918 u76 76),Z474,Z474⟩,⟨(R Z2028 u104 104),(R Z6194 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2989 u26 26),(R Z7527 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3886⟩,⟨⟨(R u79 Z755 79),(R (R Z5146 u96 96) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2344,(R Z6600 u122 122),Z2344,Z2344⟩,⟨(R u127 Z3261 127),(R (R Z7828 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4147 u96 96)⟩,⟨⟨Z1129,Z5447,Z1129,Z1129⟩,⟨(R u113 Z2527 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3500,(R Z4454 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4524 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1192,(R Z5504 u124 124),Z1192,Z1192⟩,⟨(R u49 Z2549 49),Z7012,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3555⟩,⟨⟨(R Z295 u102 102),(R (R Z4788 u86 86) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1817,(R Z5978 u89 89),Z1817,Z1817⟩,⟨(R u63 Z2808 63),(R Z7251 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3763⟩,⟨⟨(R u15 Z621 15),(R (R Z5006 u76 76) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2133,(R (R Z6323 u40 40) u104 104),Z2133,Z2133⟩,⟨(R u63 Z3127 63),(R Z7594 u89 89),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4000 u91 91)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5345 u86 86) u91 91),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z2366 38),(R (R (R Z6652 u40 40) u104 104) u122 122),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3321,(R (R Z4270 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4634,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1364 u28 28),(R Z5660 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2633 113),(R (R Z7047 u74 74) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3617⟩,⟨⟨(R u79 Z340 79),(R Z4811 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1918 u102 102),Z6042,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,(R (R Z7300 u40 40) u104 104),Z2859,Z2859⟩,Z3829⟩,⟨⟨Z689,(R Z5053 u76 76),Z689,Z689⟩,⟨(R u108 Z2173 108),(R Z6412 u89 89),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3199 u30 30),(R (R (R Z7753 u40 40) u104 104) u122 122),(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R Z4044 u124 124)⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R (R (R Z5371 u86 86) u96 96) u124 124),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R Z2398 u102 102),(R (R Z6747 u74 74) u122 122),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3417,(R (R Z4306 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4692,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5745 u96 96) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),(R Z7131 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3672⟩,⟨⟨(R u1 Z411 1),Z4890,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z6130 u74 74),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u49 Z2921 49),(R (R (R Z7416 u40 40) u89 89) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3873⟩,⟨⟨(R u15 Z735 15),Z5094,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2295,Z6554,Z2295,Z2295⟩,⟨(R u63 Z3244 63),(R (R Z7800 u40 40) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨Z1079,(R (R Z5410 u86 86) u124 124),Z1079,Z1079⟩,⟨(R Z2478 u40 40),(R (R (R Z6894 u40 40) u74 74) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3462,Z4356⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4732 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5857,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2761 38),(R (R Z7171 u74 74) u122 122),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3716⟩,⟨⟨(R u15 Z513 15),(R (R Z4940 u76 76) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z2087,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2087,Z2087⟩,⟨(R u63 Z3023 63),(R Z7536 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3902⟩,⟨⟨(R u15 Z760 15),Z5187,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2349,Z6622,Z2349,Z2349⟩,⟨(R u63 Z3266 63),(R (R (R Z7832 u40 40) u104 104) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4164⟩,⟨⟨Z1150,(R Z5457 u96 96),Z1150,Z1150⟩,⟨(R u113 Z2531 113),(R Z6945 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3519,(R Z4468 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4536 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1202,(R (R Z5601 u91 91) u96 96),Z1202,Z1202⟩,⟨(R u113 Z2570 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3572⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4794 u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5998,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u63 Z2821 63),(R (R Z7256 u82 82) u122 122),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3771⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2142,(R Z6362 u88 88),Z2142,Z2142⟩,⟨(R u63 Z3138 63),Z7733,(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4006 u96 96)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R (R Z5350 u86 86) u91 91) u124 124),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2377,(R Z6698 u122 122),Z2377,Z2377⟩,Z3327,(R Z4286 u86 86)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R Z4644 u124 124),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1465,(R Z5729 u96 96),Z1465,Z1465⟩,⟨Z2652,(R Z7058 u74 74),Z2652,Z2652⟩,Z3632⟩,⟨⟨(R u79 Z346 79),(R Z4835 u91 91),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1923,Z6062,Z1923,Z1923⟩,⟨(R Z2883 u40 40),(R Z7317 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3842⟩,⟨⟨(R Z695 u30 30),(R Z5076 u86 86),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z2210 u44 44),(R (R (R Z6424 u40 40) u89 89) u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u94 Z3212 94),(R Z7758 u122 122),(R u94 Z3212 94),(R u94 Z3212 94)⟩,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨Z1023,(R Z5394 u86 86),Z1023,Z1023⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6799 u40 40) u88 88) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3433,(R Z4320 u91 91)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4704 u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5750 u96 96) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2727 113),(R (R Z7136 u74 74) u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3680⟩,⟨⟨(R u1 Z426 1),(R Z4901 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1989,(R (R (R Z6143 u40 40) u74 74) u104 104),Z1989,Z1989⟩,⟨(R u113 Z2952 113),(R (R Z7472 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3878⟩,⟨⟨(R u79 Z743 79),(R Z5100 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2317,(R Z6566 u122 122),Z2317,Z2317⟩,⟨(R u127 Z3250 127),(R Z7807 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4128 u86 86)⟩,⟨⟨Z1086,(R Z5414 u86 86),Z1086,Z1086⟩,⟨(R Z2504 u104 104),(R Z6913 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3467,Z4366⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4744 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u100 Z1752 100),(R Z5868 u124 124),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u38 Z2769 38),(R Z7198 u82 82),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3733⟩,⟨⟨(R u15 Z531 15),(R (R Z4947 u76 76) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2107,(R (R Z6230 u82 82) u122 122),Z2107,Z2107⟩,⟨(R u127 Z3056 127),(R (R (R Z7546 u40 40) u88 88) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3971⟩,⟨⟨(R u15 Z764 15),(R (R Z5314 u86 86) u91 91),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z2353 38),(R (R Z6632 u40 40) u104 104),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3270 63),(R Z7851 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4176⟩,⟨⟨Z1168,(R Z5461 u96 96),Z1168,Z1168⟩,⟨(R u113 Z2536 113),(R Z6953 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3531,Z4484⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4500,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1180 u88 88),Z5490,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2542 49),Z6997,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3543⟩,⟨⟨Z261,(R Z4757 u96 96),Z261,Z261⟩,⟨(R Z1786 u36 36),Z5890,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2800 u102 102),(R (R (R (R Z7208 u40 40) u82 82) u88 88) u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3741⟩,⟨⟨Z576,(R (R Z4955 u76 76) u96 96),Z576,Z576⟩,⟨Z2115,(R (R Z6266 u40 40) u104 104),Z2115,Z2115⟩,⟨(R Z3092 u44 44),(R Z7555 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z3985 u86 86)⟩,⟨⟨(R u79 Z786 79),(R Z5322 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z2359 38),(R (R Z6643 u40 40) u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u127 Z3292 127),Z4186⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4546 u96 96) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1248,(R (R (R Z5606 u91 91) u96 96) u124 124),Z1248,Z1248⟩,⟨(R u49 Z2596 49),(R Z7026 u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3591⟩,⟨⟨(R u15 Z315 15),Z4801,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6014,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u127 Z2841 127),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3799⟩,⟨⟨(R u79 Z648 79),(R Z5041 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2153,(R (R (R Z6374 u40 40) u88 88) u104 104),Z2153,Z2153⟩,⟨(R u127 Z3163 127),Z7742,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4028⟩,⟨⟨Z917,(R (R Z5361 u86 86) u124 124),Z917,Z917⟩,⟨Z2386,(R Z6714 u82 82),Z2386,Z2386⟩,Z3357,(R Z4298 u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4664,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u94 Z1482 94),(R Z5737 u96 96),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z7085 u74 74) u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3642⟩,⟨⟨(R Z377 u40 40),(R Z4854 u96 96),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u38 Z1933 38),(R (R Z6075 u40 40) u104 104),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7370 u40 40) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3859⟩,⟨⟨(R u94 Z713 94),(R Z5083 u86 86),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u108 Z2223 108),Z6534,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3224 u122 122),(R Z7768 u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩,(R (R Z4080 u76 76) u96 96)⟩,⟨⟨Z1064,(R Z5400 u86 86),Z1064,Z1064⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6856 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3451,Z4342⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4714 u124 124),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1631 u28 28),(R Z5821 u124 124),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2739 113),(R (R (R Z7154 u40 40) u74 74) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3688⟩,⟨⟨Z463,(R Z4915 u76 76),Z463,Z463⟩,⟨(R Z2024 u104 104),(R (R Z6166 u74 74) u122 122),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2976,(R Z7523 u88 88),Z2976,Z2976⟩,Z3883⟩,⟨⟨(R u79 Z749 79),(R Z5141 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2328,(R (R Z6576 u40 40) u104 104),Z2328,Z2328⟩,⟨(R u127 Z3257 127),(R (R Z7821 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4144⟩,⟨⟨(R Z1097 u30 30),(R Z5436 u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u49 Z2524 49),Z6930,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3495,(R Z4444 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1186,Z5500,Z1186,Z1186⟩,⟨(R u49 Z2546 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3550⟩,⟨⟨Z275,(R Z4784 u86 86),Z275,Z275⟩,⟨Z1791,(R Z5962 u82 82),Z1791,Z1791⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7217 u82 82) u89 89),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3760⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4991 u76 76) u96 96),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z2122,(R Z6298 u89 89),Z2122,Z2122⟩,⟨Z3124,(R Z7564 u88 88),Z3124,Z3124⟩,Z3990⟩,⟨⟨Z811,(R Z5326 u86 86),Z811,Z811⟩,⟨(R u38 Z2363 38),(R (R Z6648 u40 40) u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3317,(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4624,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1356,(R Z5642 u91 91),Z1356,Z1356⟩,⟨(R u113 Z2621 113),(R (R (R Z7039 u74 74) u82 82) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3614⟩,⟨⟨(R u79 Z331 79),Z4808,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u38 Z1875 38),(R Z6030 u74 74),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2850 127),(R Z7288 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3826⟩,⟨⟨(R u79 Z659 79),(R Z5048 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u108 Z2163 108),(R Z6390 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3177,(R (R Z7750 u40 40) u104 104),Z3177,Z3177⟩,Z4036⟩,⟨⟨(R u84 Z949 84),(R (R Z5368 u86 86) u96 96),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2395 u102 102),(R (R Z6731 u74 74) u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3397,(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4680,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 Z1536 94),(R Z5742 u96 96),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u100 (R u84 Z2689 84) 100),(R (R (R Z7094 u74 74) u88 88) u122 122),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,Z3651⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4858 u96 96),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u38 Z1943 38),(R Z6100 u122 122),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2914 49),(R Z7387 u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3864⟩,⟨⟨(R u15 Z728 15),(R Z5087 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z6543 u40 40) u104 104),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3238 63),(R (R Z7780 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4104 u76 76)⟩,⟨⟨(R Z1074 u86 86),(R Z5405 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6873 u122 122),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3456,Z4350⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4724 u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5847,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,(R (R Z7162 u74 74) u122 122),Z2750,Z2750⟩,Z3703⟩,⟨⟨(R Z483 u26 26),(R Z4920 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z2029,(R Z6200 u82 82),Z2029,Z2029⟩,⟨(R Z2990 u26 26),(R Z7528 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3894⟩,⟨⟨(R u79 Z757 79),(R Z5147 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2345,(R (R Z6602 u40 40) u104 104),Z2345,Z2345⟩,⟨(R u127 Z3263 127),(R (R (R Z7829 u40 40) u104 104) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4148 u96 96)⟩,⟨⟨Z1130,Z5450,Z1130,Z1130⟩,⟨(R u113 Z2528 113),Z6942,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3503,(R Z4456 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4528 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1196,(R Z5506 u124 124),Z1196,Z1196⟩,⟨(R u49 Z2550 49),Z7013,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3559⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4791 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5990,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2814 63),(R Z7253 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3764⟩,⟨⟨(R u15 Z622 15),(R (R Z5007 u76 76) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2134,Z6342,Z2134,Z2134⟩,⟨(R u63 Z3128 63),(R Z7595 u89 89),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4002⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5346 u86 86) u91 91),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2367,Z6666,Z2367,Z2367⟩,Z3323,(R (R Z4271 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4636,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1366 u28 28),(R (R Z5661 u96 96) u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2635 113),(R (R Z7049 u74 74) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3618⟩,⟨⟨(R u79 Z341 79),Z4812,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1919 u102 102),Z6043,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2866,(R Z7310 u88 88),Z2866,Z2866⟩,Z3830⟩,⟨⟨(R Z692 u30 30),(R (R Z5054 u76 76) u124 124),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z6414 u89 89),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R Z3200 u30 30),Z7755,(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4046⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5372 u86 86) u96 96),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R Z2399 u102 102),(R (R Z6750 u82 82) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3418,(R (R Z4308 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4694,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5747 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),(R Z7133 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3674⟩,⟨⟨(R u1 Z414 1),Z4891,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z6134 u74 74),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u49 Z2926 49),(R (R Z7446 u40 40) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3874⟩,⟨⟨(R u15 Z736 15),Z5097,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z2300,Z6558,Z2300,Z2300⟩,⟨(R u63 Z3247 63),(R (R Z7801 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4118 u76 76)⟩,⟨⟨Z1080,(R Z5411 u86 86),Z1080,Z1080⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6902 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3463,Z4358⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4735 u76 76) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5863,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2765 38),(R (R Z7174 u82 82) u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3719⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4941 u76 76) u86 86) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z2095,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2095,Z2095⟩,⟨(R u63 Z3024 63),(R (R (R Z7539 u40 40) u88 88) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3922 u91 91)⟩,⟨⟨(R u15 Z761 15),(R Z5188 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z2350 38),(R Z6626 u122 122),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3267 63),Z7838,(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4168⟩,⟨⟨Z1153,(R Z5458 u96 96),Z1153,Z1153⟩,⟨(R u113 Z2532 113),(R Z6949 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3527,(R Z4470 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4538 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1203 u20 20),(R (R Z5602 u91 91) u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u113 Z2573 113),(R (R Z7019 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3575⟩,⟨⟨Z300,(R Z4795 u86 86),Z300,Z300⟩,⟨(R u100 Z1854 100),(R (R Z6002 u40 40) u104 104),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2826 63),(R Z7268 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3773⟩,⟨⟨Z643,(R (R Z5011 u76 76) u96 96),Z643,Z643⟩,⟨Z2143,(R Z6364 u88 88),Z2143,Z2143⟩,⟨(R u63 Z3140 63),(R (R Z7734 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4007 u96 96)⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R (R Z5351 u86 86) u91 91),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2378,(R Z6706 u122 122),Z2378,Z2378⟩,Z3335,(R Z4288 u86 86)⟩⟩,⟨⟨⟨Z88,Z4646,Z88,Z88⟩,⟨Z1466,(R Z5733 u96 96),Z1466,Z1466⟩,⟨Z2658,(R Z7062 u74 74),Z2658,Z2658⟩,Z3633⟩,⟨⟨Z353,(R Z4838 u96 96),Z353,Z353⟩,⟨(R u38 Z1929 38),Z6064,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2884 u40 40),(R (R Z7355 u40 40) u104 104),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3847⟩,⟨⟨(R Z696 u30 30),(R (R Z5077 u86 86) u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z2212 u44 44),(R Z6426 u89 89),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u94 Z3213 94),Z7764,(R u94 Z3213 94),(R u94 Z3213 94)⟩,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨Z1025,(R (R Z5395 u86 86) u124 124),Z1025,Z1025⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6808 u89 89),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3434,Z4324⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4706,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5751 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2731 113),(R (R (R Z7138 u40 40) u74 74) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3682⟩,⟨⟨(R u65 Z447 65),Z4902,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1990,(R (R (R Z6144 u40 40) u74 74) u104 104),Z1990,Z1990⟩,⟨(R u113 Z2955 113),(R (R (R Z7473 u40 40) u104 104) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3879⟩,⟨⟨(R u79 Z744 79),(R (R Z5116 u91 91) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2318,(R Z6568 u122 122),Z2318,Z2318⟩,⟨(R u127 Z3252 127),Z7813,(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4130⟩,⟨⟨Z1088,(R (R Z5415 u86 86) u124 124),Z1088,Z1088⟩,⟨(R u49 Z2509 49),(R Z6914 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3488,Z4368⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4747 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1763 u102 102),(R Z5869 u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u38 Z2773 38),(R Z7200 u82 82),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3735⟩,⟨⟨(R u79 Z551 79),(R (R Z4948 u76 76) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2108,(R Z6240 u88 88),Z2108,Z2108⟩,⟨(R u127 Z3061 127),(R (R (R Z7548 u40 40) u88 88) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u15 Z765 15),(R Z5315 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2355,(R (R Z6638 u40 40) u104 104),Z2355,Z2355⟩,(R u63 Z3271 63),Z4178⟩,⟨⟨Z1174,(R (R Z5462 u96 96) u124 124),Z1174,Z1174⟩,⟨(R u113 Z2537 113),(R Z6955 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3533,Z4488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4502,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,Z5491,Z1181,Z1181⟩,⟨(R u49 Z2543 49),Z6998,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3545⟩,⟨⟨(R u38 Z262 38),Z4761,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1787 u36 36),Z5918,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2801 u86 86),(R (R Z7212 u82 82) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3756⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4963 u76 76),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z2116,Z6272,Z2116,Z2116⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z7556 u88 88) u122 122),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R Z3986 u86 86)⟩,⟨⟨(R u79 Z788 79),(R Z5323 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2360,(R (R Z6644 u40 40) u104 104),Z2360,Z2360⟩,(R u127 Z3293 127),Z4188⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4548 u96 96) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1259 u26 26),(R (R Z5607 u91 91) u96 96),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2597 49),Z7032,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3595⟩,⟨⟨(R u15 Z317 15),(R Z4802 u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1871,Z6018,Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R (R (R (R Z7277 u40 40) u82 82) u104 104) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3800⟩,⟨⟨(R u79 Z656 79),(R Z5043 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2154,(R (R (R Z6375 u40 40) u88 88) u104 104),Z2154,Z2154⟩,⟨(R u127 Z3164 127),Z7744,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4030⟩,⟨⟨Z935,(R (R Z5365 u86 86) u96 96),Z935,Z935⟩,⟨Z2387,(R (R Z6724 u40 40) u104 104),Z2387,Z2387⟩,Z3359,(R Z4299 u86 86)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4668 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1499 u89 89),(R Z5739 u96 96),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u100 (R u84 Z2683 84) 100),(R (R (R (R Z7088 u40 40) u74 74) u88 88) u104 104),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,Z3644⟩,⟨⟨(R Z378 u40 40),(R Z4855 u96 96),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u38 Z1934 38),(R (R Z6076 u40 40) u104 104),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7379 u40 40) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3860⟩,⟨⟨(R u94 Z717 94),(R Z5084 u86 86),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u108 Z2224 108),Z6536,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3232 63),(R (R Z7769 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4092 u76 76)⟩,⟨⟨(R Z1070 u86 86),(R (R Z5401 u86 86) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6865 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3452,Z4344⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4716 u124 124),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1659,Z5839,Z1659,Z1659⟩,⟨(R u113 Z2743 113),(R (R (R Z7156 u40 40) u74 74) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3697⟩,⟨⟨Z470,(R Z4916 u76 76),Z470,Z470⟩,⟨(R Z2025 u104 104),(R Z6172 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2977,(R (R (R Z7524 u40 40) u88 88) u104 104),Z2977,Z2977⟩,Z3884⟩,⟨⟨(R u79 Z751 79),(R Z5144 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2342,Z6580,Z2342,Z2342⟩,⟨(R u127 Z3259 127),(R (R (R Z7822 u40 40) u104 104) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4145 u96 96)⟩,⟨⟨(R Z1100 u30 30),(R Z5440 u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u113 Z2525 113),(R Z6932 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3496,(R Z4448 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4512,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1190,(R Z5501 u124 124),Z1190,Z1190⟩,⟨(R u49 Z2547 49),Z7007,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3551⟩,⟨⟨Z284,(R (R Z4786 u86 86) u91 91),Z284,Z284⟩,⟨(R u100 Z1796 100),Z5968,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7249 u82 82),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3761⟩,⟨⟨Z618,(R (R Z5004 u76 76) u96 96),Z618,Z618⟩,⟨Z2130,Z6310,Z2130,Z2130⟩,⟨(R u63 Z3125 63),(R (R (R Z7590 u40 40) u89 89) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z3992⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5341 u86 86) u91 91) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2364,(R (R (R Z6650 u40 40) u104 104) u122 122),Z2364,Z2364⟩,Z3318,(R Z4268 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4628,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1361,(R Z5647 u91 91),Z1361,Z1361⟩,⟨(R u113 Z2622 113),(R (R Z7043 u74 74) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3615⟩,⟨⟨(R u79 Z334 79),Z4809,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u38 Z1879 38),(R Z6032 u74 74),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2852 127),(R Z7290 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3827⟩,⟨⟨(R u79 Z660 79),(R Z5050 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u108 Z2164 108),(R (R Z6398 u88 88) u122 122),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3194,(R (R Z7751 u40 40) u104 104),Z3194,Z3194⟩,Z4038⟩,⟨⟨(R u84 Z950 84),(R (R Z5369 u86 86) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2396 u102 102),(R Z6738 u74 74),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3399,(R Z4303 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4684,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z5743 u96 96),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u100 (R u84 Z2692 84) 100),(R (R Z7097 u74 74) u89 89),(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,Z3665⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4885,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u38 Z1944 38),(R Z6110 u74 74),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2917 49),(R (R (R Z7404 u40 40) u88 88) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3866⟩,⟨⟨(R u15 Z731 15),Z5090,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z6544 u40 40) u104 104),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u63 Z3241 63),(R (R Z7797 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4108 u76 76)⟩,⟨⟨Z1075,(R Z5408 u86 86),Z1075,Z1075⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6884 u74 74) u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3458,Z4352⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4726,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5850 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2753,(R Z7167 u74 74),Z2753,Z2753⟩,Z3704⟩,⟨⟨(R Z484 u26 26),(R (R Z4937 u76 76) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z2083,(R Z6202 u82 82),Z2083,Z2083⟩,⟨Z3018,(R (R Z7530 u88 88) u122 122),Z3018,Z3018⟩,Z3895⟩,⟨⟨Z758,Z5183,Z758,Z758⟩,⟨Z2347,(R (R Z6603 u40 40) u104 104),Z2347,Z2347⟩,⟨Z3264,(R (R Z7830 u40 40) u104 104),Z3264,Z3264⟩,Z4158⟩,⟨⟨Z1135,(R Z5452 u124 124),Z1135,Z1135⟩,⟨(R u113 Z2529 113),Z6943,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3505,(R Z4460 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4532 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1197,Z5507,Z1197,Z1197⟩,⟨(R u49 Z2551 49),Z7014,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3560⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4792 u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u100 Z1848 100),Z5994,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2815 63),(R Z7254 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3765⟩,⟨⟨(R u15 Z630 15),(R (R Z5008 u76 76) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2136,(R Z6346 u122 122),Z2136,Z2136⟩,⟨(R u63 Z3136 63),(R (R Z7596 u89 89) u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4004⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5348 u86 86) u91 91),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z2368 38),(R Z6670 u122 122),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3324,(R (R Z4272 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4638,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1447,(R Z5725 u96 96),Z1447,Z1447⟩,⟨(R u113 Z2636 113),(R (R Z7051 u74 74) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3619⟩,⟨⟨(R u79 Z343 79),(R (R Z4827 u91 91) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1920 u102 102),(R Z6046 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2872,(R Z7311 u88 88),Z2872,Z2872⟩,Z3831⟩,⟨⟨Z693,(R Z5073 u86 86),Z693,Z693⟩,⟨Z2189,(R Z6416 u89 89),Z2189,Z2189⟩,⟨(R Z3201 u30 30),Z7756,(R Z3201 u30 30),(R Z3201 u30 30)⟩,Z4048⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),(R Z5390 u86 86),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R Z2400 u102 102),(R (R (R Z6757 u40 40) u82 82) u104 104),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3420,(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4696,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5748 u96 96) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2717 49),(R Z7134 u74 74),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3675⟩,⟨⟨(R u1 Z415 1),Z4898,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z6138 u74 74),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u49 Z2930 49),Z7450,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3875⟩,⟨⟨(R u15 Z741 15),Z5098,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2304,Z6562,Z2304,Z2304⟩,⟨(R u127 Z3248 127),(R (R (R Z7802 u40 40) u104 104) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4120 u76 76)⟩,⟨⟨Z1082,(R Z5412 u86 86),Z1082,Z1082⟩,⟨(R u108 Z2492 108),(R (R Z6903 u82 82) u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3464,Z4360⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4736 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5865,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u38 Z2767 38),(R (R Z7188 u82 82) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3721⟩,⟨⟨(R u15 Z519 15),(R (R Z4944 u76 76) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2096,(R Z6222 u82 82),Z2096,Z2096⟩,⟨(R u63 Z3025 63),(R Z7542 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3950⟩,⟨⟨(R u15 Z762 15),Z5189,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2351,(R (R Z6630 u40 40) u104 104),Z2351,Z2351⟩,⟨(R u63 Z3268 63),(R Z7839 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4172⟩,⟨⟨Z1154,(R Z5459 u96 96),Z1154,Z1154⟩,⟨(R u113 Z2534 113),(R Z6951 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3528,(R Z4472 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4540 u96 96),Z35,Z35⟩,⟨(R Z1204 u20 20),(R (R Z5603 u91 91) u96 96),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R Z2593 u82 82) u122 122),(R (R Z7020 u40 40) u104 104),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,Z3578⟩,⟨⟨(R u15 Z308 15),(R Z4796 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z6003 u40 40) u104 104),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 Z2834 127),(R Z7270 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3774⟩,⟨⟨(R u79 Z645 79),(R Z5029 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2144,(R Z6368 u88 88),Z2144,Z2144⟩,⟨(R u127 Z3153 127),Z7735,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4008 u96 96)⟩,⟨⟨(R Z887 u20 20),(R (R Z5352 u86 86) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2380,(R Z6710 u122 122),Z2380,Z2380⟩,Z3341,(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4648,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1470 u30 30),(R Z5734 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z7067 u74 74) u122 122),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3637⟩,⟨⟨Z365,(R Z4851 u96 96),Z365,Z365⟩,⟨(R u38 Z1930 38),Z6066,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2886,Z7356,Z2886,Z2886⟩,Z3848⟩,⟨⟨(R Z697 u30 30),(R Z5080 u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z2214 u44 44),(R Z6438 u89 89),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u94 Z3218 94),(R Z7765 u122 122),(R u94 Z3218 94),(R u94 Z3218 94)⟩,(R Z4064 u76 76)⟩,⟨⟨Z1044,(R Z5397 u86 86),Z1044,Z1044⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6841 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3436,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4708,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5752 u96 96) u124 124),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u113 Z2732 113),(R (R (R Z7145 u40 40) u74 74) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3683⟩,⟨⟨(R u65 Z450 65),(R (R Z4905 u76 76) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1998 u40 40),(R Z6146 u74 74),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2961 u89 89) u122 122),(R (R Z7491 u88 88) u89 89),(R (R Z2961 u89 89) u122 122),(R (R Z2961 u89 89) u122 122)⟩,Z3880⟩,⟨⟨(R u79 Z745 79),(R Z5121 u91 91),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2319,Z6570,Z2319,Z2319⟩,⟨(R u127 Z3253 127),(R Z7817 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4132⟩,⟨⟨Z1089,(R Z5416 u86 86),Z1089,Z1089⟩,⟨(R u49 Z2510 49),(R Z6915 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3489,(R (R Z4426 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4748 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1765,Z5870,Z1765,Z1765⟩,⟨Z2775,(R (R (R Z7202 u82 82) u88 88) u89 89),Z2775,Z2775⟩,Z3737⟩,⟨⟨(R u79 Z556 79),(R (R Z4949 u76 76) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2110,(R Z6244 u89 89),Z2110,Z2110⟩,⟨(R (R Z3068 u91 91) u124 124),(R (R (R Z7549 u40 40) u88 88) u104 104),(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u15 Z766 15),(R (R Z5316 u86 86) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z2356 38),(R (R Z6639 u40 40) u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u63 Z3272 63),Z4180⟩,⟨⟨(R Z1176 u88 88),(R Z5463 u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2538 113),(R Z6956 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3536,Z4494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4504,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1184,(R Z5492 u124 124),Z1184,Z1184⟩,⟨(R u49 Z2544 49),Z6999,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3546⟩,⟨⟨(R u38 Z263 38),Z4764,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1788 u36 36),(R (R Z5926 u40 40) u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z7213 u82 82) u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3758⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R (R Z4980 u76 76) u91 91) u96 96),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z2119,(R Z6292 u122 122),Z2119,Z2119⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7562 u88 88),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R Z3987 u86 86)⟩,⟨⟨(R u79 Z793 79),(R Z5324 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2361,(R (R Z6646 u40 40) u104 104),Z2361,Z2361⟩,(R u127 Z3298 127),(R Z4254 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4550 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1260 u26 26),(R Z5634 u91 91),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2598 49),Z7034,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3596⟩,⟨⟨(R u15 Z318 15),Z4805,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u38 Z1873 38),Z6022,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2847 127),(R Z7279 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3813⟩,⟨⟨(R u79 Z657 79),(R Z5046 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2155,(R Z6378 u88 88),Z2155,Z2155⟩,⟨(R u127 Z3165 127),Z7745,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4032⟩,⟨⟨(R Z940 u20 20),(R (R Z5366 u86 86) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2390,Z6728,Z2390,Z2390⟩,Z3392,(R Z4300 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4672,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5740 u96 96),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u100 Z2685 100),(R (R Z7089 u74 74) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3647⟩,⟨⟨(R Z400 u88 88),(R Z4856 u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u38 Z1941 38),Z6090,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7380 u40 40) u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3861⟩,⟨⟨(R u15 Z726 15),(R Z5085 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2241,Z6538,Z2241,Z2241⟩,⟨(R u63 Z3234 63),(R (R Z7778 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4098 u76 76)⟩,⟨⟨(R Z1071 u86 86),(R Z5402 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6866 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3454,Z4348⟩⟩,⟨⟨⟨Z194,Z4718,Z194,Z194⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5843,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),(R (R (R (R Z7157 u40 40) u74 74) u104 104) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3699⟩,⟨⟨Z472,(R Z4917 u76 76),Z472,Z472⟩,⟨(R Z2027 u104 104),(R (R Z6182 u82 82) u89 89),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2979,(R Z7525 u88 88),Z2979,Z2979⟩,Z3885⟩,⟨⟨(R u79 Z754 79),(R Z5145 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2343,(R Z6598 u122 122),Z2343,Z2343⟩,⟨(R u127 Z3260 127),(R (R Z7827 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4146 u96 96)⟩,⟨⟨(R Z1101 u30 30),(R Z5443 u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u113 Z2526 113),(R Z6933 u89 89),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3498,(R Z4452 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4522 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1191,Z5503,Z1191,Z1191⟩,⟨(R u49 Z2548 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3553⟩,⟨⟨(R Z294 u86 86),(R Z4787 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u100 Z1798 100),Z5970,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2806,(R (R (R Z7250 u40 40) u82 82) u104 104),Z2806,Z2806⟩,Z3762⟩,⟨⟨(R u15 Z619 15),(R (R Z5005 u76 76) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z2131,Z6318,Z2131,Z2131⟩,⟨(R u63 Z3126 63),(R Z7591 u89 89),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z3998 u91 91)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5344 u86 86) u91 91),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z2365 38),(R (R (R Z6651 u40 40) u104 104) u122 122),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3320,(R (R Z4269 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1362 u28 28),(R (R Z5650 u91 91) u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u113 Z2632 113),(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3616⟩,⟨⟨(R u79 Z335 79),Z4810,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1897,(R Z6034 u82 82),Z1897,Z1897⟩,⟨Z2855,(R (R Z7291 u82 82) u122 122),Z2855,Z2855⟩,Z3828⟩,⟨⟨Z671,(R Z5051 u76 76),Z671,Z671⟩,⟨Z2167,(R Z6410 u89 89),Z2167,Z2167⟩,⟨Z3198,(R (R Z7752 u40 40) u104 104),Z3198,Z3198⟩,Z4040⟩,⟨⟨(R Z969 u91 91),(R (R Z5370 u86 86) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2397,(R Z6742 u74 74),Z2397,Z2397⟩,Z3412,(R Z4304 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4688 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R Z5744 u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨Z2700,(R (R (R Z7130 u40 40) u74 74) u104 104),Z2700,Z2700⟩,Z3671⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4886,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R u38 Z1945 38) u40 40),(R (R Z6118 u74 74) u89 89),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u49 Z2920 49),(R Z7409 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3868⟩,⟨⟨(R u15 Z732 15),(R Z5091 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6548,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R u63 Z3243 63),(R (R Z7799 u40 40) u104 104),(R u63 Z3243 63),(R u63 Z3243 63)⟩,(R Z4112 u76 76)⟩,⟨⟨Z1077,(R Z5409 u86 86),Z1077,Z1077⟩,⟨(R Z2477 u44 44),(R Z6886 u74 74),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3460,Z4354⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4728,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5852 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u38 Z2756 38),(R (R Z7169 u74 74) u122 122),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3706⟩,⟨⟨Z512,(R (R (R Z4939 u76 76) u86 86) u91 91),Z512,Z512⟩,⟨Z2084,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2084,Z2084⟩,⟨(R u63 Z3019 63),(R (R (R Z7532 u40 40) u88 88) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z3898 u76 76)⟩,⟨⟨(R u15 Z759 15),Z5186,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2348,(R (R Z6604 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u63 Z3265 63),(R (R (R Z7831 u40 40) u104 104) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4160⟩,⟨⟨Z1148,(R Z5456 u96 96),Z1148,Z1148⟩,⟨(R u113 Z2530 113),Z6944,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3517,(R Z4466 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4534 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1198,(R (R Z5600 u91 91) u96 96),Z1198,Z1198⟩,⟨(R u113 Z2568 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3561⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4793 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5996,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u63 Z2820 63),(R Z7255 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3767⟩,⟨⟨(R u15 Z632 15),(R (R Z5009 u76 76) u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z2141,(R (R Z6350 u88 88) u89 89),Z2141,Z2141⟩,⟨(R u63 Z3137 63),(R (R (R Z7616 u40 40) u89 89) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4005 u96 96)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5349 u86 86) u91 91),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2375,Z6694,Z2375,Z2375⟩,Z3325,(R Z4282 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4640,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1464,(R Z5728 u96 96),Z1464,Z1464⟩,⟨Z2647,(R (R (R Z7052 u74 74) u82 82) u122 122),Z2647,Z2647⟩,Z3620⟩,⟨⟨(R u79 Z344 79),(R Z4834 u91 91),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1922 u102 102),(R Z6050 u89 89),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2880 u40 40),(R (R (R Z7313 u40 40) u88 88) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3832⟩,⟨⟨(R Z694 u30 30),(R (R Z5075 u86 86) u91 91),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2204,(R Z6418 u89 89),Z2204,Z2204⟩,⟨(R Z3203 u30 30),Z7757,(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R Z4052 u76 76)⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),(R Z5393 u86 86),(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z2401,(R Z6796 u88 88),Z2401,Z2401⟩,Z3432,(R Z4312 u86 86)⟩⟩,⟨⟨⟨Z141,Z4700,Z141,Z141⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5749 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2719 49),(R Z7135 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3677⟩,⟨⟨(R u1 Z423 1),(R Z4899 u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1977,(R (R (R Z6142 u40 40) u74 74) u104 104),Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R (R Z7471 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3876⟩,⟨⟨(R u79 Z742 79),Z5099,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2315,Z6564,Z2315,Z2315⟩,⟨(R u127 Z3249 127),Z7804,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4126 u86 86)⟩,⟨⟨Z1083,(R (R Z5413 u86 86) u124 124),Z1083,Z1083⟩,⟨(R u108 Z2493 108),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3465,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4740 u76 76) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1736 u36 36),(R Z5866 u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2768,(R (R (R Z7195 u40 40) u82 82) u104 104),Z2768,Z2768⟩,Z3722⟩,⟨⟨(R u15 Z525 15),(R (R Z4945 u76 76) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z2104,(R Z6226 u82 82),Z2104,Z2104⟩,⟨(R u63 Z3037 63),(R Z7544 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3970⟩,⟨⟨(R u15 Z763 15),(R Z5190 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2352,(R (R Z6631 u40 40) u104 104),Z2352,Z2352⟩,⟨(R u63 Z3269 63),(R Z7841 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4174⟩,⟨⟨Z1167,(R Z5460 u96 96),Z1167,Z1167⟩,⟨(R u113 Z2535 113),(R (R (R Z6952 u40 40) u88 88) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3530,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4542 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1207 u20 20),(R (R Z5604 u91 91) u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2594,(R (R (R Z7021 u40 40) u104 104) u122 122),Z2594,Z2594⟩,Z3579⟩,⟨⟨(R u15 Z309 15),(R (R Z4797 u86 86) u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z6004 u40 40) u104 104),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2837 127),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3793⟩,⟨⟨(R u79 Z646 79),(R Z5037 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2145,(R Z6370 u88 88),Z2145,Z2145⟩,⟨(R u127 Z3154 127),(R Z7740 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4018⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5359 u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2381,(R Z6711 u122 122),Z2381,Z2381⟩,Z3351,(R Z4296 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4656,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1471 u30 30),(R Z5735 u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7078 u74 74),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3639⟩,⟨⟨Z374,(R Z4852 u96 96),Z374,Z374⟩,⟨(R u38 Z1931 38),Z6070,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2907 u88 88),(R Z7361 u122 122),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3854⟩,⟨⟨(R u94 Z705 94),(R Z5081 u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u108 Z2217 108),(R Z6442 u89 89),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u94 Z3219 94),Z7766,(R u94 Z3219 94),(R u94 Z3219 94)⟩,(R Z4076 u76 76)⟩,⟨⟨Z1046,(R Z5398 u86 86),Z1046,Z1046⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6842,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3437,(R Z4328 u96 96)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4710,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R Z1629 u28 28) u30 30),Z5817,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u113 Z2733 113),(R Z7146 u74 74),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3684⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z4908 u76 76) u91 91),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z2001 u40 40),(R Z6154 u74 74),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2966,(R (R (R (R Z7494 u40 40) u88 88) u89 89) u104 104),Z2966,Z2966⟩,Z3881⟩,⟨⟨(R u79 Z746 79),(R Z5123 u91 91),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2321,(R (R Z6574 u40 40) u104 104),Z2321,Z2321⟩,⟨(R u127 Z3254 127),(R (R Z7819 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4140 u91 91)⟩,⟨⟨Z1092,(R (R Z5417 u86 86) u124 124),Z1092,Z1092⟩,⟨(R u49 Z2514 49),Z6917,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3491,(R (R Z4428 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4752 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1782,(R Z5871 u124 124),Z1782,Z1782⟩,⟨Z2781,(R (R Z7205 u82 82) u88 88),Z2781,Z2781⟩,Z3738⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R (R (R Z4950 u76 76) u86 86) u124 124),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z2112,Z6256,Z2112,Z2112⟩,⟨Z3073,(R (R (R Z7550 u40 40) u88 88) u104 104),Z3073,Z3073⟩,Z3978⟩,⟨⟨(R u15 Z767 15),(R Z5319 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z2357 38),(R (R Z6640 u40 40) u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u63 Z3273 63),(R Z4182 u124 124)⟩,⟨⟨(R Z1177 u88 88),(R Z5486 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2540 113),Z6993,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3538,Z4496⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22082 ok22082)
