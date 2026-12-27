import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s28119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 57349) (lf 57349)) (node (lf 270365) (lf 14362001484) (lf 270365) (lf 270365)) (node (lf 16107815056) (lf 76969572139016) (lf 16107815056) (lf 16107815056)) (node (lf 7986896951) (lf 7453367404769078444074) (lf 7986896951) (lf 7986896951))) (node (node (lf 11476885643) (lf 16913031292) (lf 11476885643) (lf 11476885643)) (node (lf 32439150206995) (lf 122604942049292) (lf 32439150206995) (lf 32439150206995)) (node (lf 12765696388745191374874) (lf 1062960569982205960) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141304224719085) (lf 6980075576) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10134659219) (lf 1080947480969445400) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393267) (lf 129755190755366) (lf 138001394393267) (lf 138001394393267)) (node (lf 16577781959) (lf 7453367388276404027404) (lf 16577781959) (lf 16577781959)) (node (lf 3260685) (lf 1098997070428012626) (lf 3260685) (lf 3260685))) (node (node (lf 3959660571) (lf 14362001452) (lf 3959660571) (lf 3959660571)) (node (lf 118210990497927) (lf 103361072848956) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911023) (lf 9002893894868871446548) (lf 16040911023) (lf 16040911023)) (lf 3391803))) (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 1135017065582264392) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564352197) (lf 81370034634760) (lf 14564352197) (lf 14564352197)) (node (lf 70926621122665) (lf 1098976173398360114) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 86321394720901) (lf 100065222246416) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376486105234) (lf 122604942491660) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1827035) (lf 7305577262904345001996) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 8707755018878469062716) (lf 2105595) (lf 2105595))) (node (node (lf 10182836931263069331460) (lf 7379508363183486566428) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 68723570860061) (lf 122606955855914) (lf 68723570860061) (lf 68723570860061)) (node (lf 7181262891) (lf 118756651794444) (lf 7181262891) (lf 7181262891)) (lf 3424537)) (node (node (lf 18143888187405) (lf 11677564974) (lf 18143888187405) (lf 18143888187405)) (node (lf 118760746303684) (lf 1062972120760156228) (lf 118760746303684) (lf 118760746303684)) (node (lf 2105585) (lf 93462246801446) (lf 2105585) (lf 2105585)) (lf 3342663))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 129205167055019) (lf 14965792806) (lf 129205167055019) (lf 129205167055019)) (node (lf 1761367) (lf 846774590507466760) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 1098997068280528946) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956875) (lf 702645109854011416) (lf 9731956875) (lf 9731956875)) (node (lf 12148170901) (lf 860290892853379092) (lf 12148170901) (lf 12148170901)) (node (lf 942115) (lf 765688906225369100) (lf 942115) (lf 942115)) (node (lf 8658067569) (lf 1098981670956892220) (lf 8658067569) (lf 8658067569))) (node (node (lf 5838675991) (lf 136349911810076) (lf 5838675991) (lf 5838675991)) (node (lf 516151) (lf 122607492726834) (lf 516151) (lf 516151)) (node (lf 68727060930605) (lf 1062930883167961108) (lf 68727060930605) (lf 68727060930605)) (lf 3227943)) (node (node (lf 103914654638229) (lf 136351522422836) (lf 103914654638229) (lf 103914654638229)) (node (lf 8634058124478159274122) (lf 1099000918181838922) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315699) (lf 945859281344233510) (lf 16846315699) (lf 16846315699)) (lf 3227987))) (node (node (node (lf 9739988966106397196292) (lf 548908) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 25841409253391) (lf 12818251784) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711885015) (lf 909830483788398600) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084845) (lf 107759119401016) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1224996691971768328) (lf 98966247473176) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1107989974220161174) (lf 1099000914557960212) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7315693637) (lf 891789696731381772) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 1062957271447568452) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 9298140883638609985564) (lf 13745439023113) (lf 13745439023113)) (node (lf 11953832472922519257092) (lf 12818546744) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 138554573168868) (lf 118757188370452) (lf 138554573168868) (lf 138554573168868)) (lf 3506479)) (node (node (lf 1319063) (lf 9298276005921082507318) (lf 1319063) (lf 1319063)) (node (lf 61028197556295) (lf 134154915668084) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662517) (lf 1099008059235991590) (lf 16443662517) (lf 16443662517)) (lf 3440993)))) (node (node (node (node (lf 548869) (lf 3342701) (lf 548869) (lf 548869)) (node (lf 10805813401) (lf 16912449612) (lf 10805813401) (lf 10805813401)) (node (lf 50033618214931) (lf 909804095508938760) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130803) (lf 891806191687614506) (lf 16712130803) (lf 16712130803))) (node (node (lf 1155085) (lf 83572547584016) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 122604942196748) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1126021967331868826) (lf 129756868476936) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609606975724) (lf 134148204068920) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12013723795) (lf 9298239960631389061144) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109995) (lf 93462716678186) (lf 138001260109995) (lf 138001260109995)) (node (lf 66528037642313) (lf 8707745985290935238668) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408145) (lf 129756868477020) (lf 3408145) (lf 3408145))) (node (node (lf 10537361555) (lf 109956263641132) (lf 10537361555) (lf 10537361555)) (node (lf 8486430125394151096454) (lf 1062972120223285308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856946281) (lf 8707773011286746021908) (lf 62129856946281) (lf 62129856946281)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 9298276015816687157320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161584277) (lf 3758407688) (lf 14161584277) (lf 14161584277)) (node (lf 13872528070710259417144) (lf 8707709977384637136946) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85771571798154) (lf 113259361976336) (lf 85771571798154) (lf 85771571798154)) (node (lf 64325255864371) (lf 1062954524816015372) (lf 64325255864371) (lf 64325255864371)) (node (lf 23623073824) (lf 8707529812508821061644) (lf 23623073824) (lf 23623073824)) (node (lf 2105535) (lf 8707773033276978577468) (lf 2105535) (lf 2105535))) (node (node (lf 99516339626131) (lf 819740899189112860) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723570745373) (lf 97860763189298) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906726059) (lf 76972794019852) (lf 15906726059) (lf 15906726059)) (lf 3375389)) (node (node (lf 51131384569877) (lf 138550143057966) (lf 51131384569877) (lf 51131384569877)) (node (lf 58829979639883) (lf 1004418178912763974) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679219) (lf 97860293378086) (lf 7852679219) (lf 7852679219)) (lf 3260747))) (node (node (node (lf 4764803079) (lf 3539327) (lf 4764803079) (lf 4764803079)) (node (lf 128654538793098) (lf 14966030399) (lf 128654538793098) (lf 128654538793098)) (node (lf 1540278906820018198) (lf 103358120001544) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8255135803) (lf 882808885621522488) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706443) (lf 8855139800492854706200) (lf 13892706443) (lf 13892706443)) (node (lf 16443220149) (lf 1004411578487455764) (lf 16443220149) (lf 16443220149)) (node (lf 1990885) (lf 9002776796880513089548) (lf 1990885) (lf 1990885)) (node (lf 1056881) (lf 9002902928456405270596) (lf 1056881) (lf 1056881))) (node (node (lf 5838921751) (lf 9298059818845317169180) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 1099000916571226162) (lf 1564847) (lf 1564847)) (node (lf 110016824881924623630630988) (lf 7231889370199221420052) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3162411)) (node (node (lf 720662262378037388) (lf 1135006070465986612) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 59929625469003) (lf 115461539561554) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727597867061) (lf 1062952873400696870) (lf 68727597867061) (lf 68727597867061)) (lf 3359063))) (node (node (node (lf 1812045835) (lf 12080144436) (lf 1812045835) (lf 1812045835)) (node (lf 11142328850567594852366) (lf 122609103093768) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14564270233) (lf 103361072824328) (lf 14564270233) (lf 14564270233)) (node (lf 70926889558109) (lf 108857825738808) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1187981) (lf 100065759117336) (lf 1187981) (lf 1187981)) (node (lf 66524279136281) (lf 122607492284454) (lf 66524279136281) (lf 66524279136281)) (node (lf 1941733) (lf 76971988418572) (lf 1941733) (lf 1941733)) (node (lf 3350935) (lf 118760544206918) (lf 3350935) (lf 3350935))) (node (node (lf 10330320810210796666888) (lf 11677319212) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 15369576645) (lf 129755190755384) (lf 15369576645) (lf 15369576645)) (node (lf 7584211023) (lf 1098959680723943444) (lf 7584211023) (lf 7584211023)) (lf 3277107)) (node (node (lf 1269911) (lf 131953878499386) (lf 1269911) (lf 1269911)) (node (lf 13893198023) (lf 129757338239068) (lf 13893198023) (lf 13893198023)) (node (lf 16712114405) (lf 882798990016839722) (lf 16712114405) (lf 16712114405)) (lf 3539297)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 131956025983066) (lf 319523) (lf 319523)) (node (lf 12470404365078690807826) (lf 76972793364488) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880279) (lf 9003074050948594499626) (lf 16577880279) (lf 16577880279))) (node (node (lf 24740957921293) (lf 85771570872336) (lf 24740957921293) (lf 24740957921293)) (node (lf 133602945179827) (lf 1004410478438940684) (lf 133602945179827) (lf 133602945179827)) (node (lf 8389369947) (lf 129749620686856) (lf 8389369947) (lf 8389369947)) (node (lf 1139548161054703804) (lf 972885284268572732) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14161436819) (lf 981870486713892892) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150619963546) (lf 1004410480452206634) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13282196226605860044872) (lf 891789699013197836) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522833) (lf 1099008065946943596) (lf 3522833) (lf 3522833))) (node (node (lf 12550627475) (lf 136347495530540) (lf 12550627475) (lf 12550627475)) (node (lf 57729259987013) (lf 1004413780731969604) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657395039200723052) (lf 1062968269248233492) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 32438747504683) (lf 1135026961187029068) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443449493) (lf 129749620146184) (lf 16443449493) (lf 16443449493)) (node (lf 140754200477940) (lf 882803390479368242) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1140973579) (lf 138548129792016) (lf 1140973579) (lf 1140973579)) (node (lf 33538930286613) (lf 105013292875796) (lf 33538930286613) (lf 33538930286613)) (node (lf 843877) (lf 846753699786440716) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 118759873019964) (lf 2056383) (lf 2056383))) (node (node (lf 99516071190661) (lf 9150422815860589019164) (lf 99516071190661) (lf 99516071190661)) (node (lf 139100905971869) (lf 882810542271004722) (lf 139100905971869) (lf 139100905971869)) (node (lf 16846250155) (lf 1098955282677825548) (lf 16846250155) (lf 16846250155)) (lf 3522845)) (node (node (lf 85837127663781805736280084) (lf 7379535397975390371892) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291233317385788735498) (lf 1004418179181199434) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 111830139851395719213236274) (lf 103358120001574) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3490125))) (node (node (node (lf 13355835527) (lf 702645107102547992) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723179) (lf 105013292728328) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311441748167) (lf 115454224302088) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980598971) (lf 103360267518008) (lf 16980598971) (lf 16980598971))) (node (node (lf 7600842263877932630150) (lf 10200907800) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 118760074805268) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990891) (lf 7748434228663000907788) (lf 1990891) (lf 1990891)) (node (lf 141304157634800) (lf 8707773037675025088580) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 14429659287) (lf 1116978477548535836) (lf 14429659287) (lf 14429659287)) (node (lf 680003) (lf 108864469516344) (lf 680003) (lf 680003)) (node (lf 110016824881924623227781164) (lf 7231925398996240449556) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3326251)) (node (node (lf 846764701413179532) (lf 12214435894) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 51132458639373) (lf 1098993770618060882) (lf 51132458639373) (lf 51132458639373)) (node (lf 13724918087124272316468) (lf 107758314094630) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3359067))) (node (node (node (lf 2885902347) (lf 622627) (lf 2885902347) (lf 2885902347)) (node (lf 1071961176664260750) (lf 12818645000) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1794139) (lf 118760409694216) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 111057654333496) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1812111379) (lf 113259898847256) (lf 1812111379) (lf 1812111379)) (node (lf 11511308765289750364184) (lf 122608700391462) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1892455) (lf 7231970430594467725324) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 1098987168515031110) (lf 3178761) (lf 3178761))) (node (node (lf 119307817394325) (lf 12214255660) (lf 119307817394325) (lf 119307817394325)) (node (lf 47834058006599) (lf 882810542942093372) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449731119) (lf 846758100785922068) (lf 7449731119) (lf 7449731119)) (lf 3424567)) (node (node (lf 1237135) (lf 9298140900131284402234) (lf 1237135) (lf 1237135)) (node (lf 8781650092016033906830) (lf 134153237332072) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549813) (lf 93465468141610) (lf 16980549813) (lf 16980549813)) (lf 3260771)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 1876149) (lf 138554572243056) (lf 1876149) (lf 1876149)) (node (lf 14430134419) (lf 81367618715656) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 118759201636402) (lf 16577650871) (lf 16577650871))) (node (node (lf 81000833945388945089052676) (lf 9664036880) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 133603213631667) (lf 1004418175020449804) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241755165) (lf 6567707499954620760076) (lf 6241755165) (lf 6241755165)) (node (lf 1007735) (lf 9002893916859104002108) (lf 1007735) (lf 1007735))) (node (node (lf 10182728842672787832836) (lf 783712102170083356) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064504349) (lf 118760074985514) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315742795) (lf 909804097522712588) (lf 7315742795) (lf 7315742795)) (node (lf 3277077) (lf 1099008059235991656) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 98967723868206) (lf 14698373275) (lf 14698373275)) (node (lf 13490512069) (lf 122608700588100) (lf 13490512069) (lf 13490512069)) (node (lf 16175194349) (lf 1098959680724238356) (lf 16175194349) (lf 16175194349)) (lf 3162439))) (node (node (node (lf 1155205) (lf 3416479) (lf 1155205) (lf 1155205)) (node (lf 90068884478223274941366282) (lf 9298239996915272777818) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134154915823764) (lf 891806189405683720) (lf 134154915823764) (lf 134154915823764)) (node (lf 140754200461528) (lf 9002920932959310135346) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 5301723147) (lf 702645107706527768) (lf 5301723147) (lf 5301723147)) (node (lf 11363716799950966136882) (lf 1004400583371014164) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 942183) (lf 76971988271116) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 103361073086524) (lf 1958111) (lf 1958111))) (node (node (lf 12147990677) (lf 113260167282716) (lf 12147990677) (lf 12147990677)) (node (lf 1135011022429913244) (lf 118760075051058) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 62129722712141) (lf 846758097832951828) (lf 62129722712141) (lf 62129722712141)) (lf 3490079)) (node (node (lf 86322065875085) (lf 113261777895476) (lf 86322065875085) (lf 86322065875085)) (node (lf 1053962173398212802) (lf 122609103241290) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662515) (lf 129749620293670) (lf 16443662515) (lf 16443662515)) (lf 3457359))) (node (node (node (lf 40133852209159) (lf 13087506460) (lf 40133852209159) (lf 40133852209159)) (node (lf 1351139264859291660) (lf 105014769303560) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 135804116066455) (lf 129749620293640) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250171) (lf 891820483057057848) (lf 16846250171) (lf 16846250171))) (node (node (lf 10035172900632860393480) (lf 1116976278525018136) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 122605479460884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315726437) (lf 8707664920497642422284) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 1062968272469459012) (lf 3219847) (lf 3219847))) (node (node (lf 14429642887) (lf 8043744272225569259548) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 122609640030264) (lf 1728707) (lf 1728707)) (node (lf 1135039063399416036) (lf 9002812830075578630164) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3522861)) (node (node (lf 221199) (lf 136351656640566) (lf 221199) (lf 221199)) (node (lf 12249124496039062568972) (lf 14497079400) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16712114419) (lf 14496268326) (lf 16712114419) (lf 16712114419)) (lf 3244381))) (node (node (node (lf 10403029131) (lf 14631329882) (lf 10403029131) (lf 10403029131)) (node (lf 1974417) (lf 134153237331976) (lf 1974417) (lf 1974417)) (node (lf 51133398212635) (lf 118760543928328) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792886373586534460) (lf 14496268344) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3422773267) (lf 136349643374616) (lf 3422773267) (lf 3422773267)) (node (lf 94905178124558541550665754) (lf 14967046182) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274535) (lf 846753702739410956) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 111057654480970) (lf 3293449) (lf 3293449))) (node (node (lf 118757524684948) (lf 12482723884) (lf 118757524684948) (lf 118757524684948)) (node (lf 118211393167559) (lf 1004418178241675324) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194319) (lf 7453367392674450538516) (lf 16175194319) (lf 16175194319)) (lf 3211577)) (node (node (lf 8191210140627507527822) (lf 131954818023496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16174882961) (lf 666609712007053320) (lf 16174882961) (lf 16174882961)) (node (lf 8121147495) (lf 972880885014036522) (lf 8121147495) (lf 8121147495)) (lf 3211625))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 2214797329) (lf 14630469708) (lf 2214797329) (lf 2214797329)) (node (lf 131955221397648) (lf 846753699786227720) (lf 131955221397648) (lf 131955221397648)) (node (lf 7986798679) (lf 972885283060613162) (lf 7986798679) (lf 7986798679))) (node (node (lf 13624369291) (lf 138546787221539) (lf 13624369291) (lf 13624369291)) (node (lf 63225878437907) (lf 1004400582834143244) (lf 63225878437907) (lf 63225878437907)) (node (lf 12765696388745191309338) (lf 115455700910088) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141304224719037) (lf 129749620588600) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10403094675) (lf 1134990677303197720) (lf 10403094675) (lf 10403094675)) (node (lf 103916399583387) (lf 129757338239014) (lf 103916399583387) (lf 103916399583387)) (node (lf 135255904018630) (lf 972885281047347212) (lf 135255904018630) (lf 135255904018630)) (node (lf 3293453) (lf 115455700992082) (lf 3293453) (lf 3293453))) (node (node (lf 6107144219) (lf 16107044908) (lf 6107144219) (lf 6107144219)) (node (lf 127008023109831) (lf 105015977771068) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040714415) (lf 891794097059708948) (lf 16040714415) (lf 16040714415)) (lf 3440955))) (node (node (node (lf 1597579) (lf 3309941) (lf 1597579) (lf 1597579)) (node (lf 56628003266567) (lf 8043708267617806041160) (lf 56628003266567) (lf 56628003266567)) (node (lf 16443449555) (lf 81370839941128) (lf 16443449555) (lf 16443449555)) (node (lf 66528306077753) (lf 972880885550907442) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 702640716170477700) (lf 102264245534736) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1089973376620322962) (lf 105012756545548) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1827031) (lf 7453151215494289850380) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 972888582803505212) (lf 2105591) (lf 2105591))) (node (node (lf 86321931657363) (lf 810733699934355484) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538661785629) (lf 1062954526829281322) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040960235) (lf 118756651892748) (lf 16040960235) (lf 16040960235)) (lf 3473689)) (node (node (lf 51129505521677) (lf 113261375242286) (lf 51129505521677) (lf 51129505521677)) (node (lf 1663051) (lf 1098986074036666436) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 846770192460890150) (lf 1990771) (lf 1990771)) (lf 3162443))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 129204361715851) (lf 122608700391487) (lf 129204361715851) (lf 129204361715851)) (node (lf 65426781003847) (lf 97863514603528) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255332443) (lf 1098976173398655026) (lf 8255332443) (lf 8255332443))) (node (node (lf 9731956871) (lf 7600761203478323494936) (lf 9731956871) (lf 9731956871)) (node (lf 16443154611) (lf 1004406080929234964) (lf 16443154611) (lf 16443154611)) (node (lf 106994141370981130044981282) (lf 7231889365801174908940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056893) (lf 9003074060844199149628) (lf 1056893) (lf 1056893))) (node (node (lf 3691175955) (lf 138548935098396) (lf 3691175955) (lf 3691175955)) (node (lf 516143) (lf 1062954527366152242) (lf 516143) (lf 516143)) (node (lf 62129722466349) (lf 1098959680723795988) (lf 62129722466349) (lf 62129722466349)) (lf 3260711)) (node (node (lf 103914654638221) (lf 138550545711156) (lf 103914654638221) (lf 103914654638221)) (node (lf 51132458688581) (lf 118761350226002) (lf 51132458688581) (lf 51132458688581)) (node (lf 16309182643) (lf 118759872757798) (lf 16309182643) (lf 16309182643)) (lf 3277139))) (node (node (node (lf 9740205138888510980100) (lf 1597484) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026049810471) (lf 105015977410568) (lf 61026049810471) (lf 61026049810471)) (node (lf 14564384921) (lf 945859281344233480) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084829) (lf 1062957271447273528) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 9731956877) (lf 810731500911099928) (lf 9731956877) (lf 9731956877)) (node (lf 135252682399894) (lf 105014769303590) (lf 135252682399894) (lf 135252682399894)) (node (lf 7852564549) (lf 909804095509299212) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 1098986069003403332) (lf 3293443) (lf 3293443))) (node (node (lf 31337759301641) (lf 9298239962830412316700) (lf 31337759301641) (lf 31337759301641)) (node (lf 97926681079912863791333380) (lf 14966030392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1957999) (lf 81370034929684) (lf 1957999) (lf 1957999)) (lf 3522863)) (node (node (lf 1319055) (lf 109963645616186) (lf 1319055) (lf 1319055)) (node (lf 43435743043599) (lf 134155385634932) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028069) (lf 801734195918815274) (lf 139104933028069) (lf 139104933028069)) (lf 3473761)))) (node (node (node (node (lf 155655) (lf 3211631) (lf 155655) (lf 155655)) (node (lf 10805813393) (lf 131955220676686) (lf 10805813393) (lf 10805813393)) (node (lf 63227757748243) (lf 945832893064773640) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130791) (lf 118758665158698) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944059559947) (lf 8855121781696298680336) (lf 15944059559947) (lf 15944059559947)) (node (lf 92487031319405306755432466) (lf 860290892316508172) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1126021967331803290) (lf 134154915053576) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9445872513900345131196) (lf 1099008059235991608) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161207443) (lf 9298275989428408090648) (lf 14161207443) (lf 14161207443)) (node (lf 7010609527555859234970) (lf 105014769418282) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13282196226605860044900) (lf 9002893890470824935436) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440913) (lf 134154915053660) (lf 3440913) (lf 3440913))) (node (node (lf 10537361547) (lf 1080973869248479276) (lf 10537361547) (lf 10537361547)) (node (lf 8486466154191170060422) (lf 1098983325056270396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 70926084186217) (lf 9002920916466635718676) (lf 70926084186217) (lf 70926084186217)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 981897974504865868) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16443400341) (lf 103358119854088) (lf 16443400341) (lf 16443400341)) (node (lf 136905775554777) (lf 9002857882564526833714) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85771370446980) (lf 117657408552976) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538661834773) (lf 1062972117002059788) (lf 33538661834773) (lf 33538661834773)) (node (lf 193522637176864) (lf 9002677717688710758412) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056439) (lf 945859282015502396) (lf 2056439) (lf 2056439))) (node (node (lf 10537312403) (lf 9297978754052024352796) (lf 10537312403) (lf 10537312403)) (node (lf 103916399665309) (lf 105015306289202) (lf 103916399665309) (lf 103916399665309)) (node (lf 16040943819) (lf 1062926485121892364) (lf 16040943819) (lf 16040943819)) (lf 3391773)) (node (node (lf 51131384569869) (lf 9150512897748741242926) (lf 51131384569869) (lf 51131384569869)) (node (lf 99739700883462732043010058) (lf 122610043633734) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255332435) (lf 97862709297190) (lf 8255332435) (lf 8255332435)) (lf 3293515))) (node (node (node (lf 2617368583) (lf 9663963152) (lf 2617368583) (lf 2617368583)) (node (lf 128655344099466) (lf 14966128703) (lf 128655344099466) (lf 128655344099466)) (node (lf 1540295949585891350) (lf 107756703383560) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16980599027) (lf 909830483788398648) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745222791) (lf 9150287705672744402968) (lf 11745222791) (lf 11745222791)) (node (lf 16443154581) (lf 1004413777510744084) (lf 16443154581) (lf 16443154581)) (node (lf 1876163) (lf 801717703244398604) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 972888583340376132) (lf 17249050873) (lf 17249050873))) (node (node (lf 10268893331) (lf 927827290380402716) (lf 10268893331) (lf 10268893331)) (node (lf 565315) (lf 105015977410616) (lf 565315) (lf 565315)) (node (lf 110016382146554406048989228) (lf 7305676346494193844244) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3195179)) (node (node (lf 846764701413228692) (lf 102266795671606) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 51132458688525) (lf 122609640210514) (lf 51132458688525) (lf 51132458688525)) (node (lf 13724936103172250681444) (lf 1098981670956531750) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3408215))) (node (node (node (lf 2885787659) (lf 837769590745808950) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 122609640030216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16711884953) (lf 1062952873400696840) (lf 16711884953) (lf 16711884953)) (node (lf 68727329366109) (lf 108858631045176) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319057) (lf 102264782405656) (lf 1319057) (lf 1319057)) (node (lf 66524279119897) (lf 12818251814) (lf 66524279119897) (lf 66524279119897)) (node (lf 16443547845) (lf 76972793724940) (lf 16443547845) (lf 16443547845)) (node (lf 3482023) (lf 1062968272603676742) (lf 3482023) (lf 3482023))) (node (node (lf 10330428900450345598996) (lf 12080021548) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 13490495621) (lf 129757338239032) (lf 13490495621) (lf 13490495621)) (node (lf 7584210991) (lf 7231970434992514236436) (lf 7584210991) (lf 7584210991)) (lf 3309875)) (node (node (lf 1269903) (lf 136351925076026) (lf 1269903) (lf 1269903)) (node (lf 16040714443) (lf 134155384815708) (lf 16040714443) (lf 16040714443)) (node (lf 136905641205941) (lf 909820588183715882) (lf 136905641205941) (lf 136905641205941)) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 136354072559706) (lf 352291) (lf 352291)) (node (lf 12470512451469747699730) (lf 1062926485121237000) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880247) (lf 846774590507515954) (lf 16577880247) (lf 16577880247))) (node (node (lf 42333143965709) (lf 7379400270195359711248) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816485367955) (lf 1004411577950584844) (lf 102816485367955) (lf 102816485367955)) (node (lf 6241869853) (lf 134148204068872) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609204256956) (lf 882808887232200764) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 7748434236364146507923) (lf 1080949679992438812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 1004411579963850794) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196226605860028488) (lf 8707754992490189996044) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522835) (lf 129749620686940) (lf 3522835) (lf 3522835))) (node (node (lf 14698111123) (lf 1135026961187029036) (lf 14698111123) (lf 14698111123)) (node (lf 40136939708425) (lf 945863686705791044) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657395039200723048) (lf 1098997066267262996) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3260741))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 25841543503883) (lf 1117024657037197388) (lf 25841543503883) (lf 25841543503883)) (node (lf 16443285653) (lf 93462246801416) (lf 16443285653) (lf 16443285653)) (node (lf 1153058410315284696) (lf 8707746006181656166450) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1140973575) (lf 900799095412162576) (lf 1140973575) (lf 1140973575)) (node (lf 64325524332597) (lf 122605478920212) (lf 64325524332597) (lf 64325524332597)) (node (lf 876645) (lf 882782497342275596) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 118759873118268) (lf 2023663) (lf 2023663))) (node (node (lf 10268876933) (lf 9297996768450533867548) (lf 10268876933) (lf 10268876933)) (node (lf 103916332548252) (lf 1004410480989077554) (lf 103916332548252) (lf 103916332548252)) (node (lf 15772246187) (lf 9003074034455920082956) (lf 15772246187) (lf 15772246187)) (lf 3359007)) (node (node (lf 85837127663781805736280076) (lf 9297996781644673400884) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129207314800843) (lf 118760813355082) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577896691) (lf 107756703383590) (lf 16577896691) (lf 16577896691)) (lf 3359055))) (node (node (node (lf 13355901063) (lf 83565836787736) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964941) (lf 122605478772744) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804250415303) (lf 14495973384) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315739) (lf 103361072824376) (lf 16846315739) (lf 16846315739))) (node (node (lf 1187857) (lf 963853888912719896) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 122610043224084) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925315) (lf 972875385442549772) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 9002920942854914785348) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 1134992876326453276) (lf 12282159251) (lf 12282159251)) (node (lf 1614019) (lf 111063492804664) (lf 1614019) (lf 1614019)) (node (lf 139104396091627) (lf 801722103706828820) (lf 139104396091627) (lf 139104396091627)) (lf 3391789)) (node (node (lf 270363) (lf 113261912113206) (lf 270363) (lf 270363)) (node (lf 59928551661581) (lf 1099000918718709842) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724936101522781798452) (lf 107759119400998) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3391835))) (node (node (node (lf 5033385995) (lf 622659) (lf 5033385995) (lf 5033385995)) (node (lf 1433745) (lf 14966128648) (lf 1433745) (lf 1433745)) (node (lf 51133398278219) (lf 107758314094600) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 1062960569982206008) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3422724115) (lf 117657945423896) (lf 3422724115) (lf 3422724115)) (node (lf 1405189058262892568) (lf 122608834625574) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 7449944167) (lf 7453331359479384997900) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 118760812544074) (lf 3211529) (lf 3211529))) (node (node (lf 87971199107220) (lf 963870381587218476) (lf 87971199107220) (lf 87971199107220)) (node (lf 47834057990151) (lf 1004410481660166204) (lf 47834057990151) (lf 47834057990151)) (node (lf 110620845065368920025317422) (lf 8707709960891962720276) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506487)) (node (node (lf 1564823) (lf 9298276008120105762874) (lf 1564823) (lf 1564823)) (node (lf 16174932169) (lf 134155384815720) (lf 16174932169) (lf 16174932169)) (node (lf 9298276040563618513076) (lf 1062942977796014122) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3309923)))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 1138823) (lf 1138823)) (node (lf 1876101) (lf 138555109113976) (lf 1876101) (lf 1876101)) (node (lf 16309248211) (lf 846758097832804360) (lf 16309248211) (lf 16309248211)) (node (lf 9150697582724241866934) (lf 97862709346354) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 81000834017446539126980612) (lf 900799095143497744) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837769598330101906) (lf 118760074739724) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 8389369885) (lf 666609714423037964) (lf 8389369885) (lf 8389369885)) (node (lf 1007727) (lf 7453376421863937851452) (lf 1007727) (lf 1007727))) (node (node (lf 10182836931263069331474) (lf 9297942725255005323292) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 68723570860085) (lf 122610043404330) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315742763) (lf 8707773006888699510796) (lf 7315742763) (lf 7315742763)) (lf 3293461)) (node (node (lf 1286173) (lf 100067235512366) (lf 1286173) (lf 1286173)) (node (lf 119310502125765) (lf 107764958167108) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974511) (lf 1062930883168501780) (lf 1974511) (lf 1974511)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 9298276025712291807322) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1098997070428668052) (lf 118758664650760) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2056315) (lf 9002956961756329164850) (lf 2056315) (lf 2056315))) (node (node (lf 3154239495) (lf 6420169582758764707864) (lf 3154239495) (lf 3154239495)) (node (lf 12685058227) (lf 81368088772628) (lf 12685058227) (lf 12685058227)) (node (lf 942187) (lf 76972793577484) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 1062952873400959036) (lf 1958079) (lf 1958079))) (node (node (lf 6641530511650192507012) (lf 117658213859356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 138551150149788) (lf 122610043469874) (lf 138551150149788) (lf 138551150149788)) (node (lf 62129722712109) (lf 882786895388786708) (lf 62129722712109) (lf 62129722712109)) (lf 3522847)) (node (node (lf 103914386186389) (lf 117659824472116) (lf 103914386186389) (lf 103914386186389)) (node (lf 981897982089117834) (lf 122609103339594) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577880275) (lf 134148203675686) (lf 16577880275) (lf 16577880275)) (lf 3490127))) (node (node (node (lf 13745036271621) (lf 981870486713819164) (lf 13745036271621) (lf 13745036271621)) (node (lf 11068532865973856059404) (lf 105015306240008) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 9076798002144061571222) (lf 134148203675656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846119099) (lf 909834881834975288) (lf 16846119099) (lf 16846119099))) (node (node (lf 1224988445433233416) (lf 1134990677302935576) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968418967) (lf 1062954525352886292) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852597349) (lf 9002812825677532119052) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 107759119597636) (lf 3227907) (lf 3227907))) (node (node (lf 14429905047) (lf 9298122869240100470812) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 14496030776) (lf 1613893) (lf 1613893)) (node (lf 131957302051044) (lf 846758097833099284) (lf 131957302051044) (lf 131957302051044)) (lf 3359023)) (node (node (lf 188431) (lf 138550679928886) (lf 188431) (lf 188431)) (node (lf 12249124504285601153036) (lf 14967046248) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 136905641320629) (lf 129756868476966) (lf 136905641320629) (lf 136905641320629)) (lf 3318163))) (node (node (node (lf 11476770955) (lf 16107044899) (lf 11476770955) (lf 11476770955)) (node (lf 16107552912) (lf 860268902083624972) (lf 16107552912) (lf 16107552912)) (node (lf 67626072694859) (lf 1062958370958917640) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245805) (lf 14496366648) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5570256915) (lf 138548666662936) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550600218) (lf 14966030374) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449927719) (lf 8707709956493916209164) (lf 7449927719) (lf 7449927719)) (node (lf 3326217) (lf 1062960569982353482) (lf 3326217) (lf 3326217))) (node (node (lf 118757994471574) (lf 13422362668) (lf 118757994471574) (lf 118757994471574)) (node (lf 127007486189767) (lf 118760075132988) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943823) (lf 882786896999645204) (lf 16040943823) (lf 16040943823)) (lf 3277113)) (node (node (lf 1318945) (lf 136352864600136) (lf 1318945) (lf 1318945)) (node (lf 16107815112) (lf 76968364179464) (lf 16107815112) (lf 16107815112)) (node (lf 8121147479) (lf 846770195413827626) (lf 8121147479) (lf 8121147479)) (lf 3228009))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 270361) (lf 16107044940) (lf 270361) (lf 270361)) (node (lf 16107765904) (lf 882782497342062600) (lf 16107765904) (lf 16107765904)) (node (lf 7986798647) (lf 882798992432857130) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624500363) (lf 138551552344140) (lf 13624500363) (lf 13624500363)) (node (lf 92484965266054652776169490) (lf 76970042261516) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1126021967331868874) (lf 14496268296) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304224653501) (lf 134148203970616) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12013707411) (lf 9150566928849641881624) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393259) (lf 134153237332006) (lf 138001394393259) (lf 138001394393259)) (node (lf 66528037642343) (lf 882782498953134092) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326221) (lf 9003074072938827055186) (lf 3326221) (lf 3326221))) (node (node (lf 3959644179) (lf 16643981356) (lf 3959644179) (lf 3959644179)) (node (lf 8486466157489772093634) (lf 122608163815484) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8855513644349823500462) (lf 8707754996888236507156) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506491))) (node (node (node (lf 1597587) (lf 3342709) (lf 1597587) (lf 1597587)) (node (lf 56628540137479) (lf 9298140907827865796680) (lf 56628540137479) (lf 56628540137479)) (node (lf 14564352149) (lf 1062930883167813640) (lf 14564352149) (lf 14564352149)) (node (lf 113643749955258445950943288) (lf 846774592655032370) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 702640716170477700) (lf 109960827043856) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1482805) (lf 122604942589964) (lf 1482805) (lf 1482805)) (node (lf 1827023) (lf 972858892767887372) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 909830484996472892) (lf 2105583) (lf 2105583))) (node (node (lf 99516071190675) (lf 6863008536317934354460) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723570810925) (lf 1062972119015325738) (lf 68723570810925) (lf 68723570810925)) (node (lf 16846266603) (lf 1062968268711362572) (lf 16846266603) (lf 16846266603)) (lf 3490073)) (node (node (lf 33537050976269) (lf 131953073193006) (lf 33537050976269) (lf 33537050976269)) (node (lf 50033081294923) (lf 1099000917779185732) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255348851) (lf 882798990016725030) (lf 8255348851) (lf 8255348851)) (lf 3195211))) (node (node (node (lf 1543577607) (lf 3473791) (lf 1543577607) (lf 1543577607)) (node (lf 102266259726474) (lf 122609103093823) (lf 102266259726474) (lf 102266259726474)) (node (lf 47834326425623) (lf 1062947375842476040) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255332411) (lf 1098976173398753330) (lf 8255332411) (lf 8255332411))) (node (node (lf 13892722831) (lf 7895909108658213191704) (lf 13892722831) (lf 13892722831)) (node (lf 134702322573461) (lf 882810540257738772) (lf 134702322573461) (lf 134702322573461)) (node (lf 1892581) (lf 972870987395973132) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 972886384317087812) (lf 8658034801) (lf 8658034801))) (node (node (lf 5838659603) (lf 900805692481929244) (lf 5838659603) (lf 5838659603)) (node (lf 1564859) (lf 1062972119552196658) (lf 1564859) (lf 1564859)) (node (lf 68726792429613) (lf 765693304271880212) (lf 68726792429613) (lf 68726792429613)) (lf 3309863)) (node (node (lf 103914386137229) (lf 9298059832039456702516) (lf 103914386137229) (lf 103914386137229)) (node (lf 59928551710789) (lf 122610043732050) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007157) (lf 103360267517990) (lf 2007157) (lf 2007157)) (lf 3293523))) (node (node (node (lf 9740205143286557491204) (lf 13087653934) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026049777679) (lf 107764957872136) (lf 61026049777679) (lf 61026049777679)) (node (lf 136903762043081) (lf 118759872757768) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727732084797) (lf 1098986069003108408) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1187983) (lf 8043591147639215128600) (lf 1187983) (lf 1187983)) (node (lf 31339772813337) (lf 122606955348006) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443613413) (lf 945832893065134092) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 9003074065242245660740) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 9298275991627431346204) (lf 18143619751945) (lf 18143619751945)) (node (lf 11953940559313576148996) (lf 12818645048) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584211051) (lf 81370840236052) (lf 7584211051) (lf 7584211051)) (lf 3162419)) (node (node (lf 1564833) (lf 12482871354) (lf 1564833) (lf 1564833)) (node (lf 1504262753983479822) (lf 12818645084) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16980582645) (lf 9002812842170206535722) (lf 16980582645) (lf 16980582645)) (lf 3490145)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 10805780625) (lf 136353267253326) (lf 10805780625) (lf 10805780625)) (node (lf 63228026183699) (lf 118756651139080) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130775) (lf 1062968270724628522) (lf 16712130775) (lf 16712130775))) (node (node (lf 24740152582155) (lf 9150269686876188377104) (lf 24740152582155) (lf 24740152582155)) (node (lf 102816619602099) (lf 1004406080392364044) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956382669815962) (lf 6980075528) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975676) (lf 7305793462074738245692) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12013756563) (lf 10469343260) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 122606955462698) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13282160193960349040712) (lf 972886380558991372) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457297) (lf 129756868477032) (lf 3457297) (lf 3457297))) (node (node (lf 12550643867) (lf 1117002666804314156) (lf 12550643867) (lf 12550643867)) (node (lf 8486466157489704943750) (lf 1099000917242314812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323242088) (lf 118757188665364) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178821))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 981902372551442508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16443449541) (lf 6174326792) (lf 16443449541) (lf 16443449541)) (node (lf 141303956283609) (lf 7453367409167124955186) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85771571798148) (lf 131951059927056) (lf 85771571798148) (lf 85771571798148)) (node (lf 64325524299827) (lf 1098983321835044876) (lf 64325524299827) (lf 64325524299827)) (node (lf 193522637176864) (lf 801717702841647116) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056431) (lf 945859282820808764) (lf 2056431) (lf 2056431))) (node (node (lf 99516339658901) (lf 102265050841116) (lf 99516339658901) (lf 99516339658901)) (node (lf 139100906021045) (lf 122607492333618) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040943787) (lf 1098955282677727244) (lf 16040943787) (lf 16040943787)) (lf 3473693)) (node (node (lf 85835946946058649289785356) (lf 100067638165556) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 99740291179273090748661770) (lf 122608834904134) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255332403) (lf 1062947375842476070) (lf 8255332403) (lf 8255332403)) (lf 3342667))) (node (node (node (lf 4764917767) (lf 9664225296) (lf 4764917767) (lf 4764917767)) (node (lf 1053944579064422538) (lf 105012755791880) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1540295949585793046) (lf 108856349229064) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16980599019) (lf 945859281344233528) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706439) (lf 9297861658262689251352) (lf 13892706439) (lf 13892706439)) (node (lf 1098981675319574676) (lf 945860935041040404) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1925351) (lf 6936777489418304241676) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 909834883042984004) (lf 17249050865) (lf 17249050865))) (node (node (lf 10268893319) (lf 963856087936237596) (lf 10268893319) (lf 10268893319)) (node (lf 581699) (lf 107764957872184) (lf 581699) (lf 581699)) (node (lf 110016824881924623630434348) (lf 801722101290909716) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3244331)) (node (node (lf 846764701413228684) (lf 9150422830154240180278) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 59928551710733) (lf 1062964973599031378) (lf 59928551710733) (lf 59928551710733)) (node (lf 112434676557187077582389300) (lf 909834881834975270) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3424599))) (node (node (node (lf 5033271307) (lf 13087752250) (lf 5033271307) (lf 5033271307)) (node (lf 11745452175) (lf 14497079304) (lf 11745452175) (lf 11745452175)) (node (lf 136903761928345) (lf 1098981670956531720) (lf 136903761928345) (lf 136903761928345)) (node (lf 68727329366077) (lf 118760812396600) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1204243) (lf 109961363914776) (lf 1204243) (lf 1204243)) (node (lf 1405154423445291032) (lf 14965735462) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 2007269) (lf 1062926485121597452) (lf 2007269) (lf 2007269)) (node (lf 3514795) (lf 1062958370959097926) (lf 3514795) (lf 3514795))) (node (node (lf 10330428900450345598984) (lf 1135006070465789996) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1026930679425286276) (lf 134148203733048) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960527) (lf 7453331363877431509012) (lf 7449960527) (lf 7449960527)) (lf 3326259)) (node (node (lf 1564827) (lf 138550948364346) (lf 1564827) (lf 1564827)) (node (lf 13893197967) (lf 129755190755432) (lf 13893197967) (lf 13893197967)) (node (lf 16712114357) (lf 118758664765482) (lf 16712114357) (lf 16712114357)) (lf 3195235)))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 138553095848026) (lf 417827) (lf 417827)) (node (lf 12470512453668770955282) (lf 1098955282677071880) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781975) (lf 882803388063350834) (lf 16577781975) (lf 16577781975))) (node (node (lf 42334217707533) (lf 9150287701274697891856) (lf 42334217707533) (lf 42334217707533)) (node (lf 133603213615283) (lf 1004413776973873164) (lf 133603213615283) (lf 133603213615283)) (node (lf 68725718605853) (lf 1099008059235991560) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 882808888037507132) (lf 1056891) (lf 1056891))) (node (node (lf 1220629) (lf 1134992876326191132) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 945860936517435434) (lf 1548349) (lf 1548349)) (node (lf 1925227) (lf 972888579582279692) (lf 1925227) (lf 1925227)) (node (lf 3178773) (lf 134148204068956) (lf 3178773) (lf 3178773))) (node (node (lf 12550627467) (lf 1117024657037197356) (lf 12550627467) (lf 12550627467)) (node (lf 57729259986953) (lf 1004418178778546244) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657395039200706664) (lf 81370840530964) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 58827026571307) (lf 1135043453861691468) (lf 58827026571307) (lf 58827026571307)) (node (lf 134154915823812) (lf 846770192460890120) (lf 134154915823812) (lf 134154915823812)) (node (lf 136905708437720) (lf 9002893911361545863218) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3154255887) (lf 1116971880478769168) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864341) (lf 860280997248581652) (lf 64325255864341) (lf 64325255864341)) (node (lf 942181) (lf 945832893064986636) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 1062968271932588092) (lf 2023647) (lf 2023647))) (node (node (lf 12147957909) (lf 109961632350236) (lf 12147957909) (lf 12147957909)) (node (lf 138551150198964) (lf 1004413779524010034) (lf 138551150198964) (lf 138551150198964)) (node (lf 9224444023324234301610) (lf 801722100888158228) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440927)) (node (node (lf 85837127663780156267462668) (lf 109963242962996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 120410416439435) (lf 122610043666506) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846332147) (lf 14495973414) (lf 16846332147) (lf 16846332147)) (lf 3408207))) (node (node (node (lf 108861718642823) (lf 83567380365336) (lf 108861718642823) (lf 108861718642823)) (node (lf 59927477723149) (lf 12818104328) (lf 59927477723149) (lf 59927477723149)) (node (lf 119311441649815) (lf 6174474248) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315707) (lf 1062952873400696888) (lf 16846315707) (lf 16846315707))) (node (node (lf 9346855575561) (lf 981868287690637336) (lf 9346855575561) (lf 9346855575561)) (node (lf 93694038668630720082395158) (lf 122605479362580) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1089999768121016514) (lf 801717705660317708) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3187075) (lf 118760409890884) (lf 3187075) (lf 3187075))) (node (node (lf 14429642899) (lf 7896134290838605381660) (lf 14429642899) (lf 14429642899)) (node (lf 1630403) (lf 122609103093816) (lf 1630403) (lf 1630403)) (node (lf 139104396091621) (lf 801722104512135188) (lf 139104396091621) (lf 139104396091621)) (lf 3440941)) (node (node (lf 270351) (lf 119858981978166) (lf 270351) (lf 270351)) (node (lf 59929625468941) (lf 14497079388) (lf 59929625468941) (lf 59929625468941)) (node (lf 13724936103172250566708) (lf 1062957271447273510) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3440987))) (node (node (node (lf 5033517067) (lf 1597516) (lf 5033517067) (lf 5033517067)) (node (lf 1974447) (lf 129755190755336) (lf 1974447) (lf 1974447)) (node (lf 51133398278171) (lf 1062957271447273480) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658288700) (lf 1098989367538040888) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570207763) (lf 119856968712216) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 122609103093798) (lf 1531963) (lf 1531963)) (node (lf 7986815079) (lf 972880883000770572) (lf 7986815079) (lf 7986815079)) (node (lf 3227913) (lf 118760812642378) (lf 3227913) (lf 3227913))) (node (node (lf 972865490711134356) (lf 1116992771199516716) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 98531217785703672605851654) (lf 1004413780195098684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194347) (lf 9002857866071852417044) (lf 16175194347) (lf 16175194347)) (lf 3522871)) (node (node (lf 1826967) (lf 13422395464) (lf 1826967) (lf 1826967)) (node (lf 13893181585) (lf 1099008064269221996) (lf 13893181585) (lf 13893181585)) (node (lf 2023543) (lf 1098971775351849002) (lf 2023543) (lf 2023543)) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 3195253) (lf 1204359) (lf 1204359)) (node (lf 15302295684) (lf 981894675969966152) (lf 15302295684) (lf 15302295684)) (node (lf 14698569875) (lf 882786895388639240) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 97863514652722) (lf 2039929) (lf 2039929))) (node (node (lf 81000834017453136196747268) (lf 1116971880478507024) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1089973376620331187) (lf 122610043158540) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 68725718491165) (lf 6936642381429482881036) (lf 68725718491165) (lf 68725718491165)) (node (lf 974959) (lf 891816086486958140) (lf 974959) (lf 974959))) (node (node (lf 10182836929063844724740) (lf 6862999529118679597084) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33539064438813) (lf 122606955757610) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449960523) (lf 9002920912068589207564) (lf 7449960523) (lf 7449960523)) (lf 3326229)) (node (node (lf 15944730714125) (lf 102266258800686) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564270279) (lf 122608700686404) (lf 14564270279) (lf 14564270279)) (node (lf 17248952557) (lf 1098959680724336660) (lf 17248952557) (lf 17248952557)) (lf 3260743))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 90068884532267569981440010) (lf 9298276037806919712880) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 134154513055892) (lf 93465468026888) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615731) (lf 118759201931314) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301723143) (lf 6715317487938654404632) (lf 5301723143) (lf 5301723143)) (node (lf 103915996995733) (lf 105013293023252) (lf 103915996995733) (lf 103915996995733)) (node (lf 876579) (lf 1062926485121449996) (lf 876579) (lf 876579)) (node (lf 9445859000902036996286) (lf 1098981670956793916) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237015) (lf 119857237147676) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 122607492628530) (lf 1564735) (lf 1564735)) (node (lf 62129722662989) (lf 118757188222996) (lf 62129722662989) (lf 62129722662989)) (lf 3162407)) (node (node (lf 103914386186381) (lf 119858847760436) (lf 103914386186381) (lf 103914386186381)) (node (lf 1053955576127045770) (lf 1062960575552520266) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880243) (lf 882808885621522470) (lf 16577880243) (lf 16577880243)) (lf 3539279))) (node (node (node (lf 40133315338245) (lf 100060054863916) (lf 40133315338245) (lf 40133315338245)) (node (lf 1351139265865949196) (lf 122607492284424) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 9076798002144061472918) (lf 882808885621522440) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298289549712696230074) (lf 118760409694264) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1224996691971784716) (lf 95667712540696) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 104465887019158) (lf 1062972117538930708) (lf 104465887019158) (lf 104465887019158)) (node (lf 7047258181) (lf 846753699786588172) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 1062957271447470148) (lf 3252619) (lf 3252619))) (node (node (lf 7896026202252887867526) (lf 8855419025868775440412) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 55530505183301) (lf 14497079352) (lf 55530505183301) (lf 55530505183301)) (node (lf 138554573168874) (lf 882786895388934164) (lf 138554573168874) (lf 138554573168874)) (lf 3440943)) (node (node (lf 10551816850932691550222) (lf 9298059833138968330294) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 12249124504285601103884) (lf 129756869156972) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16980549875) (lf 134154915053606) (lf 16980549875) (lf 16980549875)) (lf 3375457))) (node (node (node (lf 13624254603) (lf 16107044931) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 1004384090159480844) (lf 1466419) (lf 1466419)) (node (lf 12765696388745191374922) (lf 1098987168514752520) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 139105067245757) (lf 129756868476984) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5570453523) (lf 9298059816646293913624) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648939) (lf 12818645030) (lf 103916399648939) (lf 103916399648939)) (node (lf 6912794663) (lf 9002857861673805905932) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 1062960569982451786) (lf 3178765) (lf 3178765))) (node (node (lf 118757994471572) (lf 622636) (lf 118757994471572) (lf 118757994471572)) (node (lf 113812943986823) (lf 105015977672764) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943791) (lf 882786897804951572) (lf 16040943791) (lf 16040943791)) (lf 3326265)) (node (node (lf 2214830105) (lf 138551887888456) (lf 2214830105) (lf 2214830105)) (node (lf 13826064528) (lf 765688905285599240) (lf 13826064528) (lf 13826064528)) (node (lf 8121147447) (lf 9002857878166480322602) (lf 8121147447) (lf 8121147447)) (lf 3260777))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (node (lf 270353) (lf 16643981388) (lf 270353) (lf 270353)) (node (lf 1728595) (lf 891789696731021320) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 9002893906963499352106) (lf 7986667575) (lf 7986667575))) (node (node (lf 7453250302387237781643) (lf 5756068777307456864272) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031319406406334308386) (lf 105012756152332) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 999919527894007962) (lf 14496366600) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 139104664527037) (lf 129749620686904) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14161191059) (lf 9298140881439586730008) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 134155384815654) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642341) (lf 882782499758440460) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375377) (lf 14496366684) (lf 3375377) (lf 3375377))) (node (node (lf 6107389979) (lf 16912449580) (lf 6107389979) (lf 6107389979)) (node (lf 7896134315035445444742) (lf 1062954528037240892) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974385) (lf 972888580119150612) (lf 1974385) (lf 1974385)) (lf 3522875))) (node (node (node (lf 873778601320824964) (lf 3252619) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 10846928735012479320070) (lf 9298239987019668127816) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16443400389) (lf 1098959680723648520) (lf 16443400389) (lf 16443400389)) (node (lf 13872528070710259515448) (lf 846774593460338738) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 79174300680324) (lf 9664299024) (lf 79174300680324) (lf 79174300680324)) (node (lf 31339638579221) (lf 1062926485121654796) (lf 31339638579221) (lf 31339638579221)) (node (lf 23623368796) (lf 666609717644263436) (lf 23623368796) (lf 23623368796)) (node (lf 2105567) (lf 909830485801779260) (lf 2105567) (lf 2105567))) (node (node (lf 10268876947) (lf 100066027552796) (lf 10268876947) (lf 10268876947)) (node (lf 68723570810909) (lf 1099000916034355242) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906726091) (lf 1098997065730392076) (lf 15906726091) (lf 15906726091)) (lf 3522841)) (node (node (lf 51129237020685) (lf 136351119769646) (lf 51129237020685) (lf 51129237020685)) (node (lf 43435877294091) (lf 1004413780866187334) (lf 43435877294091) (lf 43435877294091)) (node (lf 7852679251) (lf 118758664650790) (lf 7852679251) (lf 7852679251)) (lf 3244363))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (node (lf 128655344124075) (lf 122609640030271) (lf 128655344124075) (lf 128655344124075)) (node (lf 1540295949585891398) (lf 1098976173398310920) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 8255266907) (lf 9003074055346641010738) (lf 8255266907) (lf 8255266907))) (node (node (lf 11745222795) (lf 8043483061248158040088) (lf 11745222795) (lf 11745222795)) (node (lf 12685058197) (lf 1004410478975811604) (lf 12685058197) (lf 12685058197)) (node (lf 1925349) (lf 765688909446594572) (lf 1925349) (lf 1925349)) (node (lf 1056889) (lf 8707755023276515573828) (lf 1056889) (lf 1056889))) (node (node (lf 5838659591) (lf 8043681221830785957916) (lf 5838659591) (lf 5838659591)) (node (lf 1564855) (lf 1098983324385181746) (lf 1564855) (lf 1564855)) (node (lf 68726792233005) (lf 6936741465019331723284) (lf 68726792233005) (lf 68726792233005)) (lf 3326247)) (node (node (lf 6936696433977169445004) (lf 981883680853688372) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 42336231399437) (lf 122609640112210) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867123) (lf 103361072824358) (lf 68727597867123) (lf 68727597867123)) (lf 3342675))) (node (node (node (lf 1138699) (lf 12080021539) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852390) (lf 122608834625544) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16711885001) (lf 103360267517960) (lf 16711885001) (lf 16711885001)) (node (lf 70926889558125) (lf 118760543928376) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10805715085) (lf 6863008534118911098904) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136309) (lf 105015306240038) (lf 66524279136309) (lf 66524279136309)) (node (lf 15906676933) (lf 118756651499532) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 118760544108614) (lf 3326211) (lf 3326211))) (node (node (lf 31337759285257) (lf 810743593928343596) (lf 31337759285257) (lf 31337759285257)) (node (lf 11953940561512599404548) (lf 14966128696) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584211047) (lf 1062930883168108564) (lf 7584211047) (lf 7584211047)) (lf 3195187)) (node (node (lf 1826977) (lf 113262180548666) (lf 1826977) (lf 1826977)) (node (lf 1504262753983447054) (lf 14966128732) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 139104933028021) (lf 846770192461004842) (lf 139104933028021) (lf 139104933028021)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (node (lf 88521156264080) (lf 131955757547606) (lf 88521156264080) (lf 88521156264080)) (node (lf 12470512453668972421186) (lf 76971988058120) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130743) (lf 1062942977796309034) (lf 16712130743) (lf 16712130743))) (node (node (lf 24740957888523) (lf 9297843639466133225488) (lf 24740957888523) (lf 24740957888523)) (node (lf 100617462112403) (lf 882810539720867852) (lf 100617462112403) (lf 100617462112403)) (node (lf 6241869901) (lf 129749620588552) (lf 6241869901) (lf 6241869901)) (node (lf 1153060609606910140) (lf 7453367414664683094076) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14161240211) (lf 900805692213264412) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 882810541734133802) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13282196222757368004680) (lf 891789698207891468) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490065) (lf 134154915053672) (lf 3490065) (lf 3490065))) (node (node (lf 14698127515) (lf 1135017065582231596) (lf 14698127515) (lf 14698127515)) (node (lf 1646665) (lf 909834889686761540) (lf 1646665) (lf 1646665)) (node (lf 1657386792662171752) (lf 118757188763668) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 1117012562409111628) (lf 1400875) (lf 1400875)) (node (lf 14564237461) (lf 6979633160) (lf 14564237461) (lf 14564237461)) (node (lf 1153058410315284696) (lf 882803389674061874) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1171471) (lf 136349106503696) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 1099000914021089292) (lf 64324987412501) (lf 64324987412501)) (node (lf 23623368736) (lf 76969572352012) (lf 23623368736) (lf 23623368736)) (node (lf 2056415) (lf 8707809062073997606972) (lf 2056415) (lf 2056415))) (node (node (lf 10537345173) (lf 7379535384781250838556) (lf 10537345173) (lf 10537345173)) (node (lf 139100906021021) (lf 860290894866645042) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846250187) (lf 1062926485121990668) (lf 16846250187) (lf 16846250187)) (lf 3490077)) (node (node (lf 85837127537679366701088780) (lf 102266661453876) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99740291233316286277107722) (lf 1062972120894373958) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7718199347) (lf 1098976173398310950) (lf 7718199347) (lf 7718199347)) (lf 3391821))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 4765048839) (lf 4765048839)) (node (lf 33538124898317) (lf 122604941836296) (lf 33538124898317) (lf 33538124898317)) (node (lf 12618104419007622332438) (lf 111055640920072) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980599003) (lf 118759872757816) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892968591) (lf 783709901133545496) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 1004418175557320724) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 7231925394598193938444) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 909834883848290372) (lf 17249018097) (lf 17249018097))) (node (node (lf 12282175639) (lf 981870486714155036) (lf 12282175639) (lf 12282175639)) (node (lf 614467) (lf 122608700391480) (lf 614467) (lf 614467)) (node (lf 110016824868412175078228012) (lf 6936777493816350752788) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3309867)) (node (node (lf 846763051944411276) (lf 109963377180726) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 59929625468997) (lf 1062972121699680338) (lf 59929625468997) (lf 59929625468997)) (node (lf 13724936103172250681396) (lf 118760409694246) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3490135))) (node (node (node (lf 2885804043) (lf 13423370312) (lf 2885804043) (lf 2885804043)) (node (lf 16040452267) (lf 14966030344) (lf 16040452267) (lf 16040452267)) (node (lf 1117012018962432152) (lf 909834881834975240) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 68727329235005) (lf 111056849027128) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1543675923) (lf 10201169944) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058262908980) (lf 105015977410598) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1876165) (lf 1098955282677432332) (lf 1876165) (lf 1876165)) (node (lf 3383707) (lf 1062958370959196230) (lf 3383707) (lf 3383707))) (node (node (lf 119307280507029) (lf 837769590141796396) (lf 119307280507029) (lf 119307280507029)) (node (lf 1630279) (lf 134153237332024) (lf 1630279) (lf 1630279)) (node (lf 7449927727) (lf 972880883537641492) (lf 7449927727) (lf 7449927727)) (lf 3506485)) (node (node (lf 1826971) (lf 9298059835337991585850) (lf 1826971) (lf 1826971)) (node (lf 16040714439) (lf 129757338239080) (lf 16040714439) (lf 16040714439)) (node (lf 16980549861) (lf 93464662835242) (lf 16980549861) (lf 16980549861)) (lf 3228003)))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (node (lf 1482885) (lf 136355548954736) (lf 1482885) (lf 1482885)) (node (lf 14698602707) (lf 801722100888010760) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 909824986230226994) (lf 16577781943) (lf 16577781943))) (node (node (lf 42334217805837) (lf 9297861653864642740240) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816619585683) (lf 945860934504169484) (lf 102816619585683) (lf 102816619585683)) (node (lf 8389369933) (lf 666609713215078412) (lf 8389369933) (lf 8389369933)) (node (lf 1056879) (lf 8707746011679214305340) (lf 1056879) (lf 1056879))) (node (node (lf 29139004497941) (lf 95667980976156) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064504365) (lf 1004418177033715754) (lf 33539064504365) (lf 33539064504365)) (node (lf 7449976939) (lf 909804096717406220) (lf 7449976939) (lf 7449976939)) (node (lf 3195157) (lf 1099008059235991644) (lf 3195157) (lf 3195157))) (node (node (lf 14698111115) (lf 1135043453861691436) (lf 14698111115) (lf 14698111115)) (node (lf 57729259970569) (lf 122610043617348) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194349) (lf 1062930883168403476) (lf 16175194349) (lf 16175194349)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 9298140915524447191126) (lf 58827831894059) (lf 58827831894059)) (node (lf 118761350267028) (lf 882798990016725000) (lf 118761350267028) (lf 118761350267028)) (node (lf 140754200477912) (lf 9002902918560800620594) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 5301739535) (lf 9298275985030361579536) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299797) (lf 1004396185324437524) (lf 64325524299797) (lf 64325524299797)) (node (lf 876647) (lf 118756651352076) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 1098997068951617596) (lf 2023615) (lf 2023615))) (node (node (lf 10537312389) (lf 10469605404) (lf 10537312389) (lf 10537312389)) (node (lf 138551150198940) (lf 1004418177570586674) (lf 138551150198940) (lf 138551150198940)) (node (lf 1941613) (lf 81367618863124) (lf 1941613) (lf 1941613)) (lf 3473695)) (node (node (lf 85837127663781805736230924) (lf 12080218164) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 129207314768011) (lf 111063492952138) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443662547) (lf 6174474278) (lf 16443662547) (lf 16443662547)) (lf 3440975))) (node (node (node (lf 13745036271623) (lf 13087473688) (lf 13745036271623) (lf 13745036271623)) (node (lf 1351112876580225036) (lf 14965587976) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 118211661586583) (lf 6979780616) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 1098981670956531768) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143082815497) (lf 1080947480969183256) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 105013293416468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876069) (lf 801717706465624076) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 118760409989188) (lf 3195139) (lf 3195139))) (node (node (lf 12282159239) (lf 8043708243428550230044) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 115461539381304) (lf 1663171) (lf 1663171)) (node (lf 1135039063399416036) (lf 8707664924895688933396) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3506477)) (node (node (lf 221207) (lf 131953610063926) (lf 221207) (lf 221207)) (node (lf 12249052438445024641036) (lf 14967046236) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104933028083) (lf 115454895603750) (lf 139104933028083) (lf 139104933028083)) (lf 3539291))) (node (node (node (lf 9597722763) (lf 13826023502) (lf 9597722763) (lf 9597722763)) (node (lf 16174669969) (lf 129757338238984) (lf 16174669969) (lf 16174669969)) (node (lf 67626206978123) (lf 1098986069003108360) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672121417788) (lf 118761349333048) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570224147) (lf 131951596797976) (lf 5570224147) (lf 5570224147)) (node (lf 33539064487979) (lf 122609640030246) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274567) (lf 846753701934104588) (lf 7047274567) (lf 7047274567)) (node (lf 3260681) (lf 1062968272872112202) (lf 3260681) (lf 3260681))) (node (node (lf 972865490711134356) (lf 1135007169977434156) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 98531217821732469624815622) (lf 945860937725395004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194343) (lf 7305793440084505690132) (lf 16175194343) (lf 16175194343)) (lf 3178809)) (node (node (lf 1564815) (lf 119860189937736) (lf 1564815) (lf 1564815)) (node (lf 16174932113) (lf 1099008066416705644) (lf 16174932113) (lf 16174932113)) (node (lf 8121147507) (lf 7231970447087142141994) (lf 8121147507) (lf 8121147507)) (lf 3178857)))) (node (node (node (node (lf 1597575) (lf 3228021) (lf 1597575) (lf 1597575)) (node (lf 30239724199943) (lf 1080973869248512072) (lf 30239724199943) (lf 30239724199943)) (node (lf 8929206034056095482002) (lf 891794094777597960) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440393833) (lf 1062947375842525234) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86321394720907) (lf 98965710602256) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089971177462849682) (lf 105012756447244) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12839492372788972978204) (lf 7231790286609372577804) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 14093889000144529899582) (lf 891816087292264508) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10182836931262867980292) (lf 98966515908636) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570860077) (lf 105014769811498) (lf 68723570860077) (lf 68723570860077)) (node (lf 8255266891) (lf 9002956940865608237068) (lf 8255266891) (lf 8255266891)) (lf 3375385)) (node (node (lf 51129237069837) (lf 109962840309806) (lf 51129237069837) (lf 51129237069837)) (node (lf 14564270277) (lf 1062957277017636932) (lf 14564270277) (lf 14564270277)) (node (lf 1974509) (lf 9003074038853966594068) (lf 1974509) (lf 1974509)) (lf 3293511))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (node (lf 102816082649227) (lf 122605479125012) (lf 102816082649227) (lf 102816082649227)) (node (lf 134154915709076) (lf 97860293378056) (lf 134154915709076) (lf 134154915709076)) (node (lf 8389615707) (lf 1062968271261499442) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301985295) (lf 85772107743256) (lf 5301985295) (lf 5301985295)) (node (lf 134702859460787) (lf 122605479067668) (lf 134702859460787) (lf 134702859460787)) (node (lf 942147) (lf 1098955282677284876) (lf 942147) (lf 942147)) (node (lf 8658067577) (lf 1062952873401057340) (lf 8658067577) (lf 8658067577))) (node (node (lf 3691192343) (lf 131951865233436) (lf 3691192343) (lf 3691192343)) (node (lf 516155) (lf 105015306682418) (lf 516155) (lf 516155)) (node (lf 68727060930637) (lf 81370840088596) (lf 68727060930637) (lf 68727060930637)) (lf 3211559)) (node (node (lf 88521223348365) (lf 131953475846196) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053962173196812426) (lf 1062972121162809418) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315731) (lf 891816085010481190) (lf 16846315731) (lf 16846315731)) (lf 3162451))) (node (node (node (lf 40133852274697) (lf 360483) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 4228317192) (lf 1433647) (lf 1433647)) (node (lf 14564384969) (lf 891816085010481160) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 107758314094648) (lf 2072701) (lf 2072701))) (node (node (lf 1224996691971784712) (lf 6715425574329711493144) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135252682399922) (lf 1098983322371915796) (lf 135252682399922) (lf 135252682399922)) (node (lf 7852630117) (lf 882782497342423052) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 1098986069003305028) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 9150566931048665137180) (lf 1253401) (lf 1253401)) (node (lf 11953940561512800755778) (lf 14967046200) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 138554371817700) (lf 909808493555810324) (lf 138554371817700) (lf 138554371817700)) (lf 3457327)) (node (node (lf 1319067) (lf 1116992771199696950) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 129757339123820) (lf 1695823) (lf 1695823)) (node (lf 139104664576181) (lf 134148204068902) (lf 139104664576181) (lf 139104664576181)) (lf 3408225))) (node (node (node (lf 11476787339) (lf 16107724912) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 105012756004876) (lf 32439284441139) (lf 32439284441139)) (node (lf 12765561280206010400794) (lf 111056849027080) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 139105067180221) (lf 134154915053624) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 82814444134824463330082835) (lf 981868287690899480) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103916399648923) (lf 14966128678) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040911047) (lf 7305793435686459179020) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 9003074068540780544074) (lf 3244301) (lf 3244301))) (node (node (lf 1946378259) (lf 13825065004) (lf 1946378259) (lf 1946378259)) (node (lf 127008023060679) (lf 122608163717180) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911055) (lf 8707745989688981749780) (lf 16040911055) (lf 16040911055)) (lf 3359035)) (node (node (lf 2214830097) (lf 13825065036) (lf 2214830097) (lf 2214830097)) (node (lf 131955221397648) (lf 801717702841434120) (lf 131955221397648) (lf 131955221397648)) (node (lf 7986896983) (lf 7305793452179133595690) (lf 7986896983) (lf 7986896983)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p28119 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39dc0888e189ea319ac2e94f498336047a7a3c34b06cd12ce33684b29e8b0d8c2a78f278f2238c641388049c0f131c1244da58cda174a6c3c3c507a639b403e8ce69b0b0f7c1f48e6709ee01241ba4d4b8dc220842e94d4984761d2436a878d06cd34fe10a84d70b52130c27c8db49a7718640ad82e09a63094c667c4e91cf91e8e3d188330f1932ce0d3809c9943138c01a83669187170432d82a0917303d408f47098cea037c41b88390e111c6640687188f871e8c41986fc8f6300ec1b647ab8e4a1f9c41746e58c9e12222a8c07b014515361ab86e489671544259854c8eef14641e4854e8dcb14cc04283bc85e30b2415d8d58844f0d4c1cf836c82031964186405d8276008400380e70145001e081810103f1000605780d3016e016c02e80b50eee001c372802d044e00a405680a700f600a4277821d00520d4c09c836d073200042cf855d066217c43d840019a8200046c24227844e00a401780a700f600b41788ac51afe13a42cf855b0a461eaa178c029014e01ec05681c505e11d9e3b2883310350bc60148767043a0a9416582c10f623b947318e331baa188c17847b18b3e15742ad85250a461a3435487ab84e209ea3b3c4d709da13a47728e630c46375427c8f490e8f143c376cf450e79089e0178f3f005e00b40148d7d044e34fa372c76706a600a4277836d073200ac01686e51942000464b46e580521d9c277821d005e00ac09c8135117222ec46088c30692160c25283f107460f643d886ed0eae09641178270800f1ddc05a805d00b602dc069800719651a4e252858307e11a4634886a10d2500261628f26800f00b43a386e5000e00a4277835306da029c03d807d00121e961cf8d3c801300043d2851900120e646a547a5873e361a372c6e5005e00b401480a700f601f46a48d790f86002469d473f829e05ca004c4d90012000c27c8f490e7a1cfc36a86d90fee1d2c3d2850d1a62150c1d646e5805e00a43d5821d058e0b2c26c8029014e381c03d807d0f86333c6d28dbd1c621b923d5c4ed09b200bc3d58e07805202b405381c500f601f476f8e990f86381c7a38ed28f5700bc01484d9015a029c0e2807b00fa333c71887c309da1eac6de4e319ba20f246e64ccf89b213e47a4873d0e7e1b5436c87f70e96143c3118e491bd209446984747805a00a43a38e3106a613bc6678747000e38c6017802d1afa00bc0148d3f9a7e08741658ee29a7f13b47714747805a00a47a8835309de1d1c667c36d1a7e0e640008d828e8f001c7a846e98dd21d1a003c029199d00060048007000213f411483751ba71d143cfc7db0f3d089e10e82c11cc200a410e82a5000e00140008e31044e374a7a8c02d005e35f40178029015a029c0e2807b00fa3b3c3e184df0b8a3b6c74a8e051e8f0f243724cb38eee02d46594ca790661e8a3b3c02f0056329c3b34cb380b632cc7a88353005213bc1b6802b005a3d1c667c4ef043a10cc6674f51805e00ac0168029193e342c7a7c2cb1e9b13b410e4cb380ba016c6594f4b8daa1e627a4c007000213e41144cb38b8a00a43b38cb306a613bc10e836d1e92333e09c8cce9e9300ac0168f47873e32927a2c8330fed333e29b82c7026a22e446085430a8e232446686cd0d2532ce017802b194f333c65947678ece329a79ec8330e9138063cd87a48eef066c0698f3d0eed34c600380030a3608e265dc15103f11df6374877c8f573694372c009000e000c12882390e921d3c36a86e510061eac2a783ad0cda3b4a3e1c51b0a3238023bcc6e10f851dde3bb8cbb0ef234c279ac4f706e91de601484ef043a0a9402d802b005a325c65782cb058232fc65684db0b52188c3bc85d09e631b643fc4d31805e00ac6594cd78a1e12e42e54779903a1b643bc82f299771ddc0698ca703363cf2653c02b19751da637087688f371b643cd4777816a017402d80b701a6066c6538f3d09f20024000800704521d14372879f06ea1cf436a87f70eee00a466784ef043a13bc1a9802b005a00a466b8ca107320db266bc2a509f20b041658cd719de3cd466d4cd789b6143c311842f19cd333e000800709f208a439e86d50fee00bc015802d0052327c66f8d31043a0a9466782cb19ae0bc2698c4d709da143c66bc6231a15329e01480ad0ecf00ac017802d0052001c002800119ae3cc41528ca7059633ac698822785a216a411382890e7e20d43b34f43875a3cec3a74ccf993e0b046674f41906a1cfa79fc4ef09d23b82375c59110221bac3f184ae99af3cc466b82c1194d3cf601480ac9e771b943d54f398d8a189a79ac2d105d90bc6003800105a20bc479a82269e6f20cc39e4f358e7a20cc3bb474d904e1d32799c4f90a1d3cc610e84ef1a0d3cbe0708f2d8fc61c36409870c8ac3082c05081c882ab05540ac80268abb1584263855c9e57055c0a980269e5305340a5802693b3193c0c784888ddf15ac36480b5040e12b43ee87e30dde1bac3e8870d1022120c06e83cd0b2123a64ec82eb05ce23a24ecc9d905ca23e2793c1051e4b16e414f4f2383c207a40e64f219e42397c1e38e6e9e430f2c1e88e5a9e3f3c7c73983d31cb53c7e1e683c71cc53a3e1e98e8e9e3b136c31185ca9e37078c0f581cc99ef33dc67d83d11d7533de1e983cf19ed31e61c8839718f10d861a583609e133c6c69283d11e113c6e1e983cf1a41) (q (ReplayFast.packedGroup 6 0x16c23e6c82d0f99206641c88368fa720e43e947af90721eba3c0c8390f011d4e41c87528fdf20fc3f746e7907e1b9a3e8c83f0fa11f2641f87c88f6720fc3d9477f907e1dfa406c80d10411dee406877a8fb3209c3ec47a7904e1e9a37fc8270dfd15ce41a85728e7720cc39d46d390661b4a3dfc8330f7d1a7e422869e9017212434f47f590821a7a3f9c8470d3d1fc6421869e8fdf20f434f45b1903216c22b9c80b0ae5130e3f884c28fdb1fbc26147eb8fda130a39dc7eb09851ce63fa84c28e6f1fcc26141dd8e72077239ac73703b91cce39d81dc8e271cd40ee46e78e66077207fc71301fd004637380108dc71b8c00846df8dbe004236dc6db00211b5e36b80108da71b4c0084fe787d20f0217cc33f05f10bee19f82fa87570d3c1d543af869e0eba20ac35108293f162508fc49f7b0d147de46e589421b927d0c3451f413f961038f6a9ebf0d5c7af4f6186ae3d827b3c5c31ecd36161ab8d8499430d2c6504f5586ae3d52370c34d0dc11ec61a987b08837128420d42278076089a080c345020109c61a4827087e312941f8436d86a60db2242c4a109090f061ab83c087770d5c1dd43b986ae0ee216fc34705bd0b8e1a382e286270d14189430d868a0c32185c3450615107e1ac841e87170d541c5445d8946117222dc4a308b50b761a382dc85c30d1c170438d86aa0e321c4c35507110e161aa8384870f0d541c343bd86ae0ef21dfc357077d1236250848c8913128424444878942121a245c4a1091534ee1a38d3a9fc705ac7f0c7e10e4320b43904fdf825e05d27eeccaf1b72094c6d04fdb806a0d927eccf7306c93f5e07a8fb28ecb1d94419881b0ba13f563b987cf8fce1f3a3b8c82d0ee13f4e23481789fa317441b28fcf8f2a208a7e6c0f31f653f2e6e48da304a632c27e4c71b10453f1e2a9855509a93f160cb86e49f87032c063802686cb0d2c1b24fc1832e03040fc473184021fa40d8878b0e613efe10681729f7b19441864fbb8aee15d426a4fb9868e053c16e4fb78fc220ae416882a98433edc61081a903562fe2610cc21034a303a7dbcc1b1806069c6334d1d878a0f4c68e4fb58d461aac3444fb3869600d408e8f7306c93ec67d189409f5f0e841f4838c9f473e8c4c2430f868a0c3a7d6c1df03d205ca3a8c7890ea13eae0f381f502e53ea67d2820903d2072a7d3c2a3004e08fc0ca8310851308541444fa5841205ca7d1c31d13d53e86328830e900b1b344024f9f89ee01242878f9d80ca1ffe3ff86f98fb61be27cdc0b504d50c461a283109f330d1432883109f2f06340e64f958a6602141254f938d7e172433a4f9189da0b0c10e4f8f89ba143a7c6c5810afa13527c5c21300d608ea1f7c3a107de0e32459c8b3128a02444c44ee99dd23b5c1ca8ec49a93094c6a44ee9872e0e4c774488d9196223404888d89a2f339c0b38ca49a03340468b8d05078a34aa68bcd011a2e0f0c6844f43872e13741b24d1b84a601ac1e68f429a2f0f24680cd1b1a2e0f3c6804f8991d23e244d682e913813e2647488e09f0f00f409d4f7f8d561a8431b4f43869e14847a18f7e9f0b0f2c1e38edc9f0700cc1b34f81868a16d42dc830c9eff084c03a823a86cf13841b34d4987a6138428d834b042601ac0198d488f2b1f6c3ca4f7d83be07a40bd4f7b89da17ca38dc7db0e353de601c821c9eef139434385f29eeb0d2c1e881a719421bcc7b9c7970e3b1e2438e4f71879e0f446094f6f8ad60d0c05a82689edb15ac2a085909ed71b242564f6986aa1294251838c82fb20cc3b2417982f207840be4f678222107a16bc34105ad3d9636e878e9ec700bc1b14f6180fa0eea7afc18f03160eea7aec4a302aa009c0c481f88eb720fc3ad41af895a06bc7acc7df0e5720e43954f5782a205ea056c64d0c961352054c0a9002a02b27aac07d07793d4e0ec80dc9b0f193c3474d8580fa0efa20dc65308361222698c5270ab51f963f387e499af00dc003802693230d1432c88058aea1af23fcc4a1068a196c35e47998bca1a320e8c5c302220a7a0e7c1cf03be07423a4c4c31eae153a379c2af01e6047a370c4fd009e0dda36ec8350de51b5636a8e7a8db303a405346d598a613bc72e83970f321d24736834f09ae13a473e83c506c61e4436e88050a321b5437085488dab135c2768e7f18a61e643a48e6d09d239f42778e5d072e0d3c1e283630f1a1b543f5878f0db21fe46da821109f23d542e3850e8e7b194435e46398a82264231ac6390d4618d2370ccd709d239f462984ef1cba0e5c3cc87491cda0d3c26b83c506c61e3436a87eb0e7a13b473f84c904321b846da8505008e08ac7aa82cf0b523d4c14f8e1899af08446da46e189ae314c3cc87491cda0d3c2778e5d072e13a473e83c506c61e4c37088210f1e1b643fc84ed19ae39fa3ccc02f1a611d263a484cb098e1e641a68e6707d20ef269fc6cd0d111e663cc8d3189de3972667c5a91c311e663a48c53072e333c3c686d50f32132c2638d850779333e26b83648e93314c26b807d19ce00ac2778e5d06960e5c1b28ccf0f221b74402878d0daa1fac3a484ef1cba0d2c03e8ce7010a37b4698821300ce00842768e7f1b0e146c7ac8d3f1c313d6e33583d50a9d3d6626b84c90a9e08ec33682f51c9e0aec150435f86960d7a7abc80310661faa7aac34f0a32130a7a9c5a70b52) (ReplayFast.packedGroup 6 0x2c1435883450d522bbc34582ad0cda0bdc4d950e580d60272871c03d1e99438617b851b1f15437e0e48332a1bb0d1419a50db80f6091286cc39509ee435e0248376a1ab0e4427b8f8ea1a716bc07e8412a1a320342e850cf8b5217427eacfd5089943367969050936315ac2c849219242271419089b08b7b17042de50cb8c8219da864c4eb0f61411e2ee85ef1f193db605f90468ce73db43395085840e02dc84284aea18f082c0e650c5808e00bc0328f6506c1430e0a086c72183081485fc16b0e421f8425750bd8332196c24450bb8d96179431950b98182030c013505f840e417a16cc60702920b6285bc1410bf6112a66bc07b19ad42d6100818309263fb2859c2e9027e17f416c50b1835206ac65250af8922126c48850ad89222332855c63f1f053bee102816c9d9b17ec3134973827e05044b9410f9a0220b476683d31df5042e087810b03f13bde77b8d25078e3b62854c5430a7e265a4b0c4970932123c4b048d791b614fc46b49098a862422853d0a7092e126c46050a79206126446650a58272071a784cf091da9428e3639023840a408a850c345031a07e284fc18d062142761609040a13701ec84c506da0da0d8a84cc5290491414e1979052a0bb1dfc17d5055831a3e827a2c1ff0d82024c82e472f8fde4152387c1ff0e1e1cbc7a24847908e425e79680dc902f1b241038816a12b049c09980268e6b1cd406e501f840e407c06f5093882e116a848c0470455423e02f816ca11b14c4125508b8402211a844c49b092e2542461c2a11186170c244508782a60b72842c3e50f731ee43f14189831204ac0e45083820a0a6a840c15b08b926ae05b80b5135541fe20f843ca0fb080c40b4f838d863e0a83dc35906ae121a83cc18d039540be81787b68f7b1ccc3de472d81be1cb40d84fc18a823f0283bc04709f23d4283acf310fd50be60c282f8a0e7026c838c7050f2d41be1729024a0db143c835cf310f1d3db67b684aaa0d314041c5506789d20872832c7cd0fc1418e7969038a0c31f4c3ef505f816e037240bc569016e205a82ec53f2079416e3e487dd095d4166355848a9ebb02847ae50578312062c01347358e1a1cd23dac7d30f6941564078590a0a706347cc4fdf84123f7a828c207095d413e1f483a08ec7062409581ca8e231e8c1b246ef8ad602d43de87b30e221d8c40786eea08715ac05a87dd0fc61d6c38688110ddf3dbc82180dc8c93061c32486eea09b1a8c355868ea097153c38288088c23184435e5049874a411e2b883e48b7b16f435e50458ae209a2821c2530b21410601e821ca07f1964188503d816a15ac40b503b9f36037219fc321067d40e605a80dca06f1acc13850358302190417d50338a52091a65dc4a3197540c6327900a8fe31fc4817c7cd089940b602f80dea0573e54814c0cf04e1409e0978178a04b081c02f9023895e3f840b6470b8e421c2a810c05f01c2407e79684aea03b1d6c383501b83e205ca80cc649074a120a80bc0bf07cd3d662a088169087126c33a448d8cb6123233ac20101223f947ac87e303b21c3406e456f8c0e0524226433f8c82060419f849b0d8608043ee87df0efe1cac40c82fb05f206c40d986770cea210c035851b0b5203cc049854b10063cf40be873b04720a24302856f0fdd3fce2b48ff2a02b132414f5013830e192417d50118bba1a22807c14f05c5403636184970a8e3e0a805c18f09154026343843e9eb308047ac5001841204bc0e44fc18d8240047f248398c8220e42b58231101e1d6c3bf8fc104d1401e3ad8268a00b06642cac65b0915163e2ca86970b1d400e10084aca0031f7c3f1881910223ffe33b869b0b213ff611882689ff71f942574ff98bde1a227accfe51eb206ca7fbc6d30e2a04727fac7e50ec13fce05b83e49fe31c3406f4fef830206ca7f6c1b31eb212b27f5c64f09153fa6369878c9f83076417d4faf895a3e7e3f288149f371ecc383426b8ae209aa396c70d0e593e160f8817a9f0712ac7bac6771edb20643ef4f639fca3d6e79680de84c7098c3f94f538f2a1cda797c207012a3cbc2564f518dc61cda7a2cf5303653d0e0ee87f2902f03742c88711102d3cd62718fd090930de422e48478d86126c25548458222170c15048438cea137c33b405d806e0172420c3571f5d20fe1a58f448ddf123c377483d872a3e7a0d7c201035d20e63608f6c906f137c7a8483589be3d6a419c4a11f8120b61e68f84904f0f4c7c14821805e3d0a402c64d1009204e1a18f9a86cf0d2c1b347e786963d8a3edc0351ee91eee1a68f348de700d437947998d961e62178c2c705e10a1610a828484d30d0c134423b842608ea11ec213047908e6109823887630d3c1d84377869a0dda16cc34105b108ae108822a84530844114422d842208b2135c34304d50eb61a783ac85ab0d0416a42678686099a145c21505150a1e10a828686c70d2c1b1478b806a0d82209c35108250dd61a68374881f0d44207441186a21042399c78b0e6503fe3c580fe8f0f1e2c3c347758f161dd23b1c78b0ec51d663c587588e4f1e2c39347118f161c420eec7e703b91cbe3f3872e8f131f9c3dd470f8fce1c3a392c7e70e4900463c480108e0b1e2438246fb8f121bea3b6c7890ed91b8e3ed86e28e071f6c38147c58fb61f12408c81310211ee640987b88ebf204c3af45b1905a))) (q (q (ReplayFast.packedGroup 6 0x1a9c0f381ef0d6a457c01a8a7d05960b045448aaf0c620c3c31190a51f61457e1528aa522b62a348ae84dd15120d943cb878f0e3a3cc48af8623155e0b2c1618a7d150603cc08f81a9154145a61ac8f66a2b7456c8b4915d09ba0d8c3c687970f1e05f438e8f3122be45b453e8a890c3a188c55782c91eee168c2db85b915322a0c07a82a705120ba408e516da2ba45a426e83630f1e3cc48af8431155e188c544507d8f1e3cc43cb86fb0f1a3d2c27b8b9f0092143483e8062a2d713a48205169806a29f48b3c4e922cb0b1c820515ba2c6456c5505163894212948b0c5270771457e26e8a8109f2143c8aec397149d456e1e183d1152919e63618678a2b3196c0cc8310a27f138489f45ad8b5a190414551579f6e189a8aac32d1f4142b685688c6a2a71b3c31b473d8d9a1cf28a8d06b0a19453e0278228a29b167c2ae513780da0f2c89b514b80da03d40d383cb08e6047c38a8ca70f7e0ebc8a3c4bb08291f163e2876aa28b193c24251058a52156a7d1c52707793e2e29983be97eb01b41e6809a97a30d4407d80690da52f3627c804704512f2617e82a0960301b428c8b00973f13dc1ca804906e92d5e28d82531f152d4e27c909096a313dc1ca850e962b3d0436b4b01879a0eb256fc71d02392b361e983629583131c26283e90712006c1de4ab581d202a2554c2d116d12a7e07e85af08292a5e1e285190a9d27c6006828a926727c4249893280970844037804b00212a2e23984148dd31ba43cb4a7b89720a2240ec6d30e2908de35886a90d1908861a2834704420a6c14e801709920872110caa92106451c57189b304220a9415d8adf04422d3455e8b57150e2d2c1a580350b4e03d486f82371616206c411851b0f7e1cec3ca841309e213f4650836508822d441e2838f070a0fa45a9422195be0aec1528aa915b6420c8a38ae3136608441108a8f17262dc486f83510b4e08dc587881b0a361cec27c8b9a84430a944d98211069608845668a7b1582169c86f866d156a174c28d881b0e7613e456b422186961aa429b86b10d160a9440e8bc90b4e2a2c86f8b1f170609443368237152e088440d4a8b806a2a2c11b88230e3622e40d48a9e952f0d244d4481d8d5214dc358868b054a26cc10886b709f2188c318881d0b4e2a5c5bb90df0cda2c541288996903b0d2c2e8881b1046207439d87951e62328429c850a95bf0a9456d9083228e441456f8b6f17a22fc453c8aad82ce3e8a554cadb15522ab48798bf495b70d141a391449553420c8a38ae3068a1aa435b85c51602452c56d8aa9179a00d407a85a716d20ad48a682bb170e18c45cf8beca29b0d141a3829d09923de28a5d08321e6452c5435083868a0d1c1609082a297452c15d90eca29707940f68a8b038e17141a286a90d6e2a8c8a4c6310c463ec27d1c3971f652e7e3118fa30ba23f2408f4b018b8a07cc35481e50d6e2e7c274909d158a2d345cd863114ca05cc3118b00a28f451c26d84e31735451e1a28347220a13745f891458b720b0c14e510584fa44141618ba2a287005c01080a6a283006c053513f9e8e3c9c2a54da58f2a3d1a5e8c0ed17a10186023816700c108de2d38da4844326cc1088345068e25c44bc8221046e1cea89ec6230ba144ee0749132a273146c41a513788e60eba89ac395221944ce1a4827aa263018c3ff850ca25f44bc017802b151d44be5328033149944b627b850c9c0338041d650e1a1c244ae3a7870321c944a64e782e913f52f4607a8345068e2b8c15185b917a1449e035806d161e440c5c75125805e0d947b28062a24703cc55e51218f3e1cda88fc78d06c91e766a5879ca23b00bc3cb878f0df63cc403282e91f1d446e37d8064a2330ba44b85117899a157a88ac7710e25444e26284cd0ab51eae3d5816a9eab149c7aa51118d521adc887c5ed0c6144360248064a217188c4e0510989a217ca883c04902ce0192882c345068e2e8c8788b30a2070d141a4824d8a66021412651018f9e1fca87fd0750a1d43ee28d873a93bf43ec4ef50fd899a0ef23b9cffb0ee543ee1748a06a1f31e6c36b50f79e961eea87acb5d17c2188c5ec4d858a4e3612879c3490b3e03a413d4b0587d2153257ec0750a420eba577c06d01392bae190897895cf266c17488dc95c70d141a38ab18222170c1514a7f942e295617489d6936729fc86f8ae315d626cc1a286a90d6e2bf452a8ab105960b041638b050c622b9c577862305ee27aa52ac11514fe437c5718aeb03e60d140f2834914aa05cc0b388eb11ba08c446850df868a0d2486d4a7f95d626cc0f986a903ca1adc53f82c705922ac45828afd0c62188c52a81731603059c47c4a7f94fe26cc0f281ed15de2c0486f82cb21e5437e86f8aeea1e72ac40e390ef834a243286fcb0514fe2c0457586a90d6e2bf4318862313092c0612a824f16022b8c86ec345069240ca7fcc11d1f9217424d9c9b315623fe457790f303e6079452a817315d6059c4704ff9936643bc1a281e503da437486f86b10d523fe47bc50f3868a0d1c87950ef95620d141a390ed15de43bc879c2b705562c1457390f18b720a72877d0e714fe2ac48768aef034a07940f681c7123d43b687390eb868a43a60f281ed21bd439e2748f789367438c1a3834521062b9c01e86b10d520d2410e84c709d2091c5808ae313661a2419a49b38a6e) (ReplayFast.packedGroup 6 0x3d1c3c687bf1e6e05d41758be708e611d45dd9189164205d486181750d8e08145258413001603dc0b5871f0e4a1b9c41786290bf217f457f826104591e1e5f985ad0b4e0eac2718f470f2620342e5844597ce11cc3358445177516b61d58bf309c63d1c3c9880d0f1a05f43cb81751496128c2508bcb06b23d9c5a0804b15b210945ed4495854a4102025c5a90e3a138c1a582af0de603cc2e985d103fa060c2d6828b051212542408321027e1f543eb87710f0e1ccc859804b20690eae5f984e31e8e1e4c40687970e3a128c25083ab17960d647b38b410b522f9c5ed842515b21f6e15787c78de6126c2e943ab97ce05d45f984e31e8e1e4c40685a70f1a1efc207841501ea0eac5f784e31e8e1e343df85a7082a03d456c8793101a1f1c2e9866f23091f1e2718f470f1a1efc2d3841501ea2b640ba840f02821e4c3ed87c70cd243040ba47c7901a138c86185ca8887187423743ab89c619ac2e985cb05d6430a0bac44317760eac28c8175173a0f145f387c7179611cc00188bd17e6169c20a800d000a0ebc3d18366917b1f1c5e58be708862eec2398175173a0eac0018a9f168222f456c89570011000e1e285190f821de43d38793075e000c1b3495783ea1ad417148bd82ea2e745f387c71796110c5dd847307560f1428c803501ea0d9c3c68797194e1efc38e9137082a047455285a7054a22f23e3cbe70756110c5dd8175173a0f1425184a106b23d9c5a087c715b200d407983670f2e1c7408c811d034e0a941578aa5117b45f45f947c7894612848c888bc82eb05d45e5919517e6110c5dd83ab0a6e1abc35384a117ce1a241e484730cd628c20bac8bd03ea079c214842102e90eae45e81f503ce255c1d5919317390eae4ab83ab154a2fbc2218bbb17b6108c2188bcb15b22f9c07a8035078611cc5c28f47096a105480087c6970b255c5ed84231796110c5dd8be708e610c456c803501ea22f42358bef0f1a1e5c3df871d082a047408c85a3054a06a47bb8b84a0031c7408e82a521cd255e4ab8be69a97352c3c94959898a445a4abc8bd17de255c5ce84e707562a943d8846917b5255e1d58aa517de110c5dd88bd06b60f0c4ab813521cd255e5ce8bf30946128456c843d006a32841ac8f670f2e2d0438e80f3055e04721d5c3ab12ae2f2c2118bda92af46544ab843117b5255e5f38443177611cc20388bd011207bc8008b9d006601b41a78959094612842528ad9086e069c07a846910b6255c08c89470e2a0dc43698bad00820e1a8cac8bd03ea079c8c9c42d086605d21d5c3ab17cd452e1e38f468fb70acc8c243ab97de0eac018803315b2452c5ce43ab97e622f425184a10fb6452c1d58bcb2323041c09a841f221b132482043ab97e62e7427188e50f2e1bec3c687bf194e110c5dd83cb00da22f44ac84070b4e11cc1d58415153e03b45a08135086a11a45399191175a0dc4886519183ea128c35a84a5070a0b8c267829ea29710bc5ed47db95b21f6c5ce84e722951f6e0d3844317760f2c3ed8ca116821e5c8bb871d179603d408c514b95b2110c5dd88bd03ea079c01f821d054a452c0bb84211795463e152918d89de00fc10e44438886462c5e5513984a644e28c5c4a3094212941dd83b90042134420f4adf95be1e5a221c4a1094a110c7b08aa48887462445e844315b2458c5f78be723162c84097918d170a19c40d58942a31b04bc09a82530a3645d45f9883510063cf45ab82f50671462e2218ad922c61abc353895aa313128425280850a660f028c3c5b9054146168b38b848887110c222d16317dd110e08a8443088a46045ce842d17e614dc04486af0d4e079c0f78be70392460e34483d50cd6254a8c0c03101ea0d448b98826888b045445e81f503ce05d2221c1a717cd02f6222844307c60f847a140b9817202f4369517f9f9e3d1a8bec4ed1ef145ee17e8334a2ef128c2509168a1c7128c25084a5070a0e1c266801b078142b617e833292b745d434448e587a23d1a471c11d11833f242e948bd97ce1a9c45e88e50d5e238c3468331094223d4249848f1181238e45e88e517e62d9c5f388e3056a256c56c48e597ce438c25088f4917b2f9c25088bd11ca45dc2f890ad0926126c4835177917a23945f381e703de45dc09c81caa2ef128419888f521c7124447d48e597ce238e25088e5091e238a45ecbe7117a45dc15284ed22f60a948715177854a128485684ed1ef22a940d3904115b122f65f3917716ce0a940fa86b509da3de455290e315b2069c2f288cb05ce0b8c45e5177854a1abc35381e703de45dc0e690e70d1d45de19782a516ce07d435a85e50bde17747c4917b05c204ac150495992b245da8bdc1e703de45e67bc81c8a2ef128c4795045817e41124accfab17ce07d40f3812f026a25644ad8bf3086205ea4adc6af0d4e17148bb495992b2128c250895aa2ef45ac3445175807a3d3a51bc20122be12b24adca370926256a4acc4a30942124424d8958a2e73dcc08c4f5181ea169c7a85171894212947b09163154a0f4c5f7516f97de0f545f3515f9f3e164a546ca8d153941f63cb86fb20fa44328adc107083d2a6640687fc951b2a948ae84dd22b62a348af8a7d006a0d943cb871d15062a840d4811f05622a22541c4a3094203b407a80f315322a0c2e1841ea2db04147c3515fa2d62a948ad8a8d0d5e)) (q (ReplayFast.packedGroup 6 0xebc25e851d0a3e2acc5298047072e068c3698f8f00ca08ac0a1861f0c461884393816a833f101c21e404d88ea136c01988e50f2620343c68f4b069e28fc25184a108e611dc56783591ece2ae410a85a9033e187c310873b0a3a0ea43f987cf092a111c2258391009a0dd224ac4a3094a124c4aa447589f22aca0cfc5a90ba20aa455f40fb95a60f2c25184a1094a10845678473073e03ec5648a2d14560dc450e40fb894612941c28387098a004c1b640458f362e7a007c4eb1222003c02280fb085e10a435386b50c5e067a1bbc49312a1067e1e584a1178a11cc51740fb89d6003c02c842f01ef264c5f14045885e2ed2007c91109d6016435786a7092a1094007834b09ba00cc1e8804501ee2ec45e085a71e8e1e3407d873b042a2cd445e8689177e19ac44140fb89f22bd207bc3d100b213741a5842500da067c5238bd301ee0e5c41080fb0f1a1e5c3c78f37194e1c1479883af03462bdc27c804716a608a4862850f0a1a17f42b5813f0c4211e20cfc3d1006644dc3d18f4681ef10945354045922213ac24a800f00b2109425b80f717622f4c03685190a3a147c5e78a6b07a200cc26e8f470f1e3cc43cb86fb0f1a3d2c2128a47094a0e5c02280d30b3e100c1ce8ba900920ddc28780650c3e188488090b6808b0f4407d803309ba3d1c3cb870503460e5c3c78f31148e02640cf87f1224a187c31080451e8503ee1cb84dd0086288a07bc4bb122213ac24a800f07a200cc02c84dd1e8e1e343cb8f4b0f7e1c1427a8a45178229a41cb8475082a003400580f701f6191c2b681a31016288e06a912490171ef41f241a387a200cc0d180d70131191e25084a5173e202c5114475872e29141e8803309ba3d1c3c78f310f1a3cdc25b864708ea2bd40238b530452431428791250a1a17f42b5813f0c42035406b8f4290170e745d347278e4e202a4a2c40906e61b4a27ac91109d6125400783d10066016426e8f470f1a1efc28c877909ea2fdc45e8b488fe313744a24669872e0192331c0b7203d13d62758911092a003c1e8803300b213747a3878d0f7e1de42398519094213d433183971439198e52e88bd14ed13d62758911092a003c1e8803300b213747a3878d0f7e1e3c79884b7071e143c3bc851900b2188c5b588bd1659003e02c8b91174a003c3118b4e881f13e4578400f974a10945ca805900da0f2c26d8a73166611cc2d3834f1486292c2078415001e051454b91370f523cec40687370b9613cc27a84f70cc619a43f84a978a3222f45d04a7388e6169c3bc8a4b8f821efc3d3881b075e172c28c866f1742459c5b94445869e1de407e8444892b12545cb447988f211dc7a1449589d6244402c8be3092a264e3118b5e892b12545f14957894612848ad4495806613744728793101a125421a494d820a0a8224ac4dd09461284083841f0b46132424a85d0928b0e5c287491189d62ee402c8beb122225145cc83c709b63d1c3c78f31129a188c5b1494d80b22e644a5885b09b6143a4a5c39714dd25162178bd6922300ac53748bd89d2427242dc4f915f51f5e57d804714dd1f5629485588eef1b2437546e79f3e1642275c08900b2079c0f7917515aa2b2c0e483cb00da13ac56e87d50dce1f5c2138ac709ba00cc472878d0f2e1c1404e81ab0eee2b0a3ebcad50112079c0f781c9159e11cc2508911035642bc561868713251b9e3eb87bf05862ae43bc86e7159d1f5e03683cb0dfa0b2456181ab013a00cc563842d15a51f568ba8ad5159602240f381ef039213ac56e834f00b21f543c687d705922b5404481e703de07242758add00b20d3c3eb868706751f5e2728ac3049e2adc3eb821d007e294c4108ac68fab139456a8acb07963cdc3ea8ac3049e2adc3eb821d005200fc55f8a5315662b1c1cb804709f208ac26e911d1e8d1f5e29484e50d5e07bc16185f1061e156413a82468fab02240f381ef03922b2c56a82c90eed1de62398a9e8eef1a1c3df8ca706721b9c5678473226e2a7c2908ab905fa2ada373c42315a513ae1e580590946128426c84eb159e109c2db8ac7083e00cc7a380170f2238c43738ac30be713b43c344eb8a320d3c02c8473226e1ea465387790f1a200c54f882715722b1c275842d0be62adc3bb8255158600fc3c3c2c904391dde26c87770cbe19c456182fd0e4b0afc19c45f38b72016426c86a70d6a094c3bb865f0ce22b0c15f86370be50b162dc8105058a0a8238fc61d1f1d1b9e3388255152d05d6872907106cd016602c8bdb08622b640ba8b6702ce29ca2fcc4a1094a3d82116c04f09fa0dd202cc22d173a01648b88bbb07862f9a116c059045a17e4552422d845a2eec1e58be6845b458c8b74059845a2e7402c85f997b616b6252839f01d20ff202cc22d173a01645dd8bdb17ce2a940f381ef085e2b640e481a7094612941cf894b129a438c4a28371175901665528a73005608b45ce8bf302ea079c0f784a1069e01b45f38bdb073e10842178bcb15b207242d3847301ea069c42d8947082a0164222c7790dbd08b65f9822d006a2b645ed84251796169c0198aa5000a138c0ba815f0d4e128c35a84a1094a18c4237838f17ce0d7c3c687bf082a11cc7b08bba845b16b41168115080e0d6c21e43ab9f6e18a2116cbf30b5a169c1d584e31e8e1e4c406822d088a174a116c78717e616b42d383ab09c6) (ReplayFast.packedGroup 6 0x10f41ac8f6708ea1f6c574496392a23ecc08c82a512b7069c7bc8a808e3f295c1cb840f0e3d255e197868c92ab16bc144841305b2181c7ea495181ea03cc4a88af70b862ba24a8c4a3094203b407a841f15ed252e343855888eb128c25085a70b5211d2207c40f054a13dc27c84f112962ba45798f69002603dc1578f4d160d252e20782a509ee13e42788aed12962c1c2dc81f50d6a2bcc1718f69003a0a7a4a5c40f056a03da499c03506ca1e340be80f3051242cc7d949118bca0cea45ec6dd0e2d22163c88e310a91103e27c840f15f111d657b8f6715d1103e27c8aed08ea45dc52b80f7005a2bdc07a840e88eb13e427b8aed110611d44428af2881f059c27c84b109722ab408e840f0e3610b4411913d160d221627c84b109e2128c252838515d2295c1c7839b01e6059c7d9840e9107045407b485b9e6e1bc240fc0470a1e1bb411447a380f609223cdc7270f351e8637d87a08f372a345484727894a167c2b6472589ce1ec213bc277014d15b60748400892b174454c850a888f084c26c90fa81ef1abc35380f7088e256c22380f7001e12542b68aa1155619ac8ba8aae8adb00f47a7856d0e4a2fdc5f5867117191c96392866b0cde2aac2b68b888e4b2a845f4866d16fe15b6163856c892b111c01e80f7001e016435386b51e9e18c424a8beb16c6188c5b181f50d6a0b8c57d89e105a22cf426bc1050582405484e44958d4e1ad401e8f4f0c6201640fa8495058e410426b84ef05c615b45558aaf15222a0452783cf22ba13e402387e71512188c88e89e08adb071419d44c3853e0c4a24ac6a70d6a00f47a7863100b2130c2b687250e4e1e6c40f8b7917a612543d1481f88e6207c2fc8b74903f016440f85f91781207e31187a3856604e44e0479b96b217e42398b548e4f255c09c910c8e4b128450a456d8942285424989428987079c0f784a1155e2a240e686231476124c4b2444781ee003c02c86af0d4e128c25084a514fa11d456e8ad509b2111c57086890cd63d84565834f0a320f244418885146211cc5678f67157216a4261880d1e3a2afa2afc0e90aa1147628e8962888f03dc56e800f14fa00e456a86af0d4e079c0f784a122fa3e441648ab9061e072c561868f0ce224cc17b8ab700f60914139855081ef003c0f381ef0e4e29f487380f70592072c55a40f7801e1c9c2508a7d1b0a2b2c1a790e700722b5402c847509d21a9c35a8ae109b603dc15d8ab9157e18c410a85a90c46111c198855d0e4a157a223c62309b60d3c23a80ab211201ec78e8ab7088e206a07bc00f0e4e2b8453e90e700722b5435781e703de072c56180ab00f62adc188856d01ee2ae2393c7270596439c546843315211c9e35391670d5e1a348a647258b0e145483a850a8c8f04e4054456d95c2016435786a703ce07bc35a82bb03962b0c1889149157d03de35786a703ce07bc25083150cde0bdc0e5868d1265013613c855c801f003c8b180f715a6003c8c48ab70ada016456a83d50112079c0f781c90a36094c23a84d90c8e2b84211842d159e2b1c019804d0f36352441f85af05ea197c3388ab90e4a2b0a323c3d50a36094c109872d0cd62b1c2108acf06a2191a07bc56d01ee003a310d06b1f1d03de07b805909b246243108727163a2c441a58b1b084a2c5c41387930f1e203479887a30b4e1fc23d1d18900b21e8c7c790d5071e438c58947f18cd6172a393c0f700b21fc440f85a312ae1c9c5f18b970b46255c5e285af16760b1417a8d48903f1fc407b8059172e207c27c8af8903f13643cd47f181ee016421287270fe210c45d247f180b203dc21287270f4613643cd85a308622f4c2d78d4916920bd408282c105411e8e02c84f908622c1a3cdc34b0a36084c3cd47278a36084c26c872706961cb442d8bc70b4e1e6e7a988268e4f146c129821309b22e54207879b1731188607b805909b246243938425086218845888b95081e2e645d2821304a6146c3cdc35107aa19ac323c5a70e9118868c487a30c422c9c3118b0c8c430f4c01982530c421e6c32347a3871e0e441cb90e314cd1e6e28d825307a600cc26c883f06c61e5c382849b21c9191e5f5894b0596191a310c25307a600cc212872d178e252c2d386208e4f46243938b1b172e2f5c396c34b22723c9c4134727a312016458d8b9717c6094c01983d30596191c1c7839121c62eaa323c51b0c3a136441f86210cbe168c7bd46218a36084c26c834b06c61e343c8873b1c6214142a540f7886610bc5f1842f23122c6c35786a708661a2421784292312016407b84ef208103de28d82530426136404486af03ce07bc15282c70582429418880f70c420d442d385d11036207c39d8e31106a216a310c4a116f22f1c59b866d05ee24ca2b6c05915ba15b426e84db0e4e2e822b6c059001e2b743238bcf23122c942b68621094212941dc8515098e1cb45d08033223e0d44109873b0b5e42745a2472d885e2f7a393c43317ed191e2128bde8c4313e4581461f804204ea2b6c38f21c62ebc1c88bdf085e2e8228ec493147113d60ff872c89d70e5c3f344bd872e447224acbd30c462d6223bc5290495111e290873a81f71b4c206873a809b0e5c529400f811201640f381ef09d6003c56a8acb147e0724570834f00da0f2c26d80fb158e00cc472878d0f2e1e3c79b8ca70df61c147988475009a)))) (q (q (q (ReplayFast.packedGroup 6 0x5e278ec12502e53bfe26784d10b091eae09f85fd0f552dae0ca82488e272dac3894eef83d21b92774c5230ab13b1e0c6832b051a0c3a754c5f11471361635686a50d192fae5f584aa8aff148c2ad457b8afe15ea679c295061d05a67f08168956f3aa455b8e9699670c9c4864c7da08e28e263cce7d1cba0f4c6734aed827e08141728aec98ef0a4416f4c718d4a1acc2ed863097ef44644c24bef8d862fba5f9c20111212fbe24b84a697d71f843ef882b1032189c34c8f928f6b0f546814187830e1ed45334bbb840a04fc5e94371817e05241b8860717752f9e46882eb12d506d604b8323022e12640da47ab8f56189a5f1c2fd048d2f6e36384ae921f024c48740d1803a03425e9cfe30951075e08b83272116126c3f087df0e421cac0b481d703612f3e0a4844a8e631cc42564bcb809243643d0c7a100c52f2608b816a978b1a94359863097832bd45b94bbba05e0f9a5d6c09709322eb25d8c28d22aa07a41704a47827e291a5d7c6dd0dad2eb6100831d1fdd1dce3638772975717ec2264773840a1dca5d4c6c9095d2e9e36484a68ee71dcc8594b279dd22c9a5d2c323127d2e760248ad92259001e003815c972f17f41748628972b14244d34b8d9e3e33b466f83c519c52e26338866d1d092e1633087ee96ff056c1714b7999223b841c98eee96eb0cbc34740d99e5a03625b9c4fd229d2c8677e8d2f078e3b8217fc10d05fd074e7868d2307a63b5a0dbcb21091506d60da81d3036d2dae3b88a4696cf3e3c835835e96c718c42374b5991420b9c44f4b5591ee0bac50b4b4f857e2f225a4cdf118660e5c6f44b459d0e31641cb8e6295f301e457c4b418d8e0eaa59dc541141128862a0854314412cde0cc8312966b011c5654b3389f22f34376c6ed0a192cb62e49157095d2c9e6438c7918e12c9663e8c93072231da590c199031e0ce258dc05308aa0e2a17fc2ff05412c4e1028b12962f04fc8374b138bfa04fc36384af0fc21c843b8882b148e05ac157862696231bc40314b0d8dda08aa583c5fd027e3d0a581c6c715ff08142574af195e2261257cc1bd01452bde1e287e695a700dc5694af58e8a1e7c3704af38606092a578c2e712e12bb608b90be95d305ac0eb81ac95cb041414f4ae1800e04ea56ec395072e3b1a56cc7ff00c52b563118f1095a7071409d802101452b3e085841e87570eac2574acb805e018c564cf650fcd2b1e7db84ae8b1b1f8c408858c95871e542754abf92f20c6c4c34ab999e60f146784ab7878e33ea559c07b014d2abe40e811e955b3b9477f83c71a652a96188909f032a02aa54cc02f072e011c5e68a9790b6018a546c5a901e60a2a545d15106c52a2607988fe905320a43134445842a1112540c25521c129f61019020907f138441f4a7789b644f23f8c4df0fe129ce01a914a94d712448554839863e20e2522c207148925562498954929713944a54a698066452a2d5c4dd0b551cf61a2873c91cb00cc4724a67817e41220c3c1872031210e19488428473094c11c4a5d82ae0b8a413c34b104d20861a5882093b312844ec4a57866a294e19d818d062513ae26e84ea847301ac28d8238949718648404a478bfa0b5a3ecc18f09110e1e02983868f8307a40f081c880a301440fc477989f208a224fc3c308e61de424f87d90f8115ee2bd84d4948b02d484b8fe4948715043608590948302dc2b483e6947f01ec1254a398d4a1ab43444a2d8ca20a34196830f03d20b72515c48f1fc9288e2338a1d8bda18d24aac18312a906c610081b092ab08040d949518d8e3b3247fc5a905111f1e363820520b642da2d5c3911fb511d62db841e888713947bb868709a21562208c6c7216902f607b8afb08ea1f1c578839112aa13741b287970e0a1e343df8ca708862bdc4a88af91482128425280bd15ea46241dd91631ec22b940338b031502094c1ea8cb2817b128425284730786104420a8a2b143a12ec2d5846908ce0ebc47f8a2f00e6081436380bc93c3005410e499388e6451c89b47c7822a2be40f381ef085a2bec2d6839f150207240d38afb160e1abc35384a507f6167c8c18b0288872be4221842115e1110e221838f15f213744aa83650f2620343cb871d094612841ac8f6715d2108c57d8b07055e16a43e3444395f211d42108af109ba25541c8842115e2128c25083591ece2ba44a88423160e0abc2d48fb31fa2057c2214963854a45f24adc021002e028a4aac03501ed1c7e016910688eb11d426d8b0709ba256c578447594ae03dc23a816715d911d638f8af908422bdc1a98963160e11d452b80f7005a00fc277895115e62bec1cd895521c61c5457a87bf1515258e38f895b885a2be24aac951023a1f6e152821c8e3f1c7c57b87db08462be23edcaf10696295c4108793101a1e5c07b87db15f51c7e5788a5701ee25444ad8ae90e3e2554583471f89da2bc41a58a571042101c2518af30f1e3cc43cb871d072e03dc0168115086e2bec38f896302be264a4adc4a315e62bc41a58a5710421e3c79887970e3a03dc4a8802d13c20b0c4ad811902be2be438f899292b7295c07b8af1072e0d2c41087970e3a256c276802d022e258c57d495b89da2544016811f12b62bea4f0c40701ee045421e4993873a11ba4aac34b10421e343df817d072e0abc5568fb302c225523edcb070e3a2bc408a84a30942) (ReplayFast.packedGroup 6 0x3f42d7486b91de274417289b6800f001c0fc485da0e202622abd0a9132a151c51e44cb89a6132c2ab428f851e0b72143c03f09de0db2114cb1504510a1610f86d2850326cc4418b31173629945a684f9008e0b4411587430ed20a0442e8285050e03cc2d48ac522ea2e8a42ec85d169a220c59882a5055245f45d1428190ba437c58789b3173613e44418b31169a0b44532804704561d0c3b4828105ee2dc48c88ba3055223fa42ec9b3173613e44418b31169a0b44532804704561d144cd8211068e2a3c897912710d60a04371834f10ba2e3c1189103161d0a064d98b9b09f2220c5988b4d05a22994023822b1e6e1fdc3a1880d13361aa41a386b705020a0c0798ac522ea2e8c318862309b625d42e688390a1521ae5479127225e26cc5cd84f911062cc45a682d114ca011c115874504220d1435483470d6e21ac37180f3158a45d45d186310c462732155c2ab034a2472441c8831699266e4d9834706922d344418b3105a2266a441c9b3068a0d1c558822115b6420c5c9912717462b141a880f500620ad453287d78422011c0b38ff68e6b13e428643718ae20dc22fcc51b0a9d103e27c82d10a1e1fdc79b817d0456002c144416191062e640b08be914dd05864418b9901ee00d402c84dd06ca05843c68afb11062e6425084a5081e019c1dd8bb9078e0f145e3416182c229ba207c883173203dc01a8b3d069608443eb86d282c3220c5cc805909ba03dc01a83630f1a2cf41a5917702c22ee48c485f9163a2a840b2c21300d61b4a0b0d17711062e6402c84dd01ee00d41b1878d1e6e2cf4207834b149202f410890c504521b4c565816102ca02d403680730e69220e44186a709461ad45eb839f085a3eac5b15177808e2bea5f4c39700b12f1e550872717d12cf607a80f3167a45dc5e347d3816a1cd23e5c7d30f9517662f485d909a93fb61a485810d79065e1008fec8327065c0c951b785860c3a47ac8f505d227528dac65309aa0ecc24548498c1a119442441938326009a246c1990919194e329865709a9239627188e4a36700e405151b18b321af28d7c279015129de15a8a768c5f1b3c306862e8967095425951ad80fa029a038cf3d00e208ec0c286d2a357139c1b645af8b5e0a22846c519075d41960158062897b13e4023878d097a3cdc84847139752419422640ef81e203bc07987129f170d1c30786bc9c0b02147c54dff86621a4261bcdff1c0a0e5461b490f812a243a2dfc305211916ee2df85bb0d7946a61e884eaa34f16d42d986bca34b07fc19480910365468e328831296bf04ac09b8fc284d702fc1354b5d96be2d740fc51a18c16182426a519f8ad6204a7e3c6cf1f8e18242eb8630a33b1834230862e8f872fd43e18b00a337183c8074bab82822eaa847c203211d46663649050a32f0ed41f851958d961a228c9c20b03914646164917c82eb0f4c0ba51858a021af223ac43f08ea10da8c1c4c5099a15628b8c52f077145be2928558a2db1794318511d8bca1a423c4c6c5223904862f88690823741147b687890ec102f605e8058800b0484002811a946f1b2451b51518d921b0c50c4061805a01822cbc59722a1451e32891469f270b0c7c9514d858245b263bc61318ed2dfe3078b7e948f0ba452350178ae2405a886c61916fd41561979054a0fb0e5483e40fb86a203ea4a2c34d12890fbe88683ee9de745345d44ed58a923c9c1af4a2f9daa34841e38ef282d308140b4437786ee28ba8aec37914952e9e0d3811f001a0262055c07d01551b9e36486e7174d3ebe3648faf0b21456e1468fbc8b1b1b242c684ac97a708145e9515798020e5c66f45858b0a15fa603cc0707223042778c39707263bc27e2cfc51f454546273857e8007000c54f504b8b4e174a76bc4d909c23b5a79ac0351e69026e28d825300d6412c04d514f926a25ec18e89e297ef2fdc468514d8d92457a8a5c75b20891ee63dc8f6ca293085c01349d385d2274a8a3c32d06211eae17487aa8dd71b24375513d863a2792375c5430dd544e61189044a23b2ea4284915e9d53447475441b18306124c0d84f9f9f3e163a688c3931a21447613c8523223308642ad51178bce18c25b5cfbd16d63e82886c35506a60e82596c6c716592b1e3638ac712a13b460f481f1010e3ca2680c52b07d60ee2416c2072219043e680810f105a0f541e88ed0a21b024c24c8feca20f013c11550fb8272073a18dc3190636250a871c0d909590eae36385fb075543860e1820ea0eb41d447650bf913e22bc175888896b32d6445750b3915e222417488a095d307f408b8ae8a15f041c21a50ab908a0b1421b508186fa015283ac2eb136924be18d892ea0231ab43529010a0df0e44896506b9d0e33ac1e98e60a0b7124c501504989fe0e3281ac3c71afd40be29f8f82a043030c02a5019805600b465250158402081445f50019d663a441cb8c649fdf00841504b5596aa26fa7f1c4ff0709161626285849fc3006c0098f2b00a93f561558e209fa3395c6ad82af1c250fbe1f784ff0741161626385849f6713845654f938b723dea7c7c07900ee07e2296c52d04913dde04081f89ed3032c02a4f1d9e523c740134f6785760c4a7b2c01304393d3e2348f1e97d70e5c60644ab892e12aa4e3c4970922271a2e4c5c90d8e2faa7a6c5df1471154601c85509e870b944b84f1f826a)) (q (ReplayFast.packedGroup 6 0x21941ab903110f2061c43b83f710fe21d42b5848f10c6150c3734187814a22045cc818709a621b20c3cb9910ca0d5c0528881206221e4012801f00460064441848f030d134e01184d30492414a427cba310f116365cc827b177a167c5eb4353816a06ce10380dc814b029443a854710c5029643a849706a621fc36180a510b206cc5cc886516e221e45f787dd0fbe1ecc40c8a670cee21dc18a83f707e62dec427886f015e07ac0f18f1b040e072c044812f21c6017c42b44cb840e0d6684b84ac86a7161c05288590cbe2dc443c849106a6132c0748bd686ab15ac7d74353973221942b58bd5109d06ce1ab83590c822e6a052c65f014a167c26540a5814a06cc1aa83f710fd06ce10086c310ea12745cc886506ae0d6443b84ad0fba1f7c3d9872b1032299c7b68879091a21b40d983cd1765029643a819b00460d4c00c835701490d561008875093a2e64432835306aa15ac7a2853f109e16341fa886f1dda0e4476e40a5814a043a5ccc27317312f5e1a98357021e21d25eac2071f5d2f1e3648183022e1cc25e1c5690eed2ef60118019014d2ee60e2843c976f1f8c386905e973309d45cc840097670c848654ba386ae0d648a24b998b062e625cdc86d0c7e123443c4b9986aa0d5c06783f0972707a40f081ca971f3a041cb8c5496f70d541ab857907e12d8e1188b6296e3063c83d4b63a0be40748224693819e1a4a5aec53f1f5d2d36228843c832f060424c831d012e065a398c20109261cc259ec3d3078e2ef259cc49b04023e0a598c6cb22d92c761e883c7176d148e29185250d792c6609f82e91df52c562639108961f275c47b82e5137d18de35986a50c6d178e2eb85e309a92b5656a8f0c95c7464421f4ad18a0218341c64ac1a2ea18d254dc827006641ca540c4e309ba3a22536c03314d3137427c8a8a947b056c1c649f185960b246b749cd85ee27c411d49458af24122495c54309323eba494c54312d524961038bda881f16a4154840e92373f640024621872e18842754919a2562d5a487ce8b147a33ba44dc25f08251f5e02483511e961b4c20590d885570f4c15583d51c5d1746487889a89f70fa41c3447b87fa09e41fd443b81da110420f4413973e374c5e6433d810a14cc124431b95820fa41b68013002a43f41c442ab87aa38f4142c39f050d088e7a58b9e843f11b40bc41f7827e445452341b383020c840d94177923e0c6c496400382ee000c8c6828082ef05dc59c81f721062b420fbc17716722b8c08a8adb087105de4d981e503da07cc0fb821f16ba0b4435482cb17c205dc5bd86b1068e2f54346866f13b5087e0bb8b7b1366084435883450d5207940f6834706922b440798bd5039606a41118b19049a437486f8bb317ba1a3c54d834f00da09543388031043e24ac48d82850df9088e4d981f3068a07dc0f281ed068e0bdc19e8924843f01b40d583cb013905de15289b303e607dc0f281ed05920b1c5f08ad116ba16a407982d111fe05f440d8a7717b1000e4d981f303ee07940f6834b00062f7486e8b1902ee00cc035821f15a2088c15282ab167203cc5ae87d714d90aae10f835b0555088e10f835b04462ce4155cadb15c610ea111c00317ba05dc044821f21d62dec86e8b1905ee087c568817701120d140f281ed16f6071c155421f82ee000c5ee90dd1632459c5bd824f21062ce417b89b303e60d140fb81e503da0d1c209417780062f7486e8b1906b626cc0f9834503ee1aa40f281ed068e1adc1108b39043e2dec17b817722ea2d7431982d121ea27320bbc00317ba437458c835b04422ce410f8b7b05ee26cc0f9834503ee07940f6834715a22d740bb82d111ce059c536421f86b6000c5ee8a9b21ce4644163843e8007088c5f0800315b62ce2001c21f00062c641118be109da11ec5bd82c91ef111ee4d981f3068a07dc0f281ed068e094417b841392de0cf61688b5c843f2a6c01983d300062c641118be109c2087c0cd833d16f60bdc6a4433d868a0b24199421f84a60d148728a810e0a2dec40482c90bf2197c19a400386920d141268bb3078a13841a589b304220d1c86f8a9b006601b40018ad101e60cf45ea81a7123224a4534821f1fd10cf61a48345049a437c00181e503da0722001cbb304462f845ea842b178611cc001422389c20d2c1a283470692088c58c824d176614641e290df153600cc413806d0f1a1e5c3c98ca70e3a20341d78b01161e2b4419e82a5055e0adc59c8b7b053a13445f1433d8f7e14644d98211067a089459c8ae31786169c07a8413209611ec4a2873b0ba204742fd8bab0cce13ec880422582fa08442d480f30e761b4c11288fe961f26cc1089083167216a4587422384460f3c5ea422384462ce42d484e1162a3d1c0178a6c962b146c270834b136608443c68b0f8e7613e45ec42238a3613841ad834b136608448418ae304422b445e1803300d6209c07a85a70f1a1b4c79e873b044608e2308c4a30c211ca682e872895f716f415147878b4e03d47fc41d588b20e32070c4e50f0d036e06d81d501c11cce1a0813f0e652b160f4830e890712b4830848295430e741f84a8f8caa33ca12ec0970a8e0972537c04714cb13741cb912494933e7c7f24a3d84a637d24cdcec304a637f2407c1d5200e203a4cac24500fe3dda4bac5e70c692476364915f2331220e43a80268b5f) (ReplayFast.packedGroup 6 0x258636685e7175e1aac3058fc70d150e26007805107110e9e4b083a6939303c40ce811e938f137428649938b722d3a27ec4fd0e751cc60c187308f37138c3cd47678b520b44544876714ed254e54784d4929f1e8c2638f789237169c223480989ba29ca0b0c4bd1041003e007816082eb094c0ba44a5858612923cdc2af1f991e2e65387bf13251286650878d02fa03cc2d48a8909c63284250879305d24342393c2d10b5d1ad601a8adf0f151abe26e8b668d4f00d448d45ad8042107a252c4ed0b720a7c00b821c89471c7440444a1994200d456f43b9816e15a47ac41f588720e7c21e41e7a0b624da05eca0711de0bac4db400f801e12842b681e7017a003c35a8a070bca2eda0f3c1e7017a003c2508a0304ea003c4d088ef040a0d0c00786c7094a09e40fa85fb028227fc45380bf0ae211e484241f5894628020f3c3b903ea079c0978172817b02f400784a10adb28242488a02817b02f48ba80bd0d5e1a9c34491670d1907be0a090c0817b079c0f780bd03920ee61dc800f126d0fe610282eb158d0ee6250800f20b50e9e1d389530922253a1d3c493093628c207bc9c7139102f6252856c80b31344264855a801f003c54883cb07721e6c1dc800f15220f2c1fc8059094a0fec1cc8727152501661dc800f15220f2c02c8727149d01661dc800f15220f2c02c83f9017a03dc0168211072a01241a784a50802034c03186f11e962e7c1d386d30e4e2a0a1dcc5ad001f12842529163001e0ee2548ca91153a2e445df83d10e4e2a52548c3f9094a0fec1cf8bb48b5b0fe4252856d15210fe625084a507f20ee4555859f15222efc54e85ad17692aae2cf83c9094a12841fc83b907862e8454885ad17bd0fe62cf83f88d73004c8a043f98d721abc007853515220fe454e8bbf07862e8254ec3cf07922e421fcc03b098e1ec41fc8ab295232a4455583cb177d2a461ea83c91529003e26384a1094a462c7b083bb152200541b69081001e0f541cf8a9c801f2a44555839f001e045421c5081952210b45ef83d515392a468408ba107aa2a42840c3cf07a22aaa83dc5e51f6940962478f6a979f1b0c81246778d820ca42a086768c0f181c5e750798b3a46c22f5c2c9236d176e2f585db09a90d8601a83c306c127362d484df0cda146c2e9881b1e7a05f44e64787856a059c3c3507389c60f3c3358d4b06cd41c60cc865b22b20c3c19e81d10919211e0488846a0c71f748cc487f893221fa830c13f02821442801c72b2349014602980509e371b24801470f81261c3a763c4971ed50a36763828d1e563c6a82ec2091f5a071a82bc4811ec703ec88f40cd819a009a777c4171dde424a241c1830402120a7abc2071ec509de03d909b04ee44121fbc07d0076029c273852707ee156a1bad12106e9105607a841496bb193c3454371933226d44dc89ad06e226ea57ac4631ead24ae100892a8a27125c5ae451195ea0292258c5130962144227fc4ff2309178e6e98b72803300642f145d980321762824c0192369194e00c8652832700640c94b5f80322d7a7aec0191eb9411e00c90569f8f00647e3503d80324682768c0191da1407600c91489fc300647f04f1d80323c722bdc0190af531f600c8c7ca00f00648234ff9803242e27fbc0192129335e00c8cd69f1b00647c64fbb80323eea7d3c0191f4d02b600c80ac9e5700647954f2980323ca20aac01902a9009e00c802689ab006426a4835897620d269ec42d1a793f6601983609f87183423291529f57193c3444d15832234520eac50103a90a3e0a9828e9f070cb48ad431b87320c6a7bbc0191f852c1e1a08b06974f00c45d341d78402075a5e5c39517953d16066908096270bac5894f1b8d560b8277dcf2305b92f763648bdc9def179431a4eed8be237fa76ec1cd039204e419a4ecba3460cca735c1f104e138f60798aae9c1303a40514dfd85a2336268ec57d04e1345614b8312910b18ac31686bc896f12dc4424d0b8c16140a679c03501ea45cc1b2483f805e20fa33bc49b0ced2fa65f48c5d072a3a525f4c393072231a25f1c60f16612f86271836497bb081c81e4bdb872a39625ecce591cc20e546254bd7989a0e4462b4bbd87260e5c73547598eb21fa25dbc6cf0c612ebe36591168ecb0aa43b24ba3872e38225cdc60f05c51636017858c9733025482f4b7b9e4233a25b8c6ab0d192ab65568d1d1da60f346854af7975e0192564cecf07923b6a562c207124a025483141b1822e06c23cec4db0f3a1eea416c82d01260ac40d74a2f8b8a10f2441c3c31df922061959078818b0fec20280c507e121fe0498a448ecb138c2d487650b5d21e630782de90ef06341854875976e4662437c0110f5a0ec2436c7430ed216ba06cc20701b212a2432cef710ca3b2c1e68d0286e728bc4368ecb0796340a07ec0fd06c21e3465387bf0da60eb41b990d290cb0f14432486d87860f4468a486587a63452431c28d05be0b743558ac490b332dc12a8dc290af12f4275484f89c22bda319c4e104a6152c79387e68b1b2b2403244d38d561a84319418788e62bf2052c4fd220d00961648023a2ea073a00fc6ab0d150066052888110c6213c5cc886509a621dc0c388590402009400f80230032124c25487dd0f66299c44144d3830e2164100858d173221941fb887f10ea0d5e2b586ea830f163405288811732))) (q (q (ReplayFast.packedGroup 6 0x46fe659896aa37b2afc4b54cb39966261a8ddc49909510eee04183baa373027c05080269ebb261c24b897c82b305647ae51b78be21a2a8dac6510d15443e307910ea3631ab434745d98aee17628d3c14f05fe3ee2765cecb0675176e2ba85770bb62f120dec1bd01cd469627f90e4976f2edc19a51a19a16176281ec4db19ad289662e8e4902ce35aa4a3c9471292124c51246b183da1ac254ec1e9010e3caa2aad131123d154e18e891e861b15542a9859d207a3a3433d8a9c83230c440c88b4f0619294e7278ce7049e37b20c9c19314a5462e14f8a568c2b1854281437f8c2a0dfa2e4c5c9141146261a281f8a30b17948ca517780a605441c646ed89f21bb45a9517384a637ea8b6ccc104a233723c3c02d0f0d458e1c080269dab13843358ed4a2834504496831f12853a3e02480471b7d38a661a82531805331e7318cdf04a637a255cccc71571330e6618ec2998f0f347474cc39d2e35cc3cd8e2897fb09541288cc719862ff28afce9718d60e5c75f4cc784aa0944663515ba2b609541278df2a2b739541298de6a2af28a45d1825315b94526619825318b105de8a08176a28b279418f8a08a2830ca418e89ec8d171b343455129a25223b2898c323064a250a895c2171e39449e4778a071756280260ec8ef13bf30744ef40fd842a03f27b3c3371ece0cea579c08115e54496231861b1b072a0c6c145358a6a13520f9c1e503e605ca314c6c50c51426e518843c9a2b01f41f8495d9282247c17389268a3b147424d849112b927161a286bd132227124eec9dd1a2a426a890c2df21731aac85c51178a4e0fc288ad0e30d114426085841e9ebb027c7ae43058a620c1285cc53521bd2cde32d8b368387070c85c431385760c4c0ca819120392c562728b150ab1428600d90a0a20f004c0534305860a091a2e4c9b711de281c10285c8a20709141238015098e0872880c45f087d43f669186231a4d43d65418f7aa1cb003c1c54e078026006c703821ca1c7193c688d171021d301e86f86bc945328a460383971a2140d66448ed9072e3c3278cc60f175d33fe3658a76945333fc68383951809044e089802693bb14944e2c65509a923f647e8a288c23184430a84d491fb271447e8b1313b9276e4ed8a1a86ff0dfc281485b90b601926cdc0391565364610288889b1311bc21c4d838b7610f200cc01917892176036885c9aff119c31a4d7d9b2232226bbcd171819325664a83971e3130966cd8d7f072e3092651d0351b11307e64f8ca9078a328a60ec2e913a124262a3890887230e446be8c230726360a1c8cc1d072e0e4460f4c1d983a0e546bb50df8c2e184c26a4303869208fc1818f2903f1434e0c9848aa1a300ec05350cb8496134415150b9a286029c0ae8a8e8a5f14bc35e416982d22bfa854c61b0d794286010815ca1371af418985bd0c35425e181833299870e5c66150959a12304c1cb8d2ea127273c17389fa9e6733e47998cf0a1070ca447d412583c607c409281729eab3d546324f599802337c1c98ce088b3014c22c4eb7927e0c744f44c7b9c9e3acc3118eb6987b00cc5454c3997fa330c1cb8cc6986f188c74c4b798502298c1cb8b82969b2d3423748c19182047a56ecb7915ba31d41c88c7a974730dc61e8ba3187130f61c8839318790db61b68e549d1b40f43184893812e0254449416f82de05c40fc4be997d23d647464beb9a462fac6815081a2ae33aa83ec8a3063e22c2207c62309b6103a83cc6ab20d3140c056505b85420b7280dc3110cb2254a7d1c0831f453a6e1a6834f1d353fb60b38c6a93b7276c17488fa9fb741f4410421f843e11b45604fcd812224da6c8c1671b2127c60b389f09eab059c6b7436d86da3afa1fbc3f71ea93f1e12089538432254a7c7c1eb03c6072a7c5c6ab0d4218c2750cea112693d86448832911612e761ca8b9c9eb33a7c1cb8c5e9e670e5c6014eaf87e21002273c4e70ab53a8619489fc951713745454cd7808e13e48984bdf951e029a5dfc105004d039e07380e303f12ede105818d03912ed60f581f1022524462f6891097432bc44b54b918ae242125b3c01d083d2b7e56f8ab094ff29fc47b46b18d62122a5a7c5bd053d194e329848a95f703d40d380310f161c5408f4ae1908a2b7e8029168959f386c0798d62928f126c2488946955706540c8802688b311648344a5381060efa513c7b9211522e60f1901a829f0d1c0a781f88263294c1864125824a04c47bb471f9f1a16ae7bb827086db35cc7508c6b0dba1bec3cb836d0b563a5a1b6c36d1d691b760248395144d0db61b68c6a873700c40d388b886db0db455582b5085a3b0a1b6c03f09de1c5c36e836d071e0e6c38f8ea0955700b40b38421023a03d47574a8989b63cca513c167005a0192510c471083d287e2718fda931f0abc544498b8de63dcc5f041878786061a4c4c08103f11226244898b131214fc4c744899442287c2a38a2680a30ef41dd852f0911003e007805089ff003c27f4a9d801e41e2442c00f11092a560078ae08a47003c2914007801e001a4cac00f13292a4e0078afa9523003c7f64a8f801e3e3a2ddc00f0b752a0e00791a694ef003c7c5473d801e1cf22dec00f0b7929ce00790a0949f003c66b410b801e042a402c00f10092646007899080bb003c02e46bd801e1af20fcc00f03f128c600785bb159d) (ReplayFast.packedGroup 6 0x914033854d240a482c74d83a71d4a3a4c7558e251d3a00cc07e4b6186fe0fcc2d0859b0a9a0e3c2c38e0d171a0e744be921116c21a44347904d09da41a26a6c7dd13fe452c4d04b61a40a40141d38af99ca233a412a8e82944f0b8c0f482e303c2073250ac2cd021240724a7cb3b121a25fc4c38a2712d10ab615682b71a990dfe13c808904ea00e41bf90e123220fcc2d0859b0152366c053801b00fa253c50a8f891ef20d1c88684c515f2347250ac21906620aec8908c3b1839253e01c8279014e01f405481c51b364644870838f0b0e484c4a992192436146c4a78a1515f3029c03b807d003602a40e28af908be10f40e18ae11462416416f4a158072029c03e801b0152366c10c82bb08be44840e1494f85022d8476a8b6e8cb3436c195894e86ff00e413a808904f219641f9859b0152366c053801b00f201f41bf921d1b4e3e2485f917d1ef2131468e86911c1610942438f2d092e123c50a4e0b972610f457082dc9c0723ec1758a1a9b4f022401c82790152366c053807d243a0fcc10c813902422e4c61d90b905c530ee90f849713b505861288e0b1c0630ec0b08da6a43f42cc796c207242e3cb4254521d817a307410c90b905be0b8c1608b9286ff09e4886837f1f1230748599215242e1c343f18bef124a286a90bc2072072417c4d15205a28a25f28e5cebf1d2e31ac76b8dc88cb300e41c782790b0e166c053807d24260e7432c8691024245f232cc587007209e4053807d00f202a46cd865912a7485c90283cf23951966908897d228a427c35586590a06254c90389b6a43337c46f492191b410cfe48689871132217c4bc8861067d486e7438e631b7248668f68a68a42f398c74183c31ce5485610c80ad238a177c34552139cf6314c6da8e5d1cfa39b401784f9078a2a2a908ce53189239246d8802f14d148261079208a41f10743ec44b786c612dc54546339d1637d47328c5b0c6633ba7f6cc491c92395466e86331bcd221e1038201110d27ce18e89f29a8f351c9078fec92630ca418f8930a41f351c0b38e289903151c3208c80a41b17b48be520b99e233e465881611805482654791b2a40f0c945044f9d9cf6314c1cb8e5c8a1b3e7428645dd8bba17bc26a52059cbe0f2472d52039cc6397c1ea8cdea4030a045438b0b16d218cc530465d8a6219728ffc109053d351e6a38c9d04a635ca181c303066545de8bb83a0a3fb1aac30491c4a0570af48564243848609c2280c58320561a4a1c2d10d070a0e1c28082e2a3f744142bf82709daf13748fe4ac3979a2a643a280951585340e7868c891db205846ed48599dae3314900885923f647fc681825f072e47f419e8864a40348048fd91ff072e340a0eac2df03aa0b72900ced723f621648ff8b33179a1d143ca8d030a861f9a681cd0304aa3a428ffcc0d04aa31928fec4bd0fcd47ee69182551d65382e70582511d6547e62c19028a20f0e2c00d91068c1b18341c5445988b20b72706cc531cf639741cb8c791b6a39ec6738a6d1cb9331666291f91c1a093c75a51f984aa094c6fc4cc5998a34941288cf4a3ef32246068253187547d66d38ddb04a632da883c279220e0e2a68ec3a107e60e32120c2411a3947ce2749104a3e3437c16f51ef89ba138474351ed805e00d460c516d99be392412a8e62920735947308e890f363872480c9010a82240a6a2cd671a8a456e1298c9aa237387c6f1825319952cee8ad916d19d9175659d8a048b9f0aec16f44b58baa12d42e748bd917a001235ac6b50f2e002c88d405d81c6017281dc4f90c413e7e52080b7207514b6137852c9ed73e7c7b551eb815a1af28f4c56b0eed04360868310a3cf04241505109a21210f2762c86512f91c8e3af87229b9f3b141168dcea1db134487651e59f1a09c268ecf771a39478e51c9068a3c326dc5048327126d327e8f08d050352327a8f0c1ab034a35ea23fc18308fd3fbe0f48feea3bf3a844bd51d3868e042484351c98d6642e2084c10923913ade75b898299471a042ae46a98d6e1aa43184c1f831e464a5bdcf2116f6474c1e18ce28cf7307c65183cd07a635e2291c4e50a4619ec2ac51dd9e4a16e48c4c10d0212462414e4c3d89ee30f28edc6cb0c6114be77f8a828a5714ac29751d99966475e19489c2a3ab2a1c1e98b68a3a73c8466f4d8d8d961a32603c347180d348669081a51b1944c615d82dca1db13242ac468189ca1a04291855a9fdf07840e34767856a1d9a250c2af0941120e2498482939b0ab44e64f8583c63e12571c1c515c518ce1e98632996744c4659498b806a262a4e4c03113910976194825c82eb00cc0ba4f69a2ce43b2437c14d1ed1075602981d48edb0aec17e84c9098e3fbc125404b8eda012a416c34f10dd08a610882288faf126441646338a3618ca0fbc34103ed130626087d680e3084c03840ef868203ba2c8c6c90b2124661298918946f126451b4a9fa2b245a23e2ca9f0f8a16ba8e8ca09093624da88fc6d3223d473e86f82e2a39b26dc50382e713a1472e1e28e6ea39304340fc44c38042065426151c798960f4c62c4ea39d463ad41e28e9088b7055422d51c59f7614d27bac20511dd320624b8f749813320460483c5182532061e983c71901470e0aa845100a9470624b849912853dd63618f7517dd19ce361867297cf2f9c4c24b8f971e397a308c6110d79)) (q (ReplayFast.packedGroup 6 0x4434146821908de2c9c1c2859b07d244843d18a83858210fa0b0c0390396034413c816108de44347c482191b3602a40538c1d027201f403b859b07fa0fc41c1845114da48545a682792166081c7c485c50bc2471431d8a8313b6125c3394a838a8e276a0b0c275123200e404481cb01a209e459390350b3626ac1f48d9b014e006c541910d071613147bc9121057605848004a83839609e448c80d1011209d459389ab1b360fa40548a83183926ae1b783852166485c383870d0f661f8c82889250d2e26ac1f38a0c923303444bd80390396034413c827522524434237859b051a27d41fe80a7003601f403b83f1071613147bc9121057624623d1c4ed22fa0b0c890428d807201ec3d1855121b6131c1468f7895072b8c48ccd0302c23a8a0e5c59f04ea034413c85870396383448c8b45210216842cd8a8316be25f454e83fc96bf034413a81cb0b0e383448c85a10b362a0c5aecb8d12f92a0e8408b4508de09e44a78255067a2a0c18283fd07be2be41408e6118961af41ca84531cb12be6413878d194e2c047388397189d246606881cb0ada27d207bc0f719d5072e06882790072072c57c8b450b363e7423780a9014e0ff403e807707e211445368919166f254c4be4a6da3222ee248cc9191c9209446f44919923209445368c4895f300e40688279014e196603e895313e914c61578e14839700e413a80d104f2161c03d87a30aa20cf486d84c70a6219640c68f790bd60c3c1608293004e072c6298e5d1cf60e5c90941cb88de10f40e581e323852a7683591c707a60fa45ed4a8b806644fa541cc4922da29b61cb8e52929f4204663891904a63a1c1cb8c58923337c41cb8c3281a3167c06846b785be0b7486f81f10a4e2a722d6c1f115390ede19489da81ef300466f802f01ee32ba1bfc1e316be072207bc4f901ed0c4e2de8a83059903de6758a8b19bd03461bf80f701a20edc2d683f304ea166c2d083130d6e2fdc5f382bb058e1f0416e46b784f21adc7c490bf068e0254796849712320cbc8718d3f0be645d454180170f82416a48cce0313851ade15d82c9058e37fc3e082dd2166025461d431384f21adc5f38cf706251ade13c833f062642fc79684990c6722fc48f85cb85d62502189c10f04f20b2418990e31a7d0c4e15d833718762cdc16e917102ae0c4a2d6c0d106fe15b6901856d07a20f4c741456d99da0f3c67443b781a20dfc1f9854d021d0cfe04a80971121034607b85a10b36034419f8a27017a307435586b70576086416482c7221a421c16e9121180e055c80e81e103e20edc84d44b7934208c44f2433f81a203dc4be859b0b420dfc1c785871c1a331c1ce91ef0b5a066c5ae833f0cbe0cbc25b811522ea459431984c9129a446c2d4835f08be1e4c40685cb11de430c500433f871e25f40cd8b5d198e47bc9008e0d066a43d417a891906be10943c790bd1e620cfc2b68c3c8b5b25f4663838f0b0e16b432f84b722ea17261638d3f0ca20cca25bccc7096e48622d6c33706760bd416482c72432486c6a4851b129d12de8f7921b23da094c25b40d18b3616841f980f70a9a034451380bd183a1aac35b82bb05920b1c88682dd03d207840f8848b213503462cd85a107e603dc1bf85871c1a09d406885ad06620cbc88145ad860a1534117901515f234fc1648333200a079a068c3050b0e0e3c536854d062a09e4068900b08be16b42b685c8987b3a0461e8e688b5b0cac16482c7048a10f46c185ac94db26cc1408b6514da2a1a068c54d041e0cdc19d834505920b1c802845f1b0610f4884841f00fe034248cd1ed2432486c28d8919129d2e4619b831306752d7666382bb05920b1c88d86332432486c4c5915a944f02f42e78c1c929f337c6748ed519dd0eee90d825324310cfe675912d19c103f68228ff5160503de1bf894f067e03dc87d8be681ef0cfc4a780fd01ee0fcc1bf827916ba0eec6fd81ce877709d413c83bb20fa025461d8a270c26043c7af81cd03c20b740e790fb12992d76905809521f642fa1ddcb91021d0cfe4a780fd0b3616841f9837f07762fdc5f3821910c60cfc5ae839d1a992d761d0886516ba0b0c0ea4b5d8d162d748b8433f97ce0a9413c85871b0e3ec4468833f1605361e9058cf7921a024c44c43bb81fa03dc2d083f306fe0eec6c3810e87770eec8a08cf71bef33c46fb82531d2d0eee8ac810f077634424a7c0fd01ee16841f9837f071e2e3413a894f1b0f361c8b8868e929f2cec2c38fed171a253c5c890fb23792e4684f915922e1253e5c683a30b0e3fb459d8279129e382c7d886c712fe22645c889689c173e648ac83ba929f2e341d1894e9a23456468883109bf745d43484da799ee33c474b83d51d2503f607b859b06fe0e3c4be8cc516760e7405e8c1d0432218c07e91451a9b17c483c868a81fb472c9058e2904a600ac6fd8da31bee12f41b340f787e60dfc2a6810f01fa0dfc07b90fb01792be66a684a881ef0dfc1f9897d01fa15341c7858722da484413a80f70cbe2be48ba868b0a6219441234af9a3de486c8f68255096f12dc67540f78b0e0e3c9089205240e2be480290fb01ed2d863558503138903f61f9854d06fe043c5b0837f07e616842cd8279041e15341c780bd183a09d41a3910d10c60a3c4ca824703d2055c26684d10a620e34245841f0d7a0b6c8db82470a2a) (ReplayFast.packedGroup 6 0x401450389370822280a39ec73d240a3d847e6879f067a40141d38d291a0a0e5c607473d97723cca07bc0f70e7a09d44bd80190f0e0064234897d235e006413c8f7d07e6043c19e8d11108e3d3c8de48479b0e25f239ec0f7235e006413c82750e7a034475089f524160cec15d82c9021e2e2419e85d1128d1fe68ec85548e7b006439e87879e9e0cea39ec019235e03dc13a846910b1174619b865b0ba11b3e10388468ba319747d68f6681ef161c8d7856d01ee09d400c85a10b361b3c0988b451c1a25f44a78255153a0cec19b865d060a0bf410c834509fe3ee42e846cfa35e15b42c391af01ee006413c80d108d2383207bd08101ed199621886908b931724348465d858e0cea306c9fb126a10444fb460b821e4732304c609056a0aa46a746099aea0a9c71545d9821e25f22e8c337224a27122bbc0ad1a7d15d67948fa48a57424c4da44b180fe2622092c12504e1034606888b28777420c45f43b382ae44c2186c62309b61e1a180c2e91395098e7358b9a8323453c905413197b22ef45eb40d19126174203cc5f11a7d0066131801900f2034436788791736183c0a98631230e0c044c883ba80f3167c098826300320344367827900f218d43548f8b161a119c8ca827907fa0ecc0c88275114a2a9a0c8c97112d60b94468407981a2098c098859b003246442f99175002601e41d9857703220cd41a2852a832318ac513873d21d101e62f980130ae900662cf80d100f2183c36788790c62098c5cd8153230e264400c85b903c207a4098827509da3e448be91751f76271400a81cd0ff2342c1248fe7021e47844be8d4711dd036618685e50d5101e62cf80d10cca034413181310b3609d403c86cf04f212c431a919d0c621aa47c5860b08ce0ecc55385d90322036444c8a93130d03663cf80d922ae02542a3838b20fa31ac75f8e97008229922ecce07067a0e2c5568a2915ba2fa4159866d04aa25b2258c0d104c604c403c861d0b0e13b48ba821d002e3c9429581ed03ca0d1425881c702ef05dc8de452b84c613b410e801301a204c42cd86cf04f215d41fe83b3154e15dc315810f0a560fa48d04577a2a62c9c305860c8aeb119c5af40798d9e09e47bc803922fa13248ce86a91f1619748a180a700f201f4850848b151e107c0df843c876726d447682e5139d04c613180d10d9e04c443c8b9b0c1e054c318918713220ecc18083bb8bb229da1d9c60f10f21b3c3188b9b02a6461c00c85870b3e45f42b685748033006439e41318b3e09e44fe857704c60344367861d04f2161c1d98275161a38340988019144e176a098c58704f20344367861d07662c34706833516f218c47c5860912fa2be4098918b129e04141dd80f695f31b3c318860b233a09e4703833d08ce0ff44fa838b07be2d148408af917b12de619a86cf0be618ac00a89910492119c4b04b0da32200e48ce81c29517074421e4a278cfa22122bbc59f0aee09e44fec56d0072029c03e89528aef034430e83b313fa098c2c38a9d141226dc192897c8aeb2a748be917515c6073c8df43b387660a0200cc5750aee00624fec30d0ccb17947c5868a84c70344367910f01a2444413144b19366298c5bc8b83165e011c25884f905a22c321d9c9b314c240ec5b242638b3e289c0688f8b232a03445138275043209e4367863104c622644be898715262fbc4bd87dd07e61992131c27904c603443678a27233a085c13a821922ca3a340e186310c120c5454583f3154e0ecc19583ed114b03642a388a487db27f464089e28767083c08783ed076644225edcd33197a103c66c4bb99f9a229a5c4ccd5197234a42078d2c9517288c1fe496193ea253c4be41c38152029c00d81c28bb741ec31842638b3e034413c8a2712c2176c54583fd154e098c4fe8275130e036647d89a91162017c05a8095180a304c1e780d884c7034436782790c6209d4131897b11322a4e46889690406017c05a8f5b17dd098e2a385f517de1b0c3ef87e50ea6098c452c91915b9098e2a382790b0e2a4c452809504c52a9e13c8a0904ea1b0c4d088a713ea23bc05a805f040e3d6c57f46658f661d6c4bf8969208a3db411783a31771098e6998d2f182632f455382590cca136c1318b329527151c6358ebf1d2e37247618cfb005e025481e465da41242848d945db84f2176c3678f8b233a19724d5cb891d1619bc741465d8152450c6cd909f152600e416680a7037e26aa184c3090cb92ee630591fc90b3216481a8859198a3b646ed8c891e1a0cf44328ed696bf3f0c8a9860b1a392d365d1825115b92b8e5718b4504aa4202571c0f704aa486a54ece531c9231241cb92109517288c0684a278bda03424e3c4611b0641fa4d5d0a1151d178e1e98c72870b01dc68a41d387a62a2a0e5c5e3045905868e38c0081a3167c0e580d104f205840e98275070a11bc88690b317ee307404a8a29135624661f4810e8f47024422cc927117e0ba44a0438583a605840e580d1164e11645fb838507d23b1222cc1d3206a2c9c0b081cb01a221643d1838507d2219405e8a27057611623d1cbeb04f242cc04a8c1c8f3f3ccc5fe909483a705840e580d104f2161c8948275059e44344bd846f13ea21940e983fd067a0f7c1f491f723ea13e45a987451e6e1e7c3fb89c71b9d0a3683a89fa82c3072c0688279123209d40b08bf717ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2b061038d90957f13a47b2455599661552441c883169d04b60548037025904ee0dd813a9523185c5484a35a1122afc51a4113a08e044a55fd08909322592553c271176a16aa49ec48f12790e1e1c38d6a93a7274c50643b98d820ee2550c54d1c1527b62c08d0a939b09444e6424393da2afa063c0c7048527761a289dc809700d40254225855e089224ac4db09290dd61a68374953b08143754a939f8e406a53bd0ed22de1b448544a6d849e37ba4afc5650ace1cea248c80d09690a7614e89650922257a1dbc3b708b10a4614890df05c63e347354887910e12ba2cac1e903e2165251dcd851dd1280e2bc81ab0352326a229c29508a524b66778e57049e37d218bc323062e24b24f7ce6b05c515568df89ef0aa9187e00a861e93fb14b435e49ed862e0c944f6412b826e04ac013429d8936124c51d410d853e043414e49efa3ae46fa2bccd5b1ca2069c66e429b974a260a082c10515ca15e414d4847908e25f24e7c5ad05c1272e61b8e94938b14a45b590329323450c0549053054526261ce8692910f0814443496189d2441420091f904f5154e4d7855312d525662d5827a92a71f1c500422384461e324a7c207113d25268a382a2928b055c7a2492fa1be13542bd837b0a0524861038bf292331264247895e83ef02d40fb46098c123f42476d0b3012611620bdd17702f522ce084829a9127224c20248a587320e7c525464b8732192c200489387323aba441c3450535220621a841f215e10fa42cc8bd00c91f4e34d8fae8f3f080425746278d8e189a3c3c43f086a041c7c34755a382474238fcaa108011a3e3748b5283c707ac0f181c68d172484345892f12911a2e193831913dd19661a281768c9b00240e884368c9703341f846158ad61fca208c4112211033606480cc8c271a8c5b845eb9f8a45822ecce39078e336a2e4cac71375165604381548af3170484f45779842130c64f83971b2a13c60d28d288987319c74983971d71114e149871e8893073c7cb894c87fb0d0c3e943ed8126036a1c3cc9d078e35b21c1cdd301490d768c4829e867f0f1c1e98efc832326644d382eb11b904b60df8bde824b3dc463a83d5180903de37c806480f32c947788ec9072a3b8a00cc079003211ac560817880f301e400c812f00f200641048fad0392006403c8fa5029607cc1048fad117232ec09280f700723de479484c900fa40c420f8a6d00f23ea400c4125803201e409680f706623ea207bc01900f204bc07b801900f2082413c8fad117207cc7d2873f1976049419f859f0322072419a80391b363de48c88f29099201f426185950d421ab484d4191803201e4104873f174205e41c78fa504f241746cd81911ef10cfe00c8079041203dc45c8fa5071e07cc7d68cbb0b3e22040e48fa9054a04940a6819b02be09e42c3838300720aec1648f1d00fa0ff42bc83f121ca13c419f835d184a3b847728dd50ece38ca1aecac906ba0f247698d791b9a1d9c716435d9dbe374471787671af50cfe1ae8387184a325400287171e620cfc4418f12870f0f141e78c7f072e3be21c1c01901120c5403c838f03e608247d688b919763e940a6813d04f225f413a912b14da01f420383fd0b3612dc1f8825706de1d543e6844914010cfe311850a8323131458d8b4d17d1049600c80f7071e01e40f982091f5a22e465d813121ca13148bc801901ee0e3c03c81f304123eb445c8cbb026243944ac84cd1f4a0e1c0a6894509f607244a98881147e40a44be84b7169103de2cf8079003204bc00c807904121cfc09280f70a5603dc00c807904123ea418a888113ea0fb44bd4125803201e47d282091f5a072407b80390cb23ca207bcfd3003103467bb816e80f3167c07b861304f203441c791af00320ff42bc81251f72403c3558fb500f217bc85690b907d228a48ab868b12f90496068838f04f20ff40c891af024a2e8430591cd07d20cfc514412581a20e3c13c83fd0af203dc30991af00320cb41c18079026a17c4325864f0c9a10f420f802104960efc09285d9021e12dc5dc8c38870703441c7827907fa15e407b85c90c261b3400c83830c2a086416485768707114c1c182190bd647aa2e4c0190b9205e2309c19101a20e3c07b86cd235e006413c859b209a1a44347900f09da02b428183fd07d20484305460d92d2405c4bf419184f203dc068838f235e00640988191171e09d42e48fad0ada0ff44b083e9060a122c0f345eb868a07cc1638332832303dc8d785870ada172454e8ae312f903462cf80190bd6403c30986171f7209e407b8191062a1e7c06882bb05fe3ed427683fd209218322f5c0f703221e7c3c386cd235e14ac4fa82190592043c88a8fb5147234fc1f490688323167c07b8019032241348074191a35e09e43cf80d10f0e03dc00c852b0bd606423cfc59f0f3d211e89e89368f3f00643cf80f68d170cfc67b45eb8ca21a2c8ba8fad0bd51e1e13c91af01ee161c00c815f0f0e03442cf879f8b923f4a3c3cceb19be300465784dd005e1cf602384f90a1917268ba85c881ef167c07b441183d60c2a07bc0f7235e09e4208897d19ee0e3c514891907f9174668c83c51a0d104607b91af003209e413a84110f0e19747d6873d1ece043c8ab85d107d245c23c3c73d067e1e7a39ec33d021d10468d782790e7a0c5419b8bb9071e09e451483fd07d2) (q (ReplayFast.packedGroup 6 0x3fca2a9c6c30aa62f3a2dac7e303b63fc22bbc4db0b5203cc460455383b6407a297c7e3124914b616f85b909a914ae2df89fc8477146c11d42ef8ef60bba261c4c31e1113ee1a3828117ee4752267c6a52361130e26187b51db1130e1e883cf1a4912262dd8611083d11561578a8c82bb11540ae448780be23421c8c5d50a8e0e42231d1731d7d10466e48ac31d2d0176020805c87d731b474c83971d810efe03187ff16a10ef675b8bc3062d0ed61da90b11a410ed66b78cf5034e3ac21c0c69d168105561c08154874f286c194894082bb014c0ae43918a8628621b8c20511c10cfe5db833a866f3fbc4ca8fef14e50c6602082791212010413c8900862f25fc49c831d13cd05560aa902086270c5c18c8552861316f418486bc861f2bac4c342498d123ed48f14247952e2d4a106cb67071907ce27c822a833324dc08b88ee832b2ffc1558c4483272b64287417b849e095459141778d3218920b9cc0915c5053e0238c48829b3edc314414b85a21d9209ac51b00f1020e04183bc818702040848307219501060748041025e0834060c7c102e501e626f854f1e4e3282020c0e9008207c406080c31fee3efa020c079008205e409a916a826727143ea404180f205e48ba807902f204d4106836900820fd40bc9041098a05ea020c07902f204d4099820d06d201047be814f04e618d43488177220631ec800852b16762632099c07902f204d4139820d1efa053c020907102660c3c32a820d15ea0da4440413395ca132484e407980f204cc09a8fbf02963eb40f9820d0e7e11ac231804104f2053416684e91291053627285f1123104ce03c916b1f7e01e4234827907f6444c58d84e90ab615fc88b41279d0219bc7294079824e04d47df81f3041a01e40a7846b08d201041b4815f04f209cc09986d107f6053421183fb0326477c0ca833d07d2455c1c88a2915ba25f40d289cd0aae14244894195821e121c5038a05074e14242bb8f131e06365469491811db5064e6d38192829b053409a8463059a28540ca8adf087906561f583b5062644220c9c9f512fa17548af4133824e01040904127841a01e40a7846b00820da413c81330da2064c093816f0862109435d8281225e19645bb888316962e2c5c38b7d0b4e2cbc1549072832711ac13c81330da209cc1068079029e01041b48fbf03e6052c0ca8f251ef643d427685b50836340410e830f002a09140c94195841a0104231846908d601e40a7813303e63efc0a5819504f21b44139836902be066410e80150492091c19b88b302ee1a84244836c866f41c4188830b0b824422123cb1b09f6469426781930cb644220ccc4c509922c6c88491ff20e2440c208419584f21b44139837119660654304852f1ef506568ff8eff110504ce020866504e6083403c814f08d611a4020836904f23efc1fd8133043a00541248f9903260fa4345856d167625f20c9c1931742473418b8ab683272cec5ae4133808213b4348407986d20104231846908d608347d68135026610c403c869103da41047dc84c70992479c0cc8195074e0efc08791e1098627d203cc2791f5a07a413983fb00f2410426284c7048e0e2c0c9810f0a59091e703902116760fa43054079974215b44be4041841a09e4139833f026a3c7c39f8fbf08c611ac02080790a4e446203cc1f309d2085c48c8ed1065a40ca020c33f026a3efc78f846b08c622e40f98f4f04e601041b4820d04f201e4182833d07f6091c36891a5021e25f44fa85d515b9091e19e8ea9065a0fc412384cd163501e6106833f026a3efc0a6912b05760b2410b82791e9e3c7c235814b08c622e40f9827300820da40af8ed109f60fec1da80791ece0cdc32a910880f30a9432f843d083e168c2e8807913ea25ec4fc899f161a24d203cca2900f2455c56e897d130a188c49145d1826215b4481897b121e331c26d8d4b15910cfe0208369041a09cc19f916706761a1c39f843d03a23b2c84c84e913c10cfe1998345067609cc0208369041a09e419f8133024e41048ba8ff9098a13240a78cbb02de0a7c765833d0ba20fd40bd45d1a1ca29da19fc04106d2083413c81791f7e22e439f846908d6052c1fd85d1067a092400a821d098a2c6c296867b171a0cfc4bc85f3155925e615a910a8a5b473409889f484930cf4124852d099a2c6c1f8468b9742455c29545d19d960744792843c808307ac0f48369041a034c7d68f7d026a04cc093846908d6459c82084c70992425c19991a703320654013804120423f9c08789f512fa47348408b4504a637a46198a651be10cfe34585d1067e0f34767431992f20c644864ab9a0f642ea55bcab9156d2d262718d4a964b27346838d2f079e34a24e6c9231dc20f44789492387aa0f4c76d468b9e7e0cfc69744118d421224661868b22b21042350cba314522fa41c88add00f227340d282b70556248a32bc0e503f1148e35586a10a450c5e18b8552890b3a046b281a719d50da6143846906d20dac0bc813504390dc61398370849742f47ca824b0cae12124a4c55d00b244144a44b0d8ad624aa53bc3fb14720fc249ec33b066619448ca49199dd2460c53b437792320dda0f3c1e7093224f257cc589170927ce34883330ca21a22498c93113e625921fec20307f92b8e63a8c6f079a301222dc0210832116a564c4dd06bd07ee0fd81c92029) (ReplayFast.packedGroup 6 0x243200ecdc110ae3932003c0a90272001a00dc15705b9001e6cd812d015206e48c6835d006e006413d800701ee0342003d175231a439c82084c9015204b400c827b000e47e40e28691037e06e40cd84c706ba00dc212815d003a003c06585ab1fc21ab45e28ae502061f647c4810507820c2c00d415d825a45d48c690e720821324054801904f6001c095401b9ca239347248e13093e392a003c1c50d2206fc0dc835d006e006c0108077151e16ac0b786b30d5a2f1484f894d05be001c7c4815d08be0c2c09888fc825b02a409790410daa45d431a8037014e01f41ae812d015213248c684351f12056c4408ae120161aac16f441d81ba1c2c0b5435da27609e400c864723190c2e4d58e571ca219ac72a42f98e8e2d4a121c64505060be211bc035023e3dcc7a3413b800a3f2486741058486270c32f91bd063e26ba081c18d020a0c2a056c23f04f5021e081813a8107021c0418236810f184c13c911309d2427410b8457015a07d404390d3200a297455840878c2645a422f808703d211741cc8a82846f08dc13c805901d2010420e81df03d6479c1ae8449200a116c8b4845f114a1e1a22dc1f50082453220ec27900b203a40208087077a431c570839f087a187c4a68f9904e64262041c52707ea020c8b085eb15421074461445784f234c220cc459092623d20a7c14f1b610ef604381550a5203a413c84e90ab644141fa8527207e3fac020827900b222048c690fb202a14dc1b58377077a31ea1b5c3bd1d61021e0aa82370c2603a413c845f07ea3bbc2749161220a10641b5859508b63fe422e808722c5106622f84350742115c2cc415584f203a4072847309d244142ad8527010e14348b3900908720dac8c6841902aa4072286c27908e613a42ad85271fd60fd4139858501ca03ac34291670872000c518447387ea09e4139858501ca03ac02c911308e61a1418a80e90082117c1cf84e922ce47cc2ad9193087a149c7f5841f146227748e982810a1a2c744be8c1d096e2c2a2ccc0eb0cad143606989b305021ac42868b6514de2982294c46709a61e62286c04104f229fc22c86c9216a23d450944b189c6174a248c45f0741122e07a90f88913149c27344738bca35fa225c4d51f1a031a206d0a109610fde0108015047e16aa1e1cca1056a12443c943619e9e1ec2182c5ad23920b8a178c3d31f6504ce2cf803b0e4a0fdc8a185970c9504a63e781dd17a2112a091c60f23b503de020812312b501760e2805d15a502ae62380ab231a38d407b8cdb21ce391c18283cf1c8503de7228c471c4202ac8c68e351b5e215c1e88e42815703dc66d80ab1c8e04a471582551c861a4433881ab21f62452094c12900320bc407b8cdb006204a42c380ab1c8e38847228c471b5e1364023816709f20a1c1c7850c825302ac72380f719b60aac7108e45188e36bc42b8e350266097c5e687450df23cec09482f10dba38dc18d8e411c72108428c806d075e390c2398e3a825302ac72380f719b638ac12a8e430d2204a2099c27b1c8a388462380ab1c8e03dc66d82ab1b5e0a940698273026638ac17880610dee1bd438c86ff174e390a099c02b09b20aac12a8133013619c4721413389f20844023802b09b20aac6f2833d1c720d3c28c806d17ea1f0c37e8f37194e1cec3698bcd16a60ebc20686430c0216c43ae904481ef03a4099864704f635647108d9b188e00b40b38daf008e097c8fc8e45179a0ffc3a2838f01ed04ce0998d59054a02a40cd8e21188e36bc00c802d02ce011c143838f10b104ce01c80ab1c8e0b1c71580a70152366c03e8dff1c8621dc71c83c9240904a63388986815702ac166812919b604cc32343059b5e388442b8e44826704a40748cda8157311c0948cdb015615741988ab4815704a466d80ab1c6a1c941c782f11c42059c01682a504f202a40cd8859008e36ba055c2f11c42059c0948cdb1c8600e415280ab0aba09e48d6813281570bc471081670252336c7218039054a0cc405581339c7204cc1cb8e4482670f0c01686b506c104a615281331bca04a41278e2b05e20c1471a8e43188e38840b381a707a2001438c879309d63912182cc471c42059c01f8daf060a1bdc38c8e4308ef069c0024305808e059c0188488825302242748e210b3e085c1828c471c8a36bc015804708ee38d409482f102ce09ec12f8bcd0e8a1be4244c065071e46aa094c4e90b3e0c1410b81331c560b347218a3b03562434094895888ef215c69885d8860b38846238305059a11dc09c890c88ef38ac0d58e42860b0104178816711a104ce29481331c562bcc2748305213211dc13a91550fa90c166238daf008e391427c81331c560bc42948af3005613a45a380670042021471c834f060a097c13a826f04521f5407a86850cfe3fac2444305810a38e401081331c560bc42948af309d20a945a39033060a45542ac859d0b32390c2458afb0913122471d41338a5213a418a86250b3e04ca312c27522310c86035874d0dfe38c45ab809d064217e2156c2ad1faa35a2308c71f0809007e351801e8c1719445ba45d59e562e6a2e8d1e504f510560e6818b025505660ac8f2287cb1acc35d8d850d02133a1d4c0f5005a13dc7a587bf12be1cec5cf8415075202e41f245c181d209ec8a185aa8b7f073c1da890c8b7b0d4448d45bb8d2216fc8ca43a5874a))) (q (q (ReplayFast.packedGroup 6 0xc2600183088387000c0e145dd8006289a239c00308e5170600191e68213000c08445238006148a2bfc003194506f600181bc8ae7000c87a40e78006039a28bc00314610e260018388801f000c00744ff800613fa27dc003110913ce0018a948217000c08544bd800620ca23bc0030d7907e600181f888ab000c69f88050bb90ef613e85c5022a0b32153c2a701550e4e101902c861f4504187890c87031e242848380870f2c4c4e8435d81e60a9c11b434988f615fc1f84079856e0f4c3368078868700ec8d642f986860be46b543438686306a1a3cb01068b329c3c6882686870d1c6b883451ae60d2464e83d306850d261a28d73069235c469c84bd1ab50d2642785c0868f0e5c6b8434598360d140998c9c868b35c417c8d6b09d2022430f83870687356c42b8d3885f30a146b7406f80de38441278d3285030d0c30a424d89f20be2123c623020505be27787b08007000c143816e8443059c23b41ed93a623c2001c16f073e000a0f2c5f1077905ee2fe862682df05bc0bd8a7083271374836417b82de05ec1a3801914c244cc020824714a2064c7c490eb23221aa20c9c9b305920aec53c876714b505be0bd828113660d1c0178047003244cc069804103da02240f284dd072e064c0318acb0c3a1bc437d8f370f2e2d4c0b78f891ed247520b7c2bb02dd0796899804101a626cc5b281e5048e2b5c03082210df62cfc3cb8adb19422fc2123c347058e45d43548f88844326cc168834702ce0a9c25088df05922fc20f6c17b003244cc140822103da03a455141ed8082034c4d98047005e0d1c1cb819300c6187437886fb1e6e1e5c5a9816f1f1203a4543416f93660b2416381ed02de2dba0f6ca1f0c462af20f2c3d117c9071e7c4804116b105ee0bd828121ba006489980d30082071c0f28a6314b2093c8798a4c83cb0a040bd80192266034c02081c721ba0d2c4d98211005e011c0f28b6516162d2c1cb8a99049e08cc0318221150e1bc4595835d22461b4a0f2c28102f6437400c913301a601044d98047038e29945c18b1f049e0884551835d03c9064e023802f09ba13e41cb819283cb26cc1a28347170607b458f41c7a1ba26cc1a28347038e07945c18b1f16ca2fdc354917515b607b656b8b3f02ce0b4417b88e683cb29bc4d941c793660d141a38a6314c229645fb86a915b6296c16882f712dd05ee0f281ed068e13cc00c913301a601040bd824714c629845fb824d0d5202248ba81c721de2942126c24701d22932123c04101a626cc27c828109ba00bc02383971596018c37d88010a1e187407484fa82f70a044d9817b0442093453a8393005e011c1cb8246849b13744d9834506920cdc5268a6321b6094452c417b89ba26cc0bd8255066e298a0bdc34506922e1c22a817b049a2cf2279cbed170607940f6834700322d94899804101d22a8c12a8bf70d5245d40e390ef15ad11564d98a7510ae2da21c9c9b315522d0a1a8c1eb031e28c217dc2bd05fd099615490ce835306a46b98ca90356365a0eec35101ea2aba05cc34b00920e4c88f406f84a20954664404389be16a40168629143e3cd433386610f1a1e3c4c5879b03fa05f422a8181131e16a40798215006a0d2c05c82fb0a361cec021864709e62c1a021c04300de1b4a05cc5fd068204fc0798215006a0d2c3c187850f021dc441581dd0fea24cc5cb80b909e6162428b82650ae5195e12882f700ea08ea0fbc4eb0f2e1bec3c68f37072e13e40238bcd16a61abc86281f700c519561cb8a68835319540d481a51a55195667d81a71d75192e2d48cd08bb3176475e46499d723c543368f1289e313c40d481a719f113c62788eb88c8f1ccc4188b968bb306a40d28d2c80f3176425d80788c8b015480e462996922f82312c4e90c3f149c2cf855a877f0e5402483be8c0319bc6cb45ad89ba16a433785ac8bb3137c2e98fcf104d170622b8d6c89fb0d3427e45b58f2a150c27545ad8ba63f3c4104337808e00bc1cb8cd70a862b2a0f1c1e3066d16761179158813f027c0dc8f2b01cd05de34a81768b330a1c1cf8d228af315e41e283c91db60a1c1cf8f068b2b03cc2d488e28b0b03a400345798af23b3c1e78ef88aff166c2024579850e0e7c77a45299bfe463218cc319008209e446b450d89ba41ba0abc35d149d04ce0ab80e9026503260649196818f15f406344c784f247ca23eca2b0fba1d6c7b7848f148a1f8c40886c9136219245ab874d0a7215ac2c984d91026084427c874b1e8202d47ab8b5306861f943f986010f66299c68d87d108fa0d443f6449fa02a01044904473938e10fa1ddc3bb11a1040613c91f302023ef42ac4383870608b222ec4810f9642da22dc5b521450836228820c8893280c2bc8ce9034a358a0d9c0f1103a27220aec6c713f504b686681b2820704b46c0815d1b3e040c2244457807203a48d644499a8604b46c0815d1b3e309c6ce8435808e00bc27084eb072e13e43c68a69159616343108f370b16080c3d58b5288370e4c5b986e90fcd071628d807082bb04b40ae8157195505766ce81c5025a360461384eb02ba350a0e2c4e9025a36040e283c70ab6149c6c543c18836412213bc03f073e46aa113c4ef044d0716096801882df0b44055415d897a35a20abc03909d209dc00c857f0b8104b6143839f1b25040e1e78d9881ef17944e340d1839e) (ReplayFast.packedGroup 6 0x145c220816f05b608741aa8a7e85b7055c7348c551d0233a40188bca82df0ddc20c815719ce39b40d3816e858b0e9c4c242bf806200b46014137826e27aa15cd1c905bd0a8617c866d0c01096e168816701e6047438a8f3702fa29ec84841bd83d60dfa0b7c3cb126d055e60c82a11ace055c64d816f1aba00cc6b2825b0d161e5c37d878d1e6e13846b183d1037a34dc06b8655008e2d4c5e68065027e10d43968f6f0e4605aa150cd6509d2187c6af8c190a6e055c64d816f1aba358c55d825b1a6e0a5e03691a90f2e1c140d1878d194e3cdc26e803307a213e40238655166a2d4c3bc86210b1a1b1406a813f0bfa15ac39784790a3e0eba0b7c2851ac1055e0b78d5d052e04cc6b3838f02ad0a5e33d816f1aba359412d8d6702af358c1e784e106be1e343cb8f370df6055c60c425b872e30620abd1ed02ad05be0b7839f1ac107867008b9e839301f401dc03b0db106f659a8d3683730b2422141578112359469b8047179a2d4c0318065040602d409f841c826f0c0447540d98012179409b80d90bb504de00485e51afe1014001c1370662082c00485e50d9646747c58bc5230a46348b390e7087a000c8c94137801202862f286ae8047463400c4009814200241978331017a42fc5f3802304ea064404a8ac120721c1c3ad80b5019a2b1434b8ffd13d5008e050896100120c540508331052e0cbc05e8be7217e0254011827b1f6a0b8c16f81e103e21704268901113de3e5451f8893021d008e13d910d1582171435e80ad05be0b7435981f104e208bc0dc854317521d6412d400981420a5c004827b07ca04dc82680230c2504de52e81368013167c348904d00120b7a09bc2e313de07840f88f2302ae2e4a050c2a11dda02841508297017a06f409b829704160b7c16e8fb503d203a40e48431039210cc26141bd8546413452e4137865e00dc7da8a5d208e04dc0de8153237104de10581c9129a13248b240a1852e004c05081370ac20a8c3e0833105ba0bfc26884c9239d0a8613c82970d7a0164263905305720cc415f8017014204dc1508c1f1a76107c0fa8d88857f0a5c35e82b90662419a15cc61314ba0a8e1058763237210540e742979f120cc4090813321f50a3619885f121f604e41668f8f087e10e42e184ef01d2366c2e8421d95ce269a0fec1fd05d62f220fdc45f22b906fe26f866b0a161ff43fd880d1c62152425d87db0b9906661b7869282bb09e449f407784f205740cc80770031066631a80190d0245f203bc03b073e46b40538077069105760ae819900321ec486484c50c5e441a0ccc3990031057613c86b908ce11841c584c50f620062084c5791d7d039e18a90fa81970b242df409f9cfa39e41ea8ce680a310b478b40378bde014401b82bf0d0e1a8432690ab05fa027c07386b50c32032a073c09f0bde16e407340cb8d66185c8e4801904f609c40658840813f00dc35082bf0c9a01442dc82ff0212185c04f4109857e00dc35080510c9a443435a8a5d07dd027e1d080eb01ca0fd40078a3d03f10146343867d230a0afc02880370d421932028c5ef0d42027c35a82bf006e16e485582970c2e014417f909d003211d41e083fa813f17bc04f85b91f763e3413d409f806e16e415f82ff062a09f42e28041013e13b47bc909d231a07ec593815d051a26d415c8ffb0edd027e02885b91fc617bc2bd4051857e00dc2dc86830cfa292c27f86190d6a1a1c17f85ef200e11542bd838901d609ea01bc0510082027c2dc82bf05fe1a1c2e2810901d203ac0729187132607e4197815b05b610c421186b50dca06fc1cf81fb1a02043c4be85e5017a00dc0cc8d44837f056c0208b3108dd06e65078a1711ee0fe44df4051813e0afc34380ad215a1a842dc82ff0d0619f4276821d0032005413d842315223e348fc805082b31acc807405180a214d204fc5b9057e027c14f410981d6039408440e7a00e1aea071c6c9025902b600485b906620cbc150809f802e17ca01bc5c91381002600486cd0c1600dc09090f0806f0024366860b058a2e4c82682e28013413401b81cf00120b1409b905314ba02b45df4037a09a16e404f90531566005c01b8b9302420b8c14f409fa09a16e41628b93013e2acc00b82e30545027e267904d013d033605a812c813f16e430a899080471a1c011859f0b661a1c2f286e9037e06e401b80cd01c6039c04f81592226186a066c6e9006e167c27284012286033436e46e981d2167c27291050d0e3e3c2d985d08d7b1a1c35e80228dbb47ec13d46bd8be2439a35dcfbb04f51ad6341867d08ed030610480c08d6319444ab45db8d96176a25bc4b712f91abe7c58d8c8d530e643d846a3812a2432350c2c9231919ee2cf867a8d3300cc345c4e115991a2613c89828d03288c143467b81d21012236c46d0c6905b602f82030fc21f8c390870d02da076c1c94671845e095a333c5411f5d0ea610281410bf61b145d4871320461f843ee804910561ecc0a085fb040a1c4c3e386c51d9a0eac0f790230b4e141c01683a9162119965cf80490f4119862f8918c8cb72fec60a8bf918222ffc3b38c008cb32fdc3d190b28c53339c6528d231a4e32dc3b38cd28c2b27bc13d4351822e0be2001c00306a1027e001809e81ef000c07b440d8006103202ec00300b914ae001852a82b3000c0ac41e38006078a061c0030185)) (q (ReplayFast.packedGroup 6 0xe5c0948cc119da2cec18a8a1f0f1a010c665816d1fb9010e1578042825333b459d8315054a0b2415d890f0086332a04fcceb00532cec04f890f0d420b242f99175198e005c01481571fba47bc8a481291be2094c74341298696011c1cb817f1e6e2d4c1678f250252094c0b280f31c3d05fe378817e82530e5c0238211069637cc6f183370d1603cc0468fe8813f027c66380ef850a00fa04fc1d70252316474380ef1a8a135c167809f1fb903be0948df300d6084c1ad8b451d0e3164019834b143e1e343cb878f1e6e1bec7988fdd1586011c5a98a8904c21b4c83280d701dd04a60eb83d304a630cc6f884eb0f1a3cdc0f0815707a613ac3c78f310f1a3cdc1cb84e300660d2c7ee8211066e011c5a98a8901ae023406a812883c3135c1678b531fb9075e27180330696075c1e982531866378c10a85a91be213ac3c68fdd09f2195429d873a83af387c2d48df304263164271803306b60d2c7438b451fba2b0c02384f9046a1ce439d86fb02ff1e34832809506c505b679b84f916a616f416781d119c905a636182a50cbe057c0bf805f162e414453e816d0cc6075c3f1808917ce25fc486870d12e20e4c30781db016a05a44b481150b060b8c4f78fef22f621e20bfc20502fe22644be853f23d20616139896882ff1a2444c416d82da41420a4c6c51305034608a81a701a1050e87d918c81db14744a38509053902fe47689de801705f479b82d111fe002c0f9409f8d1e208204ec1cf184224da039c0930d4501c653f824b0ad207b2031ce49049e37a2024c2b30562040a01fcc531cf636d401f80491cfa167c0318e5d02de0a1a031c063007e012473e813319ce2d6c14b8e7880c70e3c1cb82871cb900fe73686d5007e187c73e403f9cda00fc22b8ce6807f018c06a80d7007d018e0158e6d013a011c039806300e21bc2024c519009100fe01584d9008e2d6c736809d007e01c4378878d0fee01943458e5d0636399c830822b225a37b42c4834d0056136427c8047042201ac28d90770fda0dd43a6880b030a2d5a038ce6d09f23d2c79b8bcd04be01c472e831b1cce0d345cf8447023501c61a5844700e100fe736802b011214dc5ad84bb007e397463c84eb14d21e342c48f3703c22f34129825f00e30cf46f6403f9cda1364023831b1cce00fc2c4873516661fdc2b890f6807f39b418d8e670976022429b8b5b00e200fc04f80ec80e312fc25d802b008e3d2c79b8b9f21b207cc5e6811b0292094c038880a813b0e541cb8e6706363972039c02b1cda011c03182f10de239747a58f3706362f347338b9f02363db403587b70f9a0b6a024c09d017e05fc1a784d909f2011c108803f1cba00bc1cb84eb1f6618842c686550f1a034c101858b1e6e07cc5e6813f016a1bbc0248ce707fa001c0398157025303bc3694049994e01b45808049148100fe01f8129231a339c12a8e4f0be60aec6678e7e817f02740bf834f09b213e402382110daa1cdc3ca84eb1cba04a48c68ce7005601b412a86e31c9e459415d815701e6386204ec17f069e136427c804704222d6c04e87ed0e6e1fac37f87a71c621e547a0854b09d607cc2c48e5d0252339c015806d017e2c0457786e317ea423405b83e703fe060c0a187bc813b05fc26c82810b12152c403879509d602720bfc3cd02fe339a140cb5b03c2027672e812919ce00ac73c809d1cfe169c2d4918d1cee386421482bb0b7d078627c83970c420c0441f417f878a04a472e40ed89b203b205fc4d904220e545ad802b00da0f3414081e1017e15c40bf804901db1fdc4018b510602153a024c5a300920d347a58ca70da6130486c908d01da39dc2208a20860317dc31e85c70d7e1fbc414417f879a01b401584d9042213dc0248395069a13f43f690770fd643fc3a486f10dfa1e9c7a086bf226a4194577908d03e6080c0bf863f160d0b6e0248f4b1e6e130486c860703e50a0603683cd03c20f841f1802b042213dc024834d09b22ccc5e68bc10452162c3a287411e6e3d040a286f90e063cec71887f70fd644d48328aef211a153c5a885ff0816080c0bf863f08f21172115c54d067a0f7c44d41298a6e1b543d886a90252399c0038d9b0092055c6f6802d04260d0c86880a9231a39b4033819b054a077473b84271cf214a473f83c90cd6282204ec06d0866055c0d3809d0dfa329c89b84271ced04a60748ce71cf6314c1c7827901a6002473e84d90252397463c8b351b6904a673d8279001239f426c8c5300560e3c5ad804101a60e64733834d009213dc3328b9d077e2f2c03185690b1617ec3788f37231a36d4108822b179a052405f82db202a04a43b0882f050209a479c85a5088d0b6e1528c53071e034c0cd813902ae0ea442c41bb837607040fc428d8d963eaa125cc1d17ee1bac53f41e5810a092c702400987ea15740f2828d04e60022146d0bb12ea2afc568400982de03a4274855b0a4e0dcc0044101843a2fdc22c8b0d14fd00260b7855d09d20a34020897d098e04040048a52820301042638937076a45340808847096e37e2146d167201107961d0816f89d214dc24485970732139c8f9855d0a4a463401f89751e9e17c4146901512c2034c1fa80e903ca077c0f481eb04e640848698aab02de184c171836b06ee31ec20c8ce71cda0f2c423416fa02a17c44ba853722ce1a1415d84390d6e) (ReplayFast.packedGroup 6 0x640288061014e372409c82c4814f01dc13c80a7132e22dc048814312c9029e336866b1b890186217863480a301f401180191a820be412a866d0d02265a002c1a300460a9410c82170032161c27c80050c46136c28587f70ffa002c406805100c2029c84e82a10969029e2e282cd014e10bc71f40a789b6142c3fd8e31055612cc0df8e2480c30b1c15d8d57055606fc6a9405189f2136c311850b10021df40b382f2800b068c01182a5000a0b2415d817f01560b4409b40058032008c10c81a30056029c023821100fa0a9403b8005028601d4210842d00a23c140818ec3035203440ee808d00c101d60bc8d7d07763ad2002c019004608640d180a700ee001403a82f904aa10b40654075854a04dc168842d0286053c03a40058206161c01182a509b201dc00287171e621cd41c782870031053e12a90ee800b059c11085d9000904de0b38b530e861dec17640a7854a0b2c84e80ab05a22d4c3a187690b5e10a42178f0080c3059c0d288bd00c101f601180190d9a086414385f10732092203bc13304f200e4053807d1566008c03b91af000e02242cd85a1003213bc354814f04ea0e140d181b3033a04dc8e48b9305c506ce19582bb057204da0d1c0ef003106765b08aa4826f08745fb813721662d8c0f6400b8552002a068c08901a1002613c8008804301241564015802a008205cc32f0171061e2f2828c815b1af405640c383d6030a0bfc2c70592040a034c069036505be488893c82ab1a1c0aa416d84a20c820b2c58b15f1053e10c83608187077c061412980e6227404b889482331b3c84581d920061f7a086cf9b20bd03f624b902e81f31b0c25540e18736320a066c3290402126c2a086670d362ce205cd05504f202b48da408f850a4634143836904ea023c04f897d07e609e401f8a0711de27fc4d088a701321b1c33180cd049e094c4f88ad48133281c47789ff01fa2682047c287073e28748c64021804201ec2d5407585920b0c711406393ae26fc1738a168097131426691f0805300a42cf86250086023c29191750096252c07082c90d0e01d42688017036e11d4886918a8097023c8ba81570052167c29180430096189479085370252059422480630172379c109806b029e026407a80f31c9a384c2db82c3021a44345704099869600c436d86df0da61bfc38c878d0132046402f8fd8817304a41278deb01f202e2093c0f3046d03e61278b0902fe37c2047c0290b3e010c025808f00c6012c014808f025200ac496859f0086189479084e90a6e03e40ab9041213a0a940c380b9042a16a4093416594da3942093c4e306963d1c3c68793101a174c32f85590a2a1cec27c812681f3023c025812901f202e2094cc33049e312207cc08f125a045422480290b3e010c02586251e4232843cb871d0de61e4c40687050f1a3cdc01980f91bce37bc6f5866f056e01b425884b5000a27245d381a309721b1c0fb80d50c8e424207cc047011e24b408a84490052167c021804b0c4a3c8465087970e3a1bcc382878d00660d2c127806b02ca394407881a303ee394a05ccda1049e36c2047c0290b3e010c02586251e4213a48b28157006202e40d3819d011e068472f8def18aa39bc742852119421e3407c827d090a07dc6db40f989c60d2c0ab8e1b044a36da05cc02909d245940ab859f008618940258537017204a407c816d02de061c1578e891b762db47428c5b02fe39d20c3cb29187e385c70d8e1d1b5205fe1cb829682df14c4732416d8052167c02184e922ca189405c804b025205b207cc4e90cbe459479080f902db10f42e1816d05fe3faa07cc157006203e2094c65f02ae00c479082a5057603e607c81291cc239942bb8e148173012c01484e922ca055c018859f0086189479080b9054a0aec07c81291896396c6f48db31c2a0d3c0368213008e38f2094c15700622a0411b800d01e203cc5678c3f1b5238740d181f681f3055c01887010e0a1c643cb811f01e62b3c05588e51c2902e601484e90b3e45bc52b84e90b3e45bc31281b7008645940b6843c80eb13a429181b90d0e3ba427d404b807e00a4660809f01f218946748cef19be012c0ab84e920824594600909d19d60a9466e85ad1995012e6008cdf19d2338c6608cef16f632843c68ca7030e339403a8521075a0f7c1d784711e9600d427182130b3e012c8769183041a3d646708ceb09ee02e421d90d68097300466f8ce919c633046778b7b19421e34653818719ca01d429083af08e21e4c4068797150a197c840812902da332c025879a82db0aec8b4910d03a104a66728ca10f2620343cb871d0f1a3d2c08a84e30892337437982b71996174c25a86a722d212e43e3845121ae338207bc6cb01ed03e604f84e519d2187c6718b7b007e300466f8ceb09d61e3465381870846339204fc59f00870a1c01bc28502dd00a6014803701de337a01bc0291802027c0148ced09c20d2c660851b042600bc1cb80371a8a45d44878fdd09f2011c19b816d03ae07845e68ccb046616a4169873b20ee1bc407c83fd00c900de04f8397005e00a467684e1069633041098b3b0252010c48785f3002e3f740238037199603cc0eb8bcd04661b4c3c6817e83af0e5c01784e10e8a3cdc3ca817f8fee0d8c2a1873482db0e5c2708b530dda16d43a24037806e3e4c792861d059e0932021c029013e)))) (q (q (q (ReplayFast.packedGroup 6 0xefc80c855722ca1a4204dc0e9050e0e7c1008273007e18d41fa80090046026c12681251a4e188c2cc4125879a0f5413c824f0a86094c092811b1415093e363824f0f661f74253424f92fe3db44b4424d87ea01044778d770132094c4be409b850e0e7c0048201004603a4139803f0c6a0fd4020809b0c463c2c69383d5017a3074163809910c612da04dc287073e0024100802301d209cc31a83f50082034c6438f0f1e0e166426f866b07aa00ac04d809884031984350824d01d210cc1438399073e00240208201077635dc01f85bf04aa35f2100c36d00b20802126c0e90d4210cc0e7424b8722260c124c21d12f905260a48984846f03a409b42358af22c82119c12f01b108ae2198634845309e450c42218b421b4210ec53f130d085613c89f8841b26141c0897a8403010418c88ee83ef0f4c54d40c580823e2406282de83d732bc6dc83d31b6504de09b856c83c317c44b0869083bf046421b41dd85ca249a0ddc5cb117d04ae0dd80530255074629f849714910736364856b0b26203c77941bf92d215ac51b897c837303a45c641b38ad206ca0dbc0b7025906ce362859282eb05d461941ab83761a420d4c4990995068e2fe82e90c4d05460a88848833b125c79741958d86125c1ac41918462065c5d68181063a1a54394417fa00a402c199415589f2064a042c32706a101fe03f808507e101be0aa806f19f90556037899a82330744422910d153d020e24d8118800b167c00240718ad21b2484240599eaa393a004c05904f2157402086bd202a00242bf862b098e17c4074817f03210166263804104f2157407483f5006e0164001820b005225f45bd8fa302aa073202cc2790aba00241ce845f01d235fc2638041202a0644041868502aa077c0f481eb02fe01647548517021612f4322405984f215740048041202a35fc1fa80e9032201c4041815503d2016401b843d05f60b720bfc04102fe2f9a041c2790aba002402090151afe0fd4074819100e200dc22f8059098e184c04182e103d2054c3128feb139e107c01e843c832309e401b83f50aba131c014897d121a2dec7d185eb02aa1094224417f808209e413980e9005202f45aa8357032104ee020827911ee24fc08b89be826f18945bd40c584f204ec09b8613065a03144c18a170082000c13c817d8d8e24fc0a1c9e9032e2812092c2791349031609b813b024a050c7da8041018a09cc10e40c58c26185c13c86b30189050e09d8fb50082000c80a853723d1031606283b307150316274861f018904ee2f8813784f201045aa827303222f9c001901506ae02f2094c0411f11049630c8041000609cc080c04104f2040460e40e187da1c343f191ba81970cac43140c1893a1c3a053c46b02f101f62348f7c8043008430440758c0a08a2032c12f01810146092805080c310048ae840480a3303c2f18c8e80472b5401f400580ee0064011807d034600140288061058e0b2415d82a50b0e196c03284210c5101960328cbf192e0c3465a406589f2019431184950b4e192a032c0ab1a3e0b444368b5280c3014414382a5042e01dc2c3838f0d0201846098bfb1806136439a87f702fa01940658c1480cb3e442138bff0e4e302a030c38f0432085c03a806509b2018409486ed01c2059c1748103014e0be2070c4d90e7a00b408182f90c4619b40704129997e32c464b86230cda059c070c2c520ba242a030c38f042e3e4407080611962325c0b381cf1e9e0eea070ccad1932059c016873c80cb32a465e8167005a011c032873d0de2136c79b8d3303e63e446fe4075859642745ed84d900ea032c658840f1999032e31180a78cda286a03accbf0156018616886ec80a301dc2cc4005834601f40118275003200140288287073e3c32028c21700a245d42f9807704f210b40a185ed02f21964431830f1d65014603b805100560a9403a80610576029c0658287073e363a065c2bb050e032c155808e8197059c01584df054a023c7a785950a8e2342053cddf0156096c081406180ee029c0308ec0814f0a942c384df014e0be40658463067a15e475385191d7219ac2a484a30441032e17c80d11d71029e12a80a7029e24340d58d94814f01dc0a140758432459403a8eb90c9209544c3407587aa023a028c219042e32446178051192601d48b2909d18d2310c646866d04aa06ac16889771df6243203ac2a5184601d415d8c430b520b440798289190e1dac210871b01c2323203acc2318d2073c0a740518be645d46348c23004a053a002c019004601f40d1800500a245d410b85f300ee09e4143839f011e0094610807300ea24342a3889680a301441428c8a80c30184081405180a213e403b82790b0e188c26d850b0fee002c340808f0252065409c82bb039d0146618808f07aa30b2002c1a300fa008c00c800500a2029c1648287073e3772053c21900ee029c06581371a7a040a09bc2cb085e3772065c11502ce0b340a1842d02f20eec6e140a780ee427416181031bc2372c030c143029d014600281a300fa008c00c807704f2188c028811502ce0c3403082bb0d02029c0a182c4814f3704210814302f22232030c2a5061a059c26d862300c2029c33581a7027636b2053cdd708423762030c1670056165425a8dab10461c6c11040518346188c00280230032014416387a5050d01462e2807d0046) (ReplayFast.packedGroup 6 0x3ac16780f70132020402080d3017a039c1fa80f9140e21cc43889ff04e6268413580c5202d03e62a180f881cf27d41ab80e6824b08145d487df0e5603dc04c8081008204e405ec0d9017a06d431940eb81ee0814020827901d623a409b812517521f8c40880130136034c2a1835718b2398c2c78a9901d207aa09bca171626275a092c387140d03ae07b80990026061c0758081008209e406c82e503ba2c3c4ea8323178d03ae04c85e50d964674009804101d203ac014840d0b7503de04c8013013609e44c186c9024a25c41728b13027e261457690c1121a045410585e501d2061c01f8a39031203da092c09917c60b3c13c8983040a020402080d317ce26141c0897b07ea09cc102897f16061f743d9875b0702217c43089690c1a09ac062c3a90a21026604c80c5008209e47ba8391140a47a413989a081f309cc09240c592fa02660408099138602640628273010201041b88279137e266424b856b0ccd0316040804101320dc413c898312da144c2b5827312cd026604c8137018a010413c8a1911f62a7413c8a190ad60802062c143026e0c942a380130102026c0208279092e0814062900d01f229ac31d869b0c821f7c333881916aa2c3c50889e90cf2183c52e920f217a0ad46cb91b9084a130a0a1c137008209e447b814302bb15ac13988dc8287125c2a386e6826f010413c8983028604dc2e2898711a23d7410286730d36144a0a1c279043a260a09bc081008202645f38635026e25ec1248169130d04de04080990082119c5f3412981d215b2080c23f0a55031613c83910026020419d855501d233ec04b8185127d01360178364802703a400480810136010427490672082189400b8013067e1a1c33f9009087a05fc02680c5178a03da062c0e9098e0024040809b008204a42378451049d0136886812308dd004e04084e92082131c004809b008201348868013087e10f4237811910f1004e026910d0102419c00984e92082131c004809b008209e4151901502020284062846f03bd04062918b151dd213ec0ef8878809b0204833801301d60394020810123ba0a8c80a804d018b03a413984c7001214dc04080a1018a00a41444101810213a4820809b151602042749041004203a40048081013601344db80a1018a04da05dc09b01d206e47ca80288133026c11b4081813209e405d89f901760202073c273133d02ee05d815d0322039c0209015020204e61398381134e0d5c503410184f206440ae8a170d8e039c49f8143098e04e4502819713d20cb409040bb82ba06440738279017606fc0be8a16817709cc0c880e701760b3c08040bb810206fc0ae8143045e039c0209015054a0a345d487dd0eb615ac0e6878904d2099c05d81f305de1d0a040c143037e3e54117809901ce010480a8139229e09cc5d482450fba278c040877f20263fac4fb41bf82720cb40a184c7024105760c88143045e026413c8983130a25ec2848273039a25a20a1c0e70082405413c827302ba14dc140815d01d200a40c8853704e602640738041202a04e413c81bf028647a45ca899e837f03a401481910272039c0208279037e050e49f8a7f142e3e0c3638142837f057429b80e7008240542c788150fca2ea20aec13902ba06fc04c80e70082405413c821513062fdc1064215837e09cc07480e7020200a20dfc1391e3209cc04c80e704f208544c1890d12f606fc2848984842b03a404c847b04e6039c02090150136086410b910d060a11bc1f48b27042a267c1ab89f483c7150c7b5409984e603a404d800907ea039c0208191045204040f1822f067a06e404c4229801204e42f881211f6a173a0c8c15d027306440738139030b09e48a88041202a1d542568faf0fbe1a6c2b58819040208a433b8184845309cc48b420184e626a209cc27922a2039c4c1822902722bfc3ef893f0ea609745024139808209e447b40e7808204e4001804d01ce010409c80030321062e230916881cf03a407380410272000c0c5820504e609e410089a923d22862100c0410272000c10580e904a2062c102827304f229ac1008a11031e3b72100c2050eee1a6c2b580fd1341062e118818b008204e400180e90492082c100832b21490806020827904e6080447b4231808203a4124820b04a209cc12582451c1e237411888ea84a30cac7cb424b808204e400188fb092e23ba124c04111a104e609c80e904e6078e13c80291306026c020896911a2078c00483f512fa2e341d1820517521ee44bf41e3805209e44c1804111a225a410291e9041a05741244139898e066c04d80d301d209cc19e8b8d0272398c7438ced168a39cc01984dd10ba0d8a09cc273032203a410583310272078a0bacc59189605d4600419184f2092a0aec25100823aa412d90150d96179c23b8613065a09cc13e8537051209e414b89a502ba28140c889e8852f47a4146c6c91342245c0cb899c851309e4140c98323d225a213ec5e70bb5096e36585e706621a34128c6ab175d093e098802912f509362a089da8403237447d883911d504968f48bc31345026e100828707320e7c00480d301d2026c0928f0d19123c447758d250056136c1df412581360a1c1cf82010c6a281c04d80e9050e0e7c100863507320024069812507aa3c2c6428f071dce137c01583be824b13bc13c80d31a4e34342cc8c0d09be)) (q (ReplayFast.packedGroup 6 0xe00480028173167c05c406982be02fa018c03100d1067e14891f0832f017c2a94195a1be14b203cc25500f104be0978574832704ec1c0417182e2070408c419197ce1cfc5d0418b99be33846758c01195e137420d41899efa04bc7654185a0ba03620bfd0fd19cd05f61d1817b89320f6a0b7c1af03b2132a072c0f7013e0b94072416b96061f8441587710d8e0ba409f8a4702f60ef4860408181020e82033c24702ad000e0018066801b000c006416980060782030c00300c102fe00180be82c7000c32c415d800618420adc0030ba1052e0018ac08287000c0e1413b8006253a09cc003110d04de00188988267000c2a84129800641f2093c003217d049600190b2823b000c13d41198006083a085c00311150426001884c81f3000c42540f78006227a076c003114503ae00188a881d3000c44740e7800622b2072c003114103460018890813f000c444409d800622aa03bc003115d01660018400809f000c4534013800622c2005c555000f002c62e8007013e31aa003c0071806319c1ea800b18ba02742178c648017001c601801300160be40688c668017004c6248007180600dc8ba8c6d0c46002c63588270f261e444068e3118ce20d43f8400b989245d463684e9213a31040278c6300b2002c3c6404f81ca00da009cc49000e300c01b804f186a094c63584e90c4a31840098c6300ee0be484e9175188231b4072cc2b0c46052a03bc007180600dc40480f50f1a1e2c6334013800e300c0278c3504a631ac3128c61078e312401b84dd00b21e346538afd08e2002c17c801318420d7462082c30231004e17c859f06b6001c01b8c6d0c4612841e18c410cbe45a40e78c672202004c076400b89d200dc215909d18da31040058c2a80b3001c601862518c20f1c019803709ba3d1a027cc49000e300c1ad8c2b0032016463583d318ca013c054834500ed02a61ce80a58006100a03bc00718060f7c1f480e4809f00dc27c8007180600cc26e835b18be2fa41b181930f1a188c79b8c6d009e029462082cf094901661ad801923e5001e0748003000e02a403b8287050a3f4c02c40a988ae31841e48c6680ef317401b84d91892000c00382f901ce01dc054819b01d631b43118a330c720f0a075c003000e0be401c917d1f220a940938c4081cf000c00382f901ce03a60998c6a81cf31249068c6d0c6a089c62e861d18ce19ac1e783c281cb2c04630404f85a2013c0f940d786963d4c34c405980b223ba069cc6506b640040af83d309b216340238dc2817b116c58140ad812a0652033d055065e02b43484043851e407201bce5301a600dc74a80bd09c2010c17c800300ce01dc63481671b8e011c202838f0b19034e05e80371d2a0f3c75c40bd9d7e0026004859f0147000c20240679d7200dc74a804305f233e427881cf07a224da01bc03700ce09dc75f4067806e31a402182f9085a108476080a31d5900de1438067006e3afa033cc69008605e417c816711de019c67c83d51d71019e02182f918d2059c03388ee8087010c2178eb28087010c75f80bd0af23a9c6e38003000e33e474a80191d66034c1ce83ff07be0d1a069ce9500da0d3c6348047042200ac74f8be90d321e347a58ca70da61b84846840901c902f663480431d7e371c0238003000e33e40158b810746039c06a80d701d23a5400c834b09c20f4c75980d30d3216343c681631e9602f474f841b045a15c408d880b04a6071205ec39d0179034e074800301a503a61428eb281cf010c75f8003000e33e40738e95050a10cc31a8c7b1d720f5445a40e798d2010c75f8dc7008e000c0038cf906b60bc4069c019071e2fa405ec3e90805010e2cf80431d2a13a46348003000e33e401586251b8e42748ba8ea7008e389c76083c700da02f40698eb9084a111475640e5884a3ab2069c5c518f645fc13240bd89c6137c74a809f1d7d028e729802d01ea169c15a8167023a1c6c41188371d7100262cf800912c1019e09984570211003600680671e92028a05dc45f007d029e185898680374074160801a8137086416091f081330ecc80e4097857645ea01bc59f006d0206053846b045501063e98672802710fc0c5843c8007010404088ef00820204468827911ee000c45f815d1255000e04c80130136010400181288103025c04080bd123e25ac13c89bf136e24ac2b580ba818b27040b7911c817b020404b80990026026c020800301d215b44db40bb84e6266204bc013018a026404b85e501ca0104001820b017603ac102809b232a193c05e8ba90fc21c8421e8115035604f40b540c5812e02643658013010217944f940bb840a09e405d8a11018a0a6c49f81b109261cac3ef84a8818b004c04c809701ca082c13c80bb142203ac04d80bd0026179407280410006026c13c843d022a06ac09e8bd3091e281205ec5e514721b2c28b810b02b606ac23940bb8026025c0c38098812f03ac07b80990102010413c80bd16aa285c58187e10fbe1c843e6872b01762844062829b127e2ba404b8a04818b09e410589d9031e039420381f9216e056c50740bb84f202f450b86c7008202045aa80eb01ee026c05d8a0f07f207bc3e385c5022a067a05dc279142e1b1c06280e5041601040408b550026056c53980bb140903160408279053624fc09d8730817b04941028ba90fbe1cac3ee87b30eb6) (ReplayFast.packedGroup 6 0x361e283670f2e1c743c68ca70a32055c15b800d211a0eb423883df22d24404052404f8b0a055c01c919122fa3e4400382a5187e03cc32b811f1866066c2af40339896315c6148c01006608bc29b816109f208442708a5f104e1e343c78f4b1e6e329c798804f189a04c4370822d0a1a43545b985fb0ad2162c822811b0ebe01b428c908d0d3e190c06b404f9896300441380190f1a329c600803f01520f7c1f48b01189d00ce0278c4b180230cc129851b0066315c03584e10a6e058441381d31a9205d40fb878d0f22162c0d281a1034e3cf471882390bf202d43208708809f00cc62d917502ad00ce6148c01186601ac28d8253189600cc270834b0a6e058402782390476098417a806100f2328409a800702ea1e3432f819b044a0ce415d8c3e80c330cc6258c010e5a01ac129803309c214dc0b0882702ea1e440c0816d09ea07da027c4e11b4a1d3a018c08f00b2013c018846901c1013e070803100ea281c040803101c201d450381511402013c50286c9040e12bc3f087cd06de15bc03089d080eb013c0708a050d92081c25787e30e1a00c40af838f10e221cc03a836f06f228042fd81bf0e26076c09e8145028e037c7ef802b126e022c57b4075816e26842c180e1006202340648074811b26844378ff71fa501d605b89a101761a4a030d19b00632814364804f040e12bc3f480310172281a018c031009e23bc0308a010f8e101c50286c9040e12bc3f087cd17560dbc05b89a1178603144ff406181ee281c030803192fa23bc027820700620e4406c80750179018607b8a0701c2117c22088ef016e2814027838f040e00245e189ff00c20de44e88eeb17821dca03ac04f11de016c02b8a050d9202dc103887301b2048404680d5020a1b2c05085e50d62024c09184af13ca017c4e887e10fd209fc09f87330ee20b5416b90c101e201d2082c04f0242023406c88ef00b6015c50286c9040e21c44398a07160605343f085050a0e20ac0828a010f8e25440f78f51021a14ec5e1410581c2117c082412181b2013c477805b00ae281436480e1040e03dc50380e3036e05340ed80b12182041422f810d91de03845038b030fc21f341c7887110e6449c50087bb09161f1a082c0d9007d03de50286c9009e081c25780b90fd100c64be805907be013c07089370106282404888ef140a1b2410380090272038c3f087df0fd207640ed87210e5602e450381fd006203dc0f385f102420c540d6811503ea101c20b895281ef013c49b80831412002433a8315108e05ac2f889d1003e2ec2070c0a3011f023c00c40b980b2028c1c788ef01ee28040a0861d009e081c5028ba90fc21f34438887301720dbc226869d0bfe180c779877709b225f429d90fe817302dc4d08583019e0f7c34980e113da09c47ca807f0a66175410d80b881c30e3c07b8a01009e081c5028ba90fc21f343ba80b713a215bc0e580e105b103de5bf80a308ca00fc070ca2310d502ee70291f8816f097c08e4093866224dc048897c80e31794236405f80e2247c07b89b7012600c402f89bf016e1b240d4407181ee043447082030062017c4df86c900e22f0c0db83cd136d00c601881b5136e03dc4b5809500be26fc2a1813b0cbe3b1c24b819d0fbe3f043a98315020a167412c40318062017c05140b989aa0a648f84031938200c44dc80bb11c20ba47c4838f16061f843ee87cd0eb644344dd87c71756101c1b78383017203162c180cf0d26079413840b980be26fc05c80f68177043448f80bb00be26fc07b91990fbe1ebc02f89bf01ee25ac06280910d2626dc1d180e102f502ee02f811c8173467c4cc4031937202e41c789c100be26fc43380f702fa23841018b03017a05343f087e300ae141c28287cd102200c44b580bb0ee626b40fd89bb0f8e2b1c5d585a70f3a0dd42b28a4281772704470838f03962eac05d89ba80632c0c3f1870d0fba1d6c3f087cd01ee080c05e80570fd2017c4df86c510ce21a405a856b06a6204c0c98733027e00c48604193871e26e44d68383175607ec4dd417d81ee043448f81ff0172270402f89bf02fa053648e8ba90d3a05320bec0f7021a247c0ff805f137e2ea43ef87af032615ac2c4899912d60314048869302fa26da0c9c0f7021a247c0ff805f137e1ddc4db80e180be24a44df40b9938226d402f8193137d017e0dc80b913720fcc02f40b981ee02e40e189c2817306c407081b911c2270458187dd0eb607144e180b904ea26bc4cc913912d5071607b81c3816e26dc07b81b911c2080c056896a80bf017c4da41b9821a038648f89b7037203dc0498499099602d4070419d833a26dc4de89bf138625ac0e1899901ee025429f91f9045e081c81287df0ea609620e1c0f70c7e11f20cec0f7137a26fc4db89b9074a1ecc3ee8a2a821b409c08684691369043609d80f7071e06e425787e30e1a019404490390146038613a899880bf06e407b88e120a21f8c38689b7072606e407b88e100be038482887e10e42076c84780d9138606744b540c5833603dc4b580c51086270a062c36f123e04ec00480f712d6024408689b906f226ec0df80c4821b043452041bf8bf61c4c0ed80e283731b1c36189c1036b06c44e140e181ee247c80a80e1136d06c62f280090bb505be04886c902dd06ae271904a8293161c0a4419d8d86067205fc0090d21))) (q (q (ReplayFast.packedGroup 6 0x2cca017c0811e9e01bc01780811446033a017c06f010200dc7a78a23005e014403ec01b05f101be10c82bb0132459416480811fa635fc028c459024a032442189da80370a3c04d80c7003500be00380fb01020e3c12f8009057e059c0238dc9014632c200ec26f01f6002400e84ef231a3e347a68029003a13bc7c6918d18e209bc2be819f0b0602047a78050803b09bc2c186ad0d4a1acc07d8081001200743188a390216043c037807d06220c3c0178df7006e001c42b8fca80fb07a4171807d00a1043e13785830d5a1acc7b3865d17223eb452e8051a02a058c028410b84de03ec014401d84de15f42c080fb01020e3c004917509da06547c685b9003a175c26785df1d963eb47c48028803b16dc8ba800901fe3e041878da7003a2cea07fc2c9067500760048df7006e001c17c885709ba00740b38dc51962069c67940fb8102005422b80e193120162044c7c7158e101c517403b811a00e604f887511e1005601f8585010200e48c68015144605e400480fb1569005601c918d09de31dc7c68015007500e601c80e11f2213b48be920d0112012c03a8c770895022604083a106de16140bc80890192049407f8133202a47e47cf81ec81ff002407dc00101ba35f2070c585087d037606480d9049902661478099018e47c2030c03900f6018206dc06b017d033e1878863076d03060eb8bcc81670ad4153405387d60ad417c40358176114c183829307ee2a4c13681f9004e014c6854021804200d2055c0bb04be13e440f407385760b240554051824a07b406483b913b50136234808c806b0b3402f402f82162c943118930800323bc000808c8023030440a883b1ffd000604f8001012a2342000c0bb00b223442a1800101020de434983a3013e46643ef87af07b20d6c248400191e6027c04080010f92418a000c09f11a2150c5ee8817002200241c78001092e123c01783a30006013401a890b23321f7c3f187af01b60f6201ac467006a34bc609841319790136004809f040e06fc485846707d2344c01ac1c9209d00be06785830012027c103869301c20dbc1bd81bf005e063c818900b0ca6242c2f484d2805f241c55c89048003150c40b82070d923f940f18f2f09962f543ef81db016202cc000869d0ace15943a987af01f60f741ed84dd01fe0e8c0cc844e8023027c0398ab5005e004429f853d0a86236c48688d510fe126478d88cf0fbe1ebc01a88d902260e8c1eb835b00b20fa4040838f07be002468780511a52088c02640358012061a008c02f013e2ad40398081071e00245ee8011121a126478d87df0f5e0f741ed835b074608d40b984dd009a1e3479b8bcd1979004604f80350932210c33a8323002100d604080590012231c01a90a70c9e461446580dd1a120e7c69240dd813e0164004835b021e0fa4689852f01b7081c364870d1022037406d858f0002141c7ed4035813e2f7445d8851071e0f7c10386c91fca078c7978bd509961f843ef869d0ace15940ed80b1016600043e687af07ba0f6c26e83a301fe1a4c1b78379089e2312017c09f00e602041c782070d92123c51587dd0fbe1f8c3e887af0e1a204401a890d10a2150c0f18f2f0b2203741ee84dd005e1a6c2b3856503b202c40599056806b027c51587df0f5e1cac039848f148a02041c786c9030606bc4aa8315022214fc2a1885511b6214c46780a111b2044c1d1803507ad044e2a1809f00e6020402c82070d260dbc1bc81bf11a500d629c853d030628ac3ee87d10fc220ac24786c9078a00d41b2848308fe1e343218fd70e761f5c15b850502ed044604f8073091e2ad40048d2a81e71dcc2fe83411fca1f7c40c87e110561dc439087dd0d920ba45238b191776068c5cb85a901e6016c2838bcd0e8a1d0c38d880d0ed2047c2e9828b02ca2eca008c6c9040e3f945ea8a49012a3cbc3f087dd0fbe1fa4821869d0d3615a42b3856509961dfc3e887530f5e07640ed80b1016600041ed83dd069e0e5c26e80fb01fe12041d8882d0f5a3cec08687370506090c00885b081ff3d8c38883b081f7084c12c401189ba0e5c1a78111021a096410982f7002203ec1d887a9194e20343c681ab143e03fa07dc48101f6206c0d541118f5a20941d881ab090104363a8823d04b1011e5e6804710b5042e55a8da6820b019c6c740f781ce0a3c064400388ae02ec0048c7d0176000c074c1bd04e1000e0018f94817316142118112814702e404888cd0a82028a05cc0e90a8202e2078c25f01750016002816881df00144c140e7800a2d52031c00500c50386002815c81bf00140ad40d7800a0e4206ac0051d6d03260028a7e818b001452a40bb800a047205cc005021502de0028a0a816b001407340a9800a24fa052c005142d028e00288c88127001443d408f800a21f2046c00511ed022e0028a0e80b3001402c4081800a028a03cc005143101d679582dc80db004c4c38091128501ae21881ce80c304bc704404f84660612005c33b001500ce81582fd057a08cc19a401999da337c006908119c6213c3cb86fb171a0e740178ceb195e0554023817f0cd245d468b400d801a03bc625400d801a002462c400d86b630a462b84f90032084462584e1069600cc2c2803923da115c62783c50a320d9c3c687971e7a1cec38e85a3009e316c2d485a7187e3144088800d000e0aec570910d053d) (ReplayFast.packedGroup 6 0xcec813833501760884007809704de09b411f857302560a9401f8be7024e015c04a8015008d003e15283350676063405d91f9001e01748b281c1098a01cc88684d714ae1ab4074400fa3f2463401f8f8903aa3e4c21f400180be288c02f80bb00020aec10c8099042e003c01d845f028500ee00780bb00c200468fc8058801f017c05d8001073e0aec10c8099000a097c163803b17ee04dc0ab897111a226141ce80110656003a008c0ef130e0c54486801101de062c0d380f28003017c16482c7087e017c1638179059218d405d82bb0432026402880bb000200f4020832b0732003a028c0fb17ee00fa020c069007d009e77b8f7f14ad0076002808080330204048801d003200140cd803d22ea18d4013817f1469009e04080050122007401e811502de009a01ecd7702f20002013c019010601e200ec19b1569006605d80410102001404880150c6a05fc0528019010200140228091008202ec00a8047058e46341d0836f02fe18d40ff8f9f141900660408005008a024402083150176005402382c7231a0e840cd801d06660fdc8b2803d02fe18d400491f906fa413c3b68027003201d40838063091a0ddc33a4047800a05fc31a81791aee23e2022c0bf00830204002917502f2024405d80151aee000201dcf4f00bd00e6002803e806b02041c78541040e125c0e885131d8e02540568fc1008215942b387df01620c7c26d850f0ea604344004031810211a4017c1150102001422f846701de2f9c0a488d1218205044c0402d826e23444bd8197130d00a6077814b17ce0832008c6c10a7e1274008401388ce004a010cf4311a1004e002839f073a0084486814b11a2004c002898501de052422f89732182045404489808027004c02f811702ae3e1c8a6908680432fdc5f38013817628b4007c50100b1001e0048037000e01bc67d4005805e02ec02280050016003401c80fb08d20e3c08c800f00260144016400f8176002c00e80fb0c3a003c03683150ff20c3c0108217043200d2007cceb195e33bc26d80aa800b119c01c8045005e11a405d800f062a01b4002832d0062004c01d4005808a01b423480050176007407d8029045e095c3ab87e5000a004c8cc808c805302ec13880af0052038c073400f823202ec00e8009008e008400f805b001e017c1918013117d003e3288217043228b414a829308a63e9c12080c3001e140c26a405b800a02ec06a80650d92095401881b7062d00e6022846900ce17942e2845f0be2016c03680130071016e02f83230c66016a033c04508d203fc0338046808b02ec07d804480e7003c1c6402f817603ec022917508d200bc02380bf00cf0eec2338012805f453401e80bb0cba0b1c0438333005e468a032c49f017600c418b8bc301a9011e03680bb01f600ac66e402d801200346778ceb195e00b426f8cec805b02ec12f80ab008e00b4033405b893e2504563893a80af017c059918d02060aa46aa8d351aa2215c60b4005800a027a022c04500ca004c000404588ce0202018c08123f23e544c44013800a004c0228057017602041c7825f001200c455a80950a8632f41ce81cb1a25015e05d808100ae000c0704057800a004c8cc87df0ea61b240af814b0176015c09680af0062035c375856304e208bc12c4057800a02540184045800a004c8cc87e30e1a0112026d0df0a05004e002815f017602040528013018a039c07b910d124a022c3f087e3028217ec3e6870d089a0dbc02280b723f2160c4a2807f203901165cc80308027020422f80a50d8e024c047800502be052c04581410062025449280bd21821f1c1d581b7025a1f8402d805701ea02c43e686d7008a2eaa002c0b5000a057c0a5808101a2119c0268125024e03640658013025203b432080fd00610136040846700ee013404e80f902120e3c1d4404d88be0202002c15f029602041c7810901f2119c22f8077013a05042fd87130f8e0ea41b782e905d61b243cf87e310221f7c39580bb0102119c09280cd002601dc0cd805f145a140407680eb063a06cc03689550c461f14039800480730204026807d013611a401c409b817619c48fc407d8eae1f948cc8469013d01b6036808108d20142036c07d00da0204233845f012202041c780b500ee027408480f9075101f60688095126d01b60af80bb003a002c015807d00be0ccc03682e50ca202444938cff0c6501f605d800b043206c415d809902c501b609380e50bba048a028c09f012222fa017c26d007a0b1c0b8830309e500ae07d8081071e097c0048037000e00bc015806d1b9201bc0238051231901b600380fb006e00bc0158081071e097c26c806d00fa2b0c0558047139645d4512407d80da03ec01b8007005e094c00580a1010236f46d1826d00fa057c0b380510232058c17c91d31f0d01f61e984d9000e0e3c2c68e8f073a370a036c03709b203ec003802f005602041c7825f231a0144023806d107a0e646df406d806e188c6e1842d1b95014607d8037000e00bc00580a102be059c03e8162805f020412f800919f632c45e681d719e20e7c67a400b81f6097c004802f231a002c19d87f9006e014467d8cb1018233c2028c051005e0cec3fc80370016463412f806f0a8201b2037c00908210146017833b0ff200dc00580fb00f202d4028809101510146040838f04be002467d8cb10a8a)) (q (ReplayFast.packedGroup 5 0x1c0348004800f00142348080800b03c4002800d0012463c00580810002004c036803f0082019c0078541064a001a009c00500b200fa005c005001a002431a8ef712c645d40408001002600fc8ba8963039e002a009c03f1dee0014010898717363fbc00a400f9c06036402281ba801b0014006800f0012000400b89630032036c0094019803a00bc4c381cf0029005e004801d00b202fc0534015921a0214468400f801a001400e8028801b119c00e8005005e0034010860f05c60b7c0078b3103e2054c21185b9007618b42f490bd01be018c184400d801a04dc243897a801f2f148c7860f02460b7c037802d012e25ec0248052800b00140408039000a00fc00480810002005c0138005001e00c48ba84230066018c1ce805d003200540358b9300f6015405c4015921a04cc224400f810200140048001017e00240534005809a00240408001004e005c01e806d000a00c400d804f002a003c025806100e9006e036802500150016026803d00da00240408001000a008c027802b001e014400d8fb1020a2b540a7817e80470134078803d0012001400580430192037409289db004600d460e4043807a002c03680090102000400d81ce807b009c026814b010203bc09b8bf7007a011c1b78ba90fba1ecc520897f128a24bc02d8042800b0134040800517ee0e74023404d80be0202023c017008e015c013803d00c63f84021805b009a0182037c2630175002e00580ba80db03ec05d405f9446017a00dc0bb0036017a015c02b017500be152802e80530a9401440699e3e017a021c04300bd019e15280e680cb0a9418940639f1a02ea030c44b0175017655380ba80b7031c05d4059854a2f9a02bcf7701750096012805e80a3218c02f4047851e017a020c2a5024d00f663b805e80770a948c340338bc2017a018c2c300bd009e10c805e803309b405d4017842e017a00ac5df00bd004667a8e9101a63ad2001ccdd006e39540698e48800300040088005002a00c48c68003002e03640094017817601c445c8191174208247dc900f215a40da001c00508d2004c0018b36802b004400083311e9e004a008c0011dee004401f801517ce036409380190c65005602f8179204e4594264801500663ee457881c70032257200acf8502f202ec0c4827102b22b92008c0011dee02ec1988219058e0aec04c8179007e2fdc007c12500321162000c00f08ce003c00280bb00020a9419a822108d2052c5f38011020217d44c28b2d130d003e00082a5067602ec8c683a1001e18d42f9917d002e005404b8879007e0a948138b0510ca21aa00ac6370c6a009c1318f24801f0004152918d0742) (ReplayFast.packedGroup 1 0x480070016001404080011efa409c0bc918f22ea161410f800d003e403c26b8fa100ca000c0158af0801b1614005918f000a32cc00880368017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28119 : (runProg 6 (evenMask 217) (s28119,get4 s28119 0) p28119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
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
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h44 h48 h82 h84 h86 h88 h96 h102 h104 h106 h110
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s28119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R (R (R Z5719 u32 32) u96 96) u102 102),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z6719 u68 68) u92 92),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u63 Z3031 63),Z7445,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4552 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1241,(R Z6040 u83 83),Z1241,Z1241⟩,⟨(R Z2318 u47 47),(R Z6861 u68 68),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3214,(R (R (R Z7682 u92 92) u110 110) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z434 65),(R Z5026 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1480,(R Z6286 u83 83),Z1480,Z1480⟩,⟨(R u113 Z2634 113),Z6993,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3376,(R Z7836 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5367 u32 32) u86 86) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1800,(R Z6521 u116 116),Z1800,Z1800⟩,⟨(R u127 Z2850 127),Z7136,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R Z5760 u102 102),Z935,Z935⟩,⟨(R u106 Z2164 106),(R (R Z6744 u68 68) u110 110),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3082,(R Z7577 u92 92),Z3082,Z3082⟩⟩,⟨⟨Z284,(R (R Z4827 u32 32) u96 96),Z284,Z284⟩,⟨(R Z1286 u81 81),(R Z6088 u110 110),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6892,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z7703,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z485 u42 42),Z5105,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1510,(R Z6340 u116 116),Z1510,Z1510⟩,⟨(R u49 Z2719 49),(R (R Z7027 u44 44) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3434⟩,⟨⟨Z682,(R (R (R Z5455 u32 32) u96 96) u102 102),Z682,Z682⟩,⟨(R (R Z1868 u68 68) u116 116),Z6564,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7295 u83 83) u92 92),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3651⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨Z1064,(R Z5890 u83 83),Z1064,Z1064⟩,⟨Z2189,(R Z6807 u68 68),Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R Z7626 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4912 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u82 Z1322 82),Z6126,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u49 Z2522 49),(R Z6934 u92 92),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3266 63),(R Z7731 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5146 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6440 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2768,(R Z7066 u83 83),Z2768,Z2768⟩,Z3501⟩,⟨⟨Z709,(R (R Z5540 u32 32) u96 96),Z709,Z709⟩,⟨Z1923,Z6628,Z1923,Z1923⟩,⟨(R u113 Z2956 113),(R Z7347 u83 83),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3701⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4271 u32 32) u86 86) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1141,(R (R Z5982 u68 68) u92 92),Z1141,Z1141⟩,⟨(R u106 Z2271 106),(R Z6831 u68 68),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3182,(R (R Z7649 u92 92) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4968 u32 32) u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1390 u92 92),Z6168,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2547 49),(R Z6973 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,(R Z7766 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z567,Z5186,Z567,Z567⟩,⟨(R Z1734 u42 42),(R (R Z6478 u92 92) u110 110),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z7113 u44 44) u92 92),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3542⟩,⟨⟨(R u79 Z743 79),Z5652,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1989,(R Z6686 u44 44),Z1989,Z1989⟩,⟨(R u106 Z3001 106),(R Z7397 u83 83),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3817,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z785 79),(R (R (R Z5724 u32 32) u96 96) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2096,(R Z6723 u68 68),Z2096,Z2096⟩,⟨(R u127 Z3045 127),(R Z7458 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z247,(R (R Z4740 u32 32) u96 96),Z247,Z247⟩,⟨Z1259,(R Z6056 u92 92),Z1259,Z1259⟩,⟨(R Z2344 u110 110),(R (R Z6876 u44 44) u68 68),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3224 u110 110),(R (R Z7686 u92 92) u116 116),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u65 Z446 65),Z5055,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1491,(R Z6301 u92 92),Z1491,Z1491⟩,⟨Z2664,Z6999,Z2664,Z2664⟩,⟨Z3393,(R (R Z7844 u44 44) u110 110),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5373 u86 86) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1814,Z6528,Z1814,Z1814⟩,⟨Z2860,Z7150,Z2860,Z2860⟩,Z3613⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨(R Z940 u20 20),Z5788,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z2171 106),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3096 u44 44),Z7586,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4851 u32 32) u96 96),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1292,Z6094,Z1292,Z1292⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z6899,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3252 127),Z7710,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z491,(R Z5118 u102 102),Z491,Z491⟩,⟨Z1520,(R Z6401 u92 92),Z1520,Z1520⟩,⟨(R u113 Z2733 113),(R (R Z7031 u110 110) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3451⟩,⟨⟨Z690,(R (R Z5463 u32 32) u96 96),Z690,Z690⟩,⟨Z1885,Z6580,Z1885,Z1885⟩,⟨(R u49 Z2921 49),(R (R Z7320 u83 83) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5938 u110 110),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z6818 u68 68) u92 92),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u63 Z3140 63),(R Z7633 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4918,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u82 Z1332 82),Z6136,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u113 Z2527 113),Z6945,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7740,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z531 15),Z5156,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6448,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2774,Z7072,Z2774,Z2774⟩,Z3517⟩,⟨⟨(R Z719 u110 110),(R Z5558 u102 102),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1932,(R Z6662 u116 116),Z1932,Z1932⟩,⟨Z2978,(R Z7351 u83 83),Z2978,Z2978⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4379 u32 32) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1153 u24 24),(R Z6000 u68 68),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2283 106),(R (R Z6836 u68 68) u116 116),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3189,(R (R Z7656 u92 92) u110 110),Z3189,Z3189⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4980 u32 32) u96 96),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1404,(R Z6244 u83 83),Z1404,Z1404⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z6978 u92 92) u110 110),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3328,(R (R Z7788 u44 44) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z5316 u32 32) u86 86) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u106 Z1752 106),(R Z6486 u92 92),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 Z2814 63),(R Z7117 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3559⟩,⟨⟨(R u79 Z747 79),(R (R Z5660 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2004 104),(R Z6696 u110 110),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u106 Z3005 106),(R Z7424 u92 92),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5744 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2105 u42 42),(R (R Z6728 u68 68) u116 116),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3056 127),Z7488,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z261,(R (R Z4757 u32 32) u96 96),Z261,Z261⟩,⟨Z1265,Z6064,Z1265,Z1265⟩,⟨(R u48 Z2351 48),(R (R Z6881 u68 68) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3228 u110 110),(R Z7692 u44 44),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5083 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1497,Z6312,Z1497,Z1497⟩,⟨(R Z2672 u20 20),(R Z7006 u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3399,(R Z7848 u44 44),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5388 u86 86) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1821,Z6540,Z1821,Z1821⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7165 u44 44),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,(R Z5810 u102 102),Z1025,Z1025⟩,⟨(R u106 Z2178 106),(R (R Z6777 u68 68) u83 83),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7594 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4858 u32 32) u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1300,(R Z6106 u83 83),Z1300,Z1300⟩,⟨(R u49 Z2509 49),(R Z6921 u83 83),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R (R Z7723 u44 44) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z499,Z5136,Z499,Z499⟩,⟨Z1545,Z6410,Z1545,Z1545⟩,⟨(R u113 Z2744 113),(R Z7035 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3458⟩,⟨⟨Z694,Z5522,Z694,Z694⟩,⟨Z1897,Z6608,Z1897,Z1897⟩,⟨Z2935,(R (R Z7332 u83 83) u92 92),Z2935,Z2935⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4049,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1085,(R Z5958 u68 68),Z1085,Z1085⟩,⟨Z2217,(R (R Z6823 u68 68) u92 92),Z2217,Z2217⟩,⟨(R u127 Z3154 127),(R (R Z7639 u92 92) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z349,(R (R (R Z4941 u32 32) u86 86) u96 96),Z349,Z349⟩,⟨Z1343,(R Z6150 u44 44),Z1343,Z1343⟩,⟨(R u113 Z2534 113),Z6965,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7746,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u79 Z545 79),(R Z5163 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6458 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2779,Z7097,Z2779,Z2779⟩,Z3525⟩,⟨⟨(R Z723 u110 110),(R (R (R Z5599 u32 32) u96 96) u102 102),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1942,Z6670,Z1942,Z1942⟩,⟨(R Z2989 u42 42),(R (R Z7358 u83 83) u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z4517 u32 32) u96 96) u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1181 u83 83),(R (R Z6018 u68 68) u116 116),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2295,(R (R Z6843 u44 44) u68 68),Z2295,Z2295⟩,⟨Z3197,(R (R Z7664 u92 92) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z5004 u32 32) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1418 u20 20),(R Z6256 u83 83),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2594,Z6982,Z2594,Z2594⟩,⟨Z3351,(R Z7795 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z604,(R (R (R Z5341 u32 32) u86 86) u96 96),Z604,Z604⟩,⟨Z1770,Z6494,Z1770,Z1770⟩,⟨(R u63 Z2826 63),(R Z7125 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3575⟩,⟨⟨(R u79 Z751 79),Z5701,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2029,(R Z6706 u116 116),Z2029,Z2029⟩,⟨(R u106 Z3010 106),(R (R Z7431 u92 92) u116 116),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 (R u82 Z905 82) 84),(R (R Z5751 u32 32) u96 96),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R u106 Z2113 106),(R (R Z6736 u68 68) u92 92),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3063 127),(R (R Z7573 u44 44) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z269,(R (R (R Z4788 u32 32) u86 86) u96 96),Z269,Z269⟩,⟨Z1274,Z6080,Z1274,Z1274⟩,⟨(R u48 Z2363 48),Z6888,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3237 63),Z7696,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z5093 u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1506,(R Z6330 u44 44),Z1506,Z1506⟩,⟨(R u49 Z2706 49),(R Z7013 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3417,(R Z7852 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5420 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 Z1845 104),(R Z6556 u110 110),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u88 Z2889 88),(R Z7169 u110 110),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3642⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3875,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1046,Z5867,Z1046,Z1046⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6784 u68 68),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R (R Z3123 u92 92) u116 116),Z7611,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4905 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1310 u18 18),Z6120,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u49 Z2515 49),(R (R Z6928 u83 83) u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),(R (R Z7727 u110 110) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z5140 u32 32) u96 96),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1551 u86 86),(R Z6430 u44 44),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2756,(R Z7057 u83 83),Z2756,Z2756⟩,Z3465⟩,⟨⟨Z702,(R (R Z5534 u32 32) u96 96),Z702,Z702⟩,⟨(R Z1918 u102 102),(R Z6616 u110 110),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2947 113),(R (R Z7341 u83 83) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3684⟩⟩,⟨⟨⟨Z150,(R (R Z4148 u32 32) u96 96),Z150,Z150⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z5970 u68 68),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2235,(R (R Z6827 u68 68) u92 92),Z2235,Z2235⟩,⟨(R u127 Z3165 127),(R Z7643 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4950 u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1366,(R Z6160 u116 116),Z1366,Z1366⟩,⟨(R u49 Z2542 49),Z6969,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R Z7761 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z556 79),Z5178,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6472 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2801 u86 86),Z7106,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3534⟩,⟨⟨(R u15 Z732 15),(R (R Z5606 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1947 u40 40),(R (R Z6678 u44 44) u116 116),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u106 Z2994 106),(R (R (R Z7388 u44 44) u83 83) u110 110),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4536 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z6026 u68 68),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2304,(R (R Z6851 u44 44) u68 68),Z2304,Z2304⟩,⟨Z3203,(R (R (R Z7678 u44 44) u92 92) u110 110),Z3203,Z3203⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z5010 u32 32) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1470,(R (R Z6276 u44 44) u83 83),Z1470,Z1470⟩,⟨(R u49 Z2598 49),(R Z6989 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,(R (R Z7812 u110 110) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R (R (R Z5352 u32 32) u86 86) u96 96),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨Z1796,Z6512,Z1796,Z1796⟩,⟨(R u127 Z2840 127),Z7129,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3582⟩,⟨⟨(R u79 Z757 79),(R (R Z5714 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2075 104),(R Z6713 u68 68),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u63 Z3023 63),(R Z7439 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R (R (R Z5720 u32 32) u96 96) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z6720 u68 68),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u63 Z3035 63),(R Z7448 u44 44),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4617 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1254,Z6052,Z1254,Z1254⟩,⟨(R Z2319 u47 47),(R (R Z6871 u68 68) u116 116),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3216,(R (R Z7683 u92 92) u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u65 Z437 65),(R Z5028 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1481,(R Z6288 u83 83),Z1481,Z1481⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6996 u44 44),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3378,(R (R Z7837 u110 110) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5370 u32 32) u86 86) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1808,(R Z6522 u116 116),Z1808,Z1808⟩,⟨(R u127 Z2852 127),(R Z7142 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3848,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z936,Z5763,Z936,Z936⟩,⟨(R u106 Z2165 106),(R (R Z6745 u68 68) u116 116),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3086,(R Z7583 u44 44),Z3086,Z3086⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4838 u32 32) u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1287 u81 81),(R Z6090 u116 116),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6893,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7707 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z486,(R Z5106 u102 102),Z486,Z486⟩,⟨Z1517,Z6342,Z1517,Z1517⟩,⟨(R u113 Z2727 113),(R (R Z7028 u44 44) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3436⟩,⟨⟨Z686,(R (R Z5456 u32 32) u96 96),Z686,Z686⟩,⟨Z1871,Z6566,Z1871,Z1871⟩,⟨Z2912,(R Z7296 u83 83),Z2912,Z2912⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1065,Z5914,Z1065,Z1065⟩,⟨Z2203,(R (R Z6815 u68 68) u116 116),Z2203,Z2203⟩,⟨(R u63 Z3136 63),(R Z7629 u110 110),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4913,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u82 Z1323 82),Z6128,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u49 Z2524 49),Z6936,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7732,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5147 u32 32) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6442,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2769,(R Z7067 u83 83),Z2769,Z2769⟩,Z3503⟩,⟨⟨Z711,(R (R Z5541 u32 32) u96 96),Z711,Z711⟩,⟨Z1929,(R Z6654 u44 44),Z1929,Z1929⟩,⟨(R u113 Z2958 113),(R (R Z7348 u44 44) u83 83),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3703⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4272 u32 32) u86 86) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1142,(R Z5986 u68 68),Z1142,Z1142⟩,⟨(R u106 Z2272 106),(R Z6833 u68 68),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3183,(R Z7650 u92 92),Z3183,Z3183⟩⟩,⟨⟨(R u88 Z382 88),(R Z4970 u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z6234 u83 83),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u49 Z2549 49),(R Z6974 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z7767 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z573,Z5191,Z573,Z573⟩,⟨Z1735,(R (R Z6480 u92 92) u110 110),Z1735,Z1735⟩,⟨Z2806,(R (R Z7114 u92 92) u110 110),Z2806,Z2806⟩,Z3543⟩,⟨⟨(R u79 Z744 79),(R (R Z5653 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1990,(R Z6688 u44 44),Z1990,Z1990⟩,⟨Z3002,(R Z7411 u92 92),Z3002,Z3002⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3820,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),(R (R Z5729 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2099,(R Z6725 u68 68),Z2099,Z2099⟩,⟨(R u127 Z3049 127),(R (R Z7480 u44 44) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z249,Z4748,Z249,Z249⟩,⟨Z1260,Z6058,Z1260,Z1260⟩,⟨(R Z2345 u110 110),(R (R Z6877 u44 44) u68 68),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3225,(R Z7687 u92 92),Z3225,Z3225⟩⟩,⟨⟨(R u65 Z447 65),Z5056,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1494,(R Z6302 u92 92),Z1494,Z1494⟩,⟨(R Z2669 u20 20),Z7000,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3394,(R (R Z7845 u44 44) u110 110),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z646 79),(R Z5379 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1815,Z6530,Z1815,Z1815⟩,⟨Z2870,Z7151,Z2870,Z2870⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R Z5791 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z2172 106),(R (R Z6768 u68 68) u83 83),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3100,Z7587,Z3100,Z3100⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4853 u32 32) u96 96),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1294,Z6096,Z1294,Z1294⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6900,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u127 Z3253 127),(R Z7719 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u106 Z492 106),Z5126,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1532,(R Z6402 u92 92),Z1532,Z1532⟩,⟨(R u113 Z2738 113),(R Z7032 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3452⟩,⟨⟨Z691,Z5486,Z691,Z691⟩,⟨Z1893,(R Z6584 u44 44),Z1893,Z1893⟩,⟨(R u49 Z2929 49),(R (R Z7328 u83 83) u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4005 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5942 u116 116),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6819 u68 68) u92 92),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3151 127),(R Z7635 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4919,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u82 Z1334 82),Z6140,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u113 Z2528 113),(R Z6959 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),(R Z7743 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z5157 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6450 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2776,Z7073,Z2776,Z2776⟩,Z3519⟩,⟨⟨(R Z720 u110 110),(R (R Z5587 u32 32) u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1933,(R Z6664 u116 116),Z1933,Z1933⟩,⟨(R Z2986 u42 42),(R Z7352 u83 83),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4423,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),(R Z6008 u68 68),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2284 106),(R Z6837 u68 68),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3194,(R (R Z7657 u92 92) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4991 u32 32) u96 96),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1410,(R (R Z6246 u83 83) u92 92),Z1410,Z1410⟩,⟨(R u113 Z2575 113),(R (R Z6979 u92 92) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3335,(R Z7789 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5329 u32 32) u86 86) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u106 Z1753 106),(R Z6488 u92 92),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u63 Z2815 63),Z7118,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3560⟩,⟨⟨(R u79 Z748 79),(R (R Z5661 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2006 104),(R Z6700 u110 110),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3006,(R Z7426 u92 92),Z3006,Z3006⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5745 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2107 u42 42),(R Z6729 u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3057 127),(R Z7567 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z262,Z4758,Z262,Z262⟩,⟨Z1267,Z6068,Z1267,Z1267⟩,⟨(R u48 Z2352 48),(R (R Z6882 u68 68) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3229 u110 110),(R Z7693 u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z455,(R Z5085 u86 86),Z455,Z455⟩,⟨Z1499,Z6316,Z1499,Z1499⟩,⟨(R Z2673 u20 20),Z7007,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3410,(R (R Z7849 u110 110) u116 116),Z3410,Z3410⟩⟩,⟨⟨(R u79 Z657 79),(R Z5411 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1822,Z6546,Z1822,Z1822⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7166 u44 44),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1026,(R Z5814 u102 102),Z1026,Z1026⟩,⟨(R u106 Z2182 106),(R (R Z6781 u68 68) u92 92),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3120 u92 92),Z7595,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4859 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1301,(R Z6108 u83 83),Z1301,Z1301⟩,⟨(R u49 Z2510 49),(R Z6922 u83 83),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R (R Z7724 u44 44) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u106 Z500 106),Z5137,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1547 u86 86) u96 96),Z6412,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2745 113),Z7036,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3460⟩,⟨⟨Z695,Z5531,Z695,Z695⟩,⟨Z1911,(R Z6610 u44 44),Z1911,Z1911⟩,⟨(R u113 Z2940 113),(R (R Z7333 u83 83) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4057 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1086,(R Z5960 u68 68),Z1086,Z1086⟩,⟨Z2223,(R (R (R Z6824 u44 44) u68 68) u92 92),Z2223,Z2223⟩,⟨(R u127 Z3162 127),(R (R Z7640 u92 92) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z353,(R Z4946 u86 86),Z353,Z353⟩,⟨Z1355,(R Z6152 u44 44),Z1355,Z1355⟩,⟨(R u113 Z2535 113),(R Z6966 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,Z7747,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z550 79),(R Z5164 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6462 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2781,(R Z7103 u110 110),Z2781,Z2781⟩,Z3528⟩,⟨⟨(R u15 Z726 15),(R (R Z5600 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1943,Z6672,Z1943,Z1943⟩,⟨(R Z2990 u42 42),(R (R Z7359 u83 83) u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R Z4519 u32 32) u96 96) u102 102),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z6020 u68 68) u116 116),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2300,(R (R Z6844 u68 68) u110 110),Z2300,Z2300⟩,⟨Z3198,(R Z7665 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5006 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z6260 u83 83),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u49 Z2595 49),Z6984,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3352,(R (R Z7808 u44 44) u110 110),Z3352,Z3352⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z5346 u86 86),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1783,Z6496,Z1783,Z1783⟩,⟨Z2829,Z7126,Z2829,Z2829⟩,Z3578⟩,⟨⟨(R u79 Z752 79),Z5707,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2062 104),(R Z6708 u116 116),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3013,(R Z7432 u92 92),Z3013,Z3013⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 (R u82 Z906 82) 84),(R (R Z5752 u32 32) u96 96),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u106 Z2115 106),(R Z6737 u68 68),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3068,(R (R Z7574 u92 92) u110 110),Z3068,Z3068⟩⟩,⟨⟨Z270,(R Z4789 u86 86),Z270,Z270⟩,⟨(R Z1282 u81 81),(R Z6082 u44 44),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u48 Z2364 48),(R Z6889 u92 92),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3238 63),Z7697,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z482 u42 42),Z5101,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1507,(R Z6332 u44 44),Z1507,Z1507⟩,⟨(R u49 Z2707 49),Z7014,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3418⟩,⟨⟨Z671,(R (R Z5432 u32 32) u96 96),Z671,Z671⟩,⟨Z1846,(R Z6558 u116 116),Z1846,Z1846⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7170 u116 116),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1048,Z5868,Z1048,Z1048⟩,⟨(R u106 Z2186 106),(R (R Z6788 u44 44) u68 68),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3124,Z7622,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z317 15),Z4906,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u82 Z1319 82),(R Z6121 u92 92),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u49 Z2518 49),(R (R Z6929 u83 83) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R Z7728 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z506,(R (R Z5142 u32 32) u96 96),Z506,Z506⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z6432 u44 44),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2757,(R Z7058 u83 83),Z2757,Z2757⟩,Z3467⟩,⟨⟨Z703,(R (R Z5536 u32 32) u96 96),Z703,Z703⟩,⟨(R Z1919 u102 102),(R Z6620 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2952 113),(R (R Z7342 u83 83) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3686⟩⟩,⟨⟨⟨Z152,Z4169,Z152,Z152⟩,⟨(R Z1100 u24 24),(R Z5978 u68 68),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2238,(R (R Z6828 u68 68) u92 92),Z2238,Z2238⟩,⟨(R u127 Z3166 127),(R Z7644 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4951 u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1383,Z6162,Z1383,Z1383⟩,⟨(R u49 Z2543 49),Z6970,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,(R (R Z7763 u110 110) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z557 79),Z5182,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1712,(R (R Z6473 u44 44) u92 92),Z1712,Z1712⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7107 u92 92),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3536⟩,⟨⟨(R u15 Z735 15),(R (R Z5607 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1948 u40 40),(R (R Z6680 u44 44) u116 116),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2995,(R (R Z7390 u44 44) u83 83),Z2995,Z2995⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4541 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z6030,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2312,(R Z6854 u68 68),Z2312,Z2312⟩,⟨Z3208,(R (R (R Z7679 u44 44) u92 92) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5011 u32 32) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1471,(R (R Z6280 u83 83) u110 110),Z1471,Z1471⟩,⟨(R u49 Z2607 49),Z6990,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3359,(R Z7813 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R (R (R Z5363 u32 32) u86 86) u96 96),(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨Z1797,(R Z6514 u44 44),Z1797,Z1797⟩,⟨(R u127 Z2846 127),(R Z7133 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3585⟩,⟨⟨Z758,(R (R Z5715 u32 32) u96 96),Z758,Z758⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R Z6715 u68 68) u83 83),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u63 Z3024 63),(R Z7441 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u48 (R u15 Z765 15) 48),(R (R (R Z5722 u32 32) u96 96) u102 102),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z6721 u68 68),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u63 Z3036 63),(R Z7450 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4620 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1256,(R Z6053 u92 92),Z1256,Z1256⟩,⟨(R Z2342 u110 110),(R (R (R Z6874 u44 44) u68 68) u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3218,(R (R Z7684 u92 92) u110 110),Z3218,Z3218⟩⟩,⟨⟨(R u65 Z440 65),Z5049,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1482,(R Z6290 u83 83),Z1482,Z1482⟩,⟨Z2652,(R Z6997 u110 110),Z2652,Z2652⟩,⟨Z3380,Z7842,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5371 u32 32) u86 86) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1812,(R Z6524 u116 116),Z1812,Z1812⟩,⟨Z2855,Z7143,Z2855,Z2855⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3849,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z5782,Z937,Z937⟩,⟨(R u106 Z2166 106),(R Z6746 u68 68),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3093,(R Z7584 u110 110),Z3093,Z3093⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4849 u32 32) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1288,(R Z6092 u116 116),Z1288,Z1288⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6896 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7708 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z488,Z5115,Z488,Z488⟩,⟨Z1518,Z6344,Z1518,Z1518⟩,⟨(R u113 Z2731 113),(R Z7029 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3437⟩,⟨⟨Z688,(R (R Z5461 u32 32) u96 96),Z688,Z688⟩,⟨Z1873,Z6568,Z1873,Z1873⟩,⟨(R u49 Z2917 49),(R Z7297 u83 83),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3884,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5922,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2204,(R Z6816 u68 68),Z2204,Z2204⟩,⟨(R u63 Z3137 63),(R Z7631 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4915,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1324,Z6130,Z1324,Z1324⟩,⟨(R u113 Z2525 113),(R Z6941 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R Z7736 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z5148 u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6444,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2771,(R Z7070 u92 92),Z2771,Z2771⟩,Z3505⟩,⟨⟨Z714,Z5550,Z714,Z714⟩,⟨Z1930,(R Z6656 u44 44),Z1930,Z1930⟩,⟨Z2965,(R (R Z7349 u83 83) u110 110),Z2965,Z2965⟩,Z3704⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4328 u32 32) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1148,(R Z5990 u68 68),Z1148,Z1148⟩,⟨Z2276,(R (R Z6834 u44 44) u68 68),Z2276,Z2276⟩,⟨Z3184,(R Z7651 u92 92),Z3184,Z3184⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4974,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1397,(R Z6236 u83 83),Z1397,Z1397⟩,⟨(R u113 Z2572 113),(R Z6976 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,Z7768,Z3326,Z3326⟩⟩,⟨⟨Z576,Z5192,Z576,Z576⟩,⟨(R Z1736 u42 42),(R (R Z6482 u92 92) u116 116),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u63 Z2808 63),(R (R Z7115 u92 92) u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3553⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5654 u32 32) u96 96) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z6690 u110 110) u116 116),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u106 Z3003 106),Z7422,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z789 79),(R (R Z5730 u32 32) u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2102,(R (R Z6726 u44 44) u68 68),Z2102,Z2102⟩,⟨(R u127 Z3050 127),(R Z7481 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z250,Z4749,Z250,Z250⟩,⟨Z1262,Z6060,Z1262,Z1262⟩,⟨Z2347,(R (R (R Z6878 u68 68) u110 110) u116 116),Z2347,Z2347⟩,⟨(R Z3226 u110 110),Z7688,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5077 u32 32) u86 86) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1495,(R Z6304 u92 92),Z1495,Z1495⟩,⟨(R Z2670 u20 20),(R Z7004 u44 44),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3395,(R (R Z7846 u44 44) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z647 79),(R Z5380 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1817,Z6532,Z1817,Z1817⟩,⟨(R Z2880 u40 40),(R (R Z7163 u44 44) u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R Z5802 u102 102),Z943,Z943⟩,⟨(R u106 Z2176 106),(R (R (R Z6775 u68 68) u83 83) u110 110),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3109,Z7589,Z3109,Z3109⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4856 u32 32) u96 96),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1295,Z6098,Z1295,Z1295⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6919 u83 83),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3254 127),(R Z7720 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z497,(R (R Z5127 u32 32) u96 96),Z497,Z497⟩,⟨Z1533,(R Z6404 u92 92),Z1533,Z1533⟩,⟨(R u113 Z2739 113),(R Z7033 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3455⟩,⟨⟨Z692,(R (R Z5510 u32 32) u96 96),Z692,Z692⟩,⟨Z1894,(R Z6592 u116 116),Z1894,Z1894⟩,⟨(R u49 Z2930 49),(R Z7330 u83 83),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4007 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1075 u81 81),(R Z5954 u68 68),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z6820 u68 68) u92 92),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3152 127),(R Z7637 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4920,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1337 u92 92),Z6146,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u113 Z2530 113),Z6960,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),(R Z7744 u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z5159 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6454 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2777,(R Z7095 u92 92),Z2777,Z2777⟩,Z3521⟩,⟨⟨(R Z721 u110 110),Z5596,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1934,Z6666,Z1934,Z1934⟩,⟨Z2987,(R Z7354 u83 83),Z2987,Z2987⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4472 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),(R (R Z6010 u44 44) u68 68),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2288,(R Z6838 u68 68),Z2288,Z2288⟩,⟨Z3195,(R (R Z7662 u44 44) u92 92),Z3195,Z3195⟩⟩,⟨⟨Z406,(R (R Z5002 u32 32) u96 96),Z406,Z406⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z6248 u83 83) u92 92),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6980 u92 92),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3337,(R Z7792 u110 110),Z3337,Z3337⟩⟩,⟨⟨(R Z590 u44 44),(R Z5339 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1761 u102 102),(R Z6489 u92 92),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u63 Z2820 63),Z7120,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3561⟩,⟨⟨(R u79 Z749 79),(R (R Z5662 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2007 104),(R Z6702 u116 116),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z3007 106),(R (R Z7429 u44 44) u92 92),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5746 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2108 u42 42),(R Z6730 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3061 127),(R Z7568 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z263,Z4766,Z263,Z263⟩,⟨Z1268,Z6072,Z1268,Z1268⟩,⟨Z2358,(R Z6883 u68 68),Z2358,Z2358⟩,⟨(R u63 Z3232 63),(R Z7694 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z459,(R Z5087 u86 86),Z459,Z459⟩,⟨Z1500,Z6326,Z1500,Z1500⟩,⟨Z2700,(R Z7011 u44 44),Z2700,Z2700⟩,⟨Z3412,(R (R Z7850 u110 110) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z658 79),(R Z5415 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1828,Z6548,Z1828,Z1828⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7167 u110 110) u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1027,(R Z5816 u102 102),Z1027,Z1027⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6782 u68 68),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R (R Z3121 u92 92) u116 116),Z7596,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4874 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1304,Z6110,Z1304,Z1304⟩,⟨(R u49 Z2511 49),(R Z6926 u83 83),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R Z7725 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z5138 u32 32) u96 96),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R Z1548 u86 86) u96 96),Z6420,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2750,(R Z7055 u83 83),Z2750,Z2750⟩,Z3463⟩,⟨⟨Z696,(R (R Z5532 u32 32) u96 96),Z696,Z696⟩,⟨Z1912,(R Z6612 u44 44),Z1912,Z1912⟩,⟨(R u113 Z2943 113),(R (R (R Z7338 u44 44) u83 83) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3682⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4059 u86 86),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1096,(R (R Z5966 u68 68) u83 83),Z1096,Z1096⟩,⟨Z2224,(R (R (R Z6825 u68 68) u92 92) u110 110),Z2224,Z2224⟩,⟨(R u127 Z3163 127),(R Z7641 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z354,(R Z4947 u86 86),Z354,Z354⟩,⟨Z1362,(R Z6156 u110 110),Z1362,Z1362⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6967 u110 110),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3318,(R (R Z7759 u44 44) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z551 79),Z5166,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6464 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2790,(R Z7104 u116 116),Z2790,Z2790⟩,Z3530⟩,⟨⟨(R u15 Z728 15),(R (R Z5603 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1944,(R (R Z6674 u44 44) u110 110),Z1944,Z1944⟩,⟨(R Z2991 u42 42),(R Z7360 u83 83),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4520 u32 32) u96 96) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z6022 u68 68),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2302,(R Z6846 u68 68),Z2302,Z2302⟩,⟨Z3200,(R Z7666 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5007 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,(R Z6264 u83 83),Z1447,Z1447⟩,⟨(R u49 Z2596 49),(R Z6987 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3353,(R (R Z7809 u44 44) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z613 u68 68),(R Z5350 u86 86),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1788,Z6504,Z1788,Z1788⟩,⟨(R u127 Z2834 127),Z7127,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3579⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5708 u32 32) u96 96) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2063 104),Z6710,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3018,(R Z7433 u92 92),Z3018,Z3018⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3843,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z5756 u102 102),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R u106 Z2116 106),(R Z6738 u68 68),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3071,(R (R Z7575 u92 92) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z272,(R Z4797 u86 86),Z272,Z272⟩,⟨(R Z1283 u81 81),(R Z6084 u44 44),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2368,Z6890,Z2368,Z2368⟩,⟨(R u63 Z3241 63),(R Z7701 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z483 u42 42),Z5103,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1508,(R Z6336 u110 110),Z1508,Z1508⟩,⟨(R u49 Z2712 49),Z7015,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3420⟩,⟨⟨Z676,(R (R Z5443 u32 32) u96 96),Z676,Z676⟩,⟨(R u104 Z1849 104),(R Z6560 u116 116),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u88 Z2900 88),(R Z7171 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3647⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3880,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1049,Z5872,Z1049,Z1049⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6790 u68 68) u116 116),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3125 63),(R (R Z7623 u44 44) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4908,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1320,(R Z6122 u92 92),Z1320,Z1320⟩,⟨(R u49 Z2520 49),(R Z6930 u83 83),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3263 127),(R Z7729 u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z512,(R (R Z5143 u32 32) u96 96),Z512,Z512⟩,⟨Z1553,(R Z6436 u110 110),Z1553,Z1553⟩,⟨Z2765,(R (R Z7063 u44 44) u83 83),Z2765,Z2765⟩,Z3498⟩,⟨⟨Z705,(R (R Z5537 u32 32) u96 96),Z705,Z705⟩,⟨(R Z1920 u102 102),Z6622,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2953 113),(R Z7343 u83 83),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3688⟩⟩,⟨⟨⟨Z154,(R Z4263 u86 86),Z154,Z154⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5980 u68 68),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2240,(R Z6829 u68 68),Z2240,Z2240⟩,⟨Z3175,(R (R Z7647 u44 44) u92 92),Z3175,Z3175⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4955 u32 32) u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1388 u83 83) u92 92),Z6164,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u49 Z2544 49),(R Z6971 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3322,(R Z7764 u110 110),Z3322,Z3322⟩⟩,⟨⟨Z562,Z5184,Z562,Z562⟩,⟨Z1724,(R (R Z6474 u44 44) u92 92),Z1724,Z1724⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7108 u92 92),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3539⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5616,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1950 u40 40),(R Z6682 u44 44),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u106 Z2997 106),(R (R Z7391 u44 44) u83 83),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4543 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,Z6032,Z1235,Z1235⟩,⟨(R Z2316 u47 47),(R Z6855 u68 68),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3210,(R (R Z7680 u44 44) u92 92),Z3210,Z3210⟩⟩,⟨⟨(R u1 Z426 1),Z5020,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1478,(R (R Z6282 u83 83) u116 116),Z1478,Z1478⟩,⟨(R u49 Z2610 49),Z6991,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,(R Z7815 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R (R (R (R Z5364 u32 32) u86 86) u96 96) u102 102),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨Z1798,(R Z6518 u110 110),Z1798,Z1798⟩,⟨(R u127 Z2847 127),(R Z7134 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3587⟩,⟨⟨(R u15 Z759 15),(R (R Z5716 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z6716 u68 68),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u63 Z3025 63),Z7443,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u48 (R u15 Z767 15) 48),(R (R (R Z5723 u32 32) u96 96) u102 102),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2083,(R Z6722 u68 68),Z2083,Z2083⟩,⟨(R u63 Z3037 63),Z7452,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z244,Z4733,Z244,Z244⟩,⟨Z1257,(R Z6054 u92 92),Z1257,Z1257⟩,⟨(R Z2343 u110 110),(R (R (R Z6875 u44 44) u68 68) u116 116),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3221,(R (R Z7685 u92 92) u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u65 Z441 65),Z5050,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1490,(R Z6292 u83 83),Z1490,Z1490⟩,⟨Z2658,(R Z6998 u116 116),Z2658,Z2658⟩,⟨Z3392,(R (R (R Z7843 u44 44) u110 110) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5372 u32 32) u86 86) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1813,Z6526,Z1813,Z1813⟩,⟨Z2859,(R Z7147 u44 44),Z2859,Z2859⟩,Z3596⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3854,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z938 u20 20),Z5787,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u106 Z2170 106),(R Z6747 u68 68),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3094 u44 44),(R Z7585 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z4850 u32 32) u96 96) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1291,Z6093,Z1291,Z1291⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R Z6898 u116 116),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3251 127),(R Z7709 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z5116 u32 32) u96 96),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1519,Z6348,Z1519,Z1519⟩,⟨(R u113 Z2732 113),(R Z7030 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3439⟩,⟨⟨Z689,(R (R Z5462 u32 32) u96 96),Z689,Z689⟩,⟨Z1875,Z6572,Z1875,Z1875⟩,⟨(R u49 Z2920 49),(R (R Z7302 u44 44) u83 83),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5930,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6817 u68 68),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u63 Z3138 63),Z7632,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4916,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u82 Z1331 82),Z6132,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u113 Z2526 113),(R Z6943 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7739,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z530 15),Z5152,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6446,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2773,Z7071,Z2773,Z2773⟩,Z3506⟩,⟨⟨Z718,(R Z5554 u102 102),Z718,Z718⟩,⟨Z1931,(R Z6660 u110 110),Z1931,Z1931⟩,⟨Z2966,(R (R Z7350 u83 83) u116 116),Z2966,Z2966⟩,Z3706⟩⟩,⟨⟨⟨Z194,(R (R Z4377 u32 32) u96 96),Z194,Z194⟩,⟨(R Z1151 u24 24),(R Z5996 u68 68),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2282 106),(R (R Z6835 u68 68) u110 110),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3188,(R (R Z7655 u44 44) u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u88 Z393 88),Z4979,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1398,(R Z6242 u83 83),Z1398,Z1398⟩,⟨(R u113 Z2573 113),(R (R Z6977 u44 44) u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3327,(R (R Z7787 u44 44) u110 110),Z3327,Z3327⟩⟩,⟨⟨Z579,(R Z5313 u86 86),Z579,Z579⟩,⟨(R Z1737 u42 42),(R (R Z6484 u92 92) u116 116),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u63 Z2811 63),(R Z7116 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3555⟩,⟨⟨(R u79 Z746 79),(R (R Z5655 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z6692 u110 110) u116 116),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z3004,(R Z7423 u92 92),Z3004,Z3004⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z5740 u32 32) u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R Z2104 u42 42),(R (R Z6727 u68 68) u110 110),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3051 127),(R Z7484 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z255,Z4750,Z255,Z255⟩,⟨Z1264,Z6062,Z1264,Z1264⟩,⟨(R u48 Z2350 48),(R (R Z6879 u68 68) u110 110),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3227 u110 110),Z7689,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5078 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1496,Z6310,Z1496,Z1496⟩,⟨(R Z2671 u20 20),(R Z7005 u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3397,(R (R Z7847 u44 44) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z648 79),(R Z5381 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1818,Z6538,Z1818,Z1818⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7164 u44 44) u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z5809 u102 102),Z1023,Z1023⟩,⟨(R u106 Z2177 106),(R (R (R Z6776 u68 68) u83 83) u116 116),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3118 u116 116),(R Z7593 u110 110),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z300,(R (R Z4857 u32 32) u96 96),Z300,Z300⟩,⟨Z1298,Z6100,Z1298,Z1298⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R (R Z6920 u83 83) u92 92),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3255 127),Z7721,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u106 Z498 106),Z5128,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1536,Z6406,Z1536,Z1536⟩,⟨(R u113 Z2743 113),(R Z7034 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3456⟩,⟨⟨Z693,(R (R Z5521 u32 32) u96 96),Z693,Z693⟩,⟨Z1896,Z6596,Z1896,Z1896⟩,⟨(R u49 Z2932 49),(R Z7331 u83 83),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4008 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1084,(R Z5956 u68 68),Z1084,Z1084⟩,⟨(R Z2215 u47 47),(R (R Z6821 u68 68) u92 92),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u127 Z3153 127),(R (R Z7638 u44 44) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4937 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,Z6148,Z1341,Z1341⟩,⟨(R u113 Z2531 113),Z6961,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),(R Z7745 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z5160 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6456 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2778,Z7096,Z2778,Z2778⟩,Z3524⟩,⟨⟨(R Z722 u110 110),(R (R Z5598 u32 32) u96 96),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1941,Z6668,Z1941,Z1941⟩,⟨(R Z2988 u42 42),(R (R Z7357 u44 44) u83 83),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4516 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1159 88),(R (R Z6016 u68 68) u110 110),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2293 u112 112),(R Z6840 u68 68),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3196,(R (R Z7663 u92 92) u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5003 u32 32) u96 96) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1416 u20 20) u32 32),(R Z6250 u83 83),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6981 u92 92),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3341,(R Z7794 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z595,(R Z5340 u86 86),Z595,Z595⟩,⟨Z1765,(R Z6490 u92 92),Z1765,Z1765⟩,⟨(R u63 Z2824 63),(R Z7123 u44 44),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3569⟩,⟨⟨(R u79 Z750 79),Z5671,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2009 104),(R Z6704 u116 116),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u106 Z3008 106),(R (R Z7430 u92 92) u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 (R u82 Z904 82) 84),(R (R Z5750 u32 32) u96 96),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R u106 Z2110 106),(R Z6735 u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3062 127),(R Z7570 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z267,Z4767,Z267,Z267⟩,⟨Z1273,Z6078,Z1273,Z1273⟩,⟨(R u48 Z2362 48),(R Z6885 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3234 63),Z7695,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z471,(R (R Z5091 u32 32) u96 96),Z471,Z471⟩,⟨Z1505,Z6328,Z1505,Z1505⟩,⟨(R u49 Z2701 49),(R Z7012 u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3413,(R Z7851 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z659 79),(R Z5417 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1834,(R Z6552 u44 44),Z1834,Z1834⟩,⟨(R u104 Z2888 104),(R Z7168 u110 110),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,Z5856,Z1038,Z1038⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6783 u68 68),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R (R Z3122 u92 92) u116 116),Z7604,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),Z4903,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1307,Z6112,Z1307,Z1307⟩,⟨(R u49 Z2514 49),(R (R Z6927 u44 44) u83 83),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),(R Z7726 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z5139 u32 32) u96 96) u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6428,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2753,(R (R Z7056 u83 83) u92 92),Z2753,Z2753⟩,Z3464⟩,⟨⟨Z697,(R (R (R Z5533 u32 32) u96 96) u102 102),Z697,Z697⟩,⟨Z1917,(R Z6614 u110 110),Z1917,Z1917⟩,⟨(R u113 Z2946 113),(R (R (R Z7339 u83 83) u92 92) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3683⟩⟩,⟨⟨⟨Z146,(R (R Z4080 u32 32) u96 96),Z146,Z146⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5968 u68 68) u83 83),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2230,(R (R (R Z6826 u68 68) u92 92) u116 116),Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R Z7642 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z364,(R Z4949 u86 86),Z364,Z364⟩,⟨Z1364,(R Z6158 u116 116),Z1364,Z1364⟩,⟨Z2541,(R Z6968 u116 116),Z2541,Z2541⟩,⟨Z3319,(R (R Z7760 u44 44) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z555 79),Z5167,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6470 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2800 u102 102),Z7105,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3533⟩,⟨⟨(R u15 Z731 15),(R (R Z5605 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1946 u40 40),(R (R Z6676 u44 44) u110 110),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2992,(R (R Z7384 u83 83) u110 110),Z2992,Z2992⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4524 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1218 88),(R Z6024 u68 68),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2303,(R Z6847 u68 68),Z2303,Z2303⟩,⟨Z3201,(R (R Z7673 u44 44) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5009 u32 32) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1452,(R Z6272 u83 83),Z1452,Z1452⟩,⟨(R u49 Z2597 49),(R Z6988 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3355,(R Z7810 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R Z614 u92 92),(R Z5351 u86 86),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1789,Z6510,Z1789,Z1789⟩,⟨(R u127 Z2837 127),Z7128,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3581⟩,⟨⟨(R u79 Z754 79),(R (R Z5712 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2066 104),Z6712,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3019 63),Z7434,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3845,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,(R Z5758 u102 102),Z934,Z934⟩,⟨Z2135,(R Z6739 u68 68),Z2135,Z2135⟩,⟨Z3073,(R Z7576 u92 92),Z3073,Z3073⟩⟩,⟨⟨Z275,(R (R Z4815 u32 32) u96 96),Z275,Z275⟩,⟨(R Z1285 u81 81),(R Z6086 u110 110),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2373 u42 42),Z6891,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7702 u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z5104 u32 32) u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1509,(R Z6338 u116 116),Z1509,Z1509⟩,⟨(R u49 Z2717 49),Z7026,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3432⟩,⟨⟨Z680,(R (R Z5454 u32 32) u96 96),Z680,Z680⟩,⟨(R u104 Z1855 104),Z6562,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7172,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3649⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3881,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1063,Z5882,Z1063,Z1063⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z6806 u68 68) u92 92),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u63 Z3127 63),(R Z7625 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4910 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1321,(R Z6124 u92 92),Z1321,Z1321⟩,⟨(R u49 Z2521 49),(R Z6931 u83 83),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3265 63),(R Z7730 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5145 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6438 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2767,(R (R Z7065 u83 83) u116 116),Z2767,Z2767⟩,Z3500⟩,⟨⟨Z708,(R (R Z5539 u32 32) u96 96),Z708,Z708⟩,⟨(R Z1922 u102 102),Z6624,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2955 113),(R Z7344 u83 83),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3697⟩⟩,⟨⟨⟨Z159,(R (R (R Z4269 u32 32) u86 86) u96 96),Z159,Z159⟩,⟨Z1129,(R (R Z5981 u68 68) u92 92),Z1129,Z1129⟩,⟨(R u106 Z2270 106),(R Z6830 u68 68),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3177,(R (R Z7648 u92 92) u110 110),Z3177,Z3177⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4966,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1389 u83 83) u92 92),Z6166,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u49 Z2546 49),(R Z6972 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3323,(R Z7765 u110 110),Z3323,Z3323⟩⟩,⟨⟨Z565,Z5185,Z565,Z565⟩,⟨(R Z1733 u42 42),(R (R Z6476 u44 44) u92 92),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7110 u92 92),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3540⟩,⟨⟨(R u79 Z742 79),(R Z5623 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,(R Z6684 u44 44),Z1977,Z1977⟩,⟨Z2998,(R (R Z7396 u83 83) u116 116),Z2998,Z2998⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4544 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,(R Z6038 u83 83),Z1236,Z1236⟩,⟨(R Z2317 u47 47),(R (R Z6859 u68 68) u110 110),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3212,(R (R Z7681 u44 44) u92 92),Z3212,Z3212⟩⟩,⟨⟨Z429,(R Z5024 u102 102),Z429,Z429⟩,⟨Z1479,(R (R Z6284 u83 83) u116 116),Z1479,Z1479⟩,⟨(R u113 Z2632 113),Z6992,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,Z7817,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5365 u32 32) u86 86) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1799,(R Z6520 u110 110),Z1799,Z1799⟩,⟨(R u127 Z2849 127),Z7135,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3589⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5717 u32 32) u96 96) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6718 u68 68),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u63 Z3030 63),Z7444,(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28119 ok28119)
