import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s27284 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 1098979471933505592) (lf 57349)) (node (lf 56628003266567) (lf 7516717072) (lf 56628003266567) (lf 56628003266567)) (node (lf 100949364644900102929432590) (lf 13422690400) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712130743) (lf 129757338239064) (lf 16712130743) (lf 16712130743))) (node (node (lf 1188963496839159812) (lf 109964250251288) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 103915996995733) (lf 963880281621315608) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287348761) (lf 1099000913752653832) (lf 53332287348761) (lf 53332287348761)) (node (lf 974959) (lf 1062924286098604040) (lf 974959) (lf 974959))) (node (node (lf 82814444134824463330082835) (lf 12080611395) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 138001394393267) (lf 12080119854) (lf 138001394393267) (lf 138001394393267)) (node (lf 7449944167) (lf 1004413778718703654) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 6936804515414115024916) (lf 3408159) (lf 3408159))) (node (node (lf 828750302635262088) (lf 117660831416406) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 127008023109831) (lf 837769594571014198) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 945863686705791044) (lf 7584210991) (lf 7584210991)) (node (lf 3342667) (lf 7305793452179133595690) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204359) (lf 3539327) (lf 936852082492309564) (lf 1204359)) (node (lf 15637880969) (lf 1117010363385823248) (lf 15637880969) (lf 15637880969)) (node (lf 1513262256791076880) (lf 113258020077646) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 66528306077753) (lf 8707493781512778776584) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5033517067) (lf 102265520603164) (lf 5033517067) (lf 5033517067)) (node (lf 31339772698647) (lf 1116976278525444120) (lf 31339772698647) (lf 31339772698647)) (node (lf 778327) (lf 1004417075508805644) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 7231925394598193938444) (lf 8658067569) (lf 8658067569))) (node (node (lf 1243008891927830532) (lf 927843788759089210) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 12685107381) (lf 117654187327534) (lf 12685107381) (lf 12685107381)) (node (lf 15503777959) (lf 1004411579963850794) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 7674728321559367811092) (lf 3162411) (lf 3162411))) (node (node (lf 33537050976269) (lf 13087244400) (lf 33537050976269) (lf 33537050976269)) (node (lf 128106595131529) (lf 1116992771468492854) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990771) (lf 909835989198389318) (lf 1990771) (lf 1990771)) (node (lf 3539287) (lf 9002857882564526833714) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9463472261) (lf 13087703056) (lf 7748542345840383574084) (lf 9463472261)) (node (lf 15906201741) (lf 819738698689396760) (lf 15906201741) (lf 15906201741)) (node (lf 1728709) (lf 122608700391487) (lf 1728709) (lf 1728709)) (node (lf 1153058410315284664) (lf 6936777487219280986120) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1206973497100812292) (lf 100066497314862) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1515577) (lf 12080611356) (lf 1515577) (lf 1515577)) (node (lf 13060808272824844976194) (lf 882810540257738772) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3318163) (lf 882782498684698636) (lf 3318163) (lf 3318163))) (node (node (lf 5838659591) (lf 13086965824) (lf 5838659591) (lf 5838659591)) (node (lf 581699) (lf 102266661503034) (lf 581699) (lf 581699)) (node (lf 1117020816129425608) (lf 1098976173398417458) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178809) (lf 1098959680724205588) (lf 3178809) (lf 3178809))) (node (node (lf 1269903) (lf 12079824912) (lf 1269903) (lf 1269903)) (node (lf 13893197963) (lf 113263120072768) (lf 13893197963) (lf 13893197963)) (node (lf 16846315731) (lf 122609103208522) (lf 16846315731) (lf 16846315731)) (node (lf 3195235) (lf 1098976173398622258) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9597689991) (lf 13087146000) (lf 8707908145663846449220) (lf 9597689991)) (node (lf 1378164161762451474) (lf 7896026202248525037592) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 48934106488855) (lf 882780300131205128) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727732019261) (lf 8560136001704948105224) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 113259295359110) (lf 102266662314042) (lf 113259295359110) (lf 113259295359110)) (node (lf 136901614280857) (lf 13422690332) (lf 136901614280857) (lf 136901614280857)) (node (lf 7852597349) (lf 1098959680724262932) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 6789149498030877360148) (lf 3490065) (lf 3490065))) (node (node (lf 31338296188949) (lf 13422788675) (lf 31338296188949) (lf 31338296188949)) (node (lf 1876165) (lf 13423247484) (lf 1876165) (lf 1876165)) (node (lf 15772246187) (lf 1099000916973879352) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 882796792335859750) (lf 3547567) (lf 3547567))) (node (node (lf 6509830169) (lf 113261777895440) (lf 6509830169) (lf 6509830169)) (node (lf 1712269) (lf 136347495694400) (lf 1712269) (lf 1712269)) (node (lf 16712114357) (lf 1098992671106433104) (lf 16712114357) (lf 16712114357)) (node (lf 3285391) (lf 891813887195267128) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 90119) (lf 3219847) (lf 7305793462074738245692) (lf 90119)) (node (lf 12282290311) (lf 117661166649360) (lf 12282290311) (lf 12282290311)) (node (lf 131405532717255) (lf 13422788720) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781943) (lf 1062977068226936936) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268778629) (lf 107212584992792) (lf 10268778629) (lf 10268778629)) (node (lf 134702859493557) (lf 1117002668952191000) (lf 134702859493557) (lf 134702859493557)) (node (lf 1549291054346977304) (lf 860278797688422412) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2105595) (lf 9003074032256896827400) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 107214598045750) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 100059853537326) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7449927751) (lf 105014501244966) (lf 7449927751) (lf 7449927751)) (node (lf 3522847) (lf 8707691946493453205524) (lf 3522847) (lf 3522847))) (node (node (lf 6107144219) (lf 13087146074) (lf 6107144219) (lf 6107144219)) (node (lf 7896134315035445444742) (lf 100063074844726) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911055) (lf 107758515585092) (lf 16040911055) (lf 16040911055)) (node (lf 3539279) (lf 8560172049193664806954) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1597587) (lf 10939293760) (lf 1062952873400926268) (lf 1597587)) (node (lf 58827831894059) (lf 8322416656) (lf 58827831894059) (lf 58827831894059)) (node (lf 63228026216531) (lf 117655261151318) (lf 63228026216531) (lf 63228026216531)) (node (lf 66527500640313) (lf 7231790284410349322248) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13624254603) (lf 13423370268) (lf 13624254603) (lf 13624254603)) (node (lf 65424633258023) (lf 4295344156) (lf 65424633258023) (lf 65424633258023)) (node (lf 70925010280529) (lf 105012756414476) (lf 70925010280529) (lf 70925010280529)) (node (lf 8658034785) (lf 828739303156154380) (lf 8658034785) (lf 8658034785))) (node (node (lf 99516071190661) (lf 107214866743354) (lf 99516071190661) (lf 99516071190661)) (node (lf 516155) (lf 7516979246) (lf 516155) (lf 516155)) (node (lf 13282196226605860044900) (lf 1044957720505810986) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359023) (lf 8707745989688981749780) (lf 3359023) (lf 3359023))) (node (node (lf 270363) (lf 98966247243792) (lf 270363) (lf 270363)) (node (lf 1044945627757707400) (lf 102261024358458) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852679219) (lf 1004418178912763974) (lf 7852679219) (lf 7852679219)) (node (lf 3359067) (lf 882803389405626418) (lf 3359067) (lf 3359067)))) (node (node (node (lf 882786900221427845) (lf 10939269136) (lf 9002920942854914785348) (lf 882786900221427845)) (node (lf 129754989936780) (lf 1116976278525034520) (lf 129754989936780) (lf 129754989936780)) (node (lf 14161584277) (lf 14965997631) (lf 14161584277) (lf 14161584277)) (node (lf 2056315) (lf 8707664918298619166728) (lf 2056315) (lf 2056315))) (node (node (lf 1155211) (lf 13086752814) (lf 1155211) (lf 1155211)) (node (lf 66524816023577) (lf 1116992771199516700) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876163) (lf 1004413777510744084) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 8560181039900245147660) (lf 3211529) (lf 3211529))) (node (node (lf 12282175639) (lf 13087146048) (lf 12282175639) (lf 12282175639)) (node (lf 1630403) (lf 113261777895488) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 882806686598291512) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 7231889380094826070054) (lf 3391803) (lf 3391803))) (node (node (lf 1564823) (lf 113254932381712) (lf 1564823) (lf 1564823)) (node (lf 15906513099) (lf 13422690368) (lf 15906513099) (lf 15906513099)) (node (lf 68727597867109) (lf 1098989367538212938) (lf 68727597867109) (lf 68727597867109)) (node (lf 3342691) (lf 7231970454783723536440) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355835527) (lf 13087244304) (lf 9002947967751213940810) (lf 13355835527)) (node (lf 133602945179827) (lf 837753097870065688) (lf 133602945179827) (lf 133602945179827)) (node (lf 65426781003799) (lf 909832137216704520) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329366077) (lf 7453367386077380771848) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10035172900632860393480) (lf 13423370420) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33539064487979) (lf 113256140750876) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 860285396503117862) (lf 7315693637) (lf 7315693637)) (node (lf 3195157) (lf 8707610881700160389140) (lf 3195157) (lf 3195157))) (node (node (lf 31338296188937) (lf 113262784675918) (lf 31338296188937) (lf 31338296188937)) (node (lf 47834057990151) (lf 117659824554070) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930661) (lf 891816085010505788) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260741) (lf 891803991590617126) (lf 3260741) (lf 3260741))) (node (node (lf 1319064) (lf 136351522422800) (lf 1319064) (lf 1319064)) (node (lf 15906414733) (lf 136347764326464) (lf 15906414733) (lf 15906414733)) (node (lf 8121147507) (lf 122609640079442) (lf 8121147507) (lf 8121147507)) (node (lf 3482023) (lf 909828285704781880) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3506557) (lf 8560172059089269456956) (lf 548875)) (node (lf 1368201) (lf 13422788624) (lf 1368201) (lf 1368201)) (node (lf 8781650092566125265038) (lf 963883577471844430) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528440393833) (lf 1099005860212703327) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 900803497552822404) (lf 1116982327987077144) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1098981675520925874) (lf 927825093638864920) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 67626072694811) (lf 1004410478438940684) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105535) (lf 7674512144379207122956) (lf 2105535) (lf 2105535))) (node (node (lf 1220629) (lf 100066497658934) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 13422297134) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 1062954526560845862) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 7453331363877431509012) (lf 3260709) (lf 3260709))) (node (node (lf 12550627475) (lf 13087146080) (lf 12550627475) (lf 12550627475)) (node (lf 114912455614661) (lf 109963377508406) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129722695761) (lf 1044957722250641476) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342673) (lf 6936804531906789441586) (lf 3342673) (lf 3342673)))) (node (node (node (lf 73733) (lf 10939662403) (lf 7453376426261984362564) (lf 73733)) (node (lf 12550758539) (lf 837753097467166744) (lf 12550758539) (lf 12550758539)) (node (lf 12470512453668972421186) (lf 136347495694426) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643491687329514818043960) (lf 8707529810309797806088) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 13624369291) (lf 13087014940) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 7516569628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106390194929471083827036192) (lf 1062926485121916940) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8657838145) (lf 7231970430594467725324) (lf 8657838145) (lf 8657838145))) (node (node (lf 810731505810817156) (lf 102265521143866) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564855) (lf 136347764326446) (lf 1564855) (lf 1564855)) (node (lf 1621361844068098150) (lf 882810542271004722) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3506479) (lf 8707773011286746021908) (lf 3506479) (lf 3506479))) (node (node (lf 188431) (lf 927825091356721168) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 109963645812794) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332403) (lf 1062958376529264710) (lf 8255332403) (lf 8255332403)) (node (lf 3375457) (lf 8560181060790966075442) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617319431) (lf 113260637044752) (lf 8707800059272789360708) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 109963243618328) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2007189) (lf 860268901815189512) (lf 2007189) (lf 2007189)) (node (lf 8255332443) (lf 7674674271766769500168) (lf 8255332443) (lf 8255332443))) (node (node (lf 5301739535) (lf 13087014958) (lf 5301739535) (lf 5301739535)) (node (lf 1405189058262908952) (lf 102262098051100) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1892547) (lf 1004417076045676564) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 9002947933666353479692) (lf 3326217) (lf 3326217))) (node (node (lf 12282159239) (lf 13087244352) (lf 12282159239) (lf 12282159239)) (node (lf 178127595151426) (lf 12080513088) (lf 178127595151426) (lf 178127595151426)) (node (lf 8255266859) (lf 1004413779926663224) (lf 8255266859) (lf 8255266859)) (node (lf 3277117) (lf 828753596807315494) (lf 3277117) (lf 3277117))) (node (node (lf 8191210140627507527822) (lf 4295344144) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13624713357) (lf 113256140750912) (lf 13624713357) (lf 13624713357)) (node (lf 1675405039932162148) (lf 1004418179583852624) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3309929) (lf 7305793459875714990136) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 107212584632344) (lf 1098992666073038928) (lf 1122313)) (node (lf 6863008549520194945170) (lf 109961363849240) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118211661586583) (lf 105012487979016) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227553852) (lf 8707745983091911983112) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1543675923) (lf 12080930906) (lf 1543675923) (lf 1543675923)) (node (lf 67624059232299) (lf 1117010363385823260) (lf 67624059232299) (lf 67624059232299)) (node (lf 827461) (lf 860290894061338662) (lf 827461) (lf 827461)) (node (lf 3326229) (lf 7231889370199221420052) (lf 3326229) (lf 3326229))) (node (node (lf 84122774184073) (lf 113260637421646) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027664488512300269574) (lf 12080513120) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441399517284) (lf 909834889686761540) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3211591) (lf 1062940778773020710) (lf 3211591) (lf 3211591))) (node (node (lf 2392068) (lf 100062001020944) (lf 2392068) (lf 2392068)) (node (lf 44535523139655) (lf 113263120351310) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986896983) (lf 1098993765584617535) (lf 7986896983) (lf 7986896983)) (node (lf 3195253) (lf 7748569360841078079544) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 7748524327043827548220) (lf 1138821)) (node (lf 15637733513) (lf 113258019799056) (lf 15637733513) (lf 15637733513)) (node (lf 53331750412305) (lf 1117005965339344974) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926621122665) (lf 5460866824533992112136) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 2885787659) (lf 10939121692) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 9150548914451132366872) (lf 1499191) (lf 1499191)) (node (lf 104576584825607806998102042) (lf 909804096918732812) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2023647) (lf 9002677717688710758412) (lf 2023647) (lf 2023647))) (node (node (lf 10182728842672787832836) (lf 1116992774085738550) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723839311901) (lf 136347495432238) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 1099000915765919782) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 8560136008302017871892) (lf 3211559) (lf 3211559))) (node (node (lf 33537051025429) (lf 13087244384) (lf 33537051025429) (lf 33537051025429)) (node (lf 114912455614601) (lf 9150512902146787754038) (lf 114912455614601) (lf 114912455614601)) (node (lf 13577312605488510992464) (lf 1062972120760156228) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3293523) (lf 7231970451485188653106) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4630618117) (lf 10938974224) (lf 8560181070686570725444) (lf 4630618117)) (node (lf 1548459) (lf 83570400133144) (lf 1548459) (lf 1548459)) (node (lf 16309215443) (lf 122604673818632) (lf 16309215443) (lf 16309215443)) (node (lf 141303956283625) (lf 6936741458422261956616) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944059559947) (lf 10939760668) (lf 15944059559947) (lf 15944059559947)) (node (lf 9076653869361651925158) (lf 13423247388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 1004396185324437524) (lf 876647) (lf 876647)) (node (lf 3195139) (lf 8560136003903971360780) (lf 3195139) (lf 3195139))) (node (node (lf 3691192343) (lf 113262784528448) (lf 3691192343) (lf 3691192343)) (node (lf 11806492703664705601568) (lf 100067638509622) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257865) (lf 1004418177570586674) (lf 15638257865) (lf 15638257865)) (node (lf 3277107) (lf 8707800032884510294036) (lf 3277107) (lf 3277107))) (node (node (lf 1319055) (lf 83570400100368) (lf 1319055) (lf 1319055)) (node (lf 12175328513094792527882) (lf 102262903668794) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662547) (lf 936859785985917002) (lf 16443662547) (lf 16443662547)) (node (lf 3490145) (lf 8560226096787239862322) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2617434119) (lf 13086965776) (lf 9002956971651933814852) (lf 2617434119)) (node (lf 63225878470707) (lf 1116991673835913240) (lf 63225878470707) (lf 63225878470707)) (node (lf 48934106587207) (lf 860280996443275272) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250171) (lf 9002839845076273135624) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301723143) (lf 136352529055790) (lf 5301723143) (lf 5301723143)) (node (lf 16711622839) (lf 6442975260) (lf 16711622839) (lf 16711622839)) (node (lf 1990851) (lf 1044940126843371540) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 8707908114877520871436) (lf 3326221) (lf 3326221))) (node (node (lf 13745439023113) (lf 13423370336) (lf 13745439023113) (lf 13745439023113)) (node (lf 1459221259480481796) (lf 117661167419478) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 122607895248952) (lf 16040943819) (lf 16040943819)) (node (lf 3440961) (lf 846767995316830246) (lf 3440961) (lf 3440961))) (node (node (lf 4362346525) (lf 100067638165520) (lf 4362346525) (lf 4362346525)) (node (lf 1712325) (lf 117654187327552) (lf 1712325) (lf 1712325)) (node (lf 136905641320629) (lf 1044957723055947856) (lf 136905641320629) (lf 136905641320629)) (node (lf 3244397) (lf 882806687940509752) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9739988966106397196292) (lf 837759151089598488) (lf 1062977062656868440) (lf 9739988966106397196292)) (node (lf 8929061901273685835922) (lf 83570400428056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951382) (lf 1062954524547579912) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056887) (lf 9002947931467330224136) (lf 1056887) (lf 1056887))) (node (node (lf 3422740499) (lf 12080930928) (lf 3422740499) (lf 3422740499)) (node (lf 94905178124558541550665754) (lf 8322416668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443613413) (lf 1004410480183771174) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 7305712375291212873748) (lf 3391773) (lf 3391773))) (node (node (lf 720660063086346376) (lf 117658683834454) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 127007486189767) (lf 12080611440) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 936856487451033668) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 9002812842170206535722) (lf 3162443) (lf 3162443))) (node (node (lf 19596607492) (lf 102262903357456) (lf 19596607492) (lf 19596607492)) (node (lf 44535523106831) (lf 1117010368754810966) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986667575) (lf 127558314950744) (lf 7986667575) (lf 7986667575)) (node (lf 3342709) (lf 9002947957855609290808) (lf 3342709) (lf 3342709)))))) (node (node (node (node (node (lf 90117) (lf 3506553) (lf 8707908139066776682552) (lf 90117)) (node (lf 56628540137479) (lf 136347495432208) (lf 56628540137479) (lf 56628540137479)) (node (lf 114912858300615) (lf 136352864600160) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880279) (lf 134153237332056) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268778631) (lf 927848735823216664) (lf 10268778631) (lf 10268778631)) (node (lf 134702859460787) (lf 109961364062232) (lf 134702859460787) (lf 134702859460787)) (node (lf 66526426882073) (lf 860268902083624972) (lf 66526426882073) (lf 66526426882073)) (node (lf 909407) (lf 1098953083654438920) (lf 909407) (lf 909407))) (node (node (lf 10134659219) (lf 13087703164) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 13423247406) (lf 102816351084699) (lf 102816351084699)) (node (lf 7986815079) (lf 936853736994242598) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 7231952420594004721684) (lf 3440927) (lf 3440927))) (node (node (lf 1269787) (lf 10939531354) (lf 1269787) (lf 1269787)) (node (lf 118211393151111) (lf 109963377115190) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927727) (lf 1004418178778546244) (lf 7449927727) (lf 7449927727)) (node (lf 3359055) (lf 7674728333653995716650) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1204363) (lf 10939293712) (lf 8560235109484052758588) (lf 1204363)) (node (lf 127555698213000) (lf 136347495694352) (lf 127555698213000) (lf 127555698213000)) (node (lf 14027448521) (lf 1117005965608026190) (lf 14027448521) (lf 14027448521)) (node (lf 66528305946681) (lf 6272559592575707807752) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9597722763) (lf 10939269148) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508519) (lf 1116976278525575192) (lf 65424767508519) (lf 65424767508519)) (node (lf 778319) (lf 945832893937762316) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 8560090967907697573900) (lf 8658067553) (lf 8658067553))) (node (node (lf 99516071190675) (lf 963872585778118714) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685099188) (lf 1117010363385823278) (lf 12685099188) (lf 12685099188)) (node (lf 9076870068535266164902) (lf 936853737262678058) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244331) (lf 7748515297854340235284) (lf 3244331) (lf 3244331))) (node (node (lf 85835946946058649289785356) (lf 136350381604984) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 128107132035209) (lf 109963645550650) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986913395) (lf 1004413780866187334) (lf 7986913395) (lf 7986913395)) (node (lf 3211609) (lf 7305793456577180106802) (lf 3211609) (lf 3211609)))) (node (node (node (lf 10000343173) (lf 100066497314832) (lf 909834882774548548) (lf 10000343173)) (node (lf 1548429) (lf 83567179055128) (lf 1548429) (lf 1548429)) (node (lf 2007251) (lf 107764958093380) (lf 2007251) (lf 2007251)) (node (lf 1121531563521933496) (lf 7231925392399170682888) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1206980094371930122) (lf 102265520603182) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 35737953558553) (lf 837769590141796380) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 1004410478975811604) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 8560172032700990390284) (lf 3350935) (lf 3350935))) (node (node (lf 5838921751) (lf 10939531328) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 102266661896250) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 1098976173398679602) (lf 1925227) (lf 1925227)) (node (lf 3211577) (lf 8707908119275567382548) (lf 3211577) (lf 3211577))) (node (node (lf 1564827) (lf 102258473926672) (lf 1564827) (lf 1564827)) (node (lf 1053955576127045770) (lf 117661166649408) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846315699) (lf 1044946177043005514) (lf 16846315699) (lf 16846315699)) (node (lf 3228003) (lf 8707908135768241799218) (lf 3228003) (lf 3228003)))) (node (node (node (lf 10134560903) (lf 136350381572112) (lf 9003056050843736145988) (lf 10134560903)) (node (lf 1378164162030886930) (lf 819738701508034584) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 65426915254295) (lf 1004410478170505224) (lf 65426915254295) (lf 65426915254295)) (node (lf 70926889558125) (lf 8707709954294892953608) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 9346855575561) (lf 102266661527610) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622809) (lf 136352864600092) (lf 16711622809) (lf 16711622809)) (node (lf 7047258181) (lf 1099000914557960212) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 6936723450620822208532) (lf 3522833) (lf 3522833))) (node (node (lf 31337759285257) (lf 13423370364) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613957) (lf 963883582035247182) (lf 1613957) (lf 1613957)) (node (lf 9224444023324234301610) (lf 882810542942093372) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178821) (lf 8560172046994641551398) (lf 3178821) (lf 3178821))) (node (node (lf 4362346513) (lf 12080332816) (lf 4362346513) (lf 4362346513)) (node (lf 15906513037) (lf 8322285632) (lf 15906513037) (lf 15906513037)) (node (lf 16443547829) (lf 1098992666073096272) (lf 16443547829) (lf 16443547829)) (node (lf 3375473) (lf 8560181064089500958776) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 155655) (lf 3375485) (lf 7674728343549600366652) (lf 155655)) (node (lf 15503646887) (lf 13422559248) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092566125297862) (lf 136352864632952) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577650871) (lf 1062977062656868447) (lf 16577650871) (lf 16577650871))) (node (node (lf 110511187370117) (lf 107212585041944) (lf 110511187370117) (lf 110511187370117)) (node (lf 134702591025301) (lf 109961364340760) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549304248486510616) (lf 1004393985764278284) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2105591) (lf 6789068428839538032652) (lf 2105591) (lf 2105591))) (node (node (lf 12013756563) (lf 109964250497078) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 1116992771199516718) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7986798663) (lf 122606687289382) (lf 7986798663) (lf 7986798663)) (node (lf 3178789) (lf 9002839851673342902292) (lf 3178789) (lf 3178789))) (node (node (lf 3959644179) (lf 136352529055834) (lf 3959644179) (lf 3959644179)) (node (lf 8486430125394151096454) (lf 1116992771199598646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407344877774) (lf 122608700555332) (lf 131407344877774) (lf 131407344877774)) (node (lf 3211601) (lf 8707746001783609655338) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7158066364012550996100) (lf 113260637044803) (lf 1098981670956761148) (lf 7158066364012550996100)) (node (lf 1342104577880973322) (lf 136347764326416) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 50033618214931) (lf 117656066457686) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955258445950943320) (lf 7674512142180183867400) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 11476787339) (lf 117658683621404) (lf 11476787339) (lf 11476787339)) (node (lf 65424633258007) (lf 13422149660) (lf 65424633258007) (lf 65424633258007)) (node (lf 12987084341976450662480) (lf 122604942458892) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 8658034753) (lf 8560117989505461846028) (lf 8658034753) (lf 8658034753))) (node (node (lf 10268876933) (lf 102265521045562) (lf 10268876933) (lf 10268876933)) (node (lf 516151) (lf 136347495694382) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 1062954526829281322) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408175) (lf 9002893894868871446548) (lf 3408175) (lf 3408175))) (node (node (lf 221207) (lf 819738698689216528) (lf 221207) (lf 221207)) (node (lf 1044949476249747592) (lf 102262098100282) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986896979) (lf 122608834773062) (lf 7986896979) (lf 7986896979)) (node (lf 3391835) (lf 8560172053591711318066) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 4496818192) (lf 7748569367438147846212) (lf 1105927)) (node (lf 25841409253391) (lf 83571205586968) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443400341) (lf 12818571352) (lf 16443400341) (lf 16443400341)) (node (lf 8389615731) (lf 9002812823478508863496) (lf 8389615731) (lf 8389615731))) (node (node (lf 1155205) (lf 13423370286) (lf 1155205) (lf 1155205)) (node (lf 1405158271937331224) (lf 100063880069148) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1876131) (lf 936830091722743828) (lf 1876131) (lf 1876131)) (node (lf 3227913) (lf 8707754992490189996044) (lf 3227913) (lf 3227913))) (node (node (lf 14429659287) (lf 136350381572160) (lf 14429659287) (lf 14429659287)) (node (lf 1663171) (lf 117659824472128) (lf 1663171) (lf 1663171)) (node (lf 7449960523) (lf 882810542673657912) (lf 7449960523) (lf 7449960523)) (node (lf 3473723) (lf 9002812839971183280166) (lf 3473723) (lf 3473723))) (node (node (lf 1826967) (lf 6442680336) (lf 1826967) (lf 1826967)) (node (lf 14027415693) (lf 136352864600128) (lf 14027415693) (lf 14027415693)) (node (lf 13724936103172250681444) (lf 1099000918181838922) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3178857) (lf 846777890921480248) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13355901063) (lf 89620398440472) (lf 1062960569982320714) (lf 13355901063)) (node (lf 102816485367955) (lf 900822190256504856) (lf 102816485367955) (lf 102816485367955)) (node (lf 103367511432038939215151126) (lf 1004413776705437704) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025499227619436) (lf 7674728314962298044424) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10035389081661512728588) (lf 113261778591822) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 33539064487963) (lf 113257214492700) (lf 33539064487963) (lf 33539064487963)) (node (lf 893029) (lf 1004400584578973734) (lf 893029) (lf 893029)) (node (lf 3227925) (lf 9002758786880050085908) (lf 3227925) (lf 3227925))) (node (node (lf 48932092846089) (lf 113260637323342) (lf 48932092846089) (lf 48932092846089)) (node (lf 56630151012359) (lf 12080382042) (lf 56630151012359) (lf 56630151012359)) (node (lf 13429788193594314408036) (lf 105015977639996) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293509) (lf 7674755353052736733222) (lf 3293509) (lf 3293509))) (node (node (lf 1368227) (lf 12080611344) (lf 1368227) (lf 1368227)) (node (lf 1941645) (lf 963883583377424462) (lf 1941645) (lf 1941645)) (node (lf 8121147495) (lf 1044950575089516626) (lf 8121147495) (lf 8121147495)) (node (lf 3506545) (lf 8560199078488010473528) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 548883) (lf 3539325) (lf 8707746011679214305340) (lf 548883)) (node (lf 1908903) (lf 963883575726948368) (lf 1908903) (lf 1908903)) (node (lf 8781650092016033906830) (lf 9150548944137946316878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528440393817) (lf 1099005867393450088) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1138699) (lf 1116999920173121560) (lf 1138699) (lf 1138699)) (node (lf 1098979476296319124) (lf 9150512885654113337368) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12765570287405265141786) (lf 891817738975625228) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2056439) (lf 666609716570521612) (lf 2056439) (lf 2056439))) (node (node (lf 15944596496403) (lf 107214598307894) (lf 15944596496403) (lf 15944596496403)) (node (lf 35738222026781) (lf 113254932676654) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 1062972118746890278) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 7674692292762348781588) (lf 3309861) (lf 3309861))) (node (node (lf 12550627467) (lf 136347495694403) (lf 12550627467) (lf 12550627467)) (node (lf 128106595147973) (lf 1117002670965456950) (lf 128106595147973) (lf 128106595147973)) (node (lf 70926084153425) (lf 1062957271447273535) (lf 70926084153425) (lf 70926084153425)) (node (lf 3162451) (lf 7231952437086679138354) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630585349) (lf 10939760707) (lf 7674737355146901635140) (lf 4630585349)) (node (lf 15772115115) (lf 83567178907672) (lf 15772115115) (lf 15772115115)) (node (lf 12470404365078690807826) (lf 136347495825504) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 113643749955258445145505848) (lf 9002677715489687502856) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13624500363) (lf 10939662364) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957927) (lf 136347495284764) (lf 101717107957927) (lf 101717107957927)) (node (lf 843877) (lf 1098955282677751820) (lf 843877) (lf 843877)) (node (lf 2105592) (lf 7305757406889440149516) (lf 2105592) (lf 2105592))) (node (node (lf 1237015) (lf 13422321728) (lf 1237015) (lf 1237015)) (node (lf 70922862567481) (lf 837769598329110582) (lf 70922862567481) (lf 70922862567481)) (node (lf 1621361844068098148) (lf 1004410480989077554) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522863) (lf 9002920916466635718676) (lf 3522863) (lf 3522863))) (node (node (lf 86441664369572614215221262) (lf 963853888912556048) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081278475) (lf 109963645943866) (lf 50033081278475) (lf 50033081278475)) (node (lf 7718199347) (lf 1062958370959122502) (lf 7718199347) (lf 7718199347)) (node (lf 3408225) (lf 9002902918560800620594) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764803079) (lf 113262784528400) (lf 9002947964452679057476) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 963869286505037848) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443285653) (lf 1004384089891045384) (lf 16443285653) (lf 16443285653)) (node (lf 8255332411) (lf 7748461248061741924360) (lf 8255332411) (lf 8255332411))) (node (node (lf 3154239499) (lf 10939662382) (lf 3154239499) (lf 3154239499)) (node (lf 1405189058732695576) (lf 1116994970222805020) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1892515) (lf 1004418175557320724) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 1044912086343942156) (lf 3178765) (lf 3178765))) (node (node (lf 14429642887) (lf 117661167542358) (lf 14429642887) (lf 14429642887)) (node (lf 178125514752004) (lf 136351522422848) (lf 178125514752004) (lf 178125514752004)) (node (lf 7181262891) (lf 936853738202202168) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 8707691956389057855526) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 13422149648) (lf 1318945) (lf 1318945)) (node (lf 1941707) (lf 113257214492736) (lf 1941707) (lf 1941707)) (node (lf 1675407238955417700) (lf 114355585351760) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3342697) (lf 7453367412465659838520) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13745036271623) (lf 107214464548888) (lf 9003056057440805912656) (lf 13745036271623)) (node (lf 8929061901273753084066) (lf 927825091357048856) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116066455) (lf 122604674023432) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347516) (lf 9002893888271801679880) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1812111379) (lf 13087703130) (lf 1812111379) (lf 1812111379)) (node (lf 32439015923739) (lf 7516979228) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906709733) (lf 846767995786592294) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 765693306419363860) (lf 3424537) (lf 3424537))) (node (node (lf 88520954912905) (lf 117658683654230) (lf 88520954912905) (lf 88520954912905)) (node (lf 12027736546106338197510) (lf 136351522422880) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639378441600868452) (lf 909834883244310596) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3260743) (lf 1098969576328855590) (lf 3260743) (lf 3260743))) (node (node (lf 2392164) (lf 1116992771199516688) (lf 2392164) (lf 2392164)) (node (lf 61028331806795) (lf 1117005970708299854) (lf 61028331806795) (lf 61028331806795)) (node (lf 7986896951) (lf 1098993770618060882) (lf 7986896951) (lf 7986896951)) (node (lf 3228021) (lf 936849883469054008) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 9002902924058358759484) (lf 1204357)) (node (lf 1515657) (lf 117653784674320) (lf 1515657) (lf 1515657)) (node (lf 62127843434513) (lf 1117005965339394126) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926621122649) (lf 6789032397843495747592) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 5033271307) (lf 12080930844) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796967) (lf 83569326899224) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 1004413776973873164) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 7231871351402665394188) (lf 2023615) (lf 2023615))) (node (node (lf 1243008891927830546) (lf 1116999922186387510) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1423172670715281436) (lf 8322023470) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16040911015) (lf 882810541734133802) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 8707709960891962720276) (lf 3227943) (lf 3227943))) (node (node (lf 33537051025421) (lf 136347495825475) (lf 33537051025421) (lf 33537051025421)) (node (lf 128106595147913) (lf 100063075106870) (lf 128106595147913) (lf 128106595147913)) (node (lf 13577380161132323242064) (lf 1098986074036666436) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3342675) (lf 7305757427780161077298) (lf 3342675) (lf 3342675)))) (node (node (node (lf 172037) (lf 13086457872) (lf 8707755023276515573828) (lf 172037)) (node (lf 1400973) (lf 1116976278524887064) (lf 1400973) (lf 1400973)) (node (lf 14430134419) (lf 122605479125012) (lf 14430134419) (lf 14430134419)) (node (lf 136905641238713) (lf 7231889363602151653384) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15944059559941) (lf 8322048028) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653869361651925142) (lf 12080381980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 1004400583371014164) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 7305793435686459179020) (lf 3219847) (lf 3219847))) (node (node (lf 5838675991) (lf 117658683621440) (lf 5838675991) (lf 5838675991)) (node (lf 11806492703664705568800) (lf 100067638640694) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712016101) (lf 105015306551346) (lf 16712016101) (lf 16712016101)) (node (lf 3359031) (lf 9002947938064399990804) (lf 3359031) (lf 3359031))) (node (node (lf 1564833) (lf 1116976278524854288) (lf 1564833) (lf 1564833)) (node (lf 12175328519691862294538) (lf 1116994970223247418) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662515) (lf 936859779543466058) (lf 16443662515) (lf 16443662515)) (node (lf 3514795) (lf 9002947954557074407474) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 10939531280) (lf 1044942872669519940) (lf 4764917767)) (node (lf 63225878437907) (lf 6863008534118911098904) (lf 63225878437907) (lf 63225878437907)) (node (lf 65426915254355) (lf 860285394489851912) (lf 65426915254355) (lf 65426915254355)) (node (lf 138004951548090) (lf 7231970428395444469768) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 5301985295) (lf 10939760686) (lf 5301985295) (lf 5301985295)) (node (lf 136901614297241) (lf 7516717084) (lf 136901614297241) (lf 136901614297241)) (node (lf 8929278100447367282850) (lf 1044957719029415956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 9003056020057410568204) (lf 3375377) (lf 3375377))) (node (node (lf 31337759301653) (lf 13423370352) (lf 31337759301653) (lf 31337759301653)) (node (lf 1646789) (lf 13423247450) (lf 1646789) (lf 1646789)) (node (lf 16040943787) (lf 1044957721445335096) (lf 16040943787) (lf 16040943787)) (node (lf 3473729) (lf 9002857875967457067046) (lf 3473729) (lf 3473729))) (node (node (lf 6509830173) (lf 102266661453840) (lf 6509830173) (lf 6509830173)) (node (lf 15906513093) (lf 1117010363385823296) (lf 15906513093) (lf 15906513093)) (node (lf 16443662517) (lf 1062963874087403600) (lf 16443662517) (lf 16443662517)) (node (lf 3260781) (lf 8560172056890246201400) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1188959098322862084) (lf 89620398735384) (lf 1099005860212703320) (lf 1188959098322862084)) (node (lf 103916265447603) (lf 1116976278525181976) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108007568553853078) (lf 1062924286098661384) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056879) (lf 8560235080896750436360) (lf 1056879) (lf 1056879))) (node (node (lf 3422773267) (lf 12080513091) (lf 3422773267) (lf 3422773267)) (node (lf 94905178124558541550600218) (lf 136347764326428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443547845) (lf 891817740720455718) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 7674647256766074994708) (lf 3490077) (lf 3490077))) (node (node (lf 828750302635278484) (lf 117660831318102) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 113812943986823) (lf 136351522455672) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584211051) (lf 936856481008582724) (lf 7584211051) (lf 7584211051)) (node (lf 3195211) (lf 7231952432688632627242) (lf 3195211) (lf 3195211))) (node (node (lf 1368103) (lf 13422297104) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 13422559322) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130803) (lf 129749620555839) (lf 16712130803) (lf 16712130803)) (node (lf 3252619) (lf 8707809059874974351416) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 9003056044246666379320) (lf 155653)) (node (lf 1324114368627269638) (lf 8322023440) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 131405666967751) (lf 13422788704) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880247) (lf 134148203995224) (lf 16577880247) (lf 16577880247))) (node (node (lf 110511187370119) (lf 963859940656201752) (lf 110511187370119) (lf 110511187370119)) (node (lf 134702322573461) (lf 109961364111384) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526963769369) (lf 666609717040283660) (lf 66526963769369) (lf 66526963769369)) (node (lf 909375) (lf 8707908112678497615880) (lf 909375) (lf 909375))) (node (node (lf 10403094675) (lf 837769597188259894) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109995) (lf 12080381998) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274567) (lf 945860936248999974) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 7674674278363839266836) (lf 3473695) (lf 3473695))) (node (node (lf 1946378259) (lf 13087015002) (lf 1946378259) (lf 1946378259)) (node (lf 127007486173319) (lf 927841584031465526) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449731119) (lf 107758045659199) (lf 7449731119) (lf 7449731119)) (node (lf 3457359) (lf 7748515309948968140842) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1335435) (lf 10939293724) (lf 8707809062073997606972) (lf 1335435)) (node (lf 1400875) (lf 8322285584) (lf 1400875) (lf 1400875)) (node (lf 14027440328) (lf 117654187360342) (lf 14027440328) (lf 14027440328)) (node (lf 70926621024345) (lf 6789068426640514777096) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10403029131) (lf 4496818204) (lf 10403029131) (lf 10403029131)) (node (lf 65424767508503) (lf 1116976278794076184) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827031) (lf 1004418175020449804) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 9002812825677532119052) (lf 8658067521) (lf 8658067521))) (node (node (lf 10268876947) (lf 102265520865338) (lf 10268876947) (lf 10268876947)) (node (lf 1564735) (lf 6443188270) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 105014769680426) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 882786896731209748) (lf 3309867) (lf 3309867))) (node (node (lf 10478020867438799962132) (lf 136352529088632) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1044949476249747652) (lf 927843783054721082) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8255348851) (lf 936857586962661446) (lf 8255348851) (lf 8255348851)) (node (lf 3277145) (lf 7674728338052042227762) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221568645) (lf 107214597963792) (lf 8560199085085080240196) (lf 13221568645)) (node (lf 1941693) (lf 963853888912736280) (lf 1941693) (lf 1941693)) (node (lf 1728661) (lf 114362027860048) (lf 1728661) (lf 1728661)) (node (lf 1153058410315186360) (lf 7748434226463977652232) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1206980094170578948) (lf 10939269166) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 66524816023607) (lf 100059853537308) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 1004411578487455764) (lf 1925349) (lf 1925349)) (node (lf 3408135) (lf 8707745985290935238668) (lf 3408135) (lf 3408135))) (node (node (lf 10268893331) (lf 13087014976) (lf 10268893331) (lf 10268893331)) (node (lf 680003) (lf 102266661994554) (lf 680003) (lf 680003)) (node (lf 8255283307) (lf 1099000916571226162) (lf 8255283307) (lf 8255283307)) (node (lf 3277113) (lf 9003056024455457079316) (lf 3277113) (lf 3277113))) (node (node (lf 1826971) (lf 4295196688) (lf 1826971) (lf 1826971)) (node (lf 14027415749) (lf 13422510144) (lf 14027415749) (lf 14027415749)) (node (lf 16309182643) (lf 1044957722653294666) (lf 16309182643) (lf 16309182643)) (node (lf 3260771) (lf 9003056040948131495986) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11208302727) (lf 136352529055760) (lf 9003074065242245660740) (lf 11208302727)) (node (lf 102816619602099) (lf 819738702581776408) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426781003847) (lf 891817738707189768) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926889558077) (lf 9002857859474782650376) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 18143082815497) (lf 12080930880) (lf 18143082815497) (lf 18143082815497)) (node (lf 1116994424628740248) (lf 13422788636) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 860261) (lf 860280998456541222) (lf 860261) (lf 860261)) (node (lf 3391763) (lf 7231871355800711905300) (lf 3391763) (lf 3391763))) (node (node (lf 48929945329673) (lf 963883583041880142) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630279) (lf 113261778042958) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 882808887433527356) (lf 1941613) (lf 1941613)) (node (lf 3195205) (lf 8707745999584586399782) (lf 3195205) (lf 3195205))) (node (node (lf 6509830161) (lf 12080381968) (lf 6509830161) (lf 6509830161)) (node (lf 1941701) (lf 136347495825472) (lf 1941701) (lf 1941701)) (node (lf 1117027414004498612) (lf 1099000918584492112) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3441009) (lf 8707755016679445807160) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548871) (lf 3391869) (lf 7748515319844572790844) (lf 548871)) (node (lf 1035927981061849222) (lf 13422690320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8191291231262545068174) (lf 963883575995449422) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150697582724241866934) (lf 1062977070374420584) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13490004101) (lf 89620399128600) (lf 13490004101) (lf 13490004101)) (node (lf 134702859460757) (lf 7896134288639582126104) (lf 134702859460757) (lf 134702859460757)) (node (lf 67626072694859) (lf 882810539720867852) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105583) (lf 6936642381429482881036) (lf 2105583) (lf 2105583))) (node (node (lf 14161436819) (lf 927841589735833654) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150619963546) (lf 102258876825646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986798631) (lf 1044940128051331110) (lf 7986798631) (lf 7986798631)) (node (lf 3195173) (lf 7231970434992514236436) (lf 3195173) (lf 3195173))) (node (node (lf 3959644171) (lf 10939760730) (lf 3959644171) (lf 3959644171)) (node (lf 8486466154191170060422) (lf 100063880151094) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856946281) (lf 1044942878508122180) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260753) (lf 9002893906963499352106) (lf 3260753) (lf 3260753)))) (node (node (node (lf 872488965) (lf 10939482179) (lf 8707908141265799938108) (lf 872488965)) (node (lf 1342130966160039946) (lf 83565970948120) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 63227757748243) (lf 1117010363386036310) (lf 63227757748243) (lf 63227757748243)) (node (lf 113643749955258445950943288) (lf 666607517547266056) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13624270987) (lf 117660831105052) (lf 13624270987) (lf 13624270987)) (node (lf 65424633159703) (lf 113254932529180) (lf 65424633159703) (lf 65424633159703)) (node (lf 12987084341976450662432) (lf 1044940126306500620) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8657969249) (lf 8707691942095406694412) (lf 8657969249) (lf 8657969249))) (node (node (lf 12147957909) (lf 107214866874426) (lf 12147957909) (lf 12147957909)) (node (lf 516143) (lf 8322285614) (lf 516143) (lf 516143)) (node (lf 1621357445551800420) (lf 1004403883919212594) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440943) (lf 9002902902068126203924) (lf 3440943) (lf 3440943))) (node (node (lf 221199) (lf 83567178874896) (lf 221199) (lf 221199)) (node (lf 1044949476249731208) (lf 1116994970222854202) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986896947) (lf 1044943978019749958) (lf 7986896947) (lf 7986896947)) (node (lf 3490139) (lf 8707746006181656166450) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1006706695) (lf 13086752784) (lf 936856480538820676) (lf 1006706695)) (node (lf 61026049810471) (lf 819754098428919832) (lf 61026049810471) (lf 61026049810471)) (node (lf 2007237) (lf 127558314950719) (lf 2007237) (lf 2007237)) (node (lf 8389615707) (lf 6936804508817045258248) (lf 8389615707) (lf 8389615707))) (node (node (lf 1171471) (lf 113262784528430) (lf 1171471) (lf 1171471)) (node (lf 1405189058732695606) (lf 109963645501468) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1925351) (lf 936853735786283028) (lf 1925351) (lf 1925351)) (node (lf 3260681) (lf 7748569336651822268428) (lf 3260681) (lf 3260681))) (node (node (lf 12282159251) (lf 136352529055808) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 12080332864) (lf 1728707) (lf 1728707)) (node (lf 7449960491) (lf 1004410481391730744) (lf 7449960491) (lf 7449960491)) (node (lf 3506491) (lf 6936804525309719674918) (lf 3506491) (lf 3506491))) (node (node (lf 1564815) (lf 7516422160) (lf 1564815) (lf 1564815)) (node (lf 1663173) (lf 13422788672) (lf 1663173) (lf 1663173)) (node (lf 13724936103172250681444) (lf 945870283775557712) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3211625) (lf 8560136028093227171896) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13356032135) (lf 107212584484888) (lf 945870276863344720) (lf 13356032135)) (node (lf 133603213615283) (lf 9150422813661565763608) (lf 133603213615283) (lf 133603213615283)) (node (lf 103367511432038939215052822) (lf 936853734980976648) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658419772) (lf 882780299661443080) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10035389081661512728584) (lf 117659825102934) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 67624059232307) (lf 1117005965339246620) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852564549) (lf 860288695038050342) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 6789167512429386874900) (lf 3277077) (lf 3277077))) (node (node (lf 84628054252200188107210772) (lf 113262784806990) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 56630687883271) (lf 12080513114) (lf 56630687883271) (lf 56630687883271)) (node (lf 1639371844329750628) (lf 891820491177246788) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3342661) (lf 9002947947960004640806) (lf 3342661) (lf 3342661))) (node (node (lf 1400995) (lf 100059853537296) (lf 1400995) (lf 1400995)) (node (lf 1062963874826322060) (lf 113263120171086) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 8121147479) (lf 1044957723190165586) (lf 8121147479) (lf 8121147479)) (node (lf 3539313) (lf 8707773031077955321912) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 9518817189505810874372) (lf 3359103) (lf 9002893916859104002108) (lf 9518817189505810874372)) (node (lf 12416508041) (lf 113256140750864) (lf 12416508041) (lf 12416508041)) (node (lf 1712209) (lf 963883578277150798) (lf 1712209) (lf 1712209)) (node (lf 66528440393785) (lf 1099008059235991647) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1006739467) (lf 89620399226904) (lf 1006739467) (lf 1006739467)) (node (lf 1098981675319574676) (lf 963853889584152600) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12765696389844703002650) (lf 1004411577950584844) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056431) (lf 8559955859918876213260) (lf 2056431) (lf 2056431))) (node (node (lf 15944596496389) (lf 100066497790006) (lf 15944596496389) (lf 15944596496389)) (node (lf 68723839311931) (lf 6442975278) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 1098983323579875366) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 7748479269057321205780) (lf 3326245) (lf 3326245))) (node (node (lf 102264984453258) (lf 136352529055840) (lf 102264984453258) (lf 102264984453258)) (node (lf 110514274869385) (lf 109963377606710) (lf 110514274869385) (lf 110514274869385)) (node (lf 111225898279995991999184976) (lf 1062957277017636932) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3195219) (lf 7305739413381651562546) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1409392645) (lf 89620398407696) (lf 7748524331441874059332) (lf 1409392645)) (node (lf 15771984011) (lf 109961363554328) (lf 15771984011) (lf 15771984011)) (node (lf 12470512451469747699730) (lf 8322416736) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955257345633878072) (lf 7231871349203642138632) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7453250302387237781643) (lf 13087146012) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617327796375) (lf 102266661453852) (lf 100617327796375) (lf 100617327796375)) (node (lf 876645) (lf 860278798225293332) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 7748479264659274694668) (lf 3162371) (lf 3162371))) (node (node (lf 1677910035) (lf 13423370304) (lf 1677910035) (lf 1677910035)) (node (lf 11806492703664705601592) (lf 100067638247478) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136904835915977) (lf 1004411580500721714) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162419) (lf 936830092259754004) (lf 3162419) (lf 3162419))) (node (node (lf 1319067) (lf 83568923705360) (lf 1319067) (lf 1319067)) (node (lf 12175328519692063694914) (lf 109963646042170) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577896691) (lf 1062972120894373958) (lf 16577896691) (lf 16577896691)) (node (lf 3440993) (lf 9002920932959310135346) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617368583) (lf 117658683621392) (lf 945863679793578052) (lf 2617368583)) (node (lf 1466419) (lf 98966247833624) (lf 1466419) (lf 1466419)) (node (lf 134154513055892) (lf 860278797419986952) (lf 134154513055892) (lf 134154513055892)) (node (lf 8255135803) (lf 828737104132898824) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301723147) (lf 13087146030) (lf 5301723147) (lf 5301723147)) (node (lf 12416639157) (lf 13422297116) (lf 12416639157) (lf 12416639157)) (node (lf 1990891) (lf 105013293285396) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 1062926485121859596) (lf 3244301) (lf 3244301))) (node (node (lf 14429905047) (lf 13423370330) (lf 14429905047) (lf 14429905047)) (node (lf 1459221259480481796) (lf 12080611392) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040960235) (lf 1004418177973239864) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 7231970444888118886438) (lf 3375425) (lf 3375425))) (node (node (lf 2214830105) (lf 136347495284752) (lf 2214830105) (lf 2214830105)) (node (lf 1663117) (lf 1117005965339246656) (lf 1663117) (lf 1663117)) (node (lf 1675407239156768868) (lf 122609505861712) (lf 1675407239156768868) (lf 1675407239156768868)) (node (lf 3178861) (lf 7674728341350577111096) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13745036271621) (lf 819744752580083736) (lf 1044950569250914386) (lf 13745036271621)) (node (lf 8929043885775664726162) (lf 963853888912883736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951430) (lf 1044940126038065160) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020102025498824900668) (lf 909801897425715208) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 3422724115) (lf 12080382019) (lf 3422724115) (lf 3422724115)) (node (lf 67623924949035) (lf 8322285596) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443580645) (lf 882796790993641510) (lf 16443580645) (lf 16443580645)) (node (lf 3490073) (lf 8560054943508725055508) (lf 3490073) (lf 3490073))) (node (node (lf 101715094446217) (lf 117660831137878) (lf 101715094446217) (lf 101715094446217)) (node (lf 12027736550504384708614) (lf 12080611424) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941739) (lf 1004413780731969604) (lf 1941739) (lf 1941739)) (node (lf 3293511) (lf 9003074048749571244070) (lf 3293511) (lf 3293511))) (node (node (lf 19596607492) (lf 102258876825616) (lf 19596607492) (lf 19596607492)) (node (lf 44535523139599) (lf 117661166731350) (lf 44535523139599) (lf 44535523139599)) (node (lf 7986798679) (lf 1099000918718709842) (lf 7986798679) (lf 7986798679)) (node (lf 3277173) (lf 8560226100085774745656) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 7748542341442337062972) (lf 1597573)) (node (lf 1908921) (lf 117654187327504) (lf 1908921) (lf 1908921)) (node (lf 62128917192721) (lf 113258019946574) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926621122617) (lf 7231754255613330292744) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5033287691) (lf 13087703068) (lf 5033287691) (lf 5033287691)) (node (lf 31339772796951) (lf 1116976278525394968) (lf 31339772796951) (lf 31339772796951)) (node (lf 794719) (lf 936853735249412108) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 7231889365801174908940) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1243006692703223812) (lf 100066497888310) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1423205656265465914) (lf 13422559278) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16577781959) (lf 1004410480452206634) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 7305793440084505690132) (lf 3309863) (lf 3309863))) (node (node (lf 18143888187405) (lf 136352529055856) (lf 18143888187405) (lf 18143888187405)) (node (lf 128107132035269) (lf 1116992771199860790) (lf 128107132035269) (lf 128107132035269)) (node (lf 13577380161132323209296) (lf 1098986069003329604) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3424599) (lf 8560136024794692288562) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630683653) (lf 13086605328) (lf 9002902928456405270596) (lf 4630683653)) (node (lf 1941675) (lf 83571205439512) (lf 1941675) (lf 1941675)) (node (lf 16309182611) (lf 122606687084582) (lf 16309182611) (lf 16309182611)) (node (lf 1153058410315284712) (lf 765686709349597192) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9887580933094851559428) (lf 12080930862) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 12080513052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942187) (lf 1004403881905946644) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 7674728317161321299980) (lf 3285391) (lf 3285391))) (node (node (lf 3691175955) (lf 117660831105088) (lf 3691175955) (lf 3691175955)) (node (lf 1597507) (lf 1116992775226589238) (lf 1597507) (lf 1597507)) (node (lf 15638241481) (lf 1044957721042681906) (lf 15638241481) (lf 15638241481)) (node (lf 3424567) (lf 1044916484390453268) (lf 3424567) (lf 3424567))) (node (node (lf 1826977) (lf 83571205406736) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 102262903799866) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880275) (lf 945866978798223434) (lf 16577880275) (lf 16577880275)) (node (lf 3539297) (lf 8560235103986494619698) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4765048839) (lf 13087014928) (lf 1062957271447437380) (lf 4765048839)) (node (lf 1378133375436873746) (lf 900819991233216536) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 48934106587159) (lf 1004403881100640264) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727732084845) (lf 7748479262460251439112) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13892706443) (lf 100067639058486) (lf 13892706443) (lf 13892706443)) (node (lf 12416622745) (lf 136347495432220) (lf 12416622745) (lf 12416622745)) (node (lf 1876069) (lf 1062954525352886292) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 9003074034455920082956) (lf 3408145) (lf 3408145))) (node (node (lf 48929945346069) (lf 136352865214584) (lf 48929945346069) (lf 48929945346069)) (node (lf 15369576645) (lf 13423247456) (lf 15369576645) (lf 15369576645)) (node (lf 16846250187) (lf 1062950674377728056) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 7305793449980110340134) (lf 3506497) (lf 3506497))) (node (node (lf 2214797329) (lf 12080119824) (lf 2214797329) (lf 2214797329)) (node (lf 14027366541) (lf 136347495645248) (lf 14027366541) (lf 14027366541)) (node (lf 16712114405) (lf 1062963868517261392) (lf 16712114405) (lf 16712114405)) (node (lf 3309933) (lf 8707746009480191049784) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1188963496369373188) (lf 83567380529176) (lf 1099008059235991640) (lf 1188963496369373188)) (node (lf 101716973740181) (lf 83571205734424) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 1098983321566609416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007727) (lf 9002956938666584981512) (lf 1007727) (lf 1007727))) (node (node (lf 5570256915) (lf 13087703152) (lf 5570256915) (lf 5570256915)) (node (lf 103916399648939) (lf 100067638165550) (lf 103916399648939) (lf 103916399648939)) (node (lf 1099008067021611204) (lf 1004411579695415334) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522845) (lf 801722103438393364) (lf 3522845) (lf 3522845))) (node (node (lf 828746454143238280) (lf 1117010366271782998) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 127008023060679) (lf 837769590544482358) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211047) (lf 1004417079266902084) (lf 7584211047) (lf 7584211047)) (node (lf 3260747) (lf 828755795830571050) (lf 3260747) (lf 3260747))) (node (node (lf 30239724199943) (lf 113254932676624) (lf 30239724199943) (lf 30239724199943)) (node (lf 43435743043599) (lf 13422690394) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130791) (lf 129755190755416) (lf 16712130791) (lf 16712130791)) (node (lf 3375481) (lf 1044936275599753272) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 9003074058645175894072) (lf 548869)) (node (lf 1324114369164140550) (lf 113263120072720) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 114912858267791) (lf 136352864600176) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577781975) (lf 134155384815704) (lf 16577781975) (lf 16577781975))) (node (node (lf 13490004103) (lf 963877532842246168) (lf 13490004103) (lf 13490004103)) (node (lf 103916265447573) (lf 109961364242456) (lf 103916265447573) (lf 103916265447573)) (node (lf 1549304248956297302) (lf 1004384090159480844) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 115457138689183988937637950) (lf 9003056017858387312648) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013707411) (lf 100066497396790) (lf 12013707411) (lf 12013707411)) (node (lf 7010609527555859234970) (lf 12080611374) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274535) (lf 1004418176765280294) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 8560117993903508357140) (lf 3490079) (lf 3490079))) (node (node (lf 3959660571) (lf 10939662426) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489772093634) (lf 100062001102902) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943823) (lf 107764958036036) (lf 16040943823) (lf 16040943823)) (node (lf 3490127) (lf 882798991359115306) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335443) (lf 10939293742) (lf 1044938474623008828) (lf 1335443)) (node (lf 32438747488267) (lf 136347495825424) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728595) (lf 1117010363385856086) (lf 1728595) (lf 1728595)) (node (lf 70926621024313) (lf 6936642379230459625480) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 11476770955) (lf 13086752796) (lf 11476770955) (lf 11476770955)) (node (lf 30239992635415) (lf 12079972380) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827023) (lf 76971720040460) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 7231952416195958210572) (lf 8658034801) (lf 8658034801))) (node (node (lf 12147925139) (lf 102265520914490) (lf 12147925139) (lf 12147925139)) (node (lf 532543) (lf 7516930094) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 1044940128319766570) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326251) (lf 8560172037099036901396) (lf 3326251) (lf 3326251))) (node (node (lf 10478020867438799962124) (lf 83564762955792) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 936859236700815496) (lf 102260621705274) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7852679251) (lf 1004417079401119814) (lf 7852679251) (lf 7852679251)) (node (lf 3293529) (lf 7748515314347014651954) (lf 3293529) (lf 3293529)))) (node (node (node (lf 10000375941) (lf 102265520603152) (lf 8707773037675025088580) (lf 10000375941)) (node (lf 1941645) (lf 83569326538776) (lf 1941645) (lf 1941645)) (node (lf 16443400389) (lf 122609640030271) (lf 16443400389) (lf 16443400389)) (node (lf 1153058410180968632) (lf 801715506368626696) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1206980094371930116) (lf 4496818222) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 66524279136281) (lf 109963377033244) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 909808494965243924) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 9002893890470824935436) (lf 3178761) (lf 3178761))) (node (node (lf 10268893319) (lf 10939662400) (lf 10268893319) (lf 10268893319)) (node (lf 1614019) (lf 13423247424) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 846777891391242296) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 9003074038853966594068) (lf 3359035) (lf 3359035))) (node (node (lf 1237135) (lf 13422002192) (lf 1237135) (lf 1237135)) (node (lf 1712331) (lf 13422559296) (lf 1712331) (lf 1712331)) (node (lf 2007157) (lf 1062960569982378058) (lf 2007157) (lf 2007157)) (node (lf 3309923) (lf 9003074055346641010738) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355786375) (lf 10939760656) (lf 1044943972181147718) (lf 13355786375)) (node (lf 100617462112403) (lf 819738703387082776) (lf 100617462112403) (lf 100617462112403)) (node (lf 47834326425623) (lf 1004411577682149384) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926889492541) (lf 7305793433487435923464) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 44531361882121) (lf 12080144448) (lf 44531361882121) (lf 44531361882121)) (node (lf 1531963) (lf 963883575726948380) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 1004396186532397094) (lf 7852630117) (lf 7852630117)) (node (lf 3178773) (lf 7674593213570546450452) (lf 3178773) (lf 3178773))) (node (node (lf 48932092846101) (lf 113260637192270) (lf 48932092846101) (lf 48932092846101)) (node (lf 56630687948871) (lf 113261778174030) (lf 56630687948871) (lf 56630687948871)) (node (lf 68727060930667) (lf 1004410481660166204) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227973) (lf 9002893904764476096550) (lf 3227973) (lf 3227973))) (node (node (lf 6510092321) (lf 12080513040) (lf 6510092321) (lf 6510092321)) (node (lf 1613965) (lf 8322416704) (lf 1613965) (lf 1613965)) (node (lf 2023543) (lf 115461539430482) (lf 2023543) (lf 2023543)) (node (lf 3457393) (lf 9002902921859335503928) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 882808886963765308) (lf 155659)) (node (lf 1515687) (lf 136352864600080) (lf 1515687) (lf 1515687)) (node (lf 8781650092566125297806) (lf 963883576398102606) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2039929) (lf 1099005865245966440) (lf 2039929) (lf 2039929))) (node (node (lf 13490135177) (lf 107212585173016) (lf 13490135177) (lf 13490135177)) (node (lf 846777897163571348) (lf 927825092565123096) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 50033349713947) (lf 882782499154460684) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105567) (lf 7231790286609372577804) (lf 2105567) (lf 2105567))) (node (node (lf 7748434236364146507923) (lf 100066497609782) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 927843783054671918) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 1044957720237375526) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 7305757411287486660628) (lf 3227941) (lf 3227941))) (node (node (lf 6107389979) (lf 10939662432) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489704943750) (lf 109963377377334) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 70926084186217) (lf 1044942872669577284) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293521) (lf 7674755355251759988778) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409359877) (lf 10939531331) (lf 9003056046445689634876) (lf 1409359877)) (node (lf 1342130966965346314) (lf 819738698689249304) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 63228026183699) (lf 117656066588758) (lf 63228026183699) (lf 63228026183699)) (node (lf 113643749955258445950812216) (lf 8559955857719852957704) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11476885643) (lf 10939482140) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 6442827804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450596896) (lf 1044957718492545036) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8657969217) (lf 9002839847275296391180) (lf 8657969217) (lf 8657969217))) (node (node (lf 12147925125) (lf 1116994973108994106) (lf 12147925125) (lf 12147925125)) (node (lf 1564859) (lf 8322416686) (lf 1564859) (lf 1564859)) (node (lf 1621361843598311524) (lf 846774592856358962) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3457327) (lf 7674755343157132083220) (lf 3457327) (lf 3457327))) (node (node (lf 778267) (lf 109961363521552) (lf 778267) (lf 778267)) (node (lf 1663051) (lf 102262903406650) (lf 1663051) (lf 1663051)) (node (lf 8255332435) (lf 1044957722384859206) (lf 8255332435) (lf 8255332435)) (node (lf 3318163) (lf 9002893911361545863218) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 13423370256) (lf 8560226106682844512324) (lf 1543577607)) (node (lf 11142328850567594852390) (lf 98966247571480) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1613973) (lf 860264503768612872) (lf 1613973) (lf 1613973)) (node (lf 8389615675) (lf 7231952413996934955016) (lf 8389615675) (lf 8389615675))) (node (node (lf 3154255887) (lf 10939482158) (lf 3154255887) (lf 3154255887)) (node (lf 11511308769138242404376) (lf 102261024309276) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1990887) (lf 936830092729516052) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 936825694213242892) (lf 3293449) (lf 3293449))) (node (node (lf 14429642899) (lf 10939760704) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 12080382016) (lf 1613893) (lf 1613893)) (node (lf 8255266891) (lf 1004411580903374904) (lf 8255266891) (lf 8255266891)) (node (lf 3522875) (lf 7231952430489609371686) (lf 3522875) (lf 3522875))) (node (node (lf 1826959) (lf 8321728528) (lf 1826959) (lf 1826959)) (node (lf 15906463941) (lf 963883575726948416) (lf 15906463941) (lf 15906463941)) (node (lf 1675407239156768882) (lf 945870277333106768) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3228009) (lf 9002857885863061717048) (lf 3228009) (lf 3228009)))) (node (node (node (lf 7305658333200028598407) (lf 89620398587928) (lf 1044949469739286608) (lf 7305658333200028598407)) (node (lf 133603213631667) (lf 837753101896597528) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 1004418174752014344) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227619388) (lf 8560172030501967134728) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1204243) (lf 117660831875158) (lf 1204243) (lf 1204243)) (node (lf 33539064422427) (lf 117654187327516) (lf 33539064422427) (lf 33539064422427)) (node (lf 958565) (lf 1004403883113906214) (lf 958565) (lf 958565)) (node (lf 3293461) (lf 6936741465019331723284) (lf 3293461) (lf 3293461))) (node (node (lf 84628054252200188107210760) (lf 1117005970372755534) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12027736550504854511682) (lf 12080611418) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639378441600868458) (lf 1004411581708681284) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162439) (lf 1044926379995103270) (lf 3162439) (lf 3162439))) (node (node (lf 1466531) (lf 109963377033232) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 113263120220238) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 1062972121699680338) (lf 8121147447) (lf 8121147447)) (node (lf 3178869) (lf 9002920936257845018680) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 7453376421863937851452) (lf 1106053)) (node (lf 15637880999) (lf 1117005965339246608) (lf 15637880999) (lf 15637880999)) (node (lf 62128917192783) (lf 113256140849230) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528440295481) (lf 1099008066416705644) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1812045835) (lf 107212585271320) (lf 1812045835) (lf 1812045835)) (node (lf 1098981675520925844) (lf 963853890657894424) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 12765696389844702937114) (lf 909832137485139980) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2023663) (lf 8707529812508821061644) (lf 2023663) (lf 2023663))) (node (node (lf 10182728842672787832836) (lf 107214598438966) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723570860061) (lf 7516717102) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257831) (lf 1098969576328912934) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 846758099712180244) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 10939760736) (lf 15944730714125) (lf 15944730714125)) (node (lf 128107132035271) (lf 927841585239539766) (lf 128107132035271) (lf 128107132035271)) (node (lf 13577380161132323242088) (lf 1062957271447494724) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277139) (lf 9002839868166017318962) (lf 3277139) (lf 3277139)))) (node (node (node (lf 106501) (lf 107212584452112) (lf 891820484265033796) (lf 106501)) (node (lf 1053944578863022218) (lf 963853888912588824) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512453668770955282) (lf 136347764326512) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905775554793) (lf 747672310840082440) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1155085) (lf 136352529055772) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 12080119836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942181) (lf 1004393986301149204) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 846753701665669132) (lf 3187075) (lf 3187075))) (node (node (lf 1677910023) (lf 113260637044800) (lf 1677910023) (lf 1677910023)) (node (lf 96718788228421268288241696) (lf 109963378065462) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016103) (lf 936853737799548978) (lf 16712016103) (lf 16712016103)) (node (lf 3227955) (lf 8560226080294565445652) (lf 3227955) (lf 3227955))) (node (node (lf 1319063) (lf 83569326358544) (lf 1319063) (lf 1319063)) (node (lf 12175256455500754599946) (lf 102261024571450) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846332147) (lf 1099000917913403462) (lf 16846332147) (lf 16846332147)) (node (lf 3473761) (lf 936846584934170674) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4764852231) (lf 117660831105040) (lf 8560235113882099269700) (lf 4764852231)) (node (lf 32439284424723) (lf 98966247964696) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761367) (lf 1004393985495842824) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 8707691939896383438856) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154239495) (lf 136350381572142) (lf 3154239495) (lf 3154239495)) (node (lf 12416639129) (lf 113254932676636) (lf 12416639129) (lf 12416639129)) (node (lf 1925315) (lf 122605479329812) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 1098955282677694476) (lf 3293453) (lf 3293453))) (node (node (lf 1253401) (lf 13423108192) (lf 1253401) (lf 1253401)) (node (lf 1459221259480481796) (lf 113263120908366) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 105015709204536) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 7305757421183091310630) (lf 3408193) (lf 3408193))) (node (node (lf 2214830097) (lf 8321875984) (lf 2214830097) (lf 2214830097)) (node (lf 15906463885) (lf 113258019799104) (lf 15906463885) (lf 15906463885)) (node (lf 16712114419) (lf 1044949475577888848) (lf 16712114419) (lf 16712114419)) (node (lf 3195245) (lf 7748515317645549535288) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9739988966106397196292) (lf 878301993096364056) (lf 9003074072938827055186) (lf 9739988966106397196292)) (node (lf 8929061900174174208146) (lf 83569326686232) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 999917328870719638) (lf 1044957718224109576) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056891) (lf 936823495189987336) (lf 1056891) (lf 1056891))) (node (node (lf 5570207763) (lf 13087703136) (lf 5570207763) (lf 5570207763)) (node (lf 67623924949019) (lf 136347495825436) (lf 67623924949019) (lf 67623924949019)) (node (lf 15638241477) (lf 882810541465698342) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 7231925398996240449556) (lf 3375389) (lf 3375389))) (node (node (lf 6789122479188201341064) (lf 117660831187030) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 118211393167559) (lf 136351522422896) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941733) (lf 936856480001851455) (lf 1941733) (lf 1941733)) (node (lf 3342663) (lf 7231925411090868355114) (lf 3342663) (lf 3342663))) (node (node (lf 19596607492) (lf 109963645501456) (lf 19596607492) (lf 19596607492)) (node (lf 61028331806791) (lf 117661166862422) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986798647) (lf 127556167467096) (lf 7986798647) (lf 7986798647)) (node (lf 3309941) (lf 8707800052675719594040) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 7748569363040101335100) (lf 1138823)) (node (lf 1908873) (lf 117655261069328) (lf 1908873) (lf 1908873)) (node (lf 1513271053890756686) (lf 1117005965339525198) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 66528306077785) (lf 630578720528236552) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 2885902347) (lf 100066497314844) (lf 2885902347) (lf 2885902347)) (node (lf 65424767508531) (lf 83570400690200) (lf 65424767508531) (lf 65424767508531)) (node (lf 778331) (lf 936825694683004940) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 6936777489418304241676) (lf 8658067577) (lf 8658067577))) (node (node (lf 1243008891726479364) (lf 102265520652346) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1423205656064114716) (lf 13422788654) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16577781927) (lf 891817740988891178) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 7453367392674450538516) (lf 3326247) (lf 3326247))) (node (node (lf 33537319477261) (lf 10939760752) (lf 33537319477261) (lf 33537319477261)) (node (lf 114912455598217) (lf 1116992771199991862) (lf 114912455598217) (lf 114912455598217)) (node (lf 13577380161132188991568) (lf 1099000917779185732) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3490135) (lf 8707709977384637136946) (lf 3490135) (lf 3490135)))) (node (node (node (lf 565253) (lf 12080930832) (lf 7674755369545411149892) (lf 565253)) (node (lf 15906349227) (lf 98966247424024) (lf 15906349227) (lf 15906349227)) (node (lf 1089988771729391762) (lf 105014501302310) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9445854497302812360888) (lf 9002776794681489833992) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 9887580933094851559428) (lf 13087703086) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653868811560468630) (lf 136351522422812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942147) (lf 1004406080929234964) (lf 942147) (lf 942147)) (node (lf 3293443) (lf 7748515293456293724172) (lf 3293443) (lf 3293443))) (node (node (lf 5838659603) (lf 10939482176) (lf 5838659603) (lf 5838659603)) (node (lf 565315) (lf 100067638738998) (lf 565315) (lf 565315)) (node (lf 16712016073) (lf 1062954527366152242) (lf 16712016073) (lf 16712016073)) (node (lf 3506487) (lf 1062930883168370708) (lf 3506487) (lf 3506487))) (node (node (lf 1269911) (lf 3087237136) (lf 1269911) (lf 1269911)) (node (lf 15772278987) (lf 1116994970491748410) (lf 15772278987) (lf 15772278987)) (node (lf 16577880243) (lf 1004418179181199434) (lf 16577880243) (lf 16577880243)) (node (lf 3162467) (lf 1062947375842787378) (lf 3162467) (lf 3162467)))) (node (node (node (lf 79187223900077411688054791) (lf 10939662352) (lf 1098986069003272260) (lf 79187223900077411688054791)) (node (lf 1378164162030911539) (lf 7600878297068635340824) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 65426915254343) (lf 882810539452432392) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727732084797) (lf 846751502642413576) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 13892706439) (lf 100067638272054) (lf 13892706439) (lf 13892706439)) (node (lf 16711622837) (lf 13422559260) (lf 16711622837) (lf 16711622837)) (node (lf 7315726437) (lf 1062972117538930708) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 6567788569145960087572) (lf 3457297) (lf 3457297))) (node (node (lf 31337759301641) (lf 13423108220) (lf 31337759301641) (lf 31337759301641)) (node (lf 13490495621) (lf 13423247472) (lf 13490495621) (lf 13490495621)) (node (lf 16846250155) (lf 1098979471933562936) (lf 16846250155) (lf 16846250155)) (node (lf 3522881) (lf 7674728331454972461094) (lf 3522881) (lf 3522881))) (node (node (lf 4362346521) (lf 13423247376) (lf 4362346521) (lf 4362346521)) (node (lf 1941713) (lf 7516979264) (lf 1941713) (lf 1941713)) (node (lf 136905641205941) (lf 1062972121565462608) (lf 136905641205941) (lf 136905641205941)) (node (lf 3342701) (lf 9002893914660080746552) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1188963496839159814) (lf 107212584779800) (lf 9003074085033454960744) (lf 1188963496839159814)) (node (lf 134702591025331) (lf 927851484602286104) (lf 134702591025331) (lf 134702591025331)) (node (lf 66526963769431) (lf 1098953083654496264) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007679) (lf 1044909887320686600) (lf 1007679) (lf 1007679))) (node (node (lf 5570453523) (lf 12080930940) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648923) (lf 102266661453870) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892455) (lf 909832139229970470) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 9002812830075578630164) (lf 3359007) (lf 3359007))) (node (node (lf 828750302635278472) (lf 1117010368419266646) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 118210990497927) (lf 9150422830154240180278) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211023) (lf 945863679390810175) (lf 7584211023) (lf 7584211023)) (node (lf 3293515) (lf 7231970447087142141994) (lf 3293515) (lf 3293515))) (node (node (lf 56628540203047) (lf 6442975248) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929465358) (lf 136352864600154) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130775) (lf 129749620613208) (lf 16712130775) (lf 16712130775)) (node (lf 3424633) (lf 1062950674377670712) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p27284 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20243a14707900e1c1a35ac8070d691e4e40387928d0f207434347c990421a1a3e3c8190d0d1f1640f86868f83206c34347bf902a1a1a260c7c509811c263e084c08e0f1efc26047058f921302381c7c7098106ce38381b28dff1c140d946e58e1206ca362c70303651afe37f81b282031b94080405f8d8a017a00ac6bf00291ae635c80148d6b1ad400a516189ce07e217cc32905f10bee19482fa8933127c24c4495893e1252235c4a108d511b6250846c8803128c20043b786860eda1ddc34307750ed61a183b4886f0d1421b44ad893a12b2255c49d0955451e0f39146a2531294894513b83da44ea88ec1e5223943d635890f4a24b154c89251098b8a4422863c33f218d457e27590d0a1e70ca487950ef868243ba850c32f2141104e253841287870d2c1e1440d894e1032205c4a708151046253841085730cc415c42bd86620af215fc331057d0c3e197830e86130cbc1844307865e0c1a106c1eb041909c60f7827084eb07bc13a443f869a10fa1c6c349071911f6252847c88f7129423d4479894a11e215bc331056d0aee19882ba84f307bc13c427383de09ca13bc1ef04ed08de0f68236871f0d241c7438b86920e2a1c3c349070d0e261a4838888eb129423a4477894a11da8a5c3492295452616d9148a183129486050cf8662433a8aec4f50bc9456e0b691598f6a1bce40086f28e031c040d95157807a0d628aac0f706ad1e7e3dd879e8e7b200439e5153807a45462e883590ed61fda8a7c0f506ad4536032806d0751452e0368521071d4526198860102920aea8a3c49d0d6212b28a2c1d90626061c0d2514383b61ef40d286fd8ec21bf2258c49d096145061988149056d44fe3da87ff90021ffa1abc33f007a047438d8356a27b0d341a38454a2770d2c2b084da86170cbc18547278a920264260822d0f92147e3a987268a37147c28d869ca2731414029852f00fa1f44367c7af0d9d42b62ce8729a15a1ca289bc0cf04a51b0e28685ad0552130410386c30f910c36197830ca26b11642455133813208ba898c3ad210e0ea2897c4830902300a59ecb3d02d605947454b3d9d52058c7494a5989c60d5a526ca4d14b22cd41648b3c94b30b0c1638b52949b296452682c5149d44b634986890c8944ae350866ea253052c23c477f8686154c3bf912486ab00e41aa5127865e16dc2dd8308a24b028411746b789d2152419f809900721ada3b5c7af0ed5448e0da81bf02fd1f0e07b803b21861c8e85b811c8ddf1ebc37741f78e2207da38dc76d0de31d4c37846df899a133c32d45f3883a0794356849d0b020cb406782e70f621edc40b87e90dfe1ca440a86df0fce448412980eb01da166c2ce82250a0e014404c802d0a92137c11787250e461ebc3fd86bf0f861c6c00a84c1040e04f42f981b30d0e060c324830ca243160419680cf04a1447e3528336a23b1274356841d095d446e19f835589d20d5288cc03103f1438e27390e2a22f13ac2a4809921a208b488ad0a70e15444e1a484a7094a0e3a888c16b02ca3c0a887c16502394436050822ca217106c0604735900e1cd20c0c4ef09d641920bec17d036e0602884c10d087d0abe19582aea20f191c3b250f5864e43d2882c03306a9440e40b8728a2031ecc37cc80f0df143fe356849d0afe100487ec59d215a1e0a87dc189092d43e624e81e721ea12bc87bc75d0f731eec3dc50f583ce0cea879c655031e0be229ac5350c79437e26090df0ae143c627281f6a1df143c02e8374a1db07d4875c07b0d931c34323c8090d91190e323868b0c8543a63ec870ea1cf00b407380c0a1cb091c7544351867e0d42871c6690ae1438626090df8faa201c3df50dd889e3f62868c03703f11b062a3856c89bb434438986c10ed61372868c03f21a10d6619f8358a1b715242b650d986aa15c43b3c7670fb31fec3ec50d787a23fa286ac6690ba5434e3b586c10e431c4c0fa44dd807e0cfc26e83568d7b1af43fa85d28d6f08bc39086b70ec60d62868c4dd03f1433e305815505751de63bc88070ec5433610f8e54a19700e427881f4a19305cc0b881d0a18f13b401e8358a18b03dc08f50c389de07e2860c60b02aa11e285fc1db036612b437f88170f6142f61a285a701ee10da85dc1f92173047c85bc7110ddb1f8437650b583661eac4078700a16718dc31c869c8ffb04ec2f6816f0c661cee37a87bb100515ce19581390bde0ac4319873b102e1ff22b7c573096a15ba74bc3d1079e3a5a854c16b0c4626ea850c6590611041625c852c8207041408181d0a10b0b1429747178a5e42a438b471f83de0a148424007800e000c850440f894e103a361c6c30e3d42c638e87758f5e1dd2857c6870b3a2054856c8170fc542ae40387788edf1adc3b750a9900e1f2a853c8070e4142963b8877aa13f152484f47978d7a1e5a851c00700021f3628283728d771aec3e647398d7a1ce23b8c6bb0ee142862a383b8a13f1f542b8477f87721dfc392509d8ef2201c3ea509b8d42167238cc8090e311dfe360877ea133201c38b47418e2e201c3a047378e6e425e3fd8722a12b141c29750938f6e42463f486dea11f053c0a9802aa11b05440a6802a828f051c0a2802aa117033c07650898e8e205c4054339864e0ce2843c38d08460e3a842c1070b7609d21a9c33f06a5420e018803b006e3862840c1e7066d) (q (ReplayFast.packedGroup 6 0x1a6c2298d151a1218f430f89e8a16f047485b90f0a4e3183c172452b8ada12e42954d0387b20f94681526f8a0a014c1ba4d039a223434681859116bd498e931926d19ee49bc93889e8a4e700ec92d527199da07240dd8d0902f6188c2298d14a4df072434881bb0d3605ec2298640a4db13c4923526b807e0d4a933c5b301fe10d2931cced06622934933853f24c549a60b3811ca4cf0cc46768a4d24cb1a4434d8644a4c70cc4930cb3714a20b0c5a3525f8ba249763f08710a4b704740fbc6ed03ed4966197833101de03d41388ce8a4af13bc2d492558ba2494e3fc92518e2a07e2927c2e1025a05ea926c5810b3548d62419234a4970ca432787bea4931abc8c2c1e323092fc63af87c8940f2fc45038bef0836282a503c41d082e281a5f8ca0d17e210646005247807e434e8698350a3a3170c8e852458c9e19c2921c03b03e10ffe06d83fe89831e5c2605241806213bc91fc07d247b1b240fc523b86b60eb291cc187246f193c17c5235827617b423552338e2a1c12918c2550b8e0a52917d08d0056099c15d522d84d60c2a915c5ef058e18b2914cc07082e2fca913c48508fe11d45405225858e488e09c85ef0561488691090030c4641fa910c61f0c52401a90fca85225f44bc5fa521d8afe1efa90dc15508f948663269136a42f48545fc84851501485623f8481151146de2f6862e82df1aa40f0848502dd307e352864d236d285e50b8c33144e106460f4a17942e107420d8c1a942f288c20b8a16a31b03748c65213883a300a908c2fb241f1d243ab518383ce460a906c1e322421abc88187550675482e092812b005548268ed80eaa40f13e42f2520580a2081a901c64d0ce147b68f681a4a403010c04847858f0a1eda8ffc2b70c0a09da8fec7eb0b3547ee0838270a3f3055423d51378d4644da8fbc7b1095d4436886817f02fa04ac0a3510d810602240a3910ca3eb050c2fc90faa3e701c407651f1a2de03b28f7c6fd034d47b637d874ca3d71aec38451e98dde1c928e9c18b05f12dde117805116e700543924abf865e474a4f4c9e916e62afc20e8b76a3cf1d4c0c4864d0366117424a51e5829205ea8f1c79d0f6947863d587b296f70ce40d38b538df61d7255fcb7b16a62afc4f481d723361d743dc91bd16e5477e8d98358a3bb1ee425751bb830e0c5c8dd51dba1221bfa8ecc0eb21221edc88e51d7846e09228eac6030d390ffe2c283fea3a7195c18591d18b7e1a728e7c58504a1473629791cb8d761c328e4c6590619471e35a91c58e1607e28e1c0cf0b0243e28e0c1870626069a8cdc31923351be618b86f8a37f033c07551bd8d4612ba8d5c319235546ee32782faa3731a948dbc3390ce246d63fa8756a3031e1c3e2517583ce46028acd1750b3505be258915902dd46ce38a876ca127424c25851b1a2061b6a8d7d08d057946b606d8400a35707648d351a98bf2050c23646f98c9e061c19486a303b612743d887b30e8e1be43fa82fb05f206940d386710cde296404c85490b5203d42b687d5214e1cd4383822d04c217dc2c187bea34f10748c051a582920aea8d1c7350e0e09842fb857d0f7d45f62bf917ca343033c8c2c339230a03aa37ec6fd1025467e1ad83eca33b052415e5137a26e12ba8cdc6a5067146662bf83fea32f14841c651958c9a125a8c9c4eb2323457c8c7d0e90ae146361e080b48cf70ddc208859f8d2e11ea2ccc59f0cf616628c5c1db095d46260ec91878d5e0ce28c2c6e10eb9460e3588338a3031ac419c917fa1ee12ba8bec0d107fd45ee84880eca2f31f9c2ce51778ebe1fb28bad171096145ce25791718f721faa8b7c7830db545b62c28252a2d703b4876859ca2d31e5c3b451678c9a12528b2c0d10d7d458e08f800f018944de33887f50f65447e88e909301d9443e3b587028a3f147c382510d80564416092817aa1ff005438150fb83661f1287cc0eb0b3643b637187eca1b30ddc23d47fb8c9a1fea85fc0d101d9422e35184aca10f1d3c3de5081821a171413b4a598cde139c33845f3865e17ca410c49d217d207e19f90d8903b00c487647fd89061ff240dc02f221d15ce1638572903313bc86a4817864e43e240ac41721fd203e0198a588eff02843bf480d865a44da404c327223d201e19f91049003154c88647fb893e43ea3e6c3410f991fa601d90c28a6b17f429a433b864e0cea128c32d04a10ef61a183bc8f77078c84544af893a12ba1b7c34106dd0dd61a0837485630cac1584253865a094a1dcc3430771093e196824e8f5f0c9c8404337864e0cda19ac32706691eb61a490868ec300f41a94435868a10d21b8c34106e10dce1a0837288630d142184433868a10ca249c49f0925125e24f849687ff128c1ff46e58ec21b923afc7610ebd1d3e3b0874e8e671d8439946e38ec21b8a0d9c7bb03651bee3dd86fa8f0f1eec3c347538f761eb2370c7bb0dc11bd63dd86f48e2b1d4c38a46d98ea61b62368c7530da100563d780148f4f1ebc3d3478f8f5e1e3a36bc7af0dad1e663d787988fcf1fa43f347858fd21e12397c7e90e5d1e76400879c8203203c08047f5901e20323d5c80f0f551d2640787488f7f205c3df46bf902e1afa3d4c8170f511e0e40b87828e8f205c3a347e18fc21fd23d2c7e10f491d463f087508e8b1f843a246d58ff61b523d1c8090f451e2e404878a8e87) (ReplayFast.packedGroup 6 0x4a1c13c85bb1be54b4e30785d0a5a3026404d8d1b254a35c2967c03306b2441c03d451f8aa6147c89252cd89ca13c46c652cb8e7a1b12964c0ff0d694b1e1978331236f041c13c473b827646dc39d816ca58b03d408e52c380a601f2960c03b02c648fa95fc60f149a0b946a552bd89aa1792938c15724e14aee029816300f94ae61088c5aa56f4aa40fa52b5865e0cc41398271099e00841065279865e0cc46cd92791a614ace04c80c0a563084462f52af842231e2956ccfb066213fc282820d00ca3192955c21118c94aa6389876b100d4a9e018870b21e14a9619792a38ac202cc11b52a18a0a014c2a481f50e161c4c386876f0e0e1b3c35d87cd06ea16cc2d885ad00fa14b4297857f246a1a9c3cf87c4a3d747ac297529fa39614b294ec5490e0d4a6e282852f0fa61c549445299842615ca94bc55307714a56323870d03e14a4e10684cf04f134262708d08a5231c54878528d8a0a473627291cd21e14a2601890f0a2731b2403e48178d62205a85bc483090a2872510ca21137612045114d1589c2187c89c4d118946036c0d949ab93560b144d64d0d81ea42da684c5a9187d34162778e0e99ff00543894cfb866233de290806d041933c601d8163216d33b638587130e1e42ac36b87d90772030420d856c996b2d4c0d245738ae632d4227926d19ed33a60b5807c99cb00c427890d29913026c62ac713175f1b5c0624b8b89ca491a3e0c06707191bd60508553077519862c087c08ae73154921870b0e6a1c443f0803b0e261bbc08f811d0cc215cc37a8d148ae715cc0ec8cfb1912174c2e883190d4a0b24678833719da1d6413d873d19d2489413046f58076315467d92430e261bbc08e811f0e161cd42b98d0902ce33b4144827f19e233a41898b8a8ae715cc68684e50dea00ec0fc87130ed64a242268baf1a2930fe30f85d0975f32242b98d0d09ca1bd401d81f90e221f842e8861f1a112e2e13185b30886341237ac5731a1a139467d8cb517160b04143828b04fa33c468a8ce905ba07cc3888751251a187c37a82e9175e339237ac32f06622df4534831b244a04e40ea873f0dea05b25d7ccfb196a2e2c1458d150ae6343494686190c2213940f9870f0fb209f4674828719e230fc1928225047a34445d78cff0cd22c6c176824f0ad54a3667d85731a1a13940f987110fc232d45c5828b251a3452947c7110b9b1f842e64b8b99da15cc6868b8b0c523422932c33116132c241638a4297174a3c5c5926516314a3e197926517592e2e67d8b8b050a33a467685731a1a13940f987110e8a0b3414f828d19e20bb4174928f24cb15cc932528f99ca15cc6868c3f064a08f45f28d110b1e093a5c5c5731a1a139467681f30e221d1438986d7187e0cbc348832506621a6c68a863f0c422eb458c8b8b05a604e4111807117ca280c2c080cf101a077439886e1036603a40c3818d006e0312946cc890ba14a2e3768711248515ce2b9866189de3454278844d19ed15ce2b98d150cc200ec0fc87130ed61134944c35919ed15ce6448661007607e438887e10e261dac37790c719ee15cc2e94c898b52322467445738cc23154198857306b62e0a62ac0f701ea34149438ce88ae7174401d811d0ae60b1c6764573807614942e8811d0d3e15cc110816518a94a1e1978331250b04342e28278a507090c14b4c89865e0cc42d085a704f204346824661996a1984941824319114a0e65a866119f64a0c6888cff051a3454277828119d20c448af870f0fb215b4942823919c94a168af87130dae1c2c8538037222e44cc04c927505e6160406081d7101a069437d8730a5074a1c67d8661050233a41468d150b5213bc0fc87110fc217443308cfb051a3454143928519d9198667d832f06621984674827d050a041c6768d1504f213bc2d09283250e07e438887e1250a1742943c037007e32241f48cf6a50b188c68452838cc233a41978331020e09e42d08cfb050a34542778cf11a2219a494186bd0e214a0e68a84ef03e533fe2a48cff19c92ebe6888cf1065e34543348baea5031f642b54d0383e2340c0604661843e19828d1c003000a08bc39b82628cc331540188cf10cc208ec1238ce51a220ba427581f90e221d4418e866908a23452330cc5519e233ec61f832f064a0cc464491a316fa2c349408d110492457c67f82250e221c3c93f87510fb20c7487186610cce3454127828b053e33b2940c32f161a322462a85250aca2eac2c089f501ce20343948598a4ff457c38787d909d615b28d1c03119e2149410e81f119da1c443a291a30c1e0b4c0b58d08a34700c40f8870f0fb21c443a2870b05d2339417682eb234649fa5c4cbe5058e2e2293fc23d1a2213ac67f856b062e2b6a8d1cce5187e0c9411e8d1109d633fc93d82d3059617bc353825904ae093c46389d10e0e468c073857d0fc61672127c581049e49f639987c8a4f70c940af816924fa0b1c58c927b140549f61928331161227b493dc0cf22421cbc37f52798b7609ca93bc313168949d604c80c499ff0cbc2a18547046e02cc67f526385d249662a491329a071b543874cfba4c6087468684e519f633dc01f91df21e133ee6818d0d09ca498c1989275196a496401d90f10e261c3437786bb023a055c172860f0a5e3424282816519f60e5462a4ac183422ad655b8ab5062a2b0293acd0d0d22))) (q (q (ReplayFast.packedGroup 6 0xd643b3856c948303bc6f9480389e615023fec32f066216ec13f827287d30fa46468a411981125e2d380f7068a001c192870b0e261c443c986ef0fc210d421b90c5023a17442e984830bda04ec326818903aa1a7c31987fd100601443a981b30d6a027424b4a41848e365452082431ac5290601d92871b0207e438587130e1e429c37787d9218a0f546b88a410476346a520c5490ae20c5c89245738b4e43521f4c32f06621c7c96391fb0b420a049238c8d03e61c443f08d631b36091c40c8d9487af0b141648a40849f18842e8402180360084048413f8a0e14b2032c5a71031001e65684e5000e00c4032813f21e21c4c3b5880718d2323209fc065000e093c65684e5027e34c495490ca827f0f5c09f8c4507924a940328007006201c465684e50ae633ec94390f10e161c4c3b7876b100e35b497292d11b2a360468d83410a0a0dd400a854907d131160328007006232b42728d71100e1f7e948876c827f01940038031049e32b4272809b027e1f7c95b8d308fbf0d0c0328007006201c465684e50ae633ec94390f10e161c4c3b7876b100e35b49728d951b0214141ba86b50a8e0fa62168706827f026c1a18065000e00c403883d7082a093c65684e50ae633ec192856521e21c2c389870d0ede1b3c3b586bb100e34c46b68c4325ca4a1c282837506e64b0c35a807b0a5a14bc6c0813f0afe0ff40ee80fd0d4e06cc8fe406587b20f5a003c3d70ae60cc41f487df007e311496384cf041a019400383db18bd311601b803b007e0f5c66083dd19051f7e1eb83d919390fa612792b90ae50f5e3ef8cad09ca0fa46ed81f30e161c4c3b7876b07ae0f941ac8d7887d331143ef8cad09ca0fa462c803103ea1c2c389870d0ede1b3c35d8c5a98b31f7c65684e518b200ec63683d7189e1dda636c24f0ae60cc469f8c7919ba019496384cf0419316665687df09ca15cc0fa87130ed60d6495883e5255d0fa665684e50ae633ec6d881f30e161c4c3b786d70ed60f5c9558cad09ca15cc67d88071ada0fa464980e7256531163ef8cad09ca15cc67d8c45006207d438587130e1a1dbc36786bb18b2316c6d8823d1a3d316e28280530a5a01ec20d837298b31f7c6ed823d1a453116622824f0ae60cbc19884cd09aa0834010806504f2316a622c7df188a15cc108823d18b131161278573065e0cc469f8d2b18f208dc032802325251f7e65684e50ae633ec62292a50fbe349c2a48c6d1a3d349e656859109ca33323efcc45254a15cc67d8da51a4615243ef4c45995a13942b98cfb188a36946d085910a8e33360f990e90ad9311665684e5188a31b67048c658fa6313e38a81f2988b36e42a387df8ae6093c69b92b5250e37346568505068213940f9870b0e261c1c36785a10b4e4b1c6f08ccd04fe084401d8d53257631b2127cc4f07ce093a1f1c56d05ef49443ef424f9a4e0f8c65684e50ae60cbc1928331042236b410781f50e161c4c386876f0d9e1aec63283410a0a38246228c6d1aa6014c03e92a10a5e14b41ba815705920b1c30785ed0c4e499493d8b7d05ee093a704c5051baf16442964c6587c632b42728573042236b40fa87130dae1b3c67d8c65192636946e1d0e701ce002403d4dad87b2313a693cd2707c632b4272857319f636c4282821118f2014c95381f50ede1c4c38683750d9e1aec961852f090637f2693c3e5189f313c1f18cad09ca15cc67d83251a4e01c40fa870b0e261c343b786cf0ed61aec4038c431ada323497283410a0a4b0c968837500f614bc0ee813b0d6a038c07d80ff0dca1e8491a4d2787c6327665684e503ea0f8c65684e50e261dac1ac92b10ae5325e314852e989f0f8c2b98c4f256231a6656857319f635b428284e500a607d438587130e1a1dbc36786bb06e601ec296841b07c235e2627c3e3195a13940fa8cad09ca477a1f1c573007e00dc0188c4f07c64ac2627c5730422313a1f1c57307d231a21ebc573195a00c49568037007e000467d8c971ada32341eb83e31ae2349c6bc4c978ae632b401892ad006e000467d83e907b60f3c6498c9d1a4e325a634c211000f00c401b803f195a15cc67d8c5f189e319463c83dd07a231b40038c689a4f0fc41b94cad8ae6084494c8c75006232b48568d271c120fa49764d27a53231d465690ad1a4e3634403876d0e2a4462693d299214a32b4856857319f636b463a803107ba0f446eb8dc307e24bac69380a125c60ee2975c23b19594b8e9288780a15b4a6496684eb07d23822656d29918ea32b48568e0925d612d497152eba53242b47048c7500624bac11e8d270aa6370c1e792eda56e3632971d2990ae633ec6d6805309664b341ed83cf1bae370c1f8809b25c60dca975d299215a38246568c75006207d494c857319f636b4385871321561dac4038d8d07b60f3c6eb8dc307e2026c1dc50ada53232b463a803109d642b46e1809b25d21c4c36b876b21ce375c1ec83591b194ba62759118a15b4a648528cad09d631d401892a51a4e07d404c870b0e261c3c85386d70fb208b406090e70ada15c42c086a1215a2032852c5490a8e349c9528dc2a1470ba48d1400787e2001c85290a2a5cf141429652e598be014c6b652e3a14a0ee2970c7250dae49d296fc6c924854b7607b811ca5b705ac92052d985d2346a96bcb83058e2f2a96ac4d5046d37ce07b832f0662) (ReplayFast.packedGroup 6 0xac38380a70a9234a2709c44d14390dce02e850f06e5343e2d9843482bb1934351848103c21e4c1a280f702ba10d406a85ab0dca1ef43e483f323792a6e2428c12943b4bb46c88a1d1bf21a64347863d15360f346e24a9b9b5a36bc50984411bda116454d83f107b2376254dc4a5094e304c50fc35b225d287663b92ed1b22284c2278df902ca336a35bc48f031e371497983d307aa34a470686b7195d284e5098ded088a4be466d4a13a5c6371454d809b195e4bac3b18a1d25a6364427485470686284c50f8cdb08a2384c2d3870709fe0f8495c4a1f9536003c0018a1f25d52a6e9758763215628749718dc50a8e2a6c0e581bd07764bd466d92f91bda37e46878178a5f34b4c6c8803d25d61db437884a5069a44249628d3c9a1f284c25284a71a1e11646ec8daf0732494297ad2e31b8a28742a392d31b224bac3b190ab077613a41a18a13088a37b46fc842b0852116497a8daf00661c1c63b84ff25ef019c88952eb943a4b4c6c884e906a1343e50e92d31b2213a4509842b0852343c63b92eb0ec60d42975ca1d25a6364427492e31b8a151c1a190ab07720fc46d78067222613fc3834d0f943a4b4c6c884e925c637142a38343094a129c01988070ec642ac1dc83f11b5e452c68780510d6936b625284a725ed287650e92eb195d28766d68a1ca5ef019c1ca83889b5b36b42268d909b5b114466d8035088636b46f64a1d9c1a287470992e31b8a026c54d8a130d1e1a64096844f088a36446f68df90c7a00e427683590ec64bd421589e908fe2daa97ac4a7094a284c22c8daf2296343c9718dc506862a6c35a804b00a20e240478c76943b336c70984a507ca36442768455227a442450e8356a5c74b8c6f692f5088a336a97ad2f507a6383297ad2f5079a364297ac33f07aa32bc01a84a506964b8c6f691091a7a03d450f8354a5c74b8c1ea8caea57312942538df91ada4ae2971d2e319b60f4c7068a1325e634a42a48345094a129c2278451078e36446fc8e1309d20d5422c85a70ec636bc38384ff1ad94bce25392f1816615841e152ef8b7609da971c1111536284c0e581bd1bf205e422c8daf011e4b8a914d229180511962338465256f0ff41fd90fa953737e450984a5094e4adc1a3844f089a11041f383e5079a0d6c66d8e13153637b46578e0d1b8a4bbc1a2842b08b200d404d854709ce36bc1c3838909fe012c87f52ef894a10a42d48ded221234f295bcd91256e4bb670984ed248d4ade95b8d90a5a7113c226844119b6384c3e18dec81ab035406c86b495372a6c509868f0d3237e431e92d2a5d7091c70641f783ee045a972c4a524f54b8e25284a7070e0e24266801f07854b4e23f8a9c85770aec15e82690416136a95cc4591b5d4ade228844319b637b401e8dad81ee1d8450fcdad0ed9284e50983df143d284e5098d91257232bc19f8e0d06aa1da43d28a1f078e371495b84891bf14ade19f83550ec642ac6f0876d0db200e43b3809b082a15fc95b51cf81b6473a95cc3e1143d287607a8d3c9427129425383d91bb2284c50e52b7a54e1ab405f92b583b64ac695284ae8f4712243d18764a55f1b5436552ad889e05e2955c6af0afe078c20d92a9a2f20cea953c6ad083a4474952d1710b39287625284a71439287e6ec84a5094e287c50ecc0f1852106c50e4a1f9bb212942538a13943e105c20e8a12943f12942538c110832287a950c6af066945e68bc875aa53346d4337523da47a0202897c60f094a1214897529389c6434a948c48316d149ee1a69108a4cb32548a58c8aa4a3019c1c4523586320c5c53447678a8e13a43b3519780da465a85bc2d7057930fe2718c968f3342dc510436d89c230fa0a0c6ef0f320474241843480bf1c1c04c90a7226608b41a287930d6a10dc21a814101ae08041b690f30e92017a90dc5af0b660be28fec4eb03e91c8636b872099db026c2a38ceca39714541c550b9a172457a8d1c43500160dd2870d0e11be5445630f8486a1d3068486250bb834242ea86ac61f0a51382626f8e09239607d2865c09b018142b61a280fd012e1ad2852c4b90ad942562a38df38b2215b26f0c09b0a8e0ee26edc50500a60dca6e6c507240936e6282852e9b630acc13a4dad8de204726d2c54903ea44548994da18e46457a6bcc60b243535b61c3838f00ce0eb26a9c0370062387269fc23103260c1a69bc0ff04c633ec0fc47398e7212dc0f98d278e16429c39a8d268e73097c8d187390e2207c2695c4b703f11c6638c870c9a4f097c12e84bd001e08ba691c3170ba5347e278803f03f10b9693683e9191a0b941218c8c85cb34c40038cc11a3e0a6c6a592431a62330407a803b06621c2c38987110e1a1e4c37787e10d7604740ab8d23052a366c17284ef0b524b4a691c0f5000e110c6c08d870b6610d40b2848318be088496690951b19347e07a803b048e3654121823b09d6358c68d81f905d21c2c39a825c99f71cd43854cdda3361afc3aa4b7b83b22dea656c007065e07fc0fe87050d6a150c0498236993b0a6c1684c9382ca01f2641c00f04c531e63af880498db1f843ed4c698d560cea62cc32f06622df45c083191585290635a86e6872f0e5c2a043e984aa0fa427884ef24f2366c13f82851a96330401d8a4124861c4c377811d02ce361a1f4d24707d1311638a87e8898f133c26385408ecf)) (q (ReplayFast.packedGroup 6 0x37b406c84b3248e37ce2278d3c9bdb141c2828cdf19b618a434c85250d1e19140e584a5037a129c088816702f6224c6f680f701ea36a48848d359a6a452c6754ded839606f4088817b0a0a141c66d8cdf02ce1a64292868f0c8a18a454484b306ae0d6c69e4da9894a129c683914b1b5137661088cfc9b5f12942538c672296315a6a7c03f22a1337e25284a71a9e452c6774cd3894a129c9324cb9806232e2664c04703961a64083871f057a05d40984cb980a248fa643c4a50e131c249488a548e1311fc2428a528e07114c06c4351856609ca06cc0bf190e03641238cde81b302fc64380d907aa332206cccb91bb2338c66980a71b5e13941a187030ed60364668870906a2330a384c0bf07ba321a06cccb91b5e338c66983430e121aec2c880d90a5102a625380a9078532e62a3854919924bcc65c4dd9814e2e2c2268cc299a712942d385a91977334c93d8cba9b8b137c94e49c99396272420b89cc98d7443c1aa4c3b8b4e174205fc0bf014e30ec63584a709ca00dc0fa87130ed60d646cc83c51bbe32fe1ad8a0698d731ac05f80a7197e35441e38cd09b23014440e4d518a9200dc2728d509adb48cc8784cbf817e31ac65f80a69aa30bdc6f94cbf8a9200dc272844508a20f1c1e690d31b0635f46cf8d3d068a169c8704cb786220922635c0bf014e139497983cd248e347261dc3d3017d30ae94f81f48ecf041c098442f87e20dca05fc0bf0ece10bc61d844f1856151c01b80a709be11140fa83430e161c4c3b583591b06367c69e85a70e0d30ee22880be885f00dc6158451014e111461d90f10e261dac227842e987711146df80a709be086c6e585a7014e35443109254840b141c0288204985700dc05387df014e113c6cc84e306b1309e1f884591519207e25d85d08ecf02fc2228037014e13943b383590eda1c545b44767814e13943b3844f1aea360c69e8d33068616cc5b4870b0e0e154c11e8d1c8ecf113c05392e508a208f4272803716d21c2c389876b06b235d46cf8d831a7a34741a185a70aa61c1a217cdbf1aea31ac1a2880e847f079c358833b21ee451a05fc0a71992026c05f823f1986138c01c83590ec642ac2178cd107e237841dc8c2b19bd10be11f8cc30072029c27183590ec60d0c6d783df19be151c2178cbb25ca334c01c80a709c60d643b190ab0136337c2a383bb091e36bc3b686d91bc20d0c61d80c11b2200e405384e306b21d8c8558de107fa10543b686d90ede026c24d837500a6016c06281d723b603b2217c7070b6616a4669844319c508fe053868f0d3211346718cd70c7a187c2208c4d08b2334a05fccc9014e331461380bf198608fc1f28cde847f129c252914b196e36b46298051005a1104669809b068636bc26f8547238a1ad4217870681b3187c66b40bf999200e405384e306b21d8c855876b198a0d3c61384a7094a452c65b83431b5e30ec05b849b017e32fc11f8cdf07da151c6f084150e06207c3b386510cce163406c423f8eca1aec3b686d90ec642ac04d8daf07be14b411f83b91857154c11e8cb8847f442c66840bf999200e405384e306b21d8c855876b184e026c1a18daf047e1c0c1dc80bf1992309c0538daf0072138c1ac876b06861c0c328834f016e15941f68daf0072138c1ac876b06861c0c3b190ab01360ee43b38415094e1294662914b196e36bc61d849b0b1a163c06cc7650d761d8c84c852f0bd21f143c3840101b2036c10240bf8ca20c443b286bb0eda1b6401c84e3013636bc61d84a50936337c1ef8cd107e614bc29686a70bd2106c3e287bf017e1d4c4058189092a19c42148417185508fe2a3855319be08fc65c4c27998a029c0e5868f094a06f434c8cd71ada330c6d68179089a338c31e861f1862309c2408a9c9adb029c66b84a7094a33148a58cb7013636bc1a784e300720d643b18765213242ac3c986bb077630fc25e8547197a337c6e28ce30886334c1ef843701fe35b400580ef1976133c13f82750532081a6e2c09b0072029c2718cd706b21d8c85583b70eca1aec25384a5198a452c65b8daf18761a3c24d86990b8e371430f863d18a614a46188bff0732105c6684dc589c20144016809b06b21d8c3b68765213242ac36886bb040e08141dd83b700f614bc29685ef01b616042a780e70c3246042004daf894a129c2838505196e452c6624dab897a12e48d14d9188560da435a4d5b883203440f2909301d934f625284a70a0e1414694ccf9229635ba687c4a70849336e25284a71a16452c6d54caf894a129c68c914b1b6d31de0838276989b12941ad8bf8985f45c42cd4b6989ca434250ec2e92249284e2dd8107050a09da053ce131b2213c40538caf0072434a35bc7151a3d029e0538df882bb010404840a7943a284c2288cdb02ce356c7098d9118ee1d8c3c980a704fe0fac70684e9088637b419f83d507c237146ec854702ba120495c84ff0e0e10a45b5415d9c26364463b87630f2628742288cdb088637b407b803d1426313425284330d6e30bc0ae8b68985f12942538b6282bb03dc3c98433094a126c0ae8417185d029e50e845119b6110c6f680f71a7a029c6874c779c26364450e84510ec2336a053ca1d088637b469e85b308a207140e5810f1426336c0b28c770082384c6c8803d067e11641238daf1c1a0d2403384e922260d6426984ff0ec6) (ReplayFast.packedGroup 6 0x1ac48bf87aea1d317b423650e18d5a12c2255c6ad0955434e2428bca86bb0d7485dc5e309f942e6018923ca16f0ddc2c5509580624a2402990eaa127055415e4e21806200dc7104e0da5021c3a6fcc1d91be70c644044ded8f561d5a6f4c0370e424aca6ecc73d0c4930b607a881a96cf30cc55184811859279e5b389e708322dc26ebc045012136c607a90fe97a72f4c20c8bde9b5f17bc09c90fa9b571aa40f0848509611dd638e877521dd344600c8d109b471a3434b85df0a7618fa6d0d15b096135b68a390f70f5d354e310907c9a6f01449674d29825a0a5a063c5ef0c65030e0638003018534861cd80672395346689f84b09a271ffc3f245958f6e1f9c2ca4d11803e0242686c0670715342e2d480f504c5340607a80d8999b13ac6664cef8b6634da675c0372171339e01b8da08a3f0d0c28f473b89061cea127c4e1049d336e26f8dd699a7078c8d045558a221552249c1e50925332601c8358987f141c61f4c8b806a43a262bc4df212931361968d109893078c8df4c4783ca469a2d7c1510b5d30f60a490b6987300fc6a94a81862e48e2443c1d9233522160ed91bc86ab0cfc1aa47af8d621eba3cac795110a24c418988b8910b0c5418c88a08f2b247c4a7831711451e162718806845b02642a4822c8ecb13b41ac46d98c1647e233fc5110a261a72312c5ef055d10062578785080115562aa84f309b516e628c838a80d301a40e845af84120af22d5c1df02d9161e442888709b514a60ec81e303be269a260c58709b5124e067841d23b1123e068841b0afe1002233c5e10c850fee2bf92a687a306240ed81a686df07648e04215858a0b0c55041198f7a1d7c87a40d98b52098201ec44d007901e622c9266807b149401e80be80af125433f86be807b015c108844300f204440de81cb02f202a41b2852507520364271803d06b21d9435d876d0da21d8c3c9876f094a08540b28c6f08b203dc08c8bf4842b1dbc01e84e3015231cc6878c5b1ba904660f083650e06126c34c922702ca12042948c6f18720dbc21a857f082e1ab42d585af0f7e47da03cc111037a072c0bc80a906ca14941d480d909c600f41ac876d0da21bc43b180570d1e129434c84a715022a0c53f8a85088601e407780f701ea37a469c92150b7619142f08db080f30da41a0849b0232035435a81db03120ecc10a8c4918e637a403c8467083202e490442158936118422c8c47216a124a06cc0a906ca072c25281bd0a4a362c06c8111042a318c1d4817902ca2a0422c84431b05085606c84a507a2360c2dc843f01de139401d925b00ae08546c543d181b2362c02b83d1042b059c10a43d1807613946ec40d98a4a02fe22880d880b716ec2f240579a16015c02d8d0d19f1016e05487030a4a138c01f805b017e036464583d1088a341a1e8c34108b20d643b1876f0f2636ac1ba870700a6169c2d98c571a3233ac1428cc880b700fc271834f00ae02a461e83410e06129424d84a702220d643b1876d0ed21dbc3c986f10fc21e941e883fb1a0e116421a843317d62fd41ba85b30b56194406a805b19d6123c22a816719de09fc5ac448f823244d4312818903b606cc35f87c50f620fdc25743fb894a0d34884844318990f4625280f701ea341c93d8cea80af12942608cf909c6015c1a6910919d600fc1ac87690fc234242218d1880af130467c84e301521c0c683845900ae1e543cb87710ed20dd4000835880af02a46838459098233e427183650a4a0e941e88d01187a1c0c24d8cd3191602fc01a809b06b203dc3b1876d0eca10d4219876f0db21aec2d58651091e0dd41b7805b00ae0fec1ef8d13018a06740d987c50c4a163c2944cd381520d9429284c107c20e92626cceb1a123462260c0a90d1e1a64292844d0c7a334c2208cdb18990f46054834106ca1c0c29292f319ce0f4464580bf07a6344c26f85491a4211342208d191a0e03dc22c85a7098210d2690c3c707490f461e883cb07493436054868f094a1a64292844d0c7a334c5fc844119b711646834cd39a32187c6854215842a3532407c7750e25090601792ba815313942928cdb01b202a46d48449248e33f2054c52519b602fc6698d211b5e00c42728703068a203c65785a71a1a35b42a180a90482368a686ccdb0a4a02fc66984a5094e452c123880f195e169c1a2852519b602fc6698d211b5e00c427287031a2635b42a1854701523402407c34519b6149406c880f08a633f2407cd211b5e00c43ef880e99fb12942538d2899b7336c6908daf006213940b28d0d19fa4b946d48dd981ee496a678c4e519e2002c9604d219a4237626dac03b2175348625384a5229636b45c58cf88483154c2a38d21048236d26a7c03b03f134f607b92689a6b10fc22a4cfd894a129c69a47038a0a141c66d85050a0e1c0c6578cfd1a9e34f267ec52519fa113c06c4cfd888233f428285070e0632bc30f84b3097617443fb86ef1b5203dc7094cfd99fa141c28285250e0632bc06c8df31a9f187c25984bb1a9d33f628285070e0632bc6f681651b5e37e467e8d3c9bf3187c25984bb22a51c0e6f685050a0e14946fc90931c1a1c0a849cdf921a6141c2828daf0966149401881f90e261bbc367807d0016424a869cded0a0a141c67e50938e06384e01d811c9c1b05946d78cfd9b5a085467e4df99a7a12cc9234ded8a4a)))) (q (q (ReplayFast.packedGroup 6 0x353e6a7820f1a2d353e3c886d1268e33843c58c7f005e014403e81651c091e2e9aa8d4f0f1e1f443c587d70ec236741f28e150b22137c29683e51c2a137c8524d4f9a9e4d561108e109a9f1274251841f0ec236742c883e51c291e8e2728d4e8ec34d1c67084a1093a1e8c6af8e050ec21da43d2848902ca4d523d1d34719c23814250849d0ec2059c3d15355843631fa9a9c09b076d4d4624f84a101ee10ca9a7ce1501ce091c659534d8ede49ba9a5c21f18fd4d260298370a68f49b42278d9ca68b091c70a4d3789e234da9a1c05100f94d06853809f045e062c35a4077a64a0ce40ef8076a67f16cc130533d8c5214ca99dc547077501ee016807a88db43848f1846ca6731ab425753238cd2139c2b540db81b64c8a693c29b1a4e07c299bc41d08362d923d7c1e70f5d376607980f101ea376292ac60708f545b627792548b8317042de869c8b6f180c34e85c108f916d62db85b50d39356606d916c9aaf35646ab81d0a66b17f42fd84daa667160440653318afe106c2cd516b83c60344357857f083645aa997c2db233943a609d848321d112c635684b0a65b1a9c20e84b10f6a1edc3ff87e70c561a042ce44b183ca10742584491859243d2040c585065a127c3ac875d0eaa1e7462687bf092211aa03fc081000201fa995c51d0d394ca633f8540a64f078c94b532583c60ce2394c5810b361ca412953238b0a0ffc0908252a4fb128c196858524fa094a0fbc03b03ed4c8628a8540a5f7473c1ff81218f0e1cc201ec03d014d046e090800502354ad60288cff99fe07c2916c6ad25692ea607b80f51f4d2e9605992a3245a00aa56bcad7174a0c5c5eb4af9862a2be2567cacf17512f9e35686a317cd48f66028bc706322b7a90ac1dd25f5479e3019214973f1a9c5cf4625858e18928d6c585235918d63018634a127182c849446589461192898c49f23cd050607b814097732ee489845b9a47a4382202c4050b7146ce8d9915ea4bb49b480746d986ee1b62617d25d0ba912ae3568c2f095524b6496831311694b8e9718be0a2e71ab48b9859aa2ef45dc98845958d5a16542575297a30e45de8bb930e8143028494b531f89ca41fa98ec4e509d613c4830531b8a0e4732722c5a70b52391298cc5a90ba54c5e2d385d2a62b04b40bc4b8586262e12958c6ad2561297e1628a5ea5770144275881ca53b3c940b18fd89a0702646814e63807638a23efce63205a404c01987df0f09298e2948a62a47b1ab495251798d5e45e48c44b91980e0b145c84b85830e2dea564c2c7170928be5178ac8973b077c164931094c74aec94e4a2f859228ba10ac215173a0b245314afba47a2bea989c4e51bd14c46357833aa5c72f642418a76a47b4b8c164923ca61f1abc2cd5171a2e216628acc6ad22b14c362428bc6a6170b241628874a613079c35884b121ee460a2cbc6af0b2d4c1e0b28f00a60b1abc2cb9303a2ee461a15dc2d523b60aea980cadf090a28d25dcc349068e0ea257ac349068e0e9a567caf5062a0c645674af597720c4c57a52ff821a115237ec64f030e1bf297ec64d0312125237ec6fd0ce12b2656482c314754b4e0ef81d91475421e442908723752e7610a8b9c977f29b41618b7e95f74b4c4494ad395f60c5418c8ad295f72bec1898bbe97432a941618ba0a16f146485b51a78c6a469a502c9c3140927d60df81c7016a051a4e2c05d040d270e4e189c5062e27d2844d0892375270e18a831913854bee0ef81d513894be67fa861f1ff141c67f990710c4241ba97ac32106192e9e3268ba693e7079c25849a993d2277416489a8935727cc4d582c9058e27b24f9ca0313760b0c4f952ed93d60c644e051518d2e45442604b2389022c8a590c48509062c823ccc1570f314ae61bd806e9cef39dc95c8ff2a5d710745084a2f94660b145174a5b94d20b1452d52e3a47a0b1443b52d3929a0b0c48d4c298642099469f4be3807e00ec7924ba995b22ea418b8be2959b0c545664b6796ce30a49698a9e985312142418c28a5a711fc54b4b9f8d521aac5ef4a6594ca0b1453c4b89973e2e22875c03121d607c27b4c05300a23da2967c43b08f14aee0f381db03c228ca2d7c5af245d47e625091f8a573058c79a4bab8db2485a56dcbe715b60c5c5d5521f950a0b246015217a42e487a33cd1810cf14a7e2838f68a53b29dc0ea8ad8a5232574940c95908fe254a052caa706322c1a051c0a501460742934c08f247149968ed8906a11342249224bb78c9a2eda410c1891041496e3cf875ca47b21fc1638908a47304b416e817c8b17133c26a858a9bb3376436252278e9a0be290ac43908f147e62f6924aa3db011c09851db83d607bc15c4631a27e18c2405d24b0c9e0c5c405866ea3b31eac3e351cb95020c5c0c391eca38b14442a051c1806243ac944515186ee4542260c589098146fe136830aa34f460426d51a3825a27a28d0c68d0d2e0b7c2ec863ea33710e40a9c47908ea054c1c55181869a0d2423a515b809a01ea063c2c5018d454e2e284548cf3423c23d4635887244a2318c6350cf218c28a8c43908e9451e21c90c0a287076c4e251358c9a062433786fd8dfa06926d1c2df1b4544be13290ce82ab055415f5113a28612ba887c06708192e7e16482c3173d35b618c8d6ca2170b5414b5109837e0afa312c1390c491ae632386b88f5f) (q (ReplayFast.packedGroup 6 0xaa4153805f00ee4644331924b0f8a1bdc0d9914503ae212a03bc8bb017a2294331924b03c61d54404405fa1b249d4331819d21f500161988325000e310c0028d630472090c1228d1b191a3654968915f0e221f8403b8d9b00be03ec6a5821d1b1a34246c340fb8a92457c38590a7045e1c3c3ec87110e8a1c4c36b8735222e092c12684eb006e03ea02fc0771b3600146b18243191a09146ca915f0e1613ac11c8d1b0a9200dc9688007065e0cc4698928504e236041a285a7256a017a07dc54905e60bd42d4829b04c2004c00580f90d8603ec09e81d903aa0b2a09ec0bd03c62b1203bc0051ac608e468d82451b2a15241218c8d25a201dc8af870b214e08bc38787d90e221d1439a8007222e092c12684eb006e310c192833105060a341448d311982352c17982f501ea0a6c13084bf0b5a1ad402c80fb033a05840fb40fb83661d743e280fb171a461c2b540fb8d4a1a7c166400580ee001c19780051a364a8c11e823b1ae23654646854709d6457c968803723221c4c33486d71b3645440628cc1062e0a2c1428c5921ee352a002c32f066200141748d31250a0fa46c0803701f6366c3fe8a131a9633040f887130dde34f46c340fb800a0ba469883e9006e0cc419792851b0201dc86187130dde322c660827d020e352c3c68d86800b01dc1978331000a34c494283e91b0200dc07d827d03e2330438986ef191503ee198832f000a34c49428d81068a0fa401b92d1000e310c1928d4b03e21c2c3898711214e1b5c3a8822b045e093412584b90aa203ec0fe82a30542005485680ef04f216ec6cd813d033e06cc3e283330cca0c7209ec31f017a0c6c33281e321f503ee1f4803700ee001c6a581f10e164264197869106621a6c9028c5f043e363407d82850c7d03ee1978331198206845614005800e001407d8d4b053607cc25a873881f700140f8803115f90016003870b0e6a001407d8d4a800b0a6c693800504b903ee385813d096a03ea09ec735214e01dc899822f05ca003c145911504c503ee3858735214e01dc00384b9097a15342a8854904c6097c007813d01ea03ec154822b1982092c1458d9b1b2a091c646870d0d761c443a880771886001c1978325043a0b7416f821b1b1a317c29688e306360c745d68a69033e19946d748e38d5e1f140d981df197101de0038c43065e0c941988b7f00ee2bfc5998b4111c60a6c15482a703fa352c10e821b259a317c4ed8b4303e600c40f180cf2622160490686af0e161d743aa81b30f7e15449a048dfa4b20bb6853870b22bd01de5bf82ed191a00dc03b42ed8476090c8b4407796fe0cbc03b82e91a364a8c11e823b1ae23654646854709d6457c96891910e260c5c5d7407793b20cc4192800718862dfc1768d4b1ac608e412182451a3632346ca82f525a2457c88b870b0e26093436788df055207f435a88e7043a086c6c68c5f11f6163c5f8807691bf090c64692d1000e0cc446f92b515fb086c62f49d986620c940038c4316fe0bb46a5801304ae096c57e89d91ac608e412182451a3632346ca822909d6457c38587070a0e08746c649d996fe0cc412b8b35062a2cfa176c29b03e22bf459a870b21321cd44ec8b3b03c6033c2c086af24f20984005818b01f2081c0d986e50a1a1d743e482ed264949e606781e30976194c2d682070d0e1efc3e480590eaa1cbc372932505de09425bfc32f066234c493c928507d247ec1398d81006e33042d087c302ae4afc8b6427181de0cbc198928504e20a046c080f7198118fe6cd863f0c422dfa8f7c5ad21f545a696c8d62a2a300d40d080c48f1b0cbc1988271050a4b1c6cd85a10f1944562d48d9aa1ef0a6c69850d98a9215c2852c0990d693846320921698db1744636856c9c0b12942538393070d363e2d384369acb139494d4d5f896243dc9884d4f819e48222eec5dd0bae136a1c3c515070d107e20f84a3093e127460b4c2599c219b2301d1ef0cdd107e612841f093e127420a84430c060ddc5fd4723a48600ec07a8722984b128424e849f18493386409875f06710cde94c833698c331e4316498385c2190220fc4a3093e128424e8415083e309460b8c610c0711dc23a81c709bb1a5c208441f893e12745fd849d093e260c2518c17094230941a6841f082a13748a88411038e495486c86970c06102c1df84da994733b48af4c6189ba2fea622cc450ed9144e289860309b52da601c87d10ef20d623c8c03721851376251849f094212746128377182d10862208ca2883f0d8426e841f084231842798d8f16d21c4c3d38ce11b11108626e841f1b2e10843c887d507aa35cc2a3824321c635923c8d0ab18fe0f546b9442189ba1084647478d8c4645b2210c4dd1b2e128c24e878d08421e4468bc71522bd3386250849d22291e3626e84fd01ce1e32630c247191d1f46251849f26a51e3e2228ca28863169c24f84a108611e3610f8c608f174d44622879a8ec3127c25085a7223645a4218448981ce01ea20fc489083e3842244c4892695107e3b08d9d0f16357c251849d07ca38542c884df083e1e3c3e885330c523812244c78b1abe4d1c67084891c224b7c0b1802f00fa01441098d1689134d1c67090a50f1a1e94244478b9a9e1e2a63fc4a3093e151c1da448989421274702816509111e2e10e8e110f1631fc852c4a3093a107c2108591269d) (ReplayFast.packedGroup 6 0xd247d18ef91f2a00fc27891570e3634f239bc347069a49b47d346018c020ae207fc0ff05d2098c39b91248ef31de46f04939825a115249ac4f1199124b601b809b238d24262758547246607e2464c8c9117d23f69368f2491d32bfc57e48c9819e2102453c31908c516ae1f78424810349b41a38349206e0204231821f0436084482d8fd91ec2141427281f30e161c3484c86bb210a21321f4c1631e490f8e27583e2810349b404040c784ca0ae415b869307d102061a38e6d069240dc029834d20aa36146c488a7018e23247ec82d505be0b7410e820f12162574231888120b63d8401881390bde1aac0ef909521e20cec38587590ede42643c986f30ffe1f3493782050b5618bc06880811bb2363a464c463068e39b41a4903700a6031c01890eb03e2256c46587130d9e4b0c1648d6504c22562453c0c711d1201e2288f2489d313a4403487f8b022362344c6930d121902063c46306920d1c1d48af510fe264429284150d6227cc3da87bd0ffe1d7c8c190f5058214fc109899d018e124448b888f11fa4504132892c90ff21fc357846290ff0d241a383a915ea149443f885d114e1054231853f132a23442c0859d0fda1d7c98882c9111648e447b48a783c6118a43fcaf5082a1ab443f89f308c521fe57a84150d5a0d241a383a90a4a1edc3f3859d0afe160421188cc909b143c4e2446388c62542410c0cf03ca03aa231c463114d11a622d849488c725144108463129a1a7c48488c9065a12740ed8469095a1ee459d87c490432fc4464446988fe121449e8b4510fd118e5de88c9065a251424e86a303b617fc49e8941031219342349131126a1fac41089390b0a1f1422d8463216a1252410c34706920d2c21183a5081621342928579129210742ce4469831217fc49e81db093a232419684ad10421ec43d4849508d21efc5f8c58112912ef646480cf109925961a4834d0942128c4418b4312c92ebe5d789950d5a26725d7c6a70d5226425d2c419083a25b25c0c48110d91be637c88848bff17fc8c0490986920d342f785ed121235e449e4b7f84ca0a425a2c349069a2d0e0a58476967f0c5c9224b3b8c9a2502599c2db23c92bfe18c8ab495fb49dc55a4af9803600640ca4adb87a6103a3e0c5df0c85182e28e860b0f812b460ed9136959715dc2ba84da9587177c27e4ac195b62b04568831917792b061898af8898b131495e4a919676295c1618b5093db4a8c1908ba493b717fc96749d98d2e1a3432248fb9aa641e2471c34906fa451c26d48bb833203cc08f48a585d2320c117484b88322a42405c1890399055630581548ffb4b8492c47f98a0e325a3e9c16b25851e360288ce8885b014c1a2876f0d6a10b493747398a42083c867820c8ccb345c3e9410182021c02330c5a722d918fe300932e8c2304e496586248a5b0c4c8c44497858645da198c187062e069a0e6c1db2672478424a401380260cbc0e683231ad5073602f832519aa004c19783311c0600ec27781f90e161c4438a87e1092e37f43348065168a240459f8b071bce4a1c69d80f50b520ba40e64497848e0c9466a8013065e2b046544325a4da113c00241cd995a34920e1cc4f0ff1004e0098d3b250e379c0e481cd0376070c02f8e030b4e0c946b5828104f633546ab84ef007603dc0fc92730e22058c3f08c71049e087c6fb432580be49b4002863f0622004c69d92871bce380c2d38c4b000e0cbc192844f19aa03dc14b84ef00761ce486182c10cca197c38987110e1a125c8b687c30dde1f8435d85070c22189408f8d230a5a1cf418c866116191ce6277803b24a6174a31fc0131a7649b400281c9039a06ec0e1863f0e72355c3fe8e030cd20f946fe4739862249b400282c1089a19ae22782968c7f0cbc1988b8d17020c4c565401380260954936800500be113c14a405fa4da11340024013800e06ec0e181c9039a004c1438d5705360a3470184ef24da00140f9870b0e6a036407f84491bcd004e12282431952335401d83111896001c19283311bfa457c275870b0e26429c36b82391a4a026488b854924b2093417982f5232249d4009829b00bd0bb617692628b931cd42d480f50e0e1ad410180d88b5b12948ea456b85fe09e22a8cb891545153619581390dc9132e2e485690cd50fa60df830a86671a940c48b7a85cb03448f8848e859b0c4c8c4818724210b2e32b91be84e310748b8911c84cf1ab48ee42618b02097e35684b1083a4a9207dc4eb01f5097607f933e845703fc67d933e840313940f941ff9db2188476e41fd8a6e14ec26d419f8d260c2a0b0c4d30996150209ec4f109ca3f6a07dc037194503e626684c50a8102f613382b680ef023c0be4013806e07c438986d70e16429c11682f305ea092c009807704ae0aa415381fd002a03142a484eb006e07c438787d9232602f40eb90db03661a843e240bd90161a9442540778a9213ac01b81f10e261b5c062919100bf00dc0f8870b214e08b4125854909d61c3c3ec873521321c546f490db03ae1a8402f8207001a01648f7870480bf12ec28682610f8a03e40d94013806e07c438590a7045a092c17a82f30a9213ac38986d70b52004c383820103fe143400a80f901ea03148c9866324961f1437b81b3228a075c4f64013806e07c438787d90e16429c116824b05ea0bcc2a484eb0e261b5c39a801301b2))) (q (q (ReplayFast.packedGroup 6 0xd2c0c481cd08ba1afc066841311990cf6356848108fe12841a4834b106e213c4329149108a21a441d88590656050c2fc81db0c9a062406a885308460abe206840b019a15e41fa40d58d5a105c2bf833c803b00742ff8b4501aa22dc4368485116103561a491810d2e0d2c1a68477038e104c43b832b0bce2d142ff80d5175e0abc4ca898b12de26944ce887f093a193420b833d8f8a1ee48c542af83aa0d241a58413065612144c289691322266424f81890afe19344398dae82032564242895c81ab0d1c1a4834b1116224c444888312ca225c44086a903b6193406a83a507da14942b2888f082e15fc2ca40d5882a462c447921d0f61007626c84c909ae134406a897f12ee007494840d581aa0d1c1a688ef0bc2115414386430a7e254a06ac463115a03544bf89810e3600a4080897483371c044bb4101863207643558255020237e41608623226a23bc088828e8203062418c81d90eba1d5c37d87f50aa6069c90180fd81ea339a06ac8ad0052118c4c0825511de0c641a3834d0bc2115414881110582154c5a98df880530abc01488ad005203f445880d508fe22da07ecb81116103561a3834d113a178449c4057811e0e9a014c057020200a423f89850312120c44589990d3e229c47980d500720d4c3b686f101fa04b447b40fd8c9a44f407e85c70cde204408e875301ee1252080c057055e136426484d709a24a044bb801d890a161c3078347069a007426c84c924d2179207ec349069a3c3c22c8f1480af0abc02b897500ae00a44c280fd068e0d34080845924da3afa080c347069249b475d40fd868e0d241a5834d01fa0404936904108b240c2080c1a1068e0d240808459033611449368f1c833711641a383490336198481e419b813600e41a9876321560eec25a924682030d1c1a4834d086e114439b81a10336076c250845f08c20404351926d01360d1c1a68d7f20b200dc32f90c322da1c2c25e90ab256e0ef2080c347069a040482c803709de30bc86141018136128419e834d00720d4c3b1876921561f841dd83b7096a12f41b483fd0b961ad46f88100886f06841a3834d24da3c8a07ec349069a1cfc04d80d500720d4c3b1876921561e4c3f083bb26760edc25a84bd0a96153c07e9019204a0fc41ef901e81fb076c250845908b610dc6b480f701fa069478786f708a21efc80d86a30b9503561a38349069a403422c900880af0abc01480d512ee118c41e899103b2234419681890d5e0ce402b80cf10b920f618c899881ab0abc23180d50e020c644c0470190ae311c4bd40d58052035423184810e0222fc41e8c4711a91c062408701117e0d241a588d9019a45d420a840d10a523ce1a4834d1d66116475a48d98d620c9c0ed81890672015e24f8349069a1d743aa81b300ae117480c47018902076c0678701117e311c4d048c9996a4c92380c327226211a21f9c347069214fc1d240d5855e00a406a846307e62604246841712f5123618c86b103b6062488984af02221ecc89e87f50b8e0cda1f9c6b1064e076c0c4849f06920d3424088bf0e7e1c04464901908ba123435f83f323ed232602b83f123ed1c0639f8349069a1c041fe848d203122fe18c89a5112e240c2f0812d05c20a5a380c1b10d620c9c0ed8189093e0fcc8ba40d583120cf41a3834912ee26643268463064e076418c873f08d21bec3a99131034a069c24a83fd006a03dc80480d50ec624d2234c75d110d0fd624f81b30e021f143d5846887e71cfc1a4834d07e20fcc1fa90190366116c3e2473f86920d2c1a6901708b2407200ec455025a0072157c34906960d346bc918108ee17fc5a285e70d2e04cc0e3841315f621dc157873f117e224c4c5896f116e07540c48c4d11b122fe1a4834d1af217fc5a28afb117e12144368b45090a0d241a68477038e0d2c8c086970826220c44485e7026621dc157873f03b606246268870917f46042f38349069a35e42ff8b4508ee2bec0998877055e1cfc0e3834b0d2e104c445898512d222c40ea8189189a234243bc349069a2d142ff8d7910ee246c242891290e7034442e455392ea10ae0ec818903490cde32686a50cdd074e04d8553045d00a61a381d3066e10ac00e8281005221069368fae80530cdc215801d0052135c268812d099213642c3871b05020d1c1a6926d1d423e9c330c0370cc11c6e242897680530cdc215801d025a0a1c140926d0bfe0d241a68d79068e2bec7c9401d805200740988b4511dd10ae188842b05022274479871b03121284088834706920d3442081d71192069437b80570d7e117439bd26d20691c6e19688be80af1ea4250845908c2015a215d26d068e0d241a68fa708b23e8a19bc1d322790bf69078a8083a70c4426c80290992171c228893d0bca240c38d827504ee0bf4479864d03a60b0416d887308c61a940ef833683a723cc17385ff11de074c22c842b24da0d1c1a4834b1fa23aec7c090311e3a059c01b811d23d244920e9c903069a0d2c479864d05ce0c441a3926d20823e1475f8fd71e46059c8928873214e2ccc231870b03a6457c8dc471b8e6e1c6a49ec28905061c6a39bc4d909920d1c1a682890bca17fc31d88ef0e6e11647d38b8b1f791cde31d834706923e8c5c58fb08e370d1c1a687370e3611649368ea11dee3e4c01b8ba91a7a1b9c37687930e2234ac21a471b868e) (ReplayFast.packedGroup 6 0x4c9425085810eba1d54881834b030617dc18382b909a223821a5c115107e033c19681ef03d6136426b81b2835303a447f41a381d223fc0f780e903d605540d18587069606a4352859706721d542fbd10303de07b40c18307022a0cb441f88dd11f2238489085810c9e0bcc3df880d05463e422c3c1ef03d623fc2cb8d2f19e6351c14d88dc869703a447f81a303de07ac0aa80e90b2e0d2c0ec88870eba1d5488184d9822a0cb40f7883f11ba23e406785810366094c15382a11f210d2e074889a83472394074c115065a07bc0f6828f052203a40d1894f1092251c48f80cf0b021a8418483070af224fc22586930c92060c0df89071146127c1a591f508f224ea0d1c0e903de0a44147811503da13643ca8309060e15e422586930c92060c0df86010b021abc2f0812d0a5211e40d185f70632161c08a832d107222ac06781e323e918064598319133d17fe3aa91030eba0cb406781e3101a17f615681b28bef128424f897289b307bc147812d09b1154e3529325110e20e226cc0e903de0a442e3828f022214a42f0845303461a9419c87570fea16cc2e584d90af2154c43c45cb85860b1444845b3a4da3f222a9c1ef03d605542bc8923125e0b2439d44d9866e243a0d1c115133e219c49888951346033c2bc8553123903a60f7828f0222045419681eb03da03a44a7899f10ce160435780cf03c61364992875d0df622e40c381a3016e09242b29297260a107c29281b312be088c099808f056e225409c891c89b30b9c3ca40e985ce1e5407489470d42193c0f782910b8e0a3c08881ed11460d2c0c384d90aca092405b860289b31a8437e40e983de0a442e3828f02221a9418a85b301d2204c3af9325107103a60f7828f02220a442e385b3062a1a9432781ed0cda15941248839116615a40f180b7022a0c54352883919a6107c4598581019e209432783390eba1d5437091030e8e03a4457825300a2492c0c782fb85f2136417d45b3862a1a9432781ed03b2221c0c3875d0eae1bec3fa81a30a9619b22ccc0312569165e18c889a88bb07bc0f5845c8b2b16cc8518cee8b0f241c18c889e8af307bc0f581ed06120c1c34991088aa71a9c08a8581065a07bc0f68309060e26343248183093e36ba2a7c5650491152e2b280b70491136611486c289af04cc15b44d18bce492a264c7e7212207ac2bf90bf0b3a01c4292822285eb0bd415382a921f512d62f382be88c3118442d448d883a106c4b3447d86b60e92231cc4722ea118620b88508407078c98841a7862a4c9208ac8bd11b6231444c831903b211840f784631be61d7437d8115052a044421588ce822b236c44c846308c2234c19088c308fa045416e886e822b045416a88c0822b23140ec8df30eaa1d1c8dd8a810c9e061c3ab87f50eba1bec3ac873d06321abc413825704b204e42468115034e19c452c8099045a1c9c39285f7002a080c158448d918a07646f9875d0df6451223ec8c503b237cc3ae86fb03de0a4c088914488c7118446281ef03d60b04149812d10de0b24161846311ad118646288db08c20c6444c446188c22262231c6011181118646d85c7118a233c19b88130ebe221a22ec2d90c01116e33a86770ce510de0ea8a810e9a472c3dc8167211505b62f781390de61cf43ff816d0c4a18bc088923087fb141c272852e87e717f429143bd8d4a4a6419a43bb9c8a392c2d98e7c876f0c5c5aa434d83b607640eb89fe869707640eb884881031abc954401d803a02021a4c41d238504663588118868f104c21242af8b020aba19ec7430e190cce29f8466855f07ec1294271864e062466e41e18d7201f20e6c69708f9046608c89f2828707846d0410186420994147405787661ad200ec057003a02dc080895b109e124c465410192b2015e00e810107c20d1c1a48056820304040a1801d039a120444780b7106e124c43841cd8202050c00e888b090626541f083f283370c641994101869200741a383e102020e9410f83a682032d142ff81011101050e2318981115a0c640cd40ff8b6603fa06ac1bf02f500a61718076803b0d1c1a4814304e200744ac83a5082a050c138801d068e0d241d283a9084601c442e8969133222c40eb80d101da42443ad888708c5007600e802904aa0d1c1a482af069603541d48071067a079488e87b7212203b406880cf0699035635684810942115c94888812292242c4b188a912aa0cac2fc888503b619343d880d5039a1efa1a5c34706920e944b188a907762552157c41d0679050e00e84a1005209541a4834b132211fc240899d111e256c8a489a1116a262448b86a303b60624326832b02860edc43083bb055e2e921ddc48d08c50ede0ed841508462214430896d22ca1ec2138c52504e223441dd841507be0edc3f187ed22061d7c231885d0d5e44849928225196d0ede1db83bd0b390fd6357859c877709c4468801d005209541a3834b07760fb21dec6a113310eee2b283b70a4a0d1c1a4834b10ba033c4ac83a700e20eec20d8969081a102c0e081c70d2e1a541de87e30b2e118a1dec985019e0cb41db84a122064484129822503f60c3c15f8929122619542fc87bf0a7e2eba1ddc5990fd61b8407681d711610ede2c088d084e3149400e802904aa0d1c1a5833d04e215941f692a70b020fec1a6c8cd0846232a0e6c5810af21a1433e84a10692)) (q (ReplayFast.packedGroup 6 0x16040f282ab0e62094c89085670ad21ab424e84c90f121b8c07680eb00a220a41a544c9822a033c2c082ab0e62094c89085670ad21ab424e917d091e0d0c02e84c90696124a264c11508c3033c284434b8e9a027c1888115065a00b43fe92750c9e1b4c3e2934105f50aae0f287b9237909660f286ad22fd095e24680e9013e0c4423140e9822a12342c0809f06220cb40748257019e259c4178943132e128c35793272492078c99285670eba1d54370878722061eec8be848f2242094c299802d00a2026c29880c503664d043694257907203a6074885a82ab426436786bb040e0a64297927100f903a62468461013e0c8c12b891f129e24dc1a584a30d42193c0eb8115019e1604196815510f60b7426480e90e961bfc34382ab150105562518115019e16041968155120e06ac09c894b0dfe0b7c264415589460454067832d03de07ac0aa82d51276132409d86fe84af027c191848d06220454067858103d645e4357932724924c9429284df017202ec3ae87550dc2440c3a387bb2242094c03880510a92141c11182df05aa0b7433b85ff105624844868a8104ae096487f45ff822a033c2c086af013e0c4499287552206094c3ae86e10f7601448908787249202ec05c932703ae128c8be848f068617fc0c3818516e649622ffc115019e027c18893250eaa440c129875d065a06cc29888790bfe21d2298c139027614c233bc1d7022a033c49889711066437c4d1891d112a061c25186530355118604f8461064220fa230c09f064211844754675813e24dc48f832108c117fe2ff924a86eb43bc1ba850b24f9147e1ff91ad239e356437a87810ef61b443b892c3090243ba246c98f013e0c448ba894688c304542c284a31136075c47f809f06220cb419188e505ce1a9444388f10eba1d543ab864d183e1d4c3c391030f7e1fd433784e70ff646b48e7850b0b46147a035c48d08c101a6035806889231ef43af84908ce7037c01546718312459c6f68df88a1310740f2911e86e319341ba83710a120fc43e387ab2329070e27781c3049d19b6000800b0239145e01f91391a3d01be26985170a2a01bc015453381da03ac029802d013601f495780c48a631dd442644b38a6612cc298402f805e324a28cc519265510f621e85bb021d007600e89ec8cc3007456541fd803a07f22eec01d0bb9144e00e85128cbf007499a4649803a46ba317c01d13e90aee00e82ba8b5f00742d744c1803a13022aac01d0aa9189600e922e8c0700749054601803a44322fdc01d2119051e00e81468bf30074847402b803a00aa26dc01d09b5116e18c8df9236a116a2fbc70913d1172e01d925681d307bc0f580e9120d1666122809e834f1a940d3459786320cda1fac58107e9161e03687388ad7079c6af418d8bf606320a6c10b0ad502f60a680bc8af31ac45f3441f883e333a26cc41f1af5135e20f8c9e89a3107c6ee445d883e36ea158c41f1b9d06be20f8de2835b107c6e941ab865636ba0d1c0371a050636267919a8317037c95c4183a20620320b6d30b0b962462074d14110f5027e08a80e90582027c4a7899f10ce160435781e30676134420e8996813f03a40d1809f03c6077c41a82dd107d027e0f781ed013e1924326864f0612249204fc1a30d4a03a4160833b043a086c04f82d705ba0b8c46e818302da20fa0c1c1150b0223e20b6c8f90eaa1a9408a832d09a2107c3df85ff0bde17e426b897c813f068c35280e905820cec3aa8115013e05b40c1818d0b020b040c5833a831b06b448a418b822a033c3aa875d065a07bc0f584d1083e10743df81b30bce04cc15f8910830704540f781eb10be210c2c081550af2117442a884723f2218a0b6c1a30d4a03a4160833b013e1d643ae8183031620d441f82df10c605b4242885a83170cec3aa8115065a062c268841f0bfe1efa0c5c115019e0cec3ae832d111a04e40d9849d131d060e08a832d0d06160442f888d019e04e40d9409f8eb21cf40d180e904360b0408a81ef03da06ac0c18307013e1a042c0892b10620c540c5818d035a2454158824d0b3238e20d6c2d511f1027e0f781ed03060c1c0d781ad0eaa440c0d186a501d2087410d8115065a094c12887bf0a1a027c26c85f90bda165c2fb82f31c82481438c85868bef241422e892e8b2f0c542cb82d51209161e01881f089b31d5488181ad022a09440f781ed03060c1c42a892312f21364268409f8eaa440c0d6811504a2027c12981ef03da060c18385871046211c18a818b05e61664720458783de07ac0aa8755220606b408a8253065a1a940d787bf0a1a07b40c1830709ae245449585ef05520c547208f9d0a9700c48e644d78eaa440c0d6811504a2134420d841d09ad136618a82f31c823e7407385911d3e091c7cf44d783de07ac0aa81ed03060c1c4ab8967124e24441bb831505e617bc7cd8e411aca3e72268c75b0fce1d74370811503da4c3c2a58c48834707bc0f681a303060c1c1a5c91f030e228a0d1c0e90346251c35081150b02212406781a9065a07bc0f5834b120e055422e82d71276252c43d84a10bda04ec87d434b81d2068c4a386a1022a160442480cf03520cb447282dd05be21ec4a58daf093a250a0d1c84903ba21ec16e88e481d303a40d188e48353193449f41a38352068c074811503de07ac0f686a50b2e20fc47688f903c6) (ReplayFast.packedGroup 6 0x129401e8a9902ca0e1a01ec357087e00f21abc441089a37d467180f708b200c40b2857086a706940e280bf039e12641ab848306a60ecc220844d1bea338c07b8459006215c608e8caf0dd2191c2ef43b3838a073c0d280bf09320d5c241803d06a71114145844f1bea11641a94357817e126435c84a506ae2a540b28387042f0a2c10b438799c611341c34357890a0d6c05f84990ae200f61ab821d00790d5e6cf8ce308aa13c41ab92e5076515c614585708d73072c0de93148933072c25281bd13d21c240bc8451042f113c2b841cf838a069405f81cb094a06f40e789e90e1205e422781c5034a02fc0e789e90c3e029c252870909de055c65c82170931073e0e781c48cef029c381861f239912669368cf8839f073c01884ef03f21c443f084b50ba110fe936816519850e1e9368cc285c303d493941cf894a12dc2d085a90b4e073c170816519720e1c21f844101de0d5c1554387839e0b840b280311a0e36a410b8d15014d0b862528cba839f111413e8d38817f183c05f863b00620d6c2b8926d055645b205fc68f0d3218f405f8165007906960e5868f037a1a640d283870c7a11442f081790bfe29420d2c1c5070e06940e782e105be2d72170c4a5102e2d1c1708bc3090229c20e7c4a501ce282c50489df09020b844d741a5838a0e1c0d281cf24da12641f8867719220f3464d44998d720f9c24c46b999220f64650467787ce0f546ba41a5894a129c5ab8bef05c206922ffc4a516b212045ae4387839612940de921702f204b41a5cb5916ba11fc4f441cf870e19dc1c383d907ce369c0e584a5037a32540738a0b1412120495689ae838b17fc62e86b9069607140e781cb037a355a35cc0310d72353436186cd0dda110496e8d548d8700c42ef92c319bd1ae627891551aaa110c9728d610d7234b22ffc6c3197900f6053803d0bfe4a22361c44f24da353235cc4ed229d0dbe0b5836e8d2b169c6e24685801e4542341c33f068235ba33bd26d1add19d610b8cf8896b187c25a43539b3e32041a98cae8ca3187c1fe435380620d4c88385de8bff1b242ef45fd889a362a2efc031268517264db89b308fe26ea2cac043011e1d9a2b8d26d1b3d154e14d825c8a671294253838f8a2a0e3a298c5e10c810dbe0e781cb037a07141b74131808604c228fc70321a913261748594870f12942538386896b087405344999a1e35f2075c4e500a203aa24ac45921dd1236277931888c735d49798d1c88bf07cc388870f0fc21f64216c5d3097a438a133c26715c90ece07a8d4486df355c639816319ad0d2e0b2816718b90d26028802e85f700ec8e642f988b20fc422f83f723b21262166c3a31af90afe367802e8153014402980a88557169c2d482719b064b946994267959a2b5212bd23514620c5451942298bbe176426d422783d62a4c23f8a8c83d7120454d41a597d6120453f41158b52139c33485490ba61fbc85387351149028606e80df0c0501ae035886700d6027c0508321129e24c445c899f030e078c08a80cf013e0c4419681ef03d6160435791890eba1d548818747101a44844c6849f21e619540d982f50f7e04cc25a891c814323fc035c09f062204540f7806b104620fc42f86a110920c8441c8553108e07643ac875d0eaa1d5c32781870e7a1bec3a387f5059a0be41138229167e15a48958b85034a171c088803505264acc16f82dd05aa1b4c431883510861724912406b80d60fbc04f831104ce0c8412b8947116624ac0f189870d4a0ce43ab87f50eba1d4c327819b0ff646e452c86c1213a028212bc09f00d6099c19082571142247c8d5892684af1a8408a8581013e01ac13380cf07de0c4419681ef03d6193c15581e3230e1d743aa875f2206203413888af093e063c0d987bf04ae04cc2f382bf113d09c608a80cf03c6160404f8311230e1d54881880d04e220b43a38a81030e448411482270eae1fd43ae86fb0c9e1a841b788c92256296405d85c90e1607c2138c187013e0c448c387570fea1d543a3875d0ea6193c35081150b020cb424f82710ff61efc52c805906860bea155c6a1013e0c44451893f03ae127c15586fb0ea60cc43fd80bb01421e0438a81f0814302846f090888557193c35081150b020cb4398874d0f8a203454085e70552241c16a926484b3107412c4267822a0fbc04f831111f223940f191870eba1d543a991032242027c191889b05ce1dfc3fd88f084af17f43e441558da649d2075d28900621c2c38981550e1903a6356859c80d703ac03580e912d610644c740eb90be01ae03580e9813e0c4424680e904ae06a423180ea83530794356878323ed03ae24680eb04ae24dc07481e5022a16048be848f035245cc08a826707620ecc1a180cf223a142424983fb0f6200b402984df0a0a1ea42b890df0faa19449a0842d0929099e0f286ad2242477439841a984ae1234075893722fa03a408a86ad0b02099c39887eb224249342ce84df0351099e0f2826684af095c42441a98dea42ac84f40eb891a03a404f831101d6118c42440eb891a03a435681150b02027c18880cf03ca095c075859b22b20d2490c87eb0fc61b843c3910301da00b408a851f126d03ae49b8115019e03ac2848581110a1ec4881825300a21d1c0f286ad0f7215a424e809f06220cb4200834103521f1433a818705f503ae49b8115019e))))) (q (q (q (ReplayFast.packedGroup 6 0x47a03cc59121b5015e2428bda807b49b403c83e500f20f641f383cd042e00f410f811d015201e402b868f0d32129c053863d0c3e0d6c914411d823a02a403c83cd007a36b402b84a5094e36dc70b8dcb08b20fc45f583a1014e1644608411d80f211040548079079a0f9c6f78dbf01f63292054c07907b2015c6f28ddf1baa139c05484411ba102a602b807907b237942d383e7194200f46d68da708b2113c66880f7006a071421a40799b16015c01e868f094a1a6403c80a9242e1904110863c8153015c6cf80a90c4612d46a640a980ae072c34781bd0d3202a432091a302f502a602b80790152055c25384a5007a49446b78d9f05563104160817508aa330c2138271031e2d6c5ac8b57023a2d1a0c7c057007a05d422a842704e2330c16080790152055c25384a524a235bc6cf82ab1882072c0de924f17e62ffc5fc8bcb023b047435880f509361fbc3fb87350dde098c08d818f0626195417c87ae81531a3c34c8c0313062d7203cc03d011e02a402b868f094a1a642538079181e2a3c2418c1b0a7e18f203cc0a900ae367c155803d0d1e1a6403c8d7d07460e64053863d1ade138430f81a518620ec41e38d7480f302a402b8d9f055600f434780791ade4bdc033853309fe14d405384e10c3e264c2e88c310fde1fc438386bb0762147c6ba859107a6366203cc0a900ae367c15583f107f20fdc6ba92f307a60f5468e8d991922139c2a481a50c36129402b8d9f0556139c2a481a50c463534384861301320d94620849b039e174c334865d1ace1efc14387551986298c404803700f22f620e7c54906821fbc3f990a70ede1c1c3ec9259045a0dac1b390d90c9e0dd20d2c3410ba21fbc3fb87070f4e0d9c24340a980ae367c155803d0d1e1a6425380a90c1e18f469083a31ade35f40d2841707e235d497983d31a3a3664273854918d90696253803d0d1e015c34c863d1a4235bc3078d9f0556086467c83730ee61f8408ec4ef0ba102a601e81cb037a129c0548d2107461a0c6b78d7d095204740d281cf08fe11644f48c19025a05ec1608aed184619c45ea41cf80ae367c25284a7182630345b18623025a2b9c60a8455084e19c45e741a580ae367c1558c41094a126c20b841907e235d497983d307aa34746cc8c9109ce15242b687d50fba1f6c853876f0e0e1b5c3f092590a160dac1b380c30ba6061c1b88a1a823b35f4252811d082e2d9a08ec4a5094e089a054c0571b3e0aac25284a7014e138430f85d10fe21aec28f811d015207ac54940a980ae367c053861f094a288401e80710151047602b8d9f09c2187c38182ab0ba21fdc37787ef0ede27a401e81cb037a129c0ab812d142e330c0bd8d7d0cda0b041cc86831ade0f1c40b87070f9a35d41d88bdc8153034428440799ade1a0c02b8d9f055611641b383691b6209c202bc057023a072c0de845102f5015e08e8157088611346c1803d02ea330c07b803b1c261bb43888353089a00f46c5811d02ea330c0ab84431b0603dc70986e70f2600ec0548c9107aa35d41a284a5094e34846b7845900f210cc699827f16c6073c02b411d889a02a464883d51aea110c6c1803d094a129c6c581a5242e047469083a3059a35bc6be845907e207ac607411d894a113408e8d8b08a2330c01d84431b0603dc053870309ca0bec0fc92730e121c2c241827f0f26499c69941a5889a04742288cc30c76069208ec5fd089a3534252811d242e11446618167059a029c381836e859b11340548c9107aa35d42218d83007a12942538d21074635bc6138d7c823b178422680a919220f546ba84431b0600f434784a50d32129c64389e90c8a34846b7845916c6294c1f882cd0bfd02a6221844d1b0600f425284a708a217f4661811d015206942f08d210c7635bc6a6845902ce294a054c11d0bfa1144221844d1b0600f425383571a4235bc22c80a9070e0a2464389e8870f330c2528d67034228dc578848515dd02a62fe8443089a360c253803d06ae34846b78459094a047490b83a31afa11446618035015235340b38d3d152a2a3437584190daa03021abc5fd089a114466180a70e060d5c6a6836f8c520bea1abc0a70e060474221844d1b06114466180f70bfa129427282fb1b6a1c241448d66823b110c2268d8308a2330c07b803501520d140e581bd02ae05ec08e86e70dda1c4435a81cf06a743c405341cf889a00f42538d211ade017433a41a5814e1c0c30782fa8153026c04c8462807b00f49368c63089a00f463981cf190100f61a98699007a0b0434781a50c82072c0de817f094a05ac90b926d01520d6c6cf40a9a4da13bc9208cb9001602a40299273014e33f4702844f19890d4e0d2803d00620b0470384ef24da07e46c58713089e1bbc1b78cd70cda49020d2c44d0349085e7008dc1195603ec6ea41a5a4da362c221803d00621144226926d1b06069466186cd0dda34f20d2c78d0fa633f201ec03d034a49b46c58dd5042e32ac1a983cd1b810d4e07d83e51c01085e93683e71b1506966398031034a13c41f083df06b232ac8d98e00834b0f646c540bf8e1a1aec973403d807a069405f81cf89de113c2208c5318de00ec2d380f7038a10d422c8c671c0a19da0e2c0f70b4e1e6c3c986f10fde047450f85d0834b320422680bfa4da318a01ec1a5038a02fc0e7849906a6085c05f84990d72) (q (ReplayFast.packedGroup 6 0x107440b4867907611e20efcb5f03be21964ef841d16b9218e10e83ac90c349b4758479590a61e5436440ff90a649b407f4005a4da001242fc0b50bf121768c6802a90b729ec55283191475216619f83452095215e359884483bf29445818b5f168e077c59b4855969e2ce45828a5503be2dc2424c4f109de13948314795a4da21243ca4853a4da402a428d26d20291b8e3718bcc8297052c23c884f8d16211a425c58122ed0d1e1e483469093039c75848478d261a5c2d648458aea0df485b81bd0cc1210e1968d4e907f42c442640ff9f063e9481f80ff2095064e04f8309060e064c2e1483d8e42272c20d8ae890771a4c34b869b0b5902ce0598305046d125e32c849687670ecc6014839958e0b1457148378c4618a476d483593d22d3c1628b3890131aa468c86a90c5506960d28825101120ce2b8919c80df34fc18381c100dd20260d2880890630b1c5be403d871a00f400f81948fe3103c3f880df07191f6e3528c248abf0c142af45cd8b9a1f6a1f1c54907c520be97689dc905b487c5e3482b945e2b1451982c715b91a660e38698905327a45a782c914a9209e11992f4904b08cc26d4823852246dc14b4813877e103a33bcacf04ae12143c4425784ae19dc53e831314dd1e26569878890233fac30f8fee8cb739440b28f04867b0b4c19e81f88abf157c32d417f837607240bf480f8ae20af2404d1c909b50fa693683e91cd917562b882b88ab7156c2af81748213042413c43878ed2187c1c345cf8baa12dc2e74127825e049a2c5c58b1d5d1fde2c091588fe7042c18646718da619c23f8c4c108151fbe988833b0fbb2e7c61947898f122eb418b8be88fab40dc1b98f608eff1dfc1c647cd89ca141c61547bf959e2b0420e89c28ab315643df8a25083630723dfc417083a28623d7c03726351eae292847c8f5313bc83f47998ede0dca3cad26d1efe068c758478995a62b723bfc6df04311dee53a847f14f51dd61bc83bf09b51bb6155841d1095182634b86088ab328a461a84191841042608486ec82332d7408c8b468aab15642aa477393ce4cdc4f0841713c91dc616489e88b3f041c97f42ab93720aac4d842178b3e085a39cc03f0e711d669368fdb0c3e3f7a3a1c80f21dd0c0e18192d504f11cfe8a98d348e7300dc01d8e8e8e6f3cd476781a120411c9e0d0843e8e4b0c645d1472195d6273420c8af28e3749b4826471989821042384c5710c9117ee2fd82b68e0749b482d449784ca0c2203cc4df00f1077e0ef8496814f00d405346eb89d643620d4c41d0351195e32b86ea8e03076c84546ff883645f20a7c14f13b51bf6046808700d600aa0c7c1fb031d1bde1a1892c8c230cac30844978b02125a265c6a7099518968ed862485f7141c17d41cb8b521c9a055c0ab015e072a1e1c3c307d90536149814d052d1bd65ba8b4f06322aea379d26d1fa907be15b82bd03de15c2324d1db0c911bc69368fd88a170b241628a66842b085428546ed82160472375c26d06111ba61358306876f0edc5a046e78bf211e2371c31317691b4e8698a708da32ae45a3831916c116b62d6811e8d9b076419d46c9a4da396a19ac6ab066904a6094812300551b0e70681f8831f001c0c746b98a0e16a434ec3431211064e26781930056064436f4699837e02d42fd41938326196a10bc21724aa136a291c6070a451a3e141805a8d070dfc0154103828e00ac081817a8cff014c0288f568cef095c51e46758cea2a2452e82c514e119d696b82c305922e4a338ca77261a2f822daca8b14e228d40cd8a828b5f16d42d745578aae196a32ac3bf0ac5191e1ad84548c83291c5908b2a8c671a9c31941cf89ea073c2f2463d8d2e1a34320463b8cae19640fe461b8a2a495223dc69b039211ea093c12700550c3e32b830e8c131a4c30446139faa188482946098ac615c22ffc3c1081d17f676986211dad00f601e838c8b93043c01545c38aae195c26d45ad8b5a181c26d45198a322fa2285cb870a162f822e0cb831796488c53845b7a44223ea2dacb3d1c32059c70f45af967a386a2c5cea90c3e3aaa2b8c6090c0a136a2b6c7990b9115762f78a608aab157408f4551889a190a127c7e1049d14d635386a9180114ce2e1865a8a170b1c53b44b58a1605ac25a451b8a3614cc8178623204d14ce31086292055147e58582c31491146e7e78fcd0c3e3f2a289c5131ffd14665c682c714f9144e0b581631e7d142e71381671cbd12d60b18f16895339349838fca894f110472e44a58b16155224dc061221d12664f78a0f058a27ea248c44708ed05b60b6894b10f60b1c48344638466158a21fc0350dde1b5c8b1443598aa07c2219cb8914ca15421fccbd505862e621fbc4eb09de3d1a1f8c0370e420e8a1d9cbc7058a2e3a1d1c03721950e862d3925e870f1e9424340b18a8e49fa054c5dd015102b605880ad03950dd65e0841b17910dc60c9836f832200aa1b5c6bb09650da67ea81671e410d5e2488daa86a7144c33c42f9823e00f420242cd8806452a155c417136d09c616a85ae80d313ac0f9403d807a01a210cc03d0a31085e01e85b683d700f499440a3807a028a0e8c03d0b81073e01e85b4839700f486441c5807a19fa0dec03d23a1069601e8abe831f00f428d4175807a42ca081c03d0205047e01e869c823b00f40e840a98cbe1902053c0f3032e) (ReplayFast.packedGroup 6 0x90c11d8fa105220c241db42cd8b0e452c1f788a501ce0b347dd48a584263f1494487130d9e3f040b5807e8ef3084c7e284e5267a3f02274c6d721cd0b368cb82cd07223ed47d7877909d1225e04c90970daa1f6492c80c5062e43622d6c5ad0e411a0e327831715a118c66d584850c6119e633c80230d0514a6294833a91271aac31646c389d61b0a447c0371912434243bc6730c9221a634b860b08251a561a2869486eb0dd44fd4863875e467a430c7b7036245ea42fc549045d0bf617e888690af4c0c1fa484789de21a2422c031247d038603080e08a1f143c94f906690870cac1938b8286070e041814829840a39b2413d30115c50d7e1af8048824346b409091ce8fe728d418c8a708f5f117c82947a98b024a5a2afcd091ce506f65e48ae117fa066c604411f837a157c08f450f8a0a143c7b742078a0e081a2dec46f0a3a16f43064773846a0922390c219071918ce89f86328c0f302c5e682c51729060627881808af346846d184c08ac32b7c9848ad48a5f4284297455d81ea36d22acd2511a1a181c89444c98a921322297c65709b513e60fc91fd0f5113ce07a8cea88b717b42ae443b83ba210a08ad01120c63eac7c4811520c1008e011843b0dcd10262048bd3083a21da20bc33f068240c21beca5f14e503fe12280fe86df193c5db432f914a2d3a183c3071a7e0dba15dc8a313d102ae05586028327218c810418b9e323bbc7138e8d09ca217207fc88906b603fa095c6cf001601f207fc575032604ac07f84f90b8e091c11e856500d60f7c1e992690bb6110c27984db06fa062c4458071011a0aec20b856d16ce19040678509042a4b8c379872108b615620c9c12b01fe01ac1978193094b11440be419380d603fc27c812b00b615d4197818b0426175411e8192865f13e402d8575047a08442ea808f032729342b085b28317088c1d683a9084615e2095c0ff0bc204aa0bfc4e518ca14ba095c12b011a021c108853f00d6276489680ff09f2091c11e85750bae17741f9839906f20f4c2ca87f303260edc3b98852825714fc11183a90a4203fc03585750bb903fe413832f011e48e41238827065e023c891857502fe05f411e806b0f5e088c27983df025604941e986b300d618bc0c584a50ee603fa413c53f0c851ebe03581fb04260844003914d0c860eb41d4832f0a4233dc2ba8577108e2ee442b91a48ac31b8c1db43f991260fe222fc66908bd0c0e41d91a6815f02bc181437d8c0e0df2291c5890a4502ce2b080b28eb3196441342f586520bd22e0c6750b8100760f6801c88bf139c22f45c386b6485a2dbc2c10b6d15ee2bd857d0e0d13ce27985718a72136a15dc57105750cbe444832f047a15dc2ba83eb07ca0f7c1e9806b0b86023410f82110f5e1d642ca841710de19dc2d94759852201ac063888f082e21bc3ac8a168b87222414883eb07ca0f7c03583ad10be14e420b86610cae19dc42888610d9216cc42980e72151105e38d886f0de10cbe444823d0aee15d41f583e507be0f4c2b2806b0d6620a420b808d043e08441d2832f0cee16cc52685958d32203a197c08d010e15dc2ba83e5065e064c2ca88450b3d105e2b283e5111220a411e83df075a0e9c29c80050b8619dc20b88528b8701ac2bb88890aca0f9441486b30b860c2442285f6905320a4378489385922b2228fc51f1631217e44b82690cc120f60df81c710bd1c86390883d083a272221ac037086921be10a89ab083a10ca3f9c2750fe609ca414c9e9105226a4437889303ca160420e91589153032c02448a782ce05ac715489580e207ec11147af912a228c9368ebd0f5e3d7a15dc69905752256936904e90df22544f4472590de2c043928b4e90771a2c41d48a583ca2772451d07125f2188c3149072914307948a1489f8c26413a44ec571057520464088fe89137084c849489984160af244bc5390416088a44acb01059228fa449cb510592295a1bec37d08e9223e32b826b1105223650289c313f20c4c4e748639e6a41b407b8ecf10c641ba445c3790b12102a444c3e503bd1036207840d0b120e32432c86516bd220e33988818982103a39fc03b006e3a422cfc59f0e7d21fe339841090f310e422a440580ce0e6420245ff805619cc2ff440988122802423c68b108e14743d64869a51e07ca431c4e51b6921760738de890973c340b28e5a8f2b0c4c58746418c82212c3ca8a48882f105c2fb484b8c822c84591441786ee1dca204c41713fd074620483a681ff06f40e880fe902f2aec4e0841d15791efe2bf8a148f2b11fc2428a448af315e467b47258fee2d42371d127240d099e13386e30e4a0b9c18b826689572f24604831915c1077e10d84ab043a0f7c1d682e305b20b7c2b281de8317062c42e4417882e10744fe43b791d20edc55a457991c6452a255c21b048a08f412382c110c60f7c10e8869041e0b745318577013e15943ca923d0af212ac50387bf0cae19842608523242e08fc2568b11179224cc2f989fa8f7f48f456087bf25d512ae531881716222f245e386710955205e40b8c0110962c72434c86910c70f7c10d886290ef106c5e844ab8b0212aa155c2ab151e106c54f406f860e06fc03748738b021f12438cb9f0d461ab461b467381ba19ca434c2c110d121be11f8b7110962c12436c0b919fd148e1c0852290d32d745af89df168e))) (q (q (ReplayFast.packedGroup 6 0xf341f38f1101623a320c5d26d07b23c320bdc17b1e32064471392890e261dac11e824703920f6c0c58f1283931e14786419182f63c6427282471d1a00dc10d821103ea3c04771870d0d760f947868c3f1e2d05ee10f817b1e1a091c0c884f103be3c0471381f50e261b3c1098ee300463c5a0ddc21f1c4d05ee226821f1c4e084c771805100a63c5c96d821d1e0105de19688728027141c329400785360e02002c325000e05dc374800503921a440dd869b0c8a110423c801302f6485a02fc62100a5001e02f83f9000e086c63e400782ee383c94487130d9e001c02883250dce014a1fcc73b02ee1e7c10d8c75006207d439d800502ee113c2208cd907f2004a3cfc21b000e141c3cf80130c3e152a3cfc325000e314417d861f00251e3602886f68e7705dc2728d0487f305046f54177843a0c940e4821f037605dc37480050d221a6c2208479089a3844009437d87f20df454946e986b60012373c02f00251b3604180890055138e2718cc88d63188c2e743558e261dac1aa46a98d5e1b3230cc83b0dcd17362a390e28adf13842c786190b9a15ba300cebd0342402a2c4c1d918d110b633484e7085901be085806e84a7160412945718fc22062264c4eb099104ae01d87e924e604ac38945298882408a23dc4eb08f514762209074895b0a64106447b8fd2050638887e10e2600ec2d38141187500ce1a292c8804700cc3c6401b8036008a20bc0450f3d06461a787388217064437440af821602ba205c343082d0bd60f388a085e70bcc17a438b89821fc21c2d0f50fdd069604f81a4842f11ec10b4381907e0dca11fd26d1d4d0756311866e83730b54080416f90c205ba0bcc53d0ae1057635386a1181504660ea81d703b226b2079c47908ee14741c540e981da43b407440a781e6290405340cd819a162420781c70372102c1c0888b02f2057411f838505be0b045ae8b5914a2120408c4385847e057444582df10c90c2e54289af083a2a1a11fc88b0b12102c1b28381081e06e406681c702f20574160921706160e1429a852903ca08fc25691e30c0114d629a8c030d622f2a300cbcb21d229c2294cc03150a2f1c874925b0a5114265e3841d17910e161608a0f135e282c87486a90f421d7c29489fa861728245fa8bc30ad62fda0aec0cd0b12102c28a8521044503362c4840f01ba071c0dc840b070a222c26980cd008a00ac048821b22090336300815d0b12102c28a81df0c86057430084c3099a1624205840f03be222c2908515038e134c40781b900e2070406684cf0bc211440bd912d004209d4122830b0a1221944294509911a2b3c2848ac08e6f1394278904e82bb162420780dd038e06e420583851116086c39b815d02f6134c3014737911616242058385081e06e406e821b09a61cea300c589081e03740e381b908160e041c2888b043621141f28521048e091426684c309a6203c3009201242e1bc4437873710552116269873b02ba134c300473b87da0114300809087ef44b44ec856280a722c445c821d1172087c71988b307263cb40298f411e1605ac39d83f710891cee39d88b911660e4c796821f1c66014c1ce8f3b01ce43aa459c8b9043e38cc7a088b307ee22f4785816b042632e477548bd843a22e2459c8b9043e38cc4598f40917322e41f38e98917322e41f28f4691730f6479d83cd1e6600dc7a284e519da43c239dc2471d3102fe0298031108a07d440e8d65017e077438586a70e764d3245bc16b108904162728591020a49fa45acd170f01189e31390f891672224038817d1e1605ac122829714a122c69368f2a915f039c40e48ada25e465c15c415182a20ada25bc4bb096e325a455cfd708863f7a38bc6a10d5e0c72329c7171b99096e329825b23a50ef6105883286df0dbc1de48a5806e4aca427c28f08a60a4223ac84f08e921060dc81c702f51f16005807303ed1de62758cb88d331a6430482bc88d7161c8cb42cd89de4462075c50701d5038e0718f4b059a3eec2358fc50ef2392c02887c51d4a039c8e047c5859a3eec2358fc501c63d2c28387791c96091c9448fc70e1a1aec66d479f80ce0e5404847798ef200dc752803f07ce3eba3bcc21b1f2e038c7a5846b1f8a141c8e686291f8115160738d3688d72104227846a89070e8c36b8713248511ae77f803b01c63d2c10e821f1f2e392c0b18341a52a177a166c3411f8e0f647d7803f09d6477c166434187b63ebc1a081df1f2d0d060718f4b06823f1410f8e4b007e0b3438986cf0f1a3f021a0c2cd0e1a1aec389876b01c63d2c3c28e4b04363e5c61f8fc0859b0b34752803703e10b361ee8d1f1f5d038e07182111c95038e3bc82131f8a350c6a088a501c63ecc1078587232e3e5c07f82cd1f8d038e944870b0ede00c427283410a0a014c84a8d651156376c93780e501c61a9c2bf85ed090604ec23587eb0f8a4cc42a287070c96464a235c79f036642b423548a5841e1de41098fc51d4a091c7e3859104763de42a4824325121c2c3b780311a8635047cb8291114a3ecc1a08053212a22ac6ed934103ba03440af9208914b229410985871f82190c2fb477984263f141078f970422392c944870d0d761de205fc4e5017e4a22455c4e500a62112452c15704263f1410782111f2e392c01892890e261b3c9618fb319ee161c8cb91a501fe1a4c7e382cd1d4a) (ReplayFast.packedGroup 6 0x44ec124417182e208820bac5d7098205d2332d21701550e0e9368e70866f1a946708336839b17e4015867307060734209462f898e457228dc21b089e087c226851a881f0a5c43240a1814218bc207840d23ce13021b5c36b0fad146e14b851b0c8627a21f9c9d907e50e861d087e88cb7070c25d817e893f019c24f4545884a0f0420944e39e4a1c9c76040a181422102241c629251910460b3927287b7059409542cd89de188c92f82cc864b39dc192865a81170d1c2084085810a022c1b843a3a426301a0fbc2f5069a2b62055c6f107ce0f6c241823d1d5200dc1d18e550156138c1ca86f081570f6c24182391f9608f47548ffd1ffe13ac0f680370746395487887130dae138c03385450122055c0fb80ab00f515161d18e55008a1bc2271cffd1ffe3f84704866b1fe507de0d09151001e07da241c66b1d523df41ed8ffd090609147e58099006e43c438986d70ed6454427190dd00f5120e1ed8ffd1fe63df47548d511ffd0f6e86683a387460f9c37843cf88a201ea1d1c4830cca3ff475482131ea20f6c7f983a30a8a0f3c7ec43db87b6120e7548fff0de20f642748ff287473aa47f985451fb2039c7f483a309061b5c03d8713223213bc22990008ccb19947ff866b1fe600c408292891d521c4c387876b0fb2446c62b90d71fb119ae1ec86f08ccb43941ed8ff301ce08f49898f7c87b70f6c378465388a601ea322c4eb1fb90aae37682aa8c771bc403d81650c2349b472741c58dbe0712301c6ab0d4a30da28fc035251621b408b40f3880e03ca04ec04d013a33fa276c51f09d916b616591c902f11666121821d0cd5153630482b88a6327fc4d68485140503a60f280e887ff033c076916f07fd133618c9174898713ac44742bfa4e61c4c00582be871b055c939407b80f63c1493683d91e0501ee9368f0300f60f9c745407b871a3c2403d81051e0d01ee03d821f1c4901ee03d84e91e1101ee2618f0701ce084c770805100f61b2c36a80e7114a14c2261c4e5020a3c2442e8530871b0e341f28f02871b0d3c1c643bd80d6130c26683bc8a6308f477644e981ce13ac868881d0e260024274451f94b60b2441844ed977e2eb2270c20902a10f5e28f83d71611136631d912c89af46c485f40d5836a0352095c4e10255134630f803b0fd2473438884bb0fc20db2251c68d0d2e14c2250c75f06a9127e0308412893b0f6422a40ad8032007c0568090890f0594391445d8e2212f435e422b8062398a0bbc22b00d1015e971877b0902015a01cc03902ed10ee01c843a85e700e41794431807243ea210c0390c21107e01c90ae87bb00e42a641ab807206aa1e4c03924950f1601c9208876b00e436241b3807206ca1cbc0390d7d0e1e01c86e486b300e4343435580721f22158c0390f8d0886031920081e703cc1c441af89ea14541cb41ad80d6180a01cc49f093a2fec24f849d0946305c2118039035a114420f41ad807206b422182b0835b06b49a887970ed249aa0d6c1af079206b20d7c49f093a2fea0d6c4d9089a00e601c81ad0442108401c81ad06aa32143c581ae835b06b41ee822086ab113c110c1ad00720d540d783e1078e32c46478c9918fe1df485587970ec6431c64284310f1d06b60d7926d09b206b415884310f361c5422787e9083d06b6936844109b100e611081af06aa13441c384d90072139c1ac876d0e2a06b415887e9088a107a1c3c1ad08820ac20d6c38709b206b4227847b083d0e1e01c8760844306bc11084e7070e00e43b08b69076a0f1c6de43b5870e06bc11084e716d20ed41e38445198d0ed60d78221070e00e42738c4506b10e1e1c3844107690e1e1da8387035e0f146de84310f361c5422787e9198d0f161e283b5870e0f1c6b943878b3208861aa822107b2365a110c3c906aa06bc27680391bfe2da46e3822108ba36ca110c355035e0e1c70584a1093a1d943b187690ede1e941da848718f6188c1108d5c88bb128c24f840317d90f26251849f093a108c60b4387894212741c3876486ab091c1aa81ae828313bc0a0435587be135c3c8870b21561f441e9845c835f191465981af06aa38541e48dc907b616b46ce43c986aa38541e481ae8c8b0d549a245ad89e22da21dac4a309424d221aac1af06aa0f646ce4355876a32cc1aa83b522be32ca2ccc4a3116a37821dac3b51b3a0f740d743b5835e0ed41e58dc8876b128c24f8547076a1adc3c045958c9e2e9a2c4c6ab18c2162227cc4eb231e07d2084d0f109f100160028108815b0014056455b800a16b223ac00508e915560028720823f001408f40ab800a02aa0a5c005029500f6002803c89a700143bf43f9800a156a1f5c0050aa9040e0028102839f00140e742f9800a0be210cc005043107ae00281ea8147001405141c5800a07120bac00502e90476002811c866303fc12441db83b622148808330871b49b47814325914e39da0efd26d202502a6322853b015107260dc8c29025106ee1c684d3005502960528b00832303440678aad0f2a2b5a0c5c77511010336109821f089a077c2cc83d309ea11441ef83eb009215d407f823d0b2a03340bdc5d703f903360be84f50a82033450386750de502c69368f0d07ce02c478c8e8d037605ec78d915f0e261b5c0bd8f1b03163c4c873800909d622ba082c665020902c69368f0d02f63c6c0c58f130b22)) (q (ReplayFast.packedGroup 6 0x129410e805b051a090c1af85fb015213d4012801b043a1294109805b048601bc2ed8179009214e407f860d233e1acc1f54049815213d4012801b00de058414684a50152087427a8213212605b4347801f0a4a090c0c881bf0382062c33d836502e9006e05484f5009200940b0828d00de007c0bd819f00360c840ca419f837e070433d821d0152084c849819f088e16f41d3419f815206fc10e80ab0c2201ec0b284a508ee0e4c15586f282f714942e384a50152087427a82130092424c0558611004a0584146807b02ca05ec037868f003e090c0c8c35f0bf219e40c5837f08de17220c5c491074d05ee435887b112205ec43a41618d1e179411c832323ce06fc1874049843a18440558049015212942e38161154628ec5528a7b0d521d5c3fa859715390586012821d015602a427a868f0622084c25285c70a4a0584353818b0c5a20143af833500ad062e2f382b908b5058651c8a970f0229e2065d2d314f501be01280a90c5e0a3427a821d02c2084c34780f90baa12945318675015212942e3852503da2a24538879514b900ae54f8aa316ce2a5c2f68808804b01bc2268025013e007c05484a5043a13d4066821f0426016c2ed802b02f2136c28a86750e12067c02382670efe0fe2015c4a5004a11340c584f5043a02a404f806f0426016c2ed821f019a007c29280f9074e0d940e78497017a074412b888d0f122b0416486a7019600ac324837b0c122b5c0c883af08361d920e8c3a7003e214c92e809f094a1b240b580cb00560dec15541cf813e20ac0ba84c1077e118c276886f0626214a0c5c23b0049016e02d84c50ed101be012823b015211340c58025043e0e9c31784f50a82129410e85c70b66099c0ec81ed008e1e3c037418b804a08ec054851509ea15041cd844d013e129410e85b30de6073c893915d0a5e16b43c781c10c76062c15541cf8cee02aa024c165079d0096226821f019a13d4054802500b61e3c2dd809f003e01241f686b3039e03e42a091c503d60f0c299851504d621fa0e7c0cd09ea14e41104025839e0d6c2298024839f0334054821d0d661144012828f07da007c05484c5039e087c0e883c2804b02a410e828f0c5d007e00f821f071e02a435980a90c5e009427a82130a8203e41c584a5043a19d42ea826503890fe672f84a90a2e3d621c7c44d074d076651a8a87150629c454581d9071e05743f99134871f16d45418a711516068419b438b843a02ac00f8025015212941c585c306b613d407c844708e90e2e252821f003e009405484f5074e03e41c2d217088611d200fc0a909ea14541c98541019a007c1b8c0c90dbd05ee2f78588803f02a400f838f06e20e4c1b284a5043a171c292817501561bcc50b82ab0812298c24283850f161d742f7878717362e5c24789f082eb0df44d5843301a2205410a40a988a2178429f821f0f2e07b4252817524c218e431b83eb09aa01ac05484150a6e14fc27a83710716281a0bac06b02f502a62f080a90f2e087c066821d08a20c941f08175049107b610e867e82eb01ac29f821d09ea0c8c21284d902e902a629b86370c7208740f683f901511e5e3cb879b0bc21e7c2528525254e160451f479f8a7e12944d7479b894a14fc54347978a7e129454240e98b02033c20e80e88cff184435f80aa894b087c10e84a4868300c41a045178cfe1de428b90128f2b17bc3c5478f850a016a0c5c42303151e2e4498c7918d11e062f685888eff077c936884b1cb61de47aa477d951e1914550477b889a0fb23b8c00901810c4e18b83130a31001e71a8e67000e390a3b6d1fd0e261b3c3bc92c31eb91da62ea8a4c8c8b15fc32247658afe43f48cc47639cd6058c79046458d4e1672308c44d0c2113c627886448a7714ec3e0476181ae06ca0c9c5c303251c661db851a89ef29c417e8a6a872713dc1c99320828b106c85f410f828a043a1a3c4c1068e1c621d1c3a3141d1cee30b850323990afe2758165057e47f2362c0d10afe03a2234c46907a31bec3a986c507a113760d9874c84e30084688806b012209c4339806709b91c9e3ae86a50dc247ca2b5ca11180a12145e682c90ad509be1008d1f24863c9a11bc4d504de08da391c1870c9e10c2390c091093e1092208d07d0e42087c25a821b200e1104227907700a603dc2084721a4da419225ac4eb263d12a625a84a88de3208c13946258a2a200a0c5c18b0e310dc610e889a84a3221c6f687fa837320345bb8250833f0c8413281b9185213840238371033e1892376c61f108d1ba65038cbf074d15ae2b58c088dcf08e414b46e5a3fe4672302c60505791b7e1e0842307d90e362c092a681df03bc1c680208b6f48842db80aa88c719642314603883a2082115c4eb21b500fe3578602804f00fc115401b804e006a1dec2d70779029e04b80a68577190c15d46d584ca22b2297c09f0a5d0c1e04f8306856f099415b41a5834a090c123902c834b3ae41228ed8810b069404291228d8b02dc43187fa8d7f059403d46bd9fc6187c7f346b7889a0a5a355c44f00f512c6121851a855f033c13084b10a4a0abc3d846a5819e078c357932510ae1d5429282afa2060abc111469b96a21dc452b4605a282181463b454f844a153a198c2490662200a348c339230e180a346c339230e1f72343c53f075919ae01f80371d79175e16f84668443) (ReplayFast.packedGroup 6 0x47ec9428279050221642d0900b05e219a403488470e161c3c3ec804b2645011e04f810700663af402380eb20a601947ea82e701fa31dc2d0876702921b940e18213209d03f682980690e221f84140900b0cd23f5482986b1209903ce311809182d60b42032c09f00663af41738065020e09f48f682d723f5019679080eb20a6027c01982e700ca412c840928504f6442a032c7e90e221f8475e8065012103ae04f82e709d6001c50985bb209e3c8401d80eb1faa09fc1a882731ebe0a640fa870b2132373407940eb813e0b9c5098f210076001c82787a30e261bbc221904b1a7a413206cc11b06d2413204fc0331d7a3e9417480918486402a025c57b013d00ce019905308a20364019905300963f548af87131e421b3c173832305063e9407580911f4903ae14c829b1ebe33dc1089033048239aa048c1770121036605b854e809700cc05b8565044a0924829820f00950246221904a80970a24003904f1ebe03ac079403385ce024479080331f4a012c13e91fb05320acc7af821b1cd64ba438590991b9a0874827404b80663e940488f21006e0b9c2a484eb1aee3f540fc91170e221c3c3f087d90096402c17886692646035e2c085cf013f185430e8621083d012e7ea8107050209dc8fd85a10b7e012c8ce8131209a0b34735404b84263f540e1904e806702447908099006e0b9c2a484eb05da16a40fc900b0e161c5439a80d71faa027c42c904b0e0a00cc2a9825d09fe012c2568f5e81af0a1c191409f81221114790409189d6152401b8099222e027c0cb819d01ae0894048900b05ce0364089814d01fa3e920a6d08104f63f54311904c82271fa438887e10b9e1fa4388874505ce0c8c2e582e71f4a0bf4942827b05320b3c7ea40d9a22e089404c8091013e06740cb87e90e221f8438980371aee044c07c80d922da495c2e784bf246e00543b0874c81b3027c2758549006e026488b8197033a035c112809120161fa438887e10b8e0b9c6bb80d90d8612342e985810d4e3e942d285a3210209ec309841e81b3445c07c809f022606740cb87e90e261b5c38587351aee198c32e80d9019e229207cc15b02b23f54079c21b1cd503661da81b30e7a1d3454080d90356093491240d78fd21c443f0870b0f261c543898d7710b2412c2d387c301ee42f461d8705002a4c5c326869f0bd6160c09b80d7086102a63e18c3b0ec6087c44f409f85ce1fa41128091201600dc38986ef218a412c04f908109e63e9204fc11119d6046c82680f506d209ec7d24091816e159465b40818e3a481203ac1a90dfd01be31a83030982204a002c0050732019c03784070102110c03a860b0daa430435984d280eb02ac0388075086502061cc8067012248041498297093a167c23881e9023a0bfc57c4075842a26ac23083d680df0e642124005873201bc2ed921700d6084410f8005084a148c33040058732485c1089093043e01bc2ed85e30b8e019c900840500d60f1c22180750d2611cc41d856301e608e4231828f03d2001203ad217212601ac23c81bf036e109429184db082a19c435982f90cb2099c8ba821506de3012037c399242e019c9008293052e21e424e846f0422424c942814d060207a435982f880570c8c38c402589ca207c2a54007843a02a410980072126006c01584a50a4a49b4037800708ae006c015839d01fe087c05481af0426087430884f11e9e3f44018874303f1001e04f801b00560e7407f8025094a087c05481af082a084c10e85c70a4a298c02b8b670ada03e400380750c2213c40408cb90d023d343c5885a80eb01d40188ce50eda0d047b24075a2d649b472d8e671c6a216c1628380800f027c00d802b073a087c05481af0426149403a816702d645ac9368007050a38a203ac01b00560e7407f821f015206bc109821d0a4a184427892ab00ea07e4936870b1e9e1e647e840f9813e02a425285f6813f02a4109801b035e087c01580ff073a087405580cd1ed200c404f87130d9e01f40b1926d100d03369368e6c813f00c468f91fd20b900ae2268451043a00ac05480cd004a006c10f81af042618bc04f80c704ce0fe204fc0a9043a00ac05584a50a4a10cc4d583d704c20852024c4f7151500ae05484f501f2009404f84a5003606bc1c24025815213d40158541004a1acc19081c48057006c0548213094a0874292802b2126012403780aa8093087405482130056424c00d8415094a171c2928a6300de0124211816117be2e6c3ca8c3282c3298c0b0816d0f7e02020b6c16101024aac340878b183505865e88a7717c22e1c5cf86451a2648aa024c525094a02a400d821d042600ac849806f062210542e391750a62012421183fb14e618c45ea406f842a10cc4d5842307f60df2024ca7908662f943188bde8057006c2118525094a02a400d8311009201bc1ce821f082a0c442e38a6302c200ac34d828d07d1058653181610fca1fac3f687ff0f721d7c870868d17b22f842f68b9f0c55058653181610afe19142dc859d0d5e2f820b0c16117a22f5499689fc82c34c2460d82c90ef901be20a805716ce1abc2118a63230e1d6c3f3859d0afe089c54782c918350126188801b082a02a4252821d0a4a02ac02b8b6725421d6c3f383f50c810096054862e8037087c035801a803f06cc39882528037006c0378025015213d4347801f0426)))) (q (q (q (ReplayFast.packedGroup 6 0xac2bb8575008e08440ea40479112011c07580aa808f011c50384150056022404188890aee091c11e83d30141011e023834b07ca2224015812d01aa210401985db0112011c04182450d6615dc123823d01f209dc8c685550376042c2ab40f99112109402dc0eb0de5011e01580330aee15d4221814a805700cc003824500e21594023805b0056031c0d38671104e0c640b740c7911219d4055402b805609142bb888900b6084468885752126074c0639217008a099c92e405b80662224015800708cd011e01582110066001c2ba88892402019c02383f3039d011e01585770aea05c4103803311121acc22581eb057500ae1088033000e15dc2ba88890056480403380470d6603e2023c3f3038500ae0198021047a09142bb82110056001c444912d008e4bbc2e3857500e215941db81a7042d011e2bb85750382449c184830d039209d40df804680572224371805b00560edc2d940f982e2010c90081ef00ce293407c80aa857719d43324033848a22240198d2907a60f7c2bb8247047a087c041808905760284503403387a60f7c1f28245111200cc503840f0936480210bca631112159410b886510aa1c9454891590fee19f40528b010fb62c1a019d26d00650b2e2c588370bf90b1650b82c905550ae628489fa8567001c11141af85961d640d742a1812e0ea202fc05f00f50a6e19680cf070d0a160f189ca80d700ec0d5400f80d6003a02dc06b00b501be035806e84f301ac366427780d60d1a0e6c06b0399028603580a084e701ac2bc408580d6021212ec06b0a9909060358618825301ac094423780d621da117c06b0ab508a60358698844f01ac23a422180d620f210bc06b0ba9081e035889c840301ac2ff41fd80d6220a0f6c06b0ce5052e035814a83d701ac43341e780d620ea093c06b024d0766035877483ab01ac41941d380d61c22081c06b020507460358352839f01ac11441c980d619820e2c06b03f9070e03585dc838301ac32f41bd80d613020a3c06b028d06de03585f8835f01ac26d41ab85ee1baa0d4c3631151067e7f585911fd902561948094821b01ac08685c50ce60d1a000c211026a146c0cf88890b6613943148b8b1eaa1fe498d87cb00024264103829905361c7c7cc41a7831602c40d381350a3613940d48fc90f461c3435d82110ff23d520d4c0b100764a4c09a41a7826a146c444819f89ca491c809418ba4da396c226926d0316396a0c8c29b00ba081a0c5ce651cbe113c05887e90282129a0bdc33f18d505e630f802482ef00c40738771115d05d63148db882df302c2b58a8a82db05bc6d540b9980228340f28c0917fa2b845e481bd0956094405c8c1f066e45d42a384e708321b0484e83b882c322241114049809228d20adc5910a55056614c8cf6829b3adc8108105205104de4e3841d15c104d69369011026a49b480890270a3639840b2844d205e1f0c2944135889e02c2078c04f01e21ad206dc3ff112a036a032d16100ca1c4425e8570826349b40088e9102623b443f48ecf02823b342208ebc8263113475e411b83c6033c3938338822703ac08d82c110ca04c413284e1022504c608d83a301d614d409a81e7026e27dc50883150c9e0ce43ae87570f721fd409889c6826f10745d98137034e302209bc41d0eba1d5c3dc87f518120c54327813115c104d629a8a0b1762300458e8581026a1d54881880d03f630f42f383c9180904d62968ade82630754380411b86160b241d1411380d60722075c607076603ac41c849923562e42075cb11179216045e586a7170617bc24c884301d62b543038bc50c9a062407ec0cf06aa10c439982a1101903e603592171a2217e410b40eb83ae078c56a40d98a0a141c7ae40d79a3e07c410080371d85030e2c3914a815313bc1d0409f89de12d204bc2e3089e05f410f8550802b04d409b8014812b061c0d940698b563782032c6690d85012e9368002808f0b6444c401b85be0cca008c44f0005003e11b882504ed000e019905100063e0c11d8ebd22be1c443a887130dae08e4805801b0e6e35dc1f692a305ce012c33380651e4218048a880c3063600240078011012a025c0f1851f01f206cc1cb875d0db6011c19d404b80063e0c11d803307da4a8c173823900961804790806580063e0c11c900b0066414422887ae809700cc82880031f0608ec75e915f0e221d4411c831f2015011e96080ec8037087c735801b20a6084c7af821d00a23f5496d904c8067000c11e8f828007000c8288033048a402a019c00320a200cc1238ebc806700cc82987910e16429c0239125207e000c1e99050808f011c1738ac0808f000c82882f10066414c3c887110fc21c4c36b870b214e026401b88891faa35dc062831707a640fc06b88008067000c82880331d7a011c003904f04021c2c85381d307a640fa023c033000e413c10087130dde0c4417382e91f4a284c79086011e42000c828888901b100ce001824720a1000e01980652016012c0019053000e413c100870b214e449402340038a9213ac03490a7045e000c0fc870f0fb2438a034c70b00d1012e01984eb0095019601984eb0486012e75e866b1b49011e1ea903e806713ac17380331d7a027c0758065008e012c82592832101012e8298f210fd21c443f080a91fa9011e075905300ca3f5404f82e70a9213ac6bb8107008e) (ReplayFast.packedGroup 6 0x6847e482391ef61524056913305ce457c38787d90e261b5c38590ab21324a1414c819d006e10547e990cb1bc21b0402c884d05c902b6853870b0fd222aa02ac06701c204f403780011fba02a41f08ea7012e01ec0d08197033a3f6c07b805480b302643858713214e42ac36b822d1bc203042c284d7101901561a28fc904723dec2a480371a9208448688f4f11be1c2c2838707214a486c02a805909b9025e03380e100de0f8475380ad04723dec04b84451fad025e0008fdd1fb6025c09e90d10e161a542288fde812f141c04b40ad827a00047ee83e11d4e3f2486887110fc211442228fdf0ae63f5a054c06700de02a41f08ea68153019c03780011fba0f1c2618fd2812f08447a7406f81c2019c03780031fb600047ee8591017101be10880031fb603fc7ee8591027a3d3c09f81050f9e3a9c3ec823b04563dea033c0e100ce0f640378097079a087c1f3844d059603ec408409781c2019c04b821f07ca0f340cf835b0171025e10f809701f63aac226900508be12c204bc59106d6315a037c21f00de11347fc406f9fea02ac30f84411fe202a4355406781c20f9410f9003015601bc7f6810301f2019c20b8097021601ea04bc0e1043e0f942298097015a04a42db89e881f303841f2821101f1042e268844d00b5040e070821101c20f941ca80f99fca3d4c22680e107ca087c80180ab09ca016c2db84d11b7201ec3e5876f092a03e2037c0e107b2042c070821f07ca0f647fb8211075e040c03786430b6e0e8a037c41700ce114c22384fb10821564037840c82070f947a98ff7043e400c7f2842f0eee1dbc38a87cb07fa16dc08190f08217087c1f2900304223d4c7fb84e5072a3f9421787770ede1c543e583fd0b6e07d4081c03b0ca503e62248ffa81c349b4727844d24da393c227807b1cb249b472783e51cae1104729847b015503766f08e6880eb4d0403a815481970f741cb8dcd002a1c7203ac0cf030e06140dc40738a920264016807d03c21b1c36590a70e0e225c12d885e806b025c343402b87ce0f640984029968e277455b81d700522d442bf841b01a22d3c5aa8b4d0d5a12bc200864d03121ef41b2880b084e00ac52783dd166a35e45a5813b05362c02015c35b006a2d3c55b8b5113ba00a420d8b4d16aa193440584270afe075c06886ad08020d9403a83b1031200ac5a18b4b06ce10a422c84651bf6329c6c2856902f500d60658b5080532d444ee8029083a2d3a014cb49006a2d1c211853f0c1e2adc014847c806b2d1c5a789e9006a2d2406e8a4f058e29341608dab0f6a1ec43ce910301c22d2c874838116a201cc4ee40e196a2277484981fb00e5037616080dd16960ddc5a1844500ed03764f48b5113ba2c045a7847f01ba0982039d333160100d65a48b4713d203845278b4f160236ac3db90910f62440c3da879d13ba07740b680730f7a2d4407c86a711ce033c2c08603101a040c1ee8139006a050a081cb49166a0e0487486d9169503e62428b4e81c32d1c5a889e913ba2adc0eb80e1169e11fc5a583771686109c5a6880b0cfa4ac421187aa81c3277455b81d7168e27a45a880dd169e097c87086810c6503760478525084648ea065c0b701962d3a014c9dd16a203741b28b4f0d5a10741978029169203442bf8400805302dc5a789dd16a210745a38377169627a435688e716aa22143da87b70f3a42443f380f901c212040148a4e81c32d1c1bb8b4b06f60d945a789dd16a21074197846d235206c409d8b3501da293c16d807101c205f207cc6810bea17c42cd859d09be159c8f5402986f600a4070c001012e1b7c0d640dd969e2d44065c9dd09262c02063ca77135a290c43e8a690d5a029e2f984ae81430c840d7409da42a032a045c8890491016e2088e88808f00c404e403d8cc615ba01ac035014d00ce275915f08ba464a00fc32d05460a9400f4001805600cc11e824701fe15d42bb800103ce037401e81c90872479c0238152807b03fc0008247005600f40b080dd006608f4290925507a6088201ec02b01fe000406e85770aea0914123823d006622240038213052e0284849803d099e144428a861b0de2089c0e8810d037e071c18684490a8a281c344805a807b03fc0e4833123ce011c0c640338056091444480c7000e0a5c05081070aea03fc11e8d2903d200cc3128515007a195c0e24033848a22240638007052e028408380ff0002037401981ed0aee09dc04584a3098d00ce07f8a07084a00ca063c0ff0002037406383e501fe109406fca070095037609781a8818f222407f8001044615dc2ba8245047a031c0e380dd01be07b410381270216083414b828f0a661784359818e818f03fc44480010446465c2bb824504ee022c2ed91a1014234a490b8269018d02d61a682f5050a07da050c889048a0a440154047837e46340db4033a4da0042015c0ff1112000405c86d110ca277c5a386a5160500064448033000e00ac02389d9010602240008415140e08040928001140e105401980071112011c4ec80f9005500061ef802b111209140448083042202840238033000e276411e8565016a09e407081030e3e048c18383b700024082081c88901f3210456d40e1828e22240708103036a05cc21e81c907e6053c1c440b5848e00ac019823d08a2222442080d507a602d2050c0470056084431f40479112)) (q (ReplayFast.packedGroup 6 0x42443fa875b0d222f5c2ca866e80c701840ab821f00020214037846700e2019c00d809f052e4a0c188873f016a005c4518071067a0ce43ae87b90dc21eec0634061810a11340428dd700c2018c6888021052e0c840f48195023901be15c846700dd02160258035043e0ae4037c07124da044c0374035843e175a00dc013010a026401a82df00360ccc588409980362c6a042cb150037004c00d80f9010a02649348b1c810b021400d80a5148d0216042801b014d021600d80a5010a03e45ce875d0eae2c7437d87530fea2abc18c80bb164903e60528b2a814f0294596401b81f2006c04289d3155646ac05340f9963a006e00d8012817710ac08880ba810b2cbc558831900022ca40429174814b026401a8b30813300d458d8099165e10741ab8a4b01f649a4009409993ae00d601a89d513a2026400a82c9090a35b44df4099806a004c93489d2806b00d45598aab15522ac420e8357145a49a40528c46806b000401a8b17099a021620a80f9017100d68d58b19083a231c01a911d0f621d1c3d987f501fa004c3db90910f060794588808508460264589408596222c341908b19083a0794934835b010a121438d40fd8d46193c18b81db210e1a0c540866f0996072a07cc88706321d741e88b2680770d6c01d403f94f628ec55282fd14d900ee003821d089e087c0be803b007e02b4009806b8052095407c801e807f113c0148255003e087c0be803b01c2004c2cc832101f6298c02481670b5e08e41228e31026e388a01dc213089e087c01f8e831c5a00ec00985991c3e087400f80290dce091412a8e3d00d63a0201fc44f043e08740be801f0052095401f801301f30c84024403f80520954055801f02c600c412182450472014c7798f3f007e3a4a056c16b0d7d01ae27781f90e261b5c38590a700d60f8c88b925924ea229432e8663065a160417e8a81032e0674067874d0e961d240d9872f056204cc40685e7057a0ab45c1403f89de07e438986d70e16429c0d581a324b202b493a4019825205f200bcb9f007e21c45f0400f8492005c00c800f0419031e5139339144502661fd848f028a14941b28071013102ee32692fd2256109c2e3864681330ea41ec83aa810b031c53c408181f2158203bc291002501d67658e21251900e6147801280530a4c009401f852e004a00ac9ad136a269c4de8319000226dc128819b22ea0ebc05b8415233e0c2a009c01f138200a4009801f002a03f426689ea803f00a40098015003e46ac583890101762dba00fc0290026079400a86ad01fa2a9c12c9325003e080a016d12d000e1a2200fd3390f62440c3dc87bd0b0245cc95886ad09261184890880d005a1ff417782f1053600e400f815f0c2e0b443a08dcc806b149c2be922c802b00a45bc801506322af200acb79002a219420a80130002460c3ae8abd07a22db200ac02900262de42668abc802700545b880fd13ca00a401a8a5502760b241618b050dea16040f186af06721ea442b875509be004c0c1403596ba005401a883505822dc407e8b050b02279401481e300ea07ec40691030eaa04f203ac077011e05241de8605187a1a2c34b82230a4a14f442b8311010900d64f28b710dea00a40f186af06721d743c38b5d16e2279429f808f054200d41b28423028501ce3278187065201cc152829f0366489a039c64f06520d54097874f053a2a0200acb05029627945b8802904061d6c3f387550e8e440c3ae86e103c60c9c07e88f50b02033c3dd920d07ea2034624802d0132152426f850700a201cc03a8397027200540404075901a014404c802d00e9052e4f28b710052080c3ad87e70d5e03f49268b04828f49b482e4143891e2d9209dc02916e227940ee813b21221d6c09ec6f5230d04ee01489e516e203f43dd8b04825f075c39140fd825e107420a886516d62dd401486af102e09440c483af01f904be4ef80ff082a27944f589e30052205c417846881fb00048cf80b70dea2dea00fc581019e0cb400f80fc824b14642858ba0813b049404e835b025e188c314926d20c504be381862124da417a04ec12501fe0274097870317c6473498d810909760844388824f1ee504be04e8395025e3cf483d803b22da169c28e412f8422143c0bf409d825e014c092865b025e014c32189e90526095414b80ff1e86023c12182391d2a3bd404e8033026f026446f91cb086904be09280ff06b6059c01d864313d20a4c04f81f924da1c4c37787a71a7a122c22b812f24f6415a097c03b263613441088f66824b01c4091d26d006d045e20e86a70d8a18a46ad410da0720dcc7b1410b84a620348ad4103858a102207dc0a71809032e16a9092814f02e43568a11083a07944b08bcd22ea0c4413380a7163d02ee20e86ad23161edc3f390910f621d1c88187bd031207941968581019e0a6c12991210c06118492692a7009e141c04c80bb09be032c03940f9826e2b7a07bc0cf03ba1082056c0e5239502a69368f26812f113414a405d8dde1b3c336807c80b30ea405c405583421bbc36b8685022d00de01b821f01c100de033806f00023f7420a813d01520f847538037012e01ec0d0819d1f9208e47bd80551f2603d48af870b0e261c3c85586d70fb20f1c7e990cb1bc21b0402c86f700ba0b9202ac06f078e019c09e806f00023f7405483e11d4e01547eb809700f6) (ReplayFast.packedGroup 6 0x2c40128051005e053201bc3cd001d00d60078021089e1adc0074021848609ec002828102fa003c01d82830c860c8412a802100ce02ac0568015007e0b2c07383d911450086010835b001d008613d8005050205f4007803b0506190c00d83210622095407d882d00421b4c4138113099900b62c0810a804b02e407d858102ba042c39591030e921d5419d8ba315022b52011c0b9000a283c3528bca8043012407d8021010210dc4164021817200145d882af13ed007e7b0882920b5003e007801280333c9c7728dcd1c51003e007821d05aa083c16e8a63001e2224002827d004e09fc08487110ea21f8438986ef0e1642640c082c100360cb4012825508aa4a14173801924da0014013818b0162403c15f81de8033006400f866900ca206418e85810e2e4c442d285a30941007e9368005004e3ca4830802107063d9445d812b1b9a03dc6c84019a4da001401381090e261bbc385909900a6418c8328e731ece22ec98d8dcd068203dc95d400f8026007c007871f004a34a400080230032149400f800f0e3e006c012802d030207cc38787d90e221f849368fdd1f9210b47ef402d935608541c684328047007c007871f0c7a0064016853f0426006c000803704760f84011826d038a195406f4023800206040f987110fc21c4c36780250c1e001437880350b42062c2d985d11eb64054011902a806f007c007871f000206040f987110fc2006429b80250a76183c00d8249015e028437880350b4217444284019800a088c00f800f0e3e21240f987130d9e33dc0fd801b0c860ea402c80eb0b020384055803102161cb4881873d0eaa00640ab90b92586080c35e8bca803303ac53193110b81003e009800f004a001c694800700022dfc00d8019006b00d433b853f04cd00660c081f30e221d1414c8005031649b42d9925d01e64052007c00f08a2007a007c001001e004c27e800504460ad41048025040e006411a80c90491003e00084fd000a088c105801f020e009401b91ed001e1d9a01bc1e9000213f40028223056a082400f8025040e049c0518772803f009400f80070026010400282b319ee0ea4002817d006e49b407d80330fe500d600280348083009400f8007004a0994002817d006e095c9368032806f00140c580b1026a33c42d94035958222341578ace804b00941408012804b00941418012806700dc0708e6d02ce38a2012c243004a09ec0094025a4da010407f8005004e09540c081f90e261bbc3678033006e177c03e80350426009201ac66d1dc9009600280370302009c0fc87130d9e01f438887e10dde00d4336802480830914936800502fa004c12a803300d600de888929c806b0014013905b20c20afc7934033800a009c0c081f90e16429c38980e11c3a39c47148e731cda059c3118033087e0cf417e823924b238ea012c05300be0092010cf2920c20bec7b24005800a004a00bcf270c523c92002c005025a087c010926d00860e7c10d807102460e6410880ff263a07cc385876f0082426420a8035010e006c002812706ba032401b829900aa0924112812108a221347b18f611ece188c00b4055850208e41e3825c808700d4010926d043608441ad80550005008610f821b00ae344401080052402018402180378036086c038926d006e10cc4d584610429010e212800102e2084410d804302a208dc15b828107960efc8eb4061884a087c13983c7093d015e002804300e249b4008803708ce044c075827106e9001610d8004808b41743149060808301043ea86290219010600b810c800b00141ad8005011e087c137870d0d76001407f931d24da01c409182110036298c02080550006108c0228433135608541be80e9022e36e41724045800a49b4108804100aa000c1cc808d043e09bc389807102460a6405e86fd008a2e7c06481012126000c00d80ff06ba0f1c1148239010a15b45b380570cee046a022c26f0e221d1400b804505a1015607f80710246040c4378371017a1bf2020ca630036084410f826f0e221d14389800524da03fc0388123013a183c4ec912d008210541cc83f3039e150c0308739002e418479380451d8649fc169805510ad018611d83cb07ed010607f8ac30c1e09bc38686bb0e1e1f6498e926d074a000c02082ab008a056c1fe8f64808b416c0b38f26808317640ec837907da073c11d8654803b3c7c8928ef0802f03640bf4005802e0f6400b8045000a018402083e1007216ec04180890002092406a8841043e09bc38590ab00024c7421290bb24da06f4359811f0d2600742098869045e08643d685bd046a07340778f291d1e01a478f404180c20014022821105064504038926d01d600da002c045043e09bc3898017084a1054038806100c600e42dd800500de01041e587210bc606f2037d26d006e01bc042c4e324b9018e0308045043e09bc3859099002e1054108807105060014936803700c601be5d588270ce20494266821480c71c0c7b0903703223ea2030c5e1008b0a5c19082930422167c22a80cb2509005e1088001043e01c4042804500ce119c030808300c6035400b884f00de032413c80bd01d501be3bd82490166007200bc061010a018c05a821f000201bc233801701aa111c2e3801b00e20c441218321050604c439f877b021e07c41d782790e26024c1e086d70182036c06780ed0dba))) (q (q (ReplayFast.packedGroup 6 0x7600c800f089a00a2006d26d001a007400c8005001e00a415982131e4d007600c800f007200ec79b824300390036018801900f61cec2758005001e07c438686bb0e261b5c367870b0e6a00e418880371e6a0c9477d8ccb116e18a425b933d00fe0024006800b009a013c8e6833d0af6098c2c784b903c6492427c87230189007601881f10e1a1aec01b8034803349b400988890042001400c8e71041e3d9410e906100624c740fc870b0e1a1aec16e801d048608ec7c5801f1112003c7d680050fbe39c48309099040a429c50e9047049609341748dcd054e0aa439a805100623ca407a8263097a12fc2d8934120c2001473880311b260f2c53180030862164c3e6401d802622240108005003239c41078f65043a4184018931d03f21c3435d801d003f0a2c832865120b900760108889000a0064738821d00624c740fc87130d9e083c7b280511d8a12240078fad1e5203d437b9047078e000a00cd26d002600641438005003a062c010828b1ce6003c72185a90cd2087473786ed1cd90076936821d003a0f8400e83c70032004c1438021082a00c48fe870d0d761c3c3ec870b2156426414581110582083c00f802720c61734822402789d6003c01380e31ece3b1c05f904905da010410240278cd2438c25e85470dda410a00fc1351eaa49743288850803b087400980190516003c00e8021000600c48fe870d0d760a1c444823b006e045200ec21d0042000c01891fd0e1a1aec38986d709d600dc0bb8ec2803349b400f83e100320014010802723fa1c3435d84eb00060874737859100420014107813f1c690066936821d00320084275800f003a059401582e11f5500ae00982dd003200740b28015000a008401391fd0e261b3c275802f07b6013402780510f8a004c16e81190032007c05b80050042009c8fe870d0d76083c7b38cf505123d540cc803707890076009800f007a0a5400f8021201e3ea411d8f870992110c82a40198042003c01e821d1e4e02c477b801f016e001401391fd0e16426485384eb041e006477282a7040a00ac65c8d91000610ec175823b0796007201ec243003f0014010803d003e062c936800509d6003c7148e430aba387200fd26d003e004c01e80050042009c16e803f02ca005410791fd0e261b3c021816509d600bc3bc87c503423d52021c3491d3500fe009800f007a0a5410e85c7000a008401391fd0e261dac38590ab21320b04107803e803f49b400f8021000a3874714800f1c8603d401e818b034233aa00fc013001e00f414a821d0b8e0014010802723fa1c4c3b5870b215642643b782c1041e00fc021900f20b63ea400f81a105da04142618f870006410c97d92f11bb6100c81b404380423b0201fc4eb001e02c477b8e8f1e4e0bb40248105008e02fc77881211e3a378478f840325e100f601e80130512008410e820f24da001401391fd0e221f84007803f1cde157c721403f800a009c8fe870d0d76003c01f8043090e3eaa021c005004e47f438887e1008500fe79380530ca23b9201ec021043a1c0c0108005019a012c107821d00260a240028021004e47f4389876b0dae1c2c39a909905ba003c00287851ec23ea4760905f003e373401285a91a1600f411c803f1f0d012e01088fc809308143c28ee4808f0014013804b22360414747404380620afc0bc80528043113c0098021001e025a020c1211bc100861218020805716443e64021911200ec0098289050e001484181090e221f84010802b001e001402d8e851c923424740402b8042004c144803b11120a1c0029083021200ac7178e7f1d0e05042208e7a8057008400982890076222414380052106042438787d9008200ac1ec8e788083004c143828900762224002908302121c443f08021041e01042d48d091c6e141c1e6869d1ce9010600780051c8e0db422083ba805701e411c8e3e8043004c144803b11120a1c002908302121c4c377800f0056008483c8fc3185a3d0a010c02b00260a2401d8889050e001484181090e1a1aec38986cf013e083c0108f7500a60d2483e4021801e00841ed8f711daa3efc02880f50dee0f34835402b8056010c00982890076222414380052106042438986ef0082011c07a881b07b241ba023c03b07b23cda020c03b001e0f647dc402b80260a1c0029083008e010c0158013051200ec44481090e1e1f6438986d70e16027c1ec83cd0081011e0218013051200ec4448287000a420c084870d0d76083c00780e3008e0f6c1ec8fb6808f3bf43288ede8087004c144803b11120a1c002908302121c3435d87130dae027c01b804302ee3b4c2438e948087003c0bb8ea28083004c1448287041e010407a80431eda1e3483440438026083c1438289008203d439a909905ba16a46808d0b007a0cac021834307e21b04447809b0a8e1a74078804701ca16348c985030e45010e7b58205004a08e401f8f8e8083014c77386b91e5d00fe531824d05e500de2c88cdb0972333201ace9509d23d0a010cee90ca23cfa007c01300420f9c0074025819e034c0604021806a0b7c16e82d5001e09fc010808b04fa11043238037015e006c0078441111200ec13f809f03e61c4c367827d0582008400281a9093a0d84359802504da09ac1828231046602840fe824104321ba40c9402594c60014841800f00760954133818b026a) (ReplayFast.packedGroup 5 0x1b3c385876f016e005400c926d1fba418481d8c5b212a4b9c9618ddb251a05a42bf80d10c4d003600684530032003c005c24300ed002600880090426001c00a800f003200c40c081f90e221d149368fdd1f5a3d9482e802120c9002600a80310032003c98e81f924da051c38587130e1a3f747d68ec520c205ac45b86290e6a1b3c36b86bb02ee01fc004800b009a013c25991cd067a12dc07280c504c6025428087eb261d004600684530046005400c803b0b6e00c4002822303e21c443a287130dae1b3c1a7800d00260e4467b80110532370c76a80911d59004e00d8013001e006403b8321062200ec32180150b6e00c4002822303e21c4c36b86cf03f6007c0128dc3002e2eec61b899b15ee1be461940178e521a8400b4023801e006403b83110076190c00a85b70062001411181f10e261b5c367801b08d6007c6e18022803f0054007801900ee0c4400281a51d5a07fc03a4015801a0064007801508a201da00ac2430026003414683110472006c00a926d003e13a40138213005e00641098643002a000c007800500520ea4015c423018500a60fd80150006006c196803123fa1c4c367870b09d6006400780b901f611ac011815d0b02159c01685270e5e0f1c20587070bd2192c1ac4027806247f4388874500320014111802b0a4a00a200fd26d006247f438686bb0e1e1f6438887450e261b3c2758019047e009c7608ec71d3a4b6c109883702d60f8c026801f02b601fc924833c805f00a47c4402b801e3e347a48f871eee00847bd4029806247f438986d7004a0cb438787d90e16426485384eb24b249d486d81ab0346193c0c3858121361a8407287e3083e440c3a38253246e0bcc2869204804f003c7638e9b1d4e3a8476080218c4605ac64e401f8e221d1438986cf1d563b4c16587d302d63b240ac82d0802f00640028a2b0d4a2fa200ac44f001b00640078029001a005400b926d000e418200bc031003207c438986cf001a005c00a807d0ed61bbc3c2866d1e51005600c800d002e00c400781f10e261bbc01d80151f864b147a140158032003400b83d90029005e0568512802b005c0188019000a07c438986cf001a01f4004817d002a139438686bb0dae1c2c855807b1e7e3ce4314933d02ee473420d8e9709720ee4798400d8032003400b80ad02c602aa00bc03103e20174389400d801a007400c8005001e00a41598213015100360068019000a149420a807b09d605f4018800f03e21c3435d87110e8a1c4c3b586d70e161cd401c83110f0a00740198f251dee005c00a84b7267a22dc8e6833d05a2163c2c680090016013425c81e3230a0314131807309f1)) (q (ReplayFast.packedGroup 3 0x2a003c019000a0024070931d03e649b43868e6f1cda399c35d817480070014001803b1872006400480e1001e001c9368e431ce639b431192568007000400c8005044600240078011001a035c385871321561dac00180c3000a0fbc201926b1ce2037470e4003800a003406b87130ed600249358e711c3a000c7374011800a003461c80d70e261dac9358005003200240708e6d1cce120c737400d889e0072001c105000500260008019001e0024006800b800e002a006c009001a00540188019000a088c98e81f90e221d14008806d0a4249b40a38fdd008a05ac25682d0802300c4004800d263a07e438686bb0e26) (ReplayFast.packedGroup 1 0x40018019001e00340038009001600640078005044600ac1d64009800a000c1f083a6800f003400c800f000a0024111846b000d00260018019001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27284 : (runProg 6 (evenMask 217) (s27284,get4 s27284 0) p27284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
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
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h82 h84 h86 h88 h102 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s27284 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R Z7681 u108 108),(R u1 Z3 1)⟩,⟨Z936,(R (R (R Z4856 u72 72) u96 96) u120 120),Z936,Z936⟩,⟨Z2002,(R (R (R Z5783 u36 36) u112 112) u120 120),Z2002,Z2002⟩,⟨(R u127 Z3051 127),(R Z6684 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R Z4084 u36 36),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1320,(R Z5015 u36 36),Z1320,Z1320⟩,⟨Z2249,Z6028,Z2249,Z2249⟩,⟨(R u63 Z3241 63),(R Z6876 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z429,(R (R Z4419 u26 26) u126 126),Z429,Z429⟩,⟨Z1480,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1480,Z1480⟩,⟨(R u49 Z2595 49),Z6264,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3462,Z7107,Z3462,Z3462⟩⟩,⟨⟨(R Z617 u108 108),(R Z4692 u126 126),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1808,(R Z5597 u126 126),Z1808,Z1808⟩,⟨(R u63 Z2815 63),Z6546,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3670,Z7444,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3886,(R Z7713 u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z1016 84),(R Z4892 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5836 u120 120) u126 126),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3086,Z6729,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z213 1),(R Z4142 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1349,(R Z5052 u112 112),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6076,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),Z6961,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4482,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u86 Z1531 86),(R (R Z5495 u87 87) u112 112),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2636 113),Z6316,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,Z7130,Z3517,Z3517⟩⟩,⟨⟨Z688,(R (R Z4728 u120 120) u126 126),Z688,Z688⟩,⟨Z1860,(R Z5652 u126 126),Z1860,Z1860⟩,⟨Z2912,Z6570,Z2912,Z2912⟩,⟨Z3724,Z7587,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3996 u26 26) u72 72),Z7742,(R u65 Z62 65)⟩,⟨(R u86 Z1112 86),(R Z4953 u87 87),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5914,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R Z3120 u108 108),Z6807,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4318 u87 87),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1394,(R (R (R Z5114 u26 26) u78 78) u126 126),Z1394,Z1394⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6130,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3326,(R Z6996 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4536 u96 96) u109 109),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5521 u26 26) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2694 u120 120),Z6445,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3581,(R Z7166 u108 108),Z3581,Z3581⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4754 u26 26) u72 72) u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1901 102),(R (R Z5709 u36 36) u96 96),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2955 113),(R Z6612 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3767,(R Z7626 u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4040 u72 72) u120 120),Z7766,(R u65 Z115 65)⟩,⟨(R (R Z1259 u17 17) u26 26),Z4985,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2198,Z5991,Z2198,Z2198⟩,⟨Z3186,Z6836,Z3186,Z3186⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4374 u26 26),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1436,(R (R (R Z5154 u36 36) u78 78) u120 120),Z1436,Z1436⟩,⟨(R u49 Z2543 49),Z6167,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,Z7056,Z3397,Z3397⟩⟩,⟨⟨Z577,(R (R Z4587 u36 36) u126 126),Z577,Z577⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R (R Z5550 u26 26) u36 36) u126 126),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2745 113),Z6492,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3620,(R Z7357 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4818 u26 26) u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u110 (R u102 Z1965 102) 110),(R (R Z5748 u96 96) u112 112),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u106 Z3007 106),Z6650,(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z3823,(R Z7655 u108 108),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3868,Z7688,(R u1 Z8 1)⟩,⟨(R u84 Z951 84),(R (R Z4862 u36 36) u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2015,(R (R (R Z5787 u36 36) u120 120) u126 126),Z2015,Z2015⟩,⟨(R u127 Z3062 127),Z6702,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4104 u109 109),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1327,(R Z5019 u36 36),Z1327,Z1327⟩,⟨(R (R Z2264 u36 36) u42 42),Z6038,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3248 127),Z6883,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4428 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1495,(R (R Z5432 u87 87) u96 96),Z1495,Z1495⟩,⟨(R u49 Z2606 49),(R Z6274 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3467,Z7116,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4700 u109 109) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1813,(R (R Z5605 u96 96) u120 120),Z1813,Z1813⟩,⟨(R u127 Z2849 127),(R Z6551 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3688,Z7450,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3931 u96 96),(R Z7725 u108 108),(R u65 Z32 65)⟩,⟨Z1038,(R (R (R Z4902 u72 72) u120 120) u126 126),Z1038,Z1038⟩,⟨Z2095,(R (R Z5857 u112 112) u120 120),Z2095,Z2095⟩,⟨Z3091,Z6738,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4152 u36 36) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,(R (R (R Z5091 u78 78) u87 87) u96 96),Z1356,Z1356⟩,⟨Z2471,(R Z6082 u108 108),Z2471,Z2471⟩,⟨(R u63 Z3270 63),(R Z6977 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z499,(R Z4500 u112 112),Z499,Z499⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5503 u87 87) u112 112) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2668 u36 36),Z6340,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3536,Z7135,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4737 u26 26) u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1868 u108 108),(R (R Z5659 u96 96) u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2921 49),Z6580,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3733,(R Z7592 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4006 u72 72) u96 96),Z7747,(R Z87 u82 82)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4964 u87 87),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u106 Z2171 106),(R Z5934 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3124,Z6816,Z3124,Z3124⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z4328 u87 87) u96 96),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1413,(R Z5125 u78 78),Z1413,Z1413⟩,⟨(R u113 Z2528 113),Z6140,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,Z7006,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4544 u96 96) u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5534 u26 26) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z6453,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,Z7297,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4760 u72 72) u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1953 102),(R (R (R Z5714 u36 36) u96 96) u120 120),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2976,Z6627,Z2976,Z2976⟩,⟨Z3774,Z7633,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4048 u72 72) u126 126),Z7802,(R u65 Z127 65)⟩,⟨Z1265,(R Z4991 u96 96),Z1265,Z1265⟩,⟨Z2205,Z5998,Z2205,Z2205⟩,⟨Z3195,Z6840,Z3195,Z3195⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4384 u26 26) u36 36),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1452,(R (R Z5168 u78 78) u112 112),Z1452,Z1452⟩,⟨(R u49 Z2547 49),Z6242,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3413,Z7066,Z3413,Z3413⟩⟩,⟨⟨Z582,(R Z4636 u112 112),Z582,Z582⟩,⟨Z1783,(R (R Z5573 u26 26) u112 112),Z1783,Z1783⟩,⟨Z2764,Z6497,Z2764,Z2764⟩,⟨Z3637,(R Z7365 u108 108),Z3637,Z3637⟩⟩,⟨⟨(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112),(R (R Z4824 u26 26) u72 72),(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112)⟩,⟨(R u102 Z1969 102),(R (R Z5752 u96 96) u126 126),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3019 63),(R Z6656 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3830,(R Z7662 u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,Z7694,(R u1 Z14 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z4867 u36 36) u72 72) u126 126),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2028,(R Z5825 u120 120),Z2028,Z2028⟩,⟨Z3073,Z6707,Z3073,Z3073⟩⟩,⟨⟨(R Z189 u72 72),Z4114,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1336 u82 82),(R Z5033 u120 120),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2314,Z6064,Z2314,Z2314⟩,⟨(R u127 Z3252 127),Z6894,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z459,(R Z4454 u112 112),Z459,Z459⟩,⟨Z1500,(R (R (R Z5454 u36 36) u87 87) u96 96),Z1500,Z1500⟩,⟨(R u113 Z2621 113),Z6286,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,Z7120,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4712 u112 112) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1845,(R (R Z5614 u36 36) u120 120),Z1845,Z1845⟩,⟨Z2871,Z6560,Z2871,Z2871⟩,⟨Z3696,Z7567,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z3963 u120 120),Z7733,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u86 Z1057 86),(R Z4909 u78 78),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2104 u42 42),(R (R Z5864 u109 109) u112 112),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3095,Z6746,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4176 u78 78) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1366,(R (R (R Z5099 u78 78) u87 87) u120 120),Z1366,Z1366⟩,⟨Z2479,Z6095,Z2479,Z2479⟩,⟨(R u63 Z3274 63),Z6982,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4510 u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5508 u87 87) u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6410,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3542,Z7150,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z735 15),(R Z4743 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,(R (R Z5668 u36 36) u112 112),Z1885,Z1885⟩,⟨(R u49 Z2930 49),Z6594,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3758,Z7602,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4018 u72 72),Z7752,(R u1 Z91 1)⟩,⟨(R Z1153 u24 24),(R (R Z4969 u26 26) u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z5958,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u63 Z3136 63),Z6822,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4356 u87 87) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5135 u78 78) u120 120),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2532 113),Z6144,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,Z7021,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4552 u96 96) u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z5539 u26 26) u96 96) u120 120),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2718 49),Z6464,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3602,(R Z7338 u108 108),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1957 102),(R (R Z5728 u96 96) u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6632,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3799,Z7643,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,(R Z4064 u87 87),(R Z7826 u108 108),Z141⟩,⟨Z1282,(R (R Z5002 u36 36) u96 96),Z1282,Z1282⟩,⟨Z2230,(R Z6010 u108 108),Z2230,Z2230⟩,⟨(R Z3201 u46 46),Z6846,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4402 u26 26) u109 109),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1456,(R Z5181 u78 78),Z1456,Z1456⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6250,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3420,Z7072,Z3420,Z3420⟩⟩,⟨⟨Z593,(R Z4646 u126 126),Z593,Z593⟩,⟨(R Z1787 u36 36),(R (R (R Z5581 u26 26) u112 112) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6538,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3644,(R Z7390 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R Z4834 u72 72) u112 112),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z1978,(R (R Z5765 u36 36) u120 120),Z1978,Z1978⟩,⟨(R u63 Z3030 63),Z6669,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3843,Z7667,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,Z7699,(R u65 Z20 65)⟩,⟨(R u84 Z1006 84),(R (R Z4882 u72 72) u126 126),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2039,(R Z5830 u109 109),Z2039,Z2039⟩,⟨Z3082,Z6713,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4130 u78 78) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,Z5045,Z1341,Z1341⟩,⟨Z2321,Z6071,Z2321,Z2321⟩,⟨(R u127 Z3258 127),Z6900,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4462,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1516,(R (R Z5462 u87 87) u96 96),Z1516,Z1516⟩,⟨(R u113 Z2632 113),Z6292,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,Z7125,Z3500,Z3500⟩⟩,⟨⟨Z677,(R (R Z4720 u112 112) u126 126),Z677,Z677⟩,⟨Z1851,Z5630,Z1851,Z1851⟩,⟨(R Z2882 u24 24),Z6564,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3704,Z7578,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3978 u72 72) u78 78),Z7738,(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4918 u78 78) u120 120),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u106 Z2112 106),Z5874,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3108,Z6782,Z3108,Z3108⟩⟩,⟨⟨Z249,(R (R Z4186 u78 78) u126 126),Z249,Z249⟩,⟨Z1389,(R (R (R Z5105 u26 26) u36 36) u78 78),Z1389,Z1389⟩,⟨(R u49 Z2514 49),Z6112,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3319,Z6989,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z518 15),(R Z4524 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1630 u24 24),(R (R Z5517 u26 26) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u84 Z2683 84),Z6428,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3559,Z7156,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4748 u72 72) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1894 u38 38),(R (R Z5704 u112 112) u126 126),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2946 113),Z6602,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3762,Z7615,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4032 u72 72) u109 109),Z7758,(R u1 Z102 1)⟩,⟨Z1248,(R Z4977 u26 26),Z1248,Z1248⟩,⟨Z2191,Z5970,Z2191,Z2191⟩,⟨(R u127 Z3165 127),Z6828,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4364 u87 87),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u84 Z1429 84),(R (R (R Z5144 u78 78) u96 96) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2537 113),Z6158,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,Z7034,Z3380,Z3380⟩⟩,⟨⟨Z567,(R (R Z4576 u36 36) u112 112),Z567,Z567⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5545 u26 26) u36 36),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2738 113),(R Z6476 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3616,(R Z7348 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4813 u26 26) u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u110 (R u102 Z1961 102) 110),(R (R Z5739 u96 96) u112 112),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨Z2995,Z6644,Z2995,Z2995⟩,⟨Z3813,(R Z7647 u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4074,(R Z7846 u108 108),(R Z163 u36 36)⟩,⟨Z1287,(R (R Z5009 u96 96) u120 120),Z1287,Z1287⟩,⟨(R Z2238 u108 108),Z6022,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3233 63),Z6868,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4410 u26 26) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1470,(R (R (R Z5191 u78 78) u120 120) u126 126),Z1470,Z1470⟩,⟨(R u113 Z2572 113),Z6256,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,Z7098,Z3452,Z3452⟩⟩,⟨⟨(R Z613 u108 108),(R Z4682 u120 120),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1797,(R (R (R Z5585 u26 26) u120 120) u126 126),Z1797,Z1797⟩,⟨Z2806,Z6542,Z2806,Z2806⟩,⟨Z3661,Z7422,Z3661,Z3661⟩⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R Z4848 u72 72) u126 126),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z1984,(R Z5777 u36 36),Z1984,Z1984⟩,⟨(R u63 Z3037 63),(R Z6680 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3849,Z7672,Z3849,Z3849⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,Z7685,(R u1 Z4 1)⟩,⟨Z937,(R (R Z4857 u72 72) u96 96),Z937,Z937⟩,⟨Z2004,(R (R Z5784 u36 36) u112 112),Z2004,Z2004⟩,⟨(R u127 Z3056 127),(R Z6686 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u84 Z175 84),Z4092,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1321,(R (R Z5016 u36 36) u109 109),Z1321,Z1321⟩,⟨Z2252,Z6030,Z2252,Z2252⟩,⟨(R u63 Z3244 63),(R Z6877 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4420 u26 26) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1490,(R (R (R Z5421 u26 26) u36 36) u87 87),Z1490,Z1490⟩,⟨(R u49 Z2596 49),Z6266,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3463,Z7108,Z3463,Z3463⟩⟩,⟨⟨Z618,(R (R Z4694 u109 109) u112 112),Z618,Z618⟩,⟨Z1809,(R (R Z5598 u36 36) u96 96),Z1809,Z1809⟩,⟨(R u63 Z2824 63),Z6548,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3680,Z7446,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3895 u72 72),Z7720,(R u65 Z28 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4899 u72 72) u112 112),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u102 Z2057 102),(R Z5837 u126 126),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3087,Z6733,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4146 u78 78) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1350,(R Z5054 u120 120),Z1350,Z1350⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6079,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),Z6968,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z488,Z4490,Z488,Z488⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R Z5497 u87 87),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨Z2645,Z6322,Z2645,Z2645⟩,⟨Z3521,Z7131,Z3521,Z3521⟩⟩,⟨⟨Z692,(R Z4730 u126 126),Z692,Z692⟩,⟨Z1863,(R (R Z5653 u36 36) u96 96),Z1863,Z1863⟩,⟨(R u49 Z2914 49),Z6572,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3726,Z7588,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3998 u72 72),(R Z7743 u108 108),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4955 u87 87) u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u110 (R u106 Z2168 106) 110),Z5915,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R Z3121 u108 108),Z6808,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4322 u87 87),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1400,(R Z5115 u78 78),Z1400,Z1400⟩,⟨(R u113 Z2525 113),Z6132,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,Z6998,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4538 u96 96) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5529 u26 26) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,Z6447,Z2700,Z2700⟩,⟨Z3582,Z7170,Z3582,Z3582⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4756 u72 72) u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1923 u109 109),(R (R Z5711 u36 36) u96 96),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u113 Z2956 113),Z6618,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3769,Z7630,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4042 u72 72),Z7767,(R u65 Z116 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z4987 u112 112),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2199,Z5992,Z2199,Z2199⟩,⟨Z3188,Z6837,Z3188,Z3188⟩⟩,⟨⟨Z354,(R Z4375 u26 26),Z354,Z354⟩,⟨(R u84 Z1440 84),(R (R Z5155 u36 36) u78 78),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2544 49),Z6168,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,Z7057,Z3399,Z3399⟩⟩,⟨⟨Z579,(R (R Z4588 u36 36) u126 126),Z579,Z579⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5560 u26 26),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2750,Z6494,Z2750,Z2750⟩,⟨Z3632,Z7359,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4821 u26 26) u72 72) u109 109),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1966 102),(R (R (R Z5749 u96 96) u112 112) u126 126),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u106 Z3011 106),Z6651,(R u106 Z3011 106),(R u106 Z3011 106)⟩,⟨Z3826,Z7657,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3873,Z7690,(R u1 Z9 1)⟩,⟨(R u84 Z952 84),(R (R (R Z4864 u36 36) u72 72) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2024,(R (R Z5788 u36 36) u126 126),Z2024,Z2024⟩,⟨(R u127 Z3063 127),Z6703,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z182,(R Z4108 u112 112),Z182,Z182⟩,⟨Z1330,(R (R Z5020 u36 36) u126 126),Z1330,Z1330⟩,⟨(R (R Z2266 u36 36) u42 42),Z6040,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3249 127),Z6889,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4432 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1496,(R Z5441 u87 87),Z1496,Z1496⟩,⟨(R u49 Z2608 49),(R Z6276 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3488,Z7117,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z630 15),(R Z4704 u109 109),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1814,(R Z5606 u96 96),Z1814,Z1814⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6552 u108 108),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3690,Z7451,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3943,(R Z7726 u108 108),(R u65 Z34 65)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z4903 u72 72) u126 126),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2096,(R (R Z5859 u112 112) u126 126),Z2096,Z2096⟩,⟨Z3092,Z6741,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z232 65),(R Z4166 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1357,(R (R (R Z5092 u36 36) u78 78) u87 87),Z1357,Z1357⟩,⟨(R Z2475 u46 46),(R Z6084 u108 108),(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u63 Z3271 63),Z6979,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4502 u120 120),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5504 u87 87) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2669 u20 20),Z6342,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3538,Z7136,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z731 15),(R Z4738 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1869 u108 108),(R (R Z5660 u96 96) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2926 49),(R Z6584 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3735,Z7594,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4007 u72 72) u96 96),Z7748,Z88⟩,⟨Z1141,(R (R Z4965 u87 87) u126 126),Z1141,Z1141⟩,⟨(R u106 Z2172 106),(R Z5935 u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3125 63),Z6817,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z4332 u36 36) u87 87),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5126 u78 78) u126 126),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2529 113),Z6141,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3353,Z7007,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z545 79),(R Z4546 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5536 u26 26) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2712 49),Z6454,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3594,Z7331,Z3594,Z3594⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4764 u72 72) u78 78) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1954 102),(R (R Z5715 u36 36) u96 96),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2986 u42 42),Z6628,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3793,(R Z7638 u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4050 u78 78),(R Z7810 u108 108),(R u65 Z129 65)⟩,⟨Z1267,(R Z4992 u36 36),Z1267,Z1267⟩,⟨Z2212,Z6000,Z2212,Z2212⟩,⟨(R Z3198 u46 46),Z6841,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4390 u26 26),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1453,(R (R Z5169 u78 78) u120 120),Z1453,Z1453⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6244,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3415,Z7067,Z3415,Z3415⟩⟩,⟨⟨Z585,(R Z4638 u120 120),Z585,Z585⟩,⟨Z1784,(R (R (R Z5577 u26 26) u109 109) u112 112),Z1784,Z1784⟩,⟨(R Z2775 u22 22),(R Z6514 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3639,Z7370,Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4825 u26 26) u72 72) u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R Z5762 u36 36),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u63 Z3023 63),Z6662,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3831,Z7664,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,Z7695,(R u1 Z16 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4877 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2029,Z5826,Z2029,Z2029⟩,⟨Z3074,Z6708,Z3074,Z3074⟩⟩,⟨⟨Z194,Z4116,Z194,Z194⟩,⟨(R Z1338 u82 82),Z5034,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2317 u46 46),Z6066,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3253 127),(R Z6896 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z460,(R Z4456 u112 112),Z460,Z460⟩,⟨Z1503,(R (R Z5456 u87 87) u96 96),Z1503,Z1503⟩,⟨(R u113 Z2622 113),Z6288,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,Z7121,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z658 79),(R Z4715 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1847,(R Z5615 u36 36),Z1847,Z1847⟩,⟨Z2876,Z6561,Z2876,Z2876⟩,⟨Z3697,Z7568,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3971 u126 126),Z7734,(R u1 Z39 1)⟩,⟨(R u86 Z1058 86),(R (R Z4910 u78 78) u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2105 u42 42),(R (R Z5869 u112 112) u120 120),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3096,Z6747,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4178 u78 78) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1369,(R (R Z5100 u78 78) u87 87),Z1369,Z1369⟩,⟨(R u49 Z2509 49),Z6099,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),Z6983,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126)⟩⟩,⟨⟨Z512,(R (R Z4515 u36 36) u96 96),Z512,Z512⟩,⟨Z1619,(R Z5509 u26 26),Z1619,Z1619⟩,⟨(R (R Z2673 u20 20) u36 36),Z6412,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3543,Z7151,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z741 15),(R Z4745 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1886,(R (R Z5669 u36 36) u120 120),Z1886,Z1886⟩,⟨(R u49 Z2932 49),Z6595,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3759,Z7604,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4020 u72 72),Z7753,(R u1 Z92 1)⟩,⟨(R Z1154 u24 24),(R Z4973 u26 26),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2182 106),Z5960,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3137 63),Z6823,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4358 u87 87) u120 120),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5136 u78 78),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2533 113),Z6148,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,(R Z7028 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z556 79),(R Z4568 u36 36),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5540 u26 26) u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2719 49),Z6466,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,Z7341,Z3613,Z3613⟩⟩,⟨⟨Z758,(R (R (R Z4803 u36 36) u72 72) u87 87),Z758,Z758⟩,⟨(R u110 (R u102 Z1958 102) 110),(R (R Z5729 u96 96) u120 120),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6635 u108 108),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3800,Z7644,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z146,(R Z4068 u26 26),Z7831,Z146⟩,⟨Z1283,(R Z5004 u96 96),Z1283,Z1283⟩,⟨Z2235,(R Z6012 u108 108),Z2235,Z2235⟩,⟨(R Z3202 u46 46),Z6847,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4404 u26 26) u109 109),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1464,(R (R (R Z5187 u78 78) u112 112) u120 120),Z1464,Z1464⟩,⟨(R u113 Z2568 113),Z6251,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3434,(R Z7077 u108 108),Z3434,Z3434⟩⟩,⟨⟨Z602,(R Z4674 u109 109),Z602,Z602⟩,⟨(R Z1788 u36 36),(R (R Z5582 u26 26) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6539,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3647,(R Z7391 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R Z4836 u72 72),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z1980,(R Z5766 u36 36),Z1980,Z1980⟩,⟨(R u63 Z3031 63),Z6670,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3845,(R Z7668 u108 108),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,Z7704,(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4889 u72 72) u109 109),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2040,(R Z5833 u112 112),Z2040,Z2040⟩,⟨Z3083,Z6719,Z3083,Z3083⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4134 u26 26) u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1343,(R (R Z5047 u109 109) u112 112),Z1343,Z1343⟩,⟨Z2401,Z6072,Z2401,Z2401⟩,⟨(R u127 Z3259 127),Z6922,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4464,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R (R Z5463 u87 87) u96 96) u126 126),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2633 113),Z6310,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3501,Z7126,Z3501,Z3501⟩⟩,⟨⟨Z679,(R Z4723 u120 120),Z679,Z679⟩,⟨Z1854,(R (R Z5647 u112 112) u120 120),Z1854,Z1854⟩,⟨(R Z2883 u24 24),Z6566,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3706,Z7579,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z3980 u72 72) u78 78),Z7739,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4919 u78 78),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2113 106),Z5882,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3112,Z6783,Z3112,Z3112⟩⟩,⟨⟨Z258,(R (R Z4187 u78 78) u126 126),Z258,Z258⟩,⟨Z1390,(R (R (R Z5111 u26 26) u78 78) u112 112),Z1390,Z1390⟩,⟨(R u49 Z2515 49),Z6120,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,Z6992,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z519 15),(R Z4530 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1631 u24 24),(R (R Z5518 u26 26) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2688 84),(R Z6430 u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3572,Z7157,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z745 79),(R Z4749 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1896 u38 38),(R Z5705 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2947 113),Z6603,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3763,Z7617,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4034 u72 72) u112 112),(R Z7760 u108 108),(R u1 Z103 1)⟩,⟨Z1254,Z4979,Z1254,Z1254⟩,⟨Z2192,Z5978,Z2192,Z2192⟩,⟨(R (R Z3175 u109 109) u126 126),Z6829,(R (R Z3175 u109 109) u126 126),(R (R Z3175 u109 109) u126 126)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4366 u87 87) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1430,(R (R (R Z5145 u78 78) u96 96) u120 120),Z1430,Z1430⟩,⟨(R u113 Z2540 113),Z6160,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,Z7035,Z3392,Z3392⟩⟩,⟨⟨Z568,(R (R Z4580 u36 36) u120 120),Z568,Z568⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R (R Z5546 u26 26) u36 36) u109 109),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2739 113),Z6484,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3617,Z7352,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4814 u26 26) u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1962 102),(R Z5741 u96 96),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u106 Z3001 106),Z6646,(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨Z3814,Z7649,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4078 u96 96),(R Z7847 u108 108),(R (R Z164 u20 20) u36 36)⟩,⟨Z1315,(R Z5010 u96 96),Z1315,Z1315⟩,⟨(R Z2240 u108 108),Z6023,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3234 63),Z6871,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4411 u26 26) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1471,(R (R Z5192 u78 78) u126 126),Z1471,Z1471⟩,⟨(R u113 Z2575 113),Z6258,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,Z7100,Z3456,Z3456⟩⟩,⟨⟨(R Z614 u108 108),(R Z4684 u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1798,(R (R Z5586 u26 26) u126 126),Z1798,Z1798⟩,⟨(R u63 Z2808 63),Z6543,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3663,Z7424,Z3663,Z3663⟩⟩,⟨⟨Z917,(R (R (R Z4849 u36 36) u72 72) u96 96),Z917,Z917⟩,⟨Z1989,(R (R (R Z5779 u36 36) u109 109) u112 112),Z1989,Z1989⟩,⟨(R u127 Z3045 127),(R Z6681 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3854,Z7676,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,Z7686,(R u1 Z5 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R (R Z4858 u72 72) u96 96) u126 126),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2009,(R (R (R Z5785 u36 36) u112 112) u126 126),Z2009,Z2009⟩,⟨(R u127 Z3057 127),(R Z6687 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z176,Z4098,Z176,Z176⟩,⟨Z1324,(R (R Z5017 u36 36) u112 112),Z1324,Z1324⟩,⟨Z2261,Z6031,Z2261,Z2261⟩,⟨(R u63 Z3245 63),Z6881,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4422,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1491,(R (R (R Z5427 u26 26) u87 87) u112 112),Z1491,Z1491⟩,⟨(R u49 Z2597 49),Z6270,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,Z7111,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4696 u109 109) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1810,(R Z5600 u96 96),Z1810,Z1810⟩,⟨(R u63 Z2826 63),(R Z6549 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3684,Z7447,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3903 u78 78),Z7721,(R u65 Z29 65)⟩,⟨Z1023,(R (R (R Z4900 u72 72) u112 112) u126 126),Z1023,Z1023⟩,⟨(R (R (R Z2081 u72 72) u112 112) u120 120),(R (R Z5853 u109 109) u112 112),(R (R (R Z2081 u72 72) u112 112) u120 120),(R (R (R Z2081 u72 72) u112 112) u120 120)⟩,⟨Z3088,Z6736,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4147 u78 78) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1351,(R Z5056 u126 126),Z1351,Z1351⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6080,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),Z6970,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4494 u109 109),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1553,(R (R (R Z5499 u87 87) u109 109) u112 112),Z1553,Z1553⟩,⟨Z2647,(R Z6330 u108 108),Z2647,Z2647⟩,⟨Z3524,(R Z7132 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R Z694 u46 46),(R Z4732 u126 126),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1865 u108 108),(R Z5655 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2917 49),Z6574,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3729,Z7590,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4000 u72 72),Z7745,(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4960 u87 87),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5927,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R Z3122 u108 108),Z6812,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4326 u87 87) u96 96),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1401,(R (R Z5116 u78 78) u96 96),Z1401,Z1401⟩,⟨(R u113 Z2526 113),Z6136,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3342,Z6999,Z3342,Z3342⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4540 u96 96) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5531 u26 26) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2705 49),Z6448,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3585,Z7171,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4757 u72 72) u78 78) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1951 102),(R (R (R Z5712 u36 36) u96 96) u109 109),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2958 113),Z6620,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3771,Z7631,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4044 u72 72),Z7768,(R u65 Z117 65)⟩,⟨Z1262,(R Z4988 u120 120),Z1262,Z1262⟩,⟨Z2203,Z5994,Z2203,Z2203⟩,⟨Z3190,Z6838,Z3190,Z3190⟩⟩,⟨⟨Z364,(R (R Z4378 u26 26) u96 96),Z364,Z364⟩,⟨(R Z1443 u96 96),(R (R (R Z5156 u36 36) u78 78) u126 126),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6234,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3403,Z7058,Z3403,Z3403⟩⟩,⟨⟨Z580,Z4628,Z580,Z580⟩,⟨Z1765,(R (R Z5562 u26 26) u112 112),Z1765,Z1765⟩,⟨Z2753,Z6495,Z2753,Z2753⟩,⟨Z3633,Z7360,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4822 u26 26) u72 72) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u110 (R u102 Z1967 102) 110),(R (R Z5750 u96 96) u120 120),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R Z3013 u126 126),Z6652,(R Z3013 u126 126),(R Z3013 u126 126)⟩,⟨Z3828,Z7658,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3874,Z7691,(R u1 Z11 1)⟩,⟨(R Z969 u87 87),(R (R (R Z4865 u36 36) u72 72) u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2025,(R Z5823 u109 109),Z2025,Z2025⟩,⟨Z3068,Z6704,Z3068,Z3068⟩⟩,⟨⟨(R u84 Z183 84),(R Z4110 u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1333,Z5030,Z1333,Z1333⟩,⟨Z2312,Z6062,Z2312,Z2312⟩,⟨(R u127 Z3250 127),Z6890,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4438,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1497,(R (R Z5443 u87 87) u96 96),Z1497,Z1497⟩,⟨(R u49 Z2609 49),Z6282,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3489,Z7118,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4706 u109 109) u126 126),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1815,(R (R Z5607 u96 96) u126 126),Z1815,Z1815⟩,⟨Z2860,Z6558,Z2860,Z2860⟩,⟨Z3692,Z7452,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3955 u109 109),Z7730,(R u1 Z36 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z4906 u78 78) u87 87),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2099,(R Z5860 u120 120),Z2099,Z2099⟩,⟨Z3093,(R Z6743 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z233 65),(R Z4168 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1361,(R (R Z5094 u78 78) u87 87),Z1361,Z1361⟩,⟨(R Z2477 u46 46),Z6090,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u63 Z3272 63),Z6980,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4504 u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5505 u87 87) u112 112) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6404,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3539,Z7144,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4740 u72 72) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1870 u108 108),(R Z5661 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2927 49),Z6590,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3739,Z7595,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4008 u72 72) u96 96),(R Z7749 u108 108),(R u1 Z89 1)⟩,⟨Z1142,(R Z4966 u26 26),Z1142,Z1142⟩,⟨(R u110 (R u106 Z2179 106) 110),Z5942,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u63 Z3127 63),Z6818,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z300,(R Z4340 u87 87),Z300,Z300⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5128 u36 36) u78 78),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2530 113),Z6142,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3355,Z7016,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z550 79),(R Z4548 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5537 u26 26) u96 96) u109 109),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2713 49),Z6456,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3595,Z7332,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4765 u72 72) u78 78) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R (R Z5716 u36 36) u96 96) u126 126),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R Z2987 u26 26),Z6630,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3794,Z7640,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4052 u78 78),(R Z7818 u108 108),(R u65 Z130 65)⟩,⟨Z1268,Z5000,Z1268,Z1268⟩,⟨Z2214,Z6002,Z2214,Z2214⟩,⟨Z3199,(R Z6843 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R Z378 u24 24),(R Z4398 u26 26),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1454,(R Z5170 u78 78),Z1454,Z1454⟩,⟨(R u49 Z2549 49),Z6246,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,Z7070,Z3417,Z3417⟩⟩,⟨⟨Z588,(R Z4640 u120 120),Z588,Z588⟩,⟨Z1785,(R (R (R Z5578 u26 26) u109 109) u120 120),Z1785,Z1785⟩,⟨(R (R Z2776 u22 22) u38 38),Z6534,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3641,Z7382,Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4827 u72 72) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1973 102),(R (R Z5763 u36 36) u109 109),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u63 Z3024 63),Z6664,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3832,Z7665,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3880,Z7696,(R (R u1 Z18 1) u17 17)⟩,⟨(R u84 Z1004 84),(R (R Z4879 u72 72) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2030,(R Z5827 u126 126),Z2030,Z2030⟩,⟨Z3075,Z6711,Z3075,Z3075⟩⟩,⟨⟨(R u1 Z195 1),(R Z4118 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1339 u82 82),(R Z5043 u112 112),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2318 u46 46),Z6068,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3254 127),Z6898,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z470,(R Z4458 u120 120),Z470,Z470⟩,⟨Z1504,(R (R (R Z5460 u87 87) u96 96) u112 112),Z1504,Z1504⟩,⟨(R u113 Z2623 113),Z6290,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,Z7122,Z3496,Z3496⟩⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R Z4716 u112 112),(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,⟨Z1848,(R (R Z5616 u36 36) u126 126),Z1848,Z1848⟩,⟨Z2880,Z6562,Z2880,Z2880⟩,⟨Z3699,Z7569,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3974 u72 72),Z7735,(R u1 Z40 1)⟩,⟨(R u86 Z1059 86),(R (R Z4911 u36 36) u78 78),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2107 u42 42),(R (R (R Z5870 u112 112) u120 120) u126 126),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3097,Z6769,Z3097,Z3097⟩⟩,⟨⟨Z244,(R (R Z4180 u78 78) u120 120),Z244,Z244⟩,⟨Z1381,(R (R Z5103 u26 26) u78 78),Z1381,Z1381⟩,⟨(R u49 Z2510 49),Z6106,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,Z6986,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4516 u36 36) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1628 u24 24),(R (R Z5510 u26 26) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2681,Z6416,Z2681,Z2681⟩,⟨Z3553,(R Z7153 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4746 u72 72) u109 109),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1892 u38 38),(R (R Z5671 u36 36) u126 126),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2940 113),Z6596,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3760,Z7611,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4026 u72 72),(R Z7754 u108 108),(R u1 Z100 1)⟩,⟨Z1235,(R (R Z4975 u26 26) u112 112),Z1235,Z1235⟩,⟨(R (R u106 Z2186 106) u108 108),Z5966,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3140 63),(R Z6824 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4360 u87 87) u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u84 Z1422 84),(R (R (R Z5138 u36 36) u78 78) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2534 113),(R Z6150 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R Z7029 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4572 u36 36) u109 109),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5541 u26 26) u96 96) u126 126),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2727 113),Z6472,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,Z7343,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4811 u72 72) u87 87),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z5730 u96 96),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6636 u108 108),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,⟨Z3810,Z7645,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z152,Z4070,(R Z7834 u108 108),Z152⟩,⟨Z1285,(R Z5006 u96 96),Z1285,Z1285⟩,⟨(R Z2236 u108 108),Z6018,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3203 u46 46),(R Z6858 u108 108),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4407 u26 26) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1465,(R (R (R Z5189 u78 78) u112 112) u126 126),Z1465,Z1465⟩,⟨(R u113 Z2569 113),Z6253,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3437,Z7079,Z3437,Z3437⟩⟩,⟨⟨Z605,(R Z4676 u109 109),Z605,Z605⟩,⟨(R Z1789 u36 36),(R (R (R Z5583 u26 26) u112 112) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6540,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3649,Z7397,Z3649,Z3649⟩⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z4838 u72 72) u96 96),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z1981,(R (R Z5775 u36 36) u112 112),Z1981,Z1981⟩,⟨(R u63 Z3035 63),Z6672,(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3847,Z7670,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,Z7706,(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4890 u72 72) u112 112),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2050,(R (R Z5834 u112 112) u126 126),Z2050,Z2050⟩,⟨Z3084,Z6721,Z3084,Z3084⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4136 u26 26) u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1344,(R Z5049 u109 109),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6074,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),Z6936,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4466 u126 126),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R (R Z5469 u36 36) u87 87) u112 112),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2634 113),Z6312,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3505,Z7128,Z3505,Z3505⟩⟩,⟨⟨Z682,(R Z4724 u120 120),Z682,Z682⟩,⟨Z1856,(R Z5648 u112 112),Z1856,Z1856⟩,⟨(R Z2884 u24 24),Z6567,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3719,Z7585,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3992 u72 72) u87 87),Z7740,(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4920 u78 78) u126 126),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2119 106),Z5890,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3118 u108 108),(R Z6788 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4314 u26 26) u87 87),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1392,(R (R (R Z5112 u26 26) u78 78) u120 120),Z1392,Z1392⟩,⟨(R u49 Z2518 49),Z6124,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,Z6994,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z524 15),(R Z4532 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1659,(R Z5519 u26 26),Z1659,Z1659⟩,⟨(R u84 Z2689 84),Z6440,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3575,(R Z7164 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4750 u72 72) u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,(R (R Z5706 u120 120) u126 126),Z1897,Z1897⟩,⟨(R u113 Z2952 113),Z6607,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3764,Z7620,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4036 u72 72) u112 112),(R Z7761 u108 108),(R u1 Z104 1)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z4981 u36 36),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2193,Z5984,Z2193,Z2193⟩,⟨Z3182,Z6833,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z341 79),(R Z4370 u26 26),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u84 Z1434 84),(R (R Z5146 u78 78) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2541,Z6162,Z2541,Z2541⟩,⟨Z3393,Z7036,Z3393,Z3393⟩⟩,⟨⟨Z569,(R Z4584 u36 36),Z569,Z569⟩,⟨(R u106 Z1752 106),(R (R (R Z5547 u26 26) u36 36) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2743 113),Z6487,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3618,Z7353,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1963 102),(R (R Z5745 u96 96) u109 109),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u106 Z3005 106),Z6647,(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3816,Z7650,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4079 u96 96),(R Z7848 u108 108),(R (R Z165 u20 20) u36 36)⟩,⟨Z1317,(R (R Z5011 u96 96) u126 126),Z1317,Z1317⟩,⟨Z2241,Z6026,Z2241,Z2241⟩,⟨(R u63 Z3238 63),Z6873,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4412 u26 26) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1478,(R (R Z5418 u26 26) u87 87),Z1478,Z1478⟩,⟨(R Z2593 u82 82),Z6260,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3458,(R Z7102 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R Z615 u108 108),Z4686,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1799,(R Z5587 u96 96),Z1799,Z1799⟩,⟨(R u63 Z2811 63),Z6544,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3666,(R Z7429 u108 108),Z3666,Z3666⟩⟩,⟨⟨Z934,(R (R Z4851 u72 72) u96 96),Z934,Z934⟩,⟨Z1990,(R (R (R Z5780 u36 36) u109 109) u120 120),Z1990,Z1990⟩,⟨(R u127 Z3049 127),(R Z6682 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3858,(R Z7679 u108 108),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,Z7687,(R u1 Z7 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z4860 u36 36) u72 72),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2010,(R (R Z5786 u36 36) u120 120),Z2010,Z2010⟩,⟨(R u127 Z3061 127),(R Z6688 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u84 Z177 84),Z4100,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1326,(R (R Z5018 u36 36) u120 120),Z1326,Z1326⟩,⟨(R (R Z2263 u36 36) u42 42),Z6032,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3247 63),Z6882,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4426 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1494,(R (R (R Z5430 u26 26) u87 87) u126 126),Z1494,Z1494⟩,⟨(R u49 Z2598 49),Z6272,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z7115,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4698 u109 109) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1812,(R (R Z5604 u96 96) u112 112),Z1812,Z1812⟩,⟨(R u127 Z2846 127),(R Z6550 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3686,(R Z7448 u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3915 u87 87),(R Z7724 u108 108),(R u65 Z31 65)⟩,⟨Z1037,(R (R Z4901 u72 72) u120 120),Z1037,Z1037⟩,⟨Z2083,(R Z5855 u109 109),Z2083,Z2083⟩,⟨Z3089,Z6737,Z3089,Z3089⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4148 u78 78) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,(R (R (R Z5088 u26 26) u78 78) u87 87),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6081 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),Z6972,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4498 u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5500 u87 87) u109 109) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,Z6338,Z2652,Z2652⟩,⟨Z3525,Z7134,Z3525,Z3525⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4733 u72 72) u78 78),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1866 u108 108),(R (R Z5658 u96 96) u109 109),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2920 49),Z6576,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3730,Z7591,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4002 u72 72),Z7746,(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4962 u87 87) u112 112),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u106 Z2170 106),Z5930,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3123 u108 108),(R Z6813 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4327 u87 87) u96 96),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1404,(R (R Z5117 u36 36) u78 78),Z1404,Z1404⟩,⟨(R u113 Z2527 113),Z6139,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,Z7000,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4542 u96 96) u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5532 u26 26) u36 36) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z6451,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,Z7172,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4758 u36 36) u72 72) u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R (R (R Z5713 u36 36) u96 96) u112 112),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z2965,Z6623,Z2965,Z2965⟩,⟨Z3773,Z7632,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4046 u72 72) u126 126),(R Z7788 u108 108),(R u65 Z118 65)⟩,⟨Z1264,(R Z4990 u126 126),Z1264,Z1264⟩,⟨Z2204,Z5996,Z2204,Z2204⟩,⟨Z3192,Z6839,Z3192,Z3192⟩⟩,⟨⟨Z366,(R (R Z4379 u26 26) u96 96),Z366,Z366⟩,⟨Z1447,(R Z5166 u78 78),Z1447,Z1447⟩,⟨(R u49 Z2546 49),Z6236,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3412,Z7061,Z3412,Z3412⟩⟩,⟨⟨Z581,(R Z4634 u112 112),Z581,Z581⟩,⟨Z1782,(R (R Z5563 u26 26) u120 120),Z1782,Z1782⟩,⟨Z2755,Z6496,Z2755,Z2755⟩,⟨Z3635,Z7361,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R (R (R Z5751 u96 96) u120 120) u126 126),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨Z3018,(R Z6654 u108 108),Z3018,Z3018⟩,⟨Z3829,Z7659,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R Z7692 u108 108),(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4866 u36 36) u72 72),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2027,(R Z5824 u112 112),Z2027,Z2027⟩,⟨Z3071,Z6706,Z3071,Z3071⟩⟩,⟨⟨(R u84 Z187 84),(R Z4112 u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1335 u82 82),(R Z5032 u112 112),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2313,Z6063,Z2313,Z2313⟩,⟨(R u127 Z3251 127),Z6891,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z455,(R Z4450 u109 109),Z455,Z455⟩,⟨Z1499,(R Z5446 u87 87),Z1499,Z1499⟩,⟨(R u49 Z2610 49),Z6284,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,Z7119,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4710 u112 112) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1817,(R (R Z5613 u36 36) u112 112),Z1817,Z1817⟩,⟨Z2870,Z6559,Z2870,Z2870⟩,⟨Z3694,Z7461,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3959 u112 112),Z7731,(R u1 Z37 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4908 u78 78),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2102,(R (R Z5861 u120 120) u126 126),Z2102,Z2102⟩,⟨Z3094,Z6745,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4170 u78 78) u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1364,(R (R (R Z5098 u78 78) u87 87) u112 112),Z1364,Z1364⟩,⟨(R Z2478 u46 46),Z6092,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u63 Z3273 63),Z6981,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4506,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5507 u87 87) u120 120) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6407,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3540,Z7145,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4741 u36 36) u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1871,(R (R Z5662 u96 96) u126 126),Z1871,Z1871⟩,⟨(R u49 Z2929 49),Z6592,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3756,Z7596,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4012 u36 36) u72 72),Z7751,(R u1 Z90 1)⟩,⟨(R Z1151 u24 24),(R (R Z4968 u26 26) u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z5954,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u63 Z3128 63),Z6819,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4350 u87 87) u109 109),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1417 u26 26),(R (R Z5134 u78 78) u112 112),(R Z1417 u26 26),(R Z1417 u26 26)⟩,⟨(R u113 Z2531 113),Z6143,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R Z7017 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4550 u96 96) u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1712,(R (R (R Z5538 u26 26) u96 96) u112 112),Z1712,Z1712⟩,⟨(R u49 Z2717 49),Z6460,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3596,Z7333,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4767 u72 72) u78 78) u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1956 102),(R Z5726 u96 96),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6631,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,⟨Z3795,Z7642,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z139,(R Z4062 u87 87),(R Z7824 u108 108),Z139⟩,⟨Z1274,(R Z5001 u126 126),Z1274,Z1274⟩,⟨Z2229,Z6008,Z2229,Z2229⟩,⟨(R Z3200 u46 46),Z6845,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z406,(R Z4400 u26 26),Z406,Z406⟩,⟨Z1455,(R (R Z5179 u78 78) u112 112),Z1455,Z1455⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6248,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3418,Z7071,Z3418,Z3418⟩⟩,⟨⟨Z590,Z4644,Z590,Z590⟩,⟨(R Z1786 u36 36),(R (R (R Z5580 u26 26) u109 109) u126 126),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6536,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3642,(R Z7389 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4828 u36 36) u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R (R Z5764 u36 36) u112 112),Z1977,Z1977⟩,⟨(R u63 Z3025 63),Z6668,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3842,Z7666,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,Z7697,(R u65 Z19 65)⟩,⟨(R u84 Z1005 84),(R Z4881 u72 72),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2038,(R (R Z5828 u109 109) u112 112),Z2038,Z2038⟩,⟨Z3080,Z6712,Z3080,Z3080⟩⟩,⟨⟨(R u1 Z199 1),(R Z4120 u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1340 u82 82),(R Z5044 u120 120),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R Z2319 u46 46),Z6070,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3257 127),Z6899,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4460 u120 120),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1510,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1510,Z1510⟩,⟨(R u113 Z2624 113),Z6291,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R Z7123 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z676,(R (R Z4718 u112 112) u126 126),Z676,Z676⟩,⟨Z1850,(R Z5628 u112 112),Z1850,Z1850⟩,⟨(R Z2881 u24 24),Z6563,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3703,Z7577,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z3976 u72 72),(R Z7736 u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1075 u87 87),(R Z4915 u78 78),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2108 u42 42),(R (R Z5872 u120 120) u126 126),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3099,(R Z6774 u108 108),Z3099,Z3099⟩⟩,⟨⟨Z247,(R Z4184 u78 78),Z247,Z247⟩,⟨Z1388,(R (R (R Z5104 u26 26) u78 78) u96 96),Z1388,Z1388⟩,⟨(R u49 Z2511 49),Z6108,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,(R Z6987 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z517 15),(R Z4522 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1629,(R (R Z5511 u26 26) u36 36),Z1629,Z1629⟩,⟨(R u84 Z2682 84),Z6422,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3557,Z7155,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4747 u72 72) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1893 u38 38),(R (R Z5698 u109 109) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2943 113),Z6600,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3761,(R Z7613 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4028 u72 72),Z7756,(R u1 Z101 1)⟩,⟨Z1247,(R (R Z4976 u26 26) u120 120),Z1247,Z1247⟩,⟨Z2189,Z5968,Z2189,Z2189⟩,⟨(R u127 Z3163 127),Z6827,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4362 u87 87),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u84 Z1428 84),(R (R Z5140 u78 78) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2535 113),(R Z6152 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,(R Z7030 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z565,(R (R Z4574 u36 36) u112 112),Z565,Z565⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5543 u26 26) u36 36),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2731 113),(R Z6474 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3615,Z7344,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4812 u72 72) u87 87) u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1960 102),(R (R Z5731 u96 96) u126 126),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u106 Z2994 106),Z6642,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3811,Z7646,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4072,Z7842,(R Z162 u20 20)⟩,⟨Z1286,(R (R Z5008 u96 96) u112 112),Z1286,Z1286⟩,⟨(R Z2237 u108 108),Z6020,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3232 63),(R Z6864 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4408 u26 26) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1466,(R (R Z5190 u78 78) u120 120),Z1466,Z1466⟩,⟨(R u113 Z2570 113),Z6254,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3451,Z7097,Z3451,Z3451⟩⟩,⟨⟨Z612,(R Z4680 u112 112),Z612,Z612⟩,⟨Z1796,(R (R Z5584 u26 26) u120 120),Z1796,Z1796⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6541,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3651,Z7413,Z3651,Z3651⟩⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R Z4839 u36 36) u72 72),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z1983,(R (R Z5776 u36 36) u120 120),Z1983,Z1983⟩,⟨(R u63 Z3036 63),(R Z6678 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3848,Z7671,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,Z7712,(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4891 u72 72) u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5835 u120 120),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3085,(R Z6726 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z211 1),(R Z4138 u78 78),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1345,(R (R Z5051 u112 112) u120 120),Z1345,Z1345⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6075,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),Z6960,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4470 u96 96),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5472 u36 36) u87 87) u126 126),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2635 113),Z6314,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3506,Z7129,Z3506,Z3506⟩⟩,⟨⟨Z685,(R (R Z4726 u120 120) u126 126),Z685,Z685⟩,⟨Z1857,(R Z5650 u120 120),Z1857,Z1857⟩,⟨(R Z2885 u24 24),Z6568,(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3722,Z7586,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z3994 u26 26) u72 72),Z7741,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u86 Z1111 86),(R (R Z4952 u26 26) u87 87),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2135 u109 109),Z5891,(R Z2135 u109 109),(R Z2135 u109 109)⟩,⟨Z3119,Z6792,Z3119,Z3119⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4316 u26 26) u87 87),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1393,(R (R Z5113 u26 26) u78 78),Z1393,Z1393⟩,⟨(R u49 Z2521 49),Z6128,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3325,Z6995,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4534 u96 96) u109 109),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5520 u26 26) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2693 84),Z6442,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3578,(R Z7165 u108 108),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4753 u72 72) u78 78) u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1900 102),(R Z5707 u126 126),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2953 113),Z6608,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3765,(R Z7625 u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z113,(R (R Z4038 u72 72) u120 120),(R Z7762 u108 108),Z113⟩,⟨(R (R Z1257 u17 17) u26 26),Z4983,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2197,Z5990,Z2197,Z2197⟩,⟨Z3184,(R Z6834 u108 108),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z344 79),(R Z4371 u26 26),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u84 Z1435 84),(R (R (R Z5153 u36 36) u78 78) u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2542 49),Z6164,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,Z7055,Z3395,Z3395⟩⟩,⟨⟨Z573,(R (R Z4586 u36 36) u126 126),Z573,Z573⟩,⟨(R u106 Z1753 106),(R (R (R Z5548 u26 26) u36 36) u120 120),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2744 113),Z6491,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3619,Z7355,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4816 u26 26) u36 36) u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u110 (R u102 Z1964 102) 110),(R (R (R Z5747 u96 96) u112 112) u120 120),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨Z3006,Z6648,Z3006,Z3006⟩,⟨Z3817,Z7651,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4080 u96 96),Z7852,(R (R Z166 u20 20) u36 36)⟩,⟨Z1318,(R Z5013 u36 36),Z1318,Z1318⟩,⟨Z2248,Z6027,Z2248,Z2248⟩,⟨(R u63 Z3240 63),(R Z6875 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4418 u26 26) u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1479,(R (R Z5419 u26 26) u87 87),Z1479,Z1479⟩,⟨Z2594,Z6262,Z2594,Z2594⟩,⟨Z3460,Z7106,Z3460,Z3460⟩⟩,⟨⟨(R Z616 u108 108),Z4688,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1800,Z5596,Z1800,Z1800⟩,⟨(R u63 Z2814 63),Z6545,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3668,Z7434,Z3668,Z3668⟩⟩,⟨⟨Z935,(R (R (R Z4855 u72 72) u96 96) u112 112),Z935,Z935⟩,⟨Z2001,(R (R Z5781 u36 36) u109 109),Z2001,Z2001⟩,⟨(R u127 Z3050 127),(R Z6683 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3860,(R Z7680 u108 108),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27284 ok27284)
