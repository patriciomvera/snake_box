import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1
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
private def s34927 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13086933027) (lf 990882084149395492) (lf 57349)) (node (lf 303139) (lf 1135012667535654936) (lf 303139) (lf 303139)) (node (lf 5436383245) (lf 74774039224328) (lf 5436383245) (lf 5436383245)) (node (lf 16577880275) (lf 134148204101727) (lf 16577880275) (lf 16577880275))) (node (node (lf 9740061028098951421958) (lf 927848736896958504) (lf 909828290939273254) (lf 9740061028098951421958)) (node (lf 12550758539) (lf 1080949679992782876) (lf 12550758539) (lf 12550758539)) (node (lf 2007261) (lf 1098983322371915796) (lf 2007261) (lf 2007261)) (node (lf 974959) (lf 7748434226463977652232) (lf 974959) (lf 974959))) (node (node (lf 79724190736521) (lf 10939727968) (lf 1044942872669356080) (lf 79724190736521)) (node (lf 11437512784544503578646) (lf 864786792409727022) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 876611) (lf 14966784048) (lf 876611) (lf 876611)) (node (lf 3473693) (lf 7231889365801174908940) (lf 3473693) (lf 3473693))) (node (node (lf 14698373275) (lf 864770299064221712) (lf 1098992670636671056) (lf 14698373275)) (node (lf 565315) (lf 1080969471739166784) (lf 565315) (lf 565315)) (node (lf 15638241449) (lf 1098986074036666436) (lf 15638241449) (lf 15638241449)) (node (lf 3539279) (lf 9002758786880050085908) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1335443) (lf 1080953530431176720) (lf 909828290805055524) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 138546787581976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912858300615) (lf 882810539720867852) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147447) (lf 6124985639985762959368) (lf 8121147447) (lf 8121147447))) (node (node (lf 9597722763) (lf 107214061633582) (lf 8117504232420335550502) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 7600842277067709333544) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 67626072694811) (lf 891802892548751396) (lf 67626072694811) (lf 67626072694811)) (node (lf 1958111) (lf 882780301003620360) (lf 1958111) (lf 1958111))) (node (node (lf 10134659219) (lf 79171279847440) (lf 115455969345584) (lf 10134659219)) (node (lf 105565532897448) (lf 837769594302578742) (lf 105565532897448) (lf 105565532897448)) (node (lf 8929278100447367282850) (lf 134155384815664) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 801717706734059532) (lf 3326247) (lf 3326247))) (node (node (lf 121506840682637) (lf 9298140877041540218896) (lf 9002920942854914785348) (lf 121506840682637)) (node (lf 12027736550504384708614) (lf 1135039055815114838) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314408036) (lf 1098987168514957382) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178845) (lf 8560090972305744085012) (lf 3178845) (lf 3178845)))) (node (node (node (lf 11074084997) (lf 119859854393368) (lf 9002902910864219226148) (lf 11074084997)) (node (lf 57727112241189) (lf 8043564128240474112028) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412305) (lf 105012756578316) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389615675) (lf 7231862342004387381256) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537279629) (lf 107214866939962) (lf 936849888971980842) (lf 10537279629)) (node (lf 35737416572945) (lf 864783493874843688) (lf 35737416572945) (lf 35737416572945)) (node (lf 53332555816989) (lf 1098968476817285156) (lf 53332555816989) (lf 53332555816989)) (node (lf 17248952513) (lf 9003056017858387312648) (lf 17248952513) (lf 17248952513))) (node (node (lf 10537312389) (lf 6420223621556246741008) (lf 8560172053591711318066) (lf 10537312389)) (node (lf 16845856923) (lf 864793389479493690) (lf 16845856923) (lf 16845856923)) (node (lf 16443547813) (lf 122608701341764) (lf 16443547813) (lf 16443547813)) (node (lf 3408183) (lf 9002893890470824935436) (lf 3408183) (lf 3408183))) (node (node (lf 86441664369572614215221262) (lf 1134992876326060056) (lf 990900776921169990) (lf 86441664369572614215221262)) (node (lf 14027366537) (lf 860264503768612872) (lf 14027366537) (lf 14027366537)) (node (lf 16040714415) (lf 1004418179583852624) (lf 16040714415) (lf 16040714415)) (node (lf 3309929) (lf 891794097328144404) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11208302727) (lf 878304192388087836) (lf 1044925280752042020) (lf 11208302727)) (node (lf 128104447385737) (lf 837755300651417628) (lf 128104447385737) (lf 128104447385737)) (node (lf 12470512451469747699730) (lf 882786897200971796) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 14020102025499227619436) (lf 9002758780282980319240) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 11745222791) (lf 113262784593998) (lf 1044932977064558640) (lf 11745222791)) (node (lf 837769598262853778) (lf 1134999473396383784) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 778331) (lf 1099000915765919782) (lf 778331) (lf 778331)) (node (lf 3178765) (lf 7231862344203410636812) (lf 3178765) (lf 3178765))) (node (node (lf 1261021641035644936) (lf 8855220860888101011472) (lf 936856486981271620) (lf 1261021641035644936)) (node (lf 516151) (lf 927847082797678656) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 909834889686761540) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 1098955282677858316) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 1135002771930857496) (lf 1044949470007853136) (lf 1318945)) (node (lf 981897982089117834) (lf 1004410478170505224) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753663541480) (lf 1098993765584724050) (lf 140753663541480) (lf 140753663541480)) (node (lf 3506553) (lf 747687701318516772) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1106053) (lf 756694357259911184) (lf 828760198977306660) (lf 1106053)) (node (lf 1351843) (lf 1135020364117164056) (lf 1351843) (lf 1351843)) (node (lf 7315628101) (lf 860268902083624972) (lf 7315628101) (lf 7315628101)) (node (lf 9224480056519836713138) (lf 6124949611188743929864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 92918464454789) (lf 107213658980392) (lf 101166210711590) (lf 92918464454789)) (node (lf 8633913991695749628042) (lf 8855419025868775440412) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 2007189) (lf 860280998322323492) (lf 2007189) (lf 2007189)) (node (lf 2105595) (lf 9002812823478508863496) (lf 2105595) (lf 2105595))) (node (node (lf 114909770817677) (lf 131952335061104) (lf 945864778902454320) (lf 114909770817677)) (node (lf 135802102669491) (lf 927837187193028654) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990885) (lf 122608834625584) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 101164465389580) (lf 3440927) (lf 3440927))) (node (node (lf 51129237020685) (lf 9298023783451228373008) (lf 1098999267706437724) (lf 51129237020685)) (node (lf 1630403) (lf 1080977167783477326) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 936857586962661446) (lf 7315742795) (lf 7315742795)) (node (lf 3227987) (lf 801722100888240148) (lf 3227987) (lf 3227987)))) (node (node (node (lf 872488965) (lf 1135014318145765392) (lf 101166076493860) (lf 872488965)) (node (lf 100616656707719) (lf 7084306414808068325404) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532717255) (lf 1004411577950584844) (lf 131405532717255) (lf 131405532717255)) (node (lf 135805928259766) (lf 828743704423596040) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 11476787339) (lf 927848737836482614) (lf 8560280133385698639910) (lf 11476787339)) (node (lf 131403384938639) (lf 9297942731852075089960) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733373595) (lf 936853736860024868) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105473) (lf 8117477194329896861704) (lf 2105473) (lf 2105473))) (node (node (lf 12013723795) (lf 6198808649475800924176) (lf 127550597431344) (lf 12013723795)) (node (lf 105565532897448) (lf 9298023804341949300790) (lf 105565532897448) (lf 105565532897448)) (node (lf 7047258181) (lf 891817741525762098) (lf 7047258181) (lf 7047258181)) (node (lf 3326251) (lf 909828289194442764) (lf 3326251) (lf 3326251))) (node (node (lf 14832345237) (lf 1080943083460100112) (lf 9002947964452679057476) (lf 14832345237)) (node (lf 14027382981) (lf 9298239996915272777818) (lf 14027382981) (lf 14027382981)) (node (lf 7584211023) (lf 990902981514461258) (lf 7584211023) (lf 7584211023)) (node (lf 3408225) (lf 936849887495585812) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074183301) (lf 10939727896) (lf 909817291930681380) (lf 11074183301)) (node (lf 26940786647049) (lf 9297942725255005323292) (lf 26940786647049) (lf 26940786647049)) (node (lf 7583965201) (lf 1098955282677751820) (lf 7583965201) (lf 7583965201)) (node (lf 16980599027) (lf 8117306057544056471560) (lf 16980599027) (lf 16980599027))) (node (node (lf 1140973579) (lf 981890282822516800) (lf 7674728333653995716650) (lf 1140973579)) (node (lf 11215908654132681310224) (lf 927833888658145320) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8389402717) (lf 1004400584578973734) (lf 8389402717) (lf 8389402717)) (node (lf 3195139) (lf 666609713886167052) (lf 3195139) (lf 3195139))) (node (node (lf 1677910023) (lf 7600815242275805528080) (lf 9002902918560800620594) (lf 1677910023)) (node (lf 16980123835) (lf 927843784262795322) (lf 16980123835) (lf 16980123835)) (node (lf 7449944167) (lf 114362028589136) (lf 7449944167) (lf 7449944167)) (node (lf 3359035) (lf 8117477196528920117260) (lf 3359035) (lf 3359035))) (node (node (lf 1564833) (lf 981877083783626776) (lf 8560226109981379395658) (lf 1564833)) (node (lf 1908945) (lf 860277697908342792) (lf 1908945) (lf 1908945)) (node (lf 62129856913457) (lf 1044949475577888848) (lf 62129856913457) (lf 62129856913457)) (node (lf 3375473) (lf 8560199058696801173524) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11208417415) (lf 85768349704220) (lf 801731996492890150) (lf 11208417415)) (node (lf 1044928033423917192) (lf 8043645193033766928412) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16309182611) (lf 936853735786283028) (lf 16309182611) (lf 16309182611)) (node (lf 16980599029) (lf 101164196954120) (lf 16980599029) (lf 16980599029))) (node (node (lf 1187857) (lf 113260637388878) (lf 108863999754288) (lf 1187857)) (node (lf 8929061901273685835922) (lf 7084369475098456277038) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827023) (lf 1004410480452206634) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 8117306059743079727116) (lf 3457297) (lf 3457297))) (node (node (lf 3959660571) (lf 819734302790434832) (lf 1098986073566904388) (lf 3959660571)) (node (lf 1564855) (lf 981890277923536960) (lf 1564855) (lf 1564855)) (node (lf 66527500754985) (lf 936856481008582724) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293509) (lf 7231862348601457147924) (lf 3293509) (lf 3293509))) (node (node (lf 6509830173) (lf 1135007169977434136) (lf 9003056064037875679324) (lf 6509830173)) (node (lf 5436432453) (lf 909832137216704520) (lf 5436432453) (lf 5436432453)) (node (lf 140753663492304) (lf 1044957723861254236) (lf 140753663492304) (lf 140753663492304)) (node (lf 3375485) (lf 7674593222366639472676) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597573) (lf 864780748316999696) (lf 7674647265562168016932) (lf 1597573)) (node (lf 1351717) (lf 1080983764853276696) (lf 1351717) (lf 1351717)) (node (lf 12249124504285802479684) (lf 1004392886252634124) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8389599349) (lf 7231754255613330292744) (lf 8389599349) (lf 8389599349))) (node (node (lf 1138699) (lf 878307492130979886) (lf 8560172046994641551398) (lf 1138699)) (node (lf 1351821) (lf 85769960816668) (lf 1351821) (lf 1351821)) (node (lf 16443285653) (lf 860285396368900132) (lf 16443285653) (lf 16443285653)) (node (lf 2105535) (lf 990893082218823688) (lf 2105535) (lf 2105535))) (node (node (lf 936836693155233932) (lf 702640708586242064) (lf 936859778536783920) (lf 936836693155233932)) (node (lf 100617327796375) (lf 95665565384750) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990887) (lf 122609640030256) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 990868890009862156) (lf 3195173) (lf 3195173))) (node (node (lf 10478164982626875817996) (lf 927820696129224720) (lf 7674737355146901635140) (lf 10478164982626875817996)) (node (lf 1459221259480481796) (lf 1080977168320561230) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 1004418178912763974) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 936830091722620948) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409392645) (lf 100066497314840) (lf 7674728330355460833316) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 756690505747988508) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125297806) (lf 1004417075508805644) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13872528070710259515496) (lf 8117233999950018412552) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13624500363) (lf 107214598307894) (lf 882798990016774186) (lf 13624500363)) (node (lf 1071961176664227982) (lf 9297978760649094119464) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029675210) (lf 1004418176631062564) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067521) (lf 8560226073697495678984) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161436819) (lf 7084252365015470014480) (lf 936849889508851762) (lf 14161436819)) (node (lf 11585104751532957909034) (lf 1135007169977696310) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7315693605) (lf 1004423675128807474) (lf 7315693605) (lf 7315693605)) (node (lf 3211569) (lf 101164465881100) (lf 3211569) (lf 3211569))) (node (node (lf 270359) (lf 783712100156669976) (lf 9003002007648207601732) (lf 270359)) (node (lf 1712327) (lf 138546787582048) (lf 1712327) (lf 1712327)) (node (lf 16175194347) (lf 1044957722653294666) (lf 16175194347) (lf 16175194347)) (node (lf 3514795) (lf 1098979474081218580) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 138551552344088) (lf 8560226089090658467876) (lf 1105927)) (node (lf 101716168335525) (lf 8043600157037493141532) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027448465) (lf 1004396185324437524) (lf 14027448465) (lf 14027448465)) (node (lf 16846315707) (lf 747672308155727880) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301723143) (lf 105559559266368) (lf 9002947950159027896362) (lf 5301723143)) (node (lf 1466419) (lf 1080956277062549544) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441861148) (lf 1004411579695415334) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3293443) (lf 7453151215494289850380) (lf 3293443) (lf 3293443))) (node (node (lf 12282159251) (lf 8855193839290336739344) (lf 8560280139982768406578) (lf 12282159251)) (node (lf 1581213) (lf 1080966172667281466) (lf 1581213) (lf 1581213)) (node (lf 6912794663) (lf 12819300460) (lf 6912794663) (lf 6912794663)) (node (lf 3522875) (lf 8117504218126684389388) (lf 3522875) (lf 3522875))) (node (node (lf 1564827) (lf 1134999473395925016) (lf 990902975944425546) (lf 1564827)) (node (lf 1044949476048404616) (lf 1004396184519131144) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 62129722499121) (lf 122609506025552) (lf 62129722499121) (lf 62129722499121)) (node (lf 3506545) (lf 936830093601931284) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1122313) (lf 1080953531236483100) (lf 936839987327270950) (lf 1122313)) (node (lf 32438747488267) (lf 9298023790048298139676) (lf 32438747488267) (lf 32438747488267)) (node (lf 2007251) (lf 1004418175557320724) (lf 2007251) (lf 2007251)) (node (lf 16980549853) (lf 936823494652854280) (lf 16980549853) (lf 16980549853))) (node (node (lf 44531361882121) (lf 13087014998) (lf 120958627840048) (lf 44531361882121)) (node (lf 7852040213) (lf 819750797746552878) (lf 7852040213) (lf 7852040213)) (node (lf 106390194929471084095471648) (lf 105014769844266) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3375385) (lf 828753600296828940) (lf 3375385) (lf 3375385))) (node (node (lf 85232590957988797898440714) (lf 9297978747454954586128) (lf 936859785516154954) (lf 85232590957988797898440714)) (node (lf 1441222253865320496) (lf 1135012667535835200) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 13282196222757368004648) (lf 990899676537126980) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260743) (lf 8117306064141126238228) (lf 3260743) (lf 3260743))) (node (node (lf 4362346513) (lf 102262634922008) (lf 4362346513) (lf 4362346513)) (node (lf 6241738821) (lf 945830694914506760) (lf 6241738821) (lf 6241738821)) (node (lf 7986896947) (lf 1098999263142862940) (lf 7986896947) (lf 7986896947)) (node (lf 3506557) (lf 765702099828031524) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597575) (lf 89619862044688) (lf 801730900873592868) (lf 1597575)) (node (lf 1026913085091496068) (lf 8053850136) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535523139655) (lf 122604942131212) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980549861) (lf 8559919828922833928200) (lf 16980549861) (lf 16980549861))) (node (node (lf 2885804043) (lf 981880387217866798) (lf 8117459196424061763622) (lf 2885804043)) (node (lf 61026184060971) (lf 1134992876326813724) (lf 61026184060971) (lf 61026184060971)) (node (lf 12618104422856248573974) (lf 882810541331480612) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056383) (lf 7453367386077380771848) (lf 2056383) (lf 2056383))) (node (node (lf 1812111379) (lf 837748699420622864) (lf 990906273405468720) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 1135002771931267118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925315) (lf 7248273456) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 828760197366693900) (lf 3162407) (lf 3162407))) (node (node (lf 10537361549) (lf 79172890968080) (lf 7674755369545411149892) (lf 10537361549)) (node (lf 47834057990151) (lf 131948912312406) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 1044943972181205062) (lf 15772246187) (lf 15772246187)) (node (lf 3359067) (lf 828760197903564820) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 113260637044760) (lf 9002893903664964468772) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 6715398554930970476572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510223439) (lf 1004423672578670604) (lf 6510223439) (lf 6510223439)) (node (lf 1693423836756607080) (lf 6125057697579801018376) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 9731940491) (lf 864793393975787578) (lf 1098971775351783466) (lf 9731940491)) (node (lf 62125695688745) (lf 837761897721184296) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956382669815962) (lf 105014367191076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969249) (lf 8560280116893024223240) (lf 8657969249) (lf 8657969249))) (node (node (lf 1946361877) (lf 702640713149677584) (lf 7305793456577180106802) (lf 1946361877)) (node (lf 12550824091) (lf 1080963974181027894) (lf 12550824091) (lf 12550824091)) (node (lf 16443580645) (lf 1098983324385181746) (lf 16443580645) (lf 16443580645)) (node (lf 3375413) (lf 7674728317161321299980) (lf 3375413) (lf 3375413))) (node (node (lf 221199) (lf 981870486713761816) (lf 7674755370644922777670) (lf 221199)) (node (lf 1630345) (lf 107764958093380) (lf 1630345) (lf 1630345)) (node (lf 16040943823) (lf 1098989372571549770) (lf 16040943823) (lf 16040943823)) (node (lf 3309923) (lf 8117450179329202356244) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764803079) (lf 878294296783290396) (lf 945846088949710884) (lf 4764803079)) (node (lf 128105521160359) (lf 9297978754052024352796) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728595) (lf 1004400583371014164) (lf 1728595) (lf 1728595)) (node (lf 9298289549712696230074) (lf 7674593206973476683784) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745239183) (lf 105564055994432) (lf 882803388063301680) (lf 11745239183)) (node (lf 102816619585683) (lf 981877085797302312) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980353181) (lf 1004423674323501094) (lf 16980353181) (lf 16980353181)) (node (lf 3211529) (lf 9002677717688710758412) (lf 3211529) (lf 3211529))) (node (node (lf 18143619751945) (lf 6862972500923845558288) (lf 9003056040948131495986) (lf 18143619751945)) (node (lf 138551351525532) (lf 9298239979323086733370) (lf 138551351525532) (lf 138551351525532)) (node (lf 15638257831) (lf 134155385372788) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 8560280119092047478796) (lf 3440961) (lf 3440961))) (node (node (lf 1826967) (lf 927837185984806936) (lf 9002956978249003581520) (lf 1826967)) (node (lf 58829979639883) (lf 105015709597704) (lf 58829979639883) (lf 58829979639883)) (node (lf 111225898279995991998988336) (lf 1004423677276291154) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3375481) (lf 9003001981259928535060) (lf 3375481) (lf 3375481)))) (node (node (node (lf 22541666230281) (lf 783718705078321192) (lf 1098969576328527910) (lf 22541666230281)) (node (lf 10994736881380117200906) (lf 927827293198991388) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832787605) (lf 1044940126843371540) (lf 14832787605) (lf 14832787605)) (node (lf 1056863) (lf 1098953083654111240) (lf 1056863) (lf 1056863))) (node (node (lf 82209907356971112272592904) (lf 138551552344150) (lf 891820483057057840) (lf 82209907356971112272592904)) (node (lf 169332575600660) (lf 8855274920576303972398) (lf 169332575600660) (lf 169332575600660)) (node (lf 942183) (lf 1099000916034355242) (lf 942183) (lf 942183)) (node (lf 3244315) (lf 8560036924712169029644) (lf 3244315) (lf 3244315))) (node (node (lf 12550627475) (lf 8855274904083629555728) (lf 1098989372101787722) (lf 12550627475)) (node (lf 12953526433) (lf 9298140903429819285568) (lf 12953526433) (lf 12953526433)) (node (lf 132506789404841) (lf 1044957722250641476) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359055) (lf 747678905225494548) (lf 3359055) (lf 3359055))) (node (node (lf 12953329821) (lf 981890277923356696) (lf 12953329821) (lf 12953329821)) (node (lf 6241738765) (lf 1004423672310235144) (lf 6241738765) (lf 6241738765)) (node (lf 16577896691) (lf 127558314983528) (lf 16577896691) (lf 16577896691)) (node (lf 3408255) (lf 891802890870849572) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 10939531331) (lf 1044925280483147812) (lf 155653)) (node (lf 319523) (lf 113256140750872) (lf 319523) (lf 319523)) (node (lf 7315628113) (lf 122604674187272) (lf 7315628113) (lf 7315628113)) (node (lf 16577880243) (lf 134155384815724) (lf 16577880243) (lf 16577880243))) (node (node (lf 9740061028098951421956) (lf 107213658701864) (lf 936849888703545382) (lf 9740061028098951421956)) (node (lf 15772115115) (lf 85769960734748) (lf 15772115115) (lf 15772115115)) (node (lf 1810581) (lf 1098959680724262932) (lf 1810581) (lf 1810581)) (node (lf 974943) (lf 8117369107938839773192) (lf 974943) (lf 974943))) (node (node (lf 114908697059469) (lf 13087211616) (lf 107759387836464) (lf 114908697059469)) (node (lf 11437512784544503480342) (lf 8855301942174068244526) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 106994141370981130044981282) (lf 107764957872176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 7674611223571009454092) (lf 3490077) (lf 3490077))) (node (node (lf 8043618171440365453450) (lf 864770299735310352) (lf 1044950574619754578) (lf 8043618171440365453450)) (node (lf 581699) (lf 9298239982621621616704) (lf 581699) (lf 581699)) (node (lf 16175145129) (lf 1098986069003329604) (lf 16175145129) (lf 16175145129)) (node (lf 3211601) (lf 7231889370199221420052) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 89619862323216) (lf 936849888569327652) (lf 1597587)) (node (lf 100617059377319) (lf 6420223628153316507676) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967755) (lf 882782499154460684) (lf 131405666967755) (lf 131405666967755)) (node (lf 7986667575) (lf 6272559592575707807752) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403029131) (lf 1135002774548742190) (lf 8560226090190170095654) (lf 10403029131)) (node (lf 96218744414351) (lf 783718700582027304) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357895706) (lf 1004411579561197604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 9002893888271801679880) (lf 1958079) (lf 1958079))) (node (node (lf 10403094675) (lf 1080943082922508304) (lf 1044956066809086000) (lf 10403094675)) (node (lf 105565532897448) (lf 864791190456238134) (lf 105565532897448) (lf 105565532897448)) (node (lf 1876069) (lf 105015709941810) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 9002812825677532119052) (lf 3162411) (lf 3162411))) (node (node (lf 14832378013) (lf 1080943082923098128) (lf 8117504248913009967172) (lf 14832378013)) (node (lf 15503843527) (lf 1080983764853325914) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 1099000917913403462) (lf 1957999) (lf 1957999)) (node (lf 3244381) (lf 801722104780570644) (lf 3244381) (lf 3244381)))) (node (node (node (lf 10000375941) (lf 10939531288) (lf 7674755351953225105444) (lf 10000375941)) (node (lf 26940786663433) (lf 783712103512260636) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434513) (lf 76973062479884) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255332443) (lf 7453223270889304653832) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537246853) (lf 927847087293972544) (lf 990893084500525098) (lf 10537246853)) (node (lf 62126769446953) (lf 8855301938875533361192) (lf 62126769446953) (lf 62126769446953)) (node (lf 8389369947) (lf 1099000915631702052) (lf 8389369947) (lf 8389369947)) (node (lf 141304157569216) (lf 1098953083654602760) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 85771907383428) (lf 6715371526736136437776) (lf 882803390747803698) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 8855301948771138011194) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369543845) (lf 108864470450246) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 7674737324360576057356) (lf 3424567) (lf 3424567))) (node (node (lf 1319067) (lf 783718697226534936) (lf 9003002008747719229510) (lf 1319067)) (node (lf 1908933) (lf 1004379691844468744) (lf 1908933) (lf 1908933)) (node (lf 8855513644349823500462) (lf 990906280049344592) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342697) (lf 9002902902068126203924) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13355786375) (lf 878307490923020316) (lf 9003056033251550101540) (lf 13355786375)) (node (lf 128105521160329) (lf 9297996768450533867548) (lf 128105521160329) (lf 128105521160329)) (node (lf 12470512453668770955282) (lf 1004410478975811604) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 14020102025499227619420) (lf 765686706665242632) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 13892706439) (lf 113260637192270) (lf 97863783039024) (lf 13892706439)) (node (lf 1089973376620322978) (lf 1080956277599633448) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778327) (lf 860285396771553322) (lf 778327) (lf 778327)) (node (lf 3195149) (lf 7453223273088327909388) (lf 3195149) (lf 3195149))) (node (node (lf 1261025489527685128) (lf 783705508053106704) (lf 990899682509815876) (lf 1261025489527685128)) (node (lf 516143) (lf 8855365002464456196160) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 909834883244310596) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 6125057704176870785044) (lf 3178821) (lf 3178821))) (node (node (lf 2214830105) (lf 864791188308672536) (lf 9003056057440805912656) (lf 2214830105)) (node (lf 1053955576127045770) (lf 891817738707189768) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507124957392) (lf 1099000918718709842) (lf 132507124957392) (lf 132507124957392)) (node (lf 3539321) (lf 6567788577942053109796) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138821) (lf 819744752043212816) (lf 7231925407792333471780) (lf 1138821)) (node (lf 1368227) (lf 6443155480) (lf 1368227) (lf 1368227)) (node (lf 6241689613) (lf 666609717040283660) (lf 6241689613) (lf 6241689613)) (node (lf 2007157) (lf 630578717843881992) (lf 2007157) (lf 2007157))) (node (node (lf 11342520453) (lf 1134999476013858856) (lf 7453367402570055188518) (lf 11342520453)) (node (lf 1400997) (lf 981870488727535644) (lf 1400997) (lf 1400997)) (node (lf 16443482309) (lf 1004396186398179364) (lf 16443482309) (lf 16443482309)) (node (lf 2105591) (lf 882806691161735176) (lf 2105591) (lf 2105591))) (node (node (lf 720655664502898824) (lf 131954482544752) (lf 990900775847247920) (lf 720655664502898824)) (node (lf 101717107859607) (lf 927837188803641390) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876163) (lf 111063492804656) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 882782497342357516) (lf 3490079) (lf 3490079))) (node (node (lf 10477894764999764770828) (lf 8043708236831480463376) (lf 127555697737832) (lf 10477894764999764770828)) (node (lf 1663171) (lf 1080977167783559246) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 936857580520210502) (lf 7315742763) (lf 7315742763)) (node (lf 3277139) (lf 101165002260500) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1409359877) (lf 107212852920344) (lf 1098979475154960420) (lf 1409359877)) (node (lf 127005875314855) (lf 7600815248872875294748) (lf 127005875314855) (lf 127005875314855)) (node (lf 113813078204559) (lf 909832137485139980) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528440393833) (lf 7231790284410349322248) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13624270987) (lf 100066497577014) (lf 990883184735125542) (lf 13624270987)) (node (lf 855780147877691534) (lf 7084369471799921393704) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003542139035) (lf 936838888822538276) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658067577) (lf 8560199052099731406856) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161207443) (lf 6420169578360718196752) (lf 1099005860212703280) (lf 14161207443)) (node (lf 12886417576) (lf 927841584568451126) (lf 12886417576) (lf 12886417576)) (node (lf 7047258149) (lf 1004411580500721714) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 936849886958714892) (lf 3359023) (lf 3359023))) (node (node (lf 14832345229) (lf 9298239956233342550032) (lf 945863681135755332) (lf 14832345229)) (node (lf 1630405) (lf 1135026961187274842) (lf 1630405) (lf 1630405)) (node (lf 7584210991) (lf 990902975072010314) (lf 7584210991) (lf 7584210991)) (node (lf 3440993) (lf 990893083024130068) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221666949) (lf 13087211544) (lf 9002920925262728740900) (lf 13221666949)) (node (lf 57727649128485) (lf 7084369465202851627036) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192721) (lf 1099000914021089292) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980599019) (lf 8560027915313891016712) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154255887) (lf 981891934036115520) (lf 8560172049193664806954) (lf 3154255887)) (node (lf 11216124835161333678120) (lf 8855364989270316662824) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6510321693) (lf 105015709843494) (lf 6510321693) (lf 6510321693)) (node (lf 3219847) (lf 6567707499954620760076) (lf 3219847) (lf 3219847))) (node (node (lf 3691192343) (lf 756683908007133200) (lf 8117504239017405317170) (lf 3691192343)) (node (lf 1532061) (lf 102261024538682) (lf 1532061) (lf 1532061)) (node (lf 7986815079) (lf 115461540216914) (lf 7986815079) (lf 7986815079)) (node (lf 3391803) (lf 8560199054298754662412) (lf 3391803) (lf 3391803))) (node (node (lf 1826977) (lf 92365419511832) (lf 936859780415881290) (lf 1826977)) (node (lf 1712265) (lf 1004392885984198664) (lf 1712265) (lf 1712265)) (node (lf 70926084186217) (lf 1044949469739343952) (lf 70926084186217) (lf 70926084186217)) (node (lf 3441009) (lf 909808495837659156) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13355901063) (lf 89620667432988) (lf 101166210220070) (lf 13355901063)) (node (lf 1044936279962468488) (lf 864776896805077020) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1089990970752647314) (lf 936830092729516052) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599005) (lf 882780298319101960) (lf 16980599005) (lf 16980599005))) (node (node (lf 26939175854093) (lf 113262784872526) (lf 111063023042608) (lf 26939175854093)) (node (lf 3422855189) (lf 819750795464851502) (lf 3422855189) (lf 3422855189)) (node (lf 12987084341976450695248) (lf 1004411579963850794) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3490065) (lf 738667311950757900) (lf 3490065) (lf 3490065))) (node (node (lf 6107144219) (lf 819734303461523472) (lf 936857586492899398) (lf 6107144219)) (node (lf 1564847) (lf 105559559422016) (lf 1564847) (lf 1564847)) (node (lf 66528037642341) (lf 1004417079266902084) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342661) (lf 7305649324896429572116) (lf 3342661) (lf 3342661))) (node (node (lf 2214797329) (lf 864793387331960856) (lf 1099005860212736104) (lf 2214797329)) (node (lf 6241787979) (lf 936853734980976648) (lf 6241787979) (lf 6241787979)) (node (lf 1990771) (lf 120959097733212) (lf 1990771) (lf 1990771)) (node (lf 3391869) (lf 8117315080136474017828) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138823) (lf 878307490117713936) (lf 7748434241857140441124) (lf 1138823)) (node (lf 10773348921001831055364) (lf 119854821228568) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12249124504285802479628) (lf 1004393985764278284) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 8121131109) (lf 7453115184498247565320) (lf 8121131109) (lf 8121131109))) (node (node (lf 1006739467) (lf 95668451065902) (lf 882796793678037030) (lf 1006739467)) (node (lf 11409850508) (lf 1134992876326617116) (lf 11409850508) (lf 11409850508)) (node (lf 1098999269451923604) (lf 1004400584444756004) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2056439) (lf 1044936277747367944) (lf 2056439) (lf 2056439))) (node (node (lf 936836693155233928) (lf 756683904919994384) (lf 990902974870536240) (lf 936836693155233928)) (node (lf 135801968418983) (lf 981880382721572910) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892547) (lf 120959097602096) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 1044912086343614476) (lf 3227941) (lf 3227941))) (node (node (lf 10478164980977407000588) (lf 9298086833846011674640) (lf 8117459212916736180292) (lf 10478164980977407000588)) (node (lf 1876165) (lf 1135020364117508174) (lf 1876165) (lf 1876165)) (node (lf 16040943787) (lf 990900776048754758) (lf 16040943787) (lf 16040943787)) (node (lf 3424599) (lf 1044916484390125588) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 107214597963800) (lf 8117450188125295378468) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 8855193845887406506012) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092566125265038) (lf 1004418175020449804) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1693423836756623476) (lf 8559955857719852957704) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1155085) (lf 1080963977066709046) (lf 936842186350526506) (lf 1155085)) (node (lf 8781505959233624260750) (lf 7084387486198430908456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191345281055680184474) (lf 990896932388569124) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034801) (lf 936823496532164616) (lf 8658034801) (lf 8658034801))) (node (node (lf 7748434236364146507923) (lf 7600761199080276983824) (lf 990893085037396018) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 981884780768084022) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852564549) (lf 1044940128856637490) (lf 7852564549) (lf 7852564549)) (node (lf 3244337) (lf 1098979473544347660) (lf 3244337) (lf 3244337))) (node (node (lf 270351) (lf 864776894657298456) (lf 1044942872938086468) (lf 270351)) (node (lf 15638077639) (lf 1135039055815180400) (lf 15638077639) (lf 15638077639)) (node (lf 16175194343) (lf 111063493083210) (lf 16175194343) (lf 16175194343)) (node (lf 3539297) (lf 7305793440084505690132) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1006706695) (lf 756690501989851164) (lf 936838889694953508) (lf 1006706695)) (node (lf 92919941079177) (lf 819740900531290140) (lf 92919941079177) (lf 92919941079177)) (node (lf 132505178595473) (lf 105013292957716) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846250203) (lf 828753600028393480) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301985295) (lf 107215269396544) (lf 990885383758381098) (lf 5301985295)) (node (lf 3959873587) (lf 1134999473396301864) (lf 3959873587) (lf 3959873587)) (node (lf 16980353243) (lf 1004413778718703654) (lf 16980353243) (lf 16980353243)) (node (lf 3326211) (lf 7674512144379207122956) (lf 3326211) (lf 3326211))) (node (node (lf 12282159239) (lf 756683910288834576) (lf 990889781804892210) (lf 12282159239)) (node (lf 2072769) (lf 102262635233338) (lf 2072769) (lf 2072769)) (node (lf 16040927463) (lf 14966784108) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 8560226075896518934540) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 819750793317302296) (lf 1044946171472969802) (lf 1826971)) (node (lf 1663051) (lf 122604673695752) (lf 1663051) (lf 1663051)) (node (lf 70926084153393) (lf 1098992671106433104) (lf 70926084153393) (lf 70926084153393)) (node (lf 3539313) (lf 9002947938064399990804) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13745036271623) (lf 1080971123422527516) (lf 990883183661023270) (lf 13745036271623)) (node (lf 58827026554891) (lf 927827290917290012) (lf 58827026554891) (lf 58827026554891)) (node (lf 1728661) (lf 990896931314827284) (lf 1728661) (lf 1728661)) (node (lf 1153060609606975708) (lf 990866690986606600) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 44533509398541) (lf 131952334995542) (lf 127555697705008) (lf 44533509398541)) (node (lf 169328146415636) (lf 9297978763947629002798) (lf 169328146415636) (lf 169328146415636)) (node (lf 12987084341976450596896) (lf 122606955888682) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3408153) (lf 7231871351402665394188) (lf 3408153) (lf 3408153))) (node (node (lf 10537361555) (lf 7084387473004291375120) (lf 990902981044699210) (lf 10537361555)) (node (lf 1441222253865320480) (lf 981890278326222912) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282196226605860044840) (lf 1004423676336767044) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293511) (lf 8560027921910960783380) (lf 3293511) (lf 3293511))) (node (node (lf 6509830161) (lf 1135009369000722456) (lf 6509830161) (lf 6509830161)) (node (lf 7315480645) (lf 1004418174752014344) (lf 7315480645) (lf 7315480645)) (node (lf 8255332435) (lf 1099000919389798492) (lf 8255332435) (lf 8255332435)) (node (lf 3539325) (lf 801730896981262372) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204363) (lf 107212048089104) (lf 9002812838871671652388) (lf 1204363)) (node (lf 1368103) (lf 138546787385368) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 860285394758287372) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554908754148) (lf 630578721870413832) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 2885902347) (lf 95668451147822) (lf 891803992932794406) (lf 2885902347)) (node (lf 61026184060943) (lf 6715398561528040243240) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794139) (lf 882795693293994020) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 7674728314962298044424) (lf 2023663) (lf 2023663))) (node (node (lf 3422724115) (lf 864770297587499024) (lf 1044949469739221040) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 1080959576134516782) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 12818677808) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 7231925394598193938444) (lf 3211559) (lf 3211559))) (node (node (lf 121506572230797) (lf 1134986279256768528) (lf 8117477227315245695044) (lf 121506572230797)) (node (lf 12027736550504854511682) (lf 8053850198) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1126030764498567338) (lf 108858899685446) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3391835) (lf 7231925398996240449556) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 113262784528408) (lf 7748524313849688014884) (lf 4630814725)) (node (lf 1384489) (lf 6862972507520915324956) (lf 1384489) (lf 1384489)) (node (lf 7583965263) (lf 1044940126306500620) (lf 7583965263) (lf 7583965263)) (node (lf 2056315) (lf 738665108900970504) (lf 2056315) (lf 2056315))) (node (node (lf 10537246859) (lf 878307492936286266) (lf 7674647268860702900266) (lf 10537246859)) (node (lf 35737416622097) (lf 9297996775047603634216) (lf 35737416622097) (lf 35737416622097)) (node (lf 1810525) (lf 90167202013220) (lf 1810525) (lf 1810525)) (node (lf 8657969217) (lf 990866692060708872) (lf 8657969217) (lf 8657969217))) (node (node (lf 1677893637) (lf 8855139796094808195088) (lf 7674728338052042227762) (lf 1677893637)) (node (lf 16845856947) (lf 9298239977124063477814) (lf 16845856947) (lf 16845856947)) (node (lf 15638241477) (lf 1099000916571226162) (lf 15638241477) (lf 15638241477)) (node (lf 3391797) (lf 8117450174931155845132) (lf 3391797) (lf 3391797))) (node (node (lf 778267) (lf 85768349646872) (lf 8117477228414757322822) (lf 778267)) (node (lf 15637995657) (lf 122608834625599) (lf 15637995657) (lf 15637995657)) (node (lf 16040943791) (lf 1098989367538212938) (lf 16040943791) (lf 16040943791)) (node (lf 3342691) (lf 8560172037099036901396) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4765048839) (lf 783715955829489692) (lf 8560280132286187012132) (lf 4765048839)) (node (lf 128104447402121) (lf 7084387479601361141788) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033618214931) (lf 105015709696020) (lf 50033618214931) (lf 50033618214931)) (node (lf 2072701) (lf 8117315064743311228936) (lf 2072701) (lf 2072701))) (node (node (lf 13892722831) (lf 107215269593152) (lf 891810587452260400) (lf 13892722831)) (node (lf 133603213631667) (lf 9298140890235679752232) (lf 133603213631667) (lf 133603213631667)) (node (lf 138553297944732) (lf 1044957720237375526) (lf 138553297944732) (lf 138553297944732)) (node (lf 3227913) (lf 738667307924226060) (lf 3227913) (lf 3227913))) (node (node (lf 10330320810210796666888) (lf 7084333429808762830864) (lf 1098976173398786098) (lf 10330320810210796666888)) (node (lf 1564735) (lf 1135009369001230394) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 891820491177246788) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 990868891083964428) (lf 3473729) (lf 3473729))) (node (node (lf 1564815) (lf 95663954444312) (lf 8560280156475442823248) (lf 1564815)) (node (lf 50033081278475) (lf 122607895642120) (lf 50033081278475) (lf 50033081278475)) (node (lf 111225898279995991730552880) (lf 1044950569250971730) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3408249) (lf 1044916484659019796) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9739988966106397196292) (lf 837761900606865448) (lf 7674647266661679644710) (lf 9739988966106397196292)) (node (lf 12550791339) (lf 9298086840443081441308) (lf 12550791339) (lf 12550791339)) (node (lf 14161584277) (lf 105013293449236) (lf 14161584277) (lf 14161584277)) (node (lf 1007735) (lf 828760197098258440) (lf 1007735) (lf 1007735))) (node (node (lf 82209907429036952849072140) (lf 119859854639194) (lf 909834881834975280) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 837765196256067630) (lf 1499191) (lf 1499191)) (node (lf 843843) (lf 105015306240048) (lf 843843) (lf 843843)) (node (lf 3375389) (lf 747674511205515276) (lf 3375389) (lf 3375389))) (node (node (lf 14698111123) (lf 837748703581650960) (lf 990906279579582544) (lf 14698111123)) (node (lf 17248559289) (lf 1080969471202164800) (lf 17248559289) (lf 17248559289)) (node (lf 15638257833) (lf 107764958199876) (lf 15638257833) (lf 15638257833)) (node (lf 3408207) (lf 7231871355800711905300) (lf 3408207) (lf 3408207))) (node (node (lf 12953329809) (lf 105559559241752) (lf 12953329809) (lf 12953329809)) (node (lf 7315480589) (lf 1044940126038065160) (lf 7315480589) (lf 7315480589)) (node (lf 16846332147) (lf 1099005865245966440) (lf 16846332147) (lf 16846332147)) (node (lf 3441023) (lf 909817289648767012) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 90119) (lf 89619861536784) (lf 90167201628196) (lf 90119)) (node (lf 352291) (lf 1080977167783411736) (lf 352291) (lf 352291)) (node (lf 6241787917) (lf 1098953083654496264) (lf 6241787917) (lf 6241787917)) (node (lf 16846315699) (lf 5460866824533992112136) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731907719) (lf 1080956280485314600) (lf 990893084232089638) (lf 9731907719)) (node (lf 15771984011) (lf 1134992876326535196) (lf 15771984011) (lf 15771984011)) (node (lf 2007237) (lf 1099000914557960212) (lf 2007237) (lf 2007237)) (node (lf 909407) (lf 8560090965708674318344) (lf 909407) (lf 909407))) (node (node (lf 88520417976457) (lf 138549404860512) (lf 1098986069003108400) (lf 88520417976457)) (node (lf 101717107957927) (lf 864786794020339758) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892581) (lf 107758515421232) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 765688909715030028) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 8855301925681393827856) (lf 1044956072177893468) (lf 1286173)) (node (lf 680003) (lf 1135012667536113728) (lf 680003) (lf 680003)) (node (lf 1080992019110461608) (lf 1099000917779185732) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162451) (lf 765693307761541140) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7158066364012550996100) (lf 107212048367632) (lf 990893084097871908) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 6715371533333206204444) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858300559) (lf 1004410478438940684) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880247) (lf 666607514862911496) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476770955) (lf 878304194132918326) (lf 936839989206581286) (lf 11476770955)) (node (lf 131403384971431) (lf 8855220874082240544808) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439179) (lf 909832139095752740) (lf 121510733439179) (lf 121510733439179)) (node (lf 1827007) (lf 9002902895471056437256) (lf 1827007) (lf 1827007))) (node (node (lf 12013707411) (lf 79172890460176) (lf 120953527566384) (lf 12013707411)) (node (lf 12886417590) (lf 8855301946572114755638) (lf 12886417590) (lf 12886417590)) (node (lf 7315726437) (lf 882810542271004722) (lf 7315726437) (lf 7315726437)) (node (lf 3195179) (lf 882806691430170636) (lf 3195179) (lf 3195179))) (node (node (lf 10537312397) (lf 79172891050000) (lf 8560226106682844512324) (lf 10537312397)) (node (lf 13893165191) (lf 119854821277786) (lf 13893165191) (lf 13893165191)) (node (lf 7584211051) (lf 936859785985917002) (lf 7584211051) (lf 7584211051)) (node (lf 3318163) (lf 882806691967041556) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 13087014936) (lf 8117477209723059650596) (lf 11074117765)) (node (lf 57727649128487) (lf 8855220867485170778140) (lf 57727649128487) (lf 57727649128487)) (node (lf 7584096337) (lf 122604942622732) (lf 7584096337) (lf 7584096337)) (node (lf 8255266907) (lf 7674584199774221926408) (lf 8255266907) (lf 8255266907))) (node (node (lf 702640716170477700) (lf 927848738507571264) (lf 1044936280029069354) (lf 702640716170477700)) (node (lf 62125695639569) (lf 864783495485456424) (lf 62125695639569) (lf 62125695639569)) (node (lf 6241869853) (lf 1004396186532397094) (lf 6241869853) (lf 6241869853)) (node (lf 3162371) (lf 6051198665889813790732) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 6862945479326081286160) (lf 9002893911361545863218) (lf 1237015)) (node (lf 1581243) (lf 864793391090106426) (lf 1581243) (lf 1581243)) (node (lf 1099005867796758692) (lf 122608835559494) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3506487) (lf 891789699281633292) (lf 3506487) (lf 3506487))) (node (node (lf 1319063) (lf 837761893560287256) (lf 1044943972449714246) (lf 1319063)) (node (lf 1613961) (lf 666607518017028104) (lf 1613961) (lf 1613961)) (node (lf 1974385) (lf 990906273606893648) (lf 1974385) (lf 1974385)) (node (lf 3244397) (lf 7674755343157132083220) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208351879) (lf 927848736091652124) (lf 1098968476817391652) (lf 11208351879)) (node (lf 828755251310133384) (lf 7600923335263932383260) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16309248211) (lf 1004411578487455764) (lf 16309248211) (lf 16309248211)) (node (lf 14020102025499227553884) (lf 765686710691774472) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 13892968591) (lf 113262784675918) (lf 1098976173398310960) (lf 13892968591)) (node (lf 1089971177395601554) (lf 9298239969427482083368) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778319) (lf 105015709876266) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 7674584201973245181964) (lf 3244301) (lf 3244301))) (node (node (lf 1261025489527668744) (lf 9297942718657935556624) (lf 1044942878038360132) (lf 1261025489527668744)) (node (lf 1581247) (lf 927847084408291392) (lf 1581247) (lf 1581247)) (node (lf 9076870068535266164902) (lf 1004413780731969604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195205) (lf 738671705970737172) (lf 3195205) (lf 3195205))) (node (node (lf 2214830097) (lf 100062001020952) (lf 1098992666073202768) (lf 2214830097)) (node (lf 1053962173196812426) (lf 891787499385962504) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663541456) (lf 1044956072647655516) (lf 140753663541456) (lf 140753663541456)) (node (lf 3187075) (lf 828753601907441700) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 837759150552727568) (lf 7305712384087305895972) (lf 1204357)) (node (lf 1400995) (lf 131948912230424) (lf 1400995) (lf 1400995)) (node (lf 7315431437) (lf 1004384090159480844) (lf 7315431437) (lf 7315431437)) (node (lf 8121131123) (lf 6567671468958578475016) (lf 8121131123) (lf 8121131123))) (node (node (lf 11342585993) (lf 837765199141748782) (lf 7674728331454972461094) (lf 11342585993)) (node (lf 11476967565) (lf 9298140883638609985564) (lf 11476967565) (lf 11476967565)) (node (lf 14832672917) (lf 105014366699556) (lf 14832672917) (lf 14832672917)) (node (lf 2105583) (lf 909828288926007304) (lf 2105583) (lf 2105583))) (node (node (lf 7674566190327676371080) (lf 1135039058432458864) (lf 108858899480624) (lf 7674566190327676371080)) (node (lf 135802102669479) (lf 95663954772014) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876131) (lf 122609505796144) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 909804095509233676) (lf 3522847) (lf 3522847))) (node (node (lf 85837127537679366701088780) (lf 927820694518611984) (lf 1099005864776204392) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 113257751511118) (lf 1728707) (lf 1728707)) (node (lf 8255266891) (lf 1004417079401119814) (lf 8255266891) (lf 8255266891)) (node (lf 3293523) (lf 882786895388868628) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2483101701) (lf 95668450738200) (lf 7305793448880598712356) (lf 2483101701)) (node (lf 100617059360903) (lf 756690505076899868) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125297862) (lf 936853735249412108) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926621122665) (lf 7305577260705321746440) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11476885643) (lf 107214598225974) (lf 1044926380263669798) (lf 11476885643)) (node (lf 1071961176664260774) (lf 819747497601056808) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410684874907) (lf 1004417077119418404) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067569) (lf 909801898767892488) (lf 8658067569) (lf 8658067569))) (node (node (lf 12013756563) (lf 6715317483540607893520) (lf 134148204101680) (lf 12013756563)) (node (lf 1531963) (lf 100062001283126) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 936846585403932722) (lf 7852630117) (lf 7852630117)) (node (lf 3506479) (lf 990893082487259148) (lf 3506479) (lf 3506479))) (node (node (lf 8117288054694580748428) (lf 1134986279257047056) (lf 8560280149878373056580) (lf 8117288054694580748428)) (node (lf 15637995717) (lf 131949449314400) (lf 15637995717) (lf 15637995717)) (node (lf 7449960495) (lf 1004423676739420234) (lf 7449960495) (lf 7449960495)) (node (lf 3473761) (lf 1044936278552674324) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221798021) (lf 138546786885656) (lf 7748569349845961801764) (lf 13221798021)) (node (lf 57727112224777) (lf 7600878299267658596380) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396716473473078771728) (lf 1004392886789505044) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16980599003) (lf 738665112927502344) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301739535) (lf 105559559241763) (lf 882798992701292586) (lf 5301739535)) (node (lf 11216124826914795094032) (lf 927833890268758056) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 68725987057693) (lf 122607895887910) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227907) (lf 7231790286609372577804) (lf 3227907) (lf 3227907))) (node (node (lf 5838675991) (lf 8043537100045640073232) (lf 8560226096787239862322) (lf 5838675991)) (node (lf 2072763) (lf 8855419042361449857082) (lf 2072763) (lf 2072763)) (node (lf 7047274567) (lf 122610311954524) (lf 7047274567) (lf 7047274567)) (node (lf 3440955) (lf 909804097791148044) (lf 3440955) (lf 3440955))) (node (node (lf 1269911) (lf 1080956277062172696) (lf 9002947967751213940810) (lf 1269911)) (node (lf 15638077577) (lf 1004393985495842824) (lf 15638077577) (lf 15638077577)) (node (lf 62129722695761) (lf 1044957723055947856) (lf 62129722695761) (lf 62129722695761)) (node (lf 3457393) (lf 8117504222524730900500) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13356032135) (lf 85768349966364) (lf 882796790993518630) (lf 13356032135)) (node (lf 1044936279962452104) (lf 8855301932278463594524) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1810643) (lf 1004417076045676564) (lf 1810643) (lf 1810643)) (node (lf 17249050869) (lf 891787497708060680) (lf 17249050869) (lf 17249050869))) (node (node (lf 26939175854089) (lf 119859854393430) (lf 114361557975088) (lf 26939175854089)) (node (lf 7852154917) (lf 819750796135940142) (lf 7852154917) (lf 7852154917)) (node (lf 12986944728738600452128) (lf 1004423674591936554) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522833) (lf 9002749775282748817420) (lf 3522833) (lf 3522833))) (node (node (lf 6107127819) (lf 8855256889685120040976) (lf 108864000065606) (lf 6107127819)) (node (lf 1581121) (lf 1080969471202082880) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 945863680263340100) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162439) (lf 7453223277486374420500) (lf 3162439) (lf 3162439))) (node (node (lf 4362346521) (lf 102261024309272) (lf 4362346521) (lf 4362346521)) (node (lf 7315529803) (lf 936823495659749384) (lf 7315529803) (lf 7315529803)) (node (lf 7852679251) (lf 120953527591004) (lf 7852679251) (lf 7852679251)) (node (lf 3416479) (lf 8560036937906308562980) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 927831143100301328) (lf 8117369123332002562084) (lf 1204359)) (node (lf 11342749829) (lf 1135026961187029016) (lf 11342749829) (lf 11342749829)) (node (lf 12249124504285802430476) (lf 860280996711710732) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 13724936103172250681444) (lf 7674476113383164837896) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1812045835) (lf 107214061355054) (lf 9002893904764476096550) (lf 1812045835)) (node (lf 1433647) (lf 1080949680529866780) (lf 1433647) (lf 1433647)) (node (lf 65426781003847) (lf 105015709827108) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056431) (lf 101164197445640) (lf 2056431) (lf 2056431))) (node (node (lf 936836693155217544) (lf 783705503086870544) (lf 111057922768944) (lf 936836693155217544)) (node (lf 7010591510958326464662) (lf 1080959575597514798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892515) (lf 122610311200816) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 76973062094860) (lf 3309861) (lf 3309861))) (node (node (lf 10478164982626875768844) (lf 79171280355344) (lf 8560181070686570725444) (lf 10478164982626875768844)) (node (lf 1613957) (lf 119853210615894) (lf 1613957) (lf 1613957)) (node (lf 16846250187) (lf 1004423676470984774) (lf 16846250187) (lf 16846250187)) (node (lf 3490135) (lf 81371108605972) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 107214866432024) (lf 8560172045895129923620) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 756690507358601244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092016033906830) (lf 990896930777956364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1693419988264583272) (lf 666607518889443336) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1946296333) (lf 100066497855542) (lf 1044928579018031146) (lf 1946296333)) (node (lf 35737416622121) (lf 837761896110571560) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224371956933029675162) (lf 1004423674189283364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034785) (lf 9002947931467330224136) (lf 8658034785) (lf 8658034785))) (node (node (lf 1220629) (lf 702640712478588944) (lf 1044936280565940274) (lf 1220629)) (node (lf 11585104751532957843482) (lf 1080963973644025910) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852564517) (lf 105015306715186) (lf 7852564517) (lf 7852564517)) (node (lf 3309873) (lf 7305793435686459179020) (lf 3309873) (lf 3309873))) (node (node (lf 778273) (lf 927827290380009496) (lf 9003056050843736145988) (lf 778273)) (node (lf 14027382921) (lf 122606552866852) (lf 14027382921) (lf 14027382921)) (node (lf 16175194319) (lf 111057922941002) (lf 16175194319) (lf 16175194319)) (node (lf 3162467) (lf 7453367392674450538516) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1543577607) (lf 756694358065217564) (lf 9002947946860493013028) (lf 1543577607)) (node (lf 128104447402149) (lf 8855256896282189807644) (lf 128104447402149) (lf 128104447402149)) (node (lf 16174948497) (lf 122605479002132) (lf 16174948497) (lf 16174948497)) (node (lf 16846250171) (lf 7231871349203642138632) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956875) (lf 1080969474624847936) (lf 1044928579286925354) (lf 9731956875)) (node (lf 3691405331) (lf 981877084186689576) (lf 3691405331) (lf 3691405331)) (node (lf 14832853149) (lf 1004417077253636134) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 8559955859918876213260) (lf 3350935) (lf 3350935))) (node (node (lf 100065692762246) (lf 9297915697060171284496) (lf 9003001997752602951730) (lf 100065692762246)) (node (lf 16980123805) (lf 1135009369001033786) (lf 16980123805) (lf 16980123805)) (node (lf 16577798375) (lf 134153237889140) (lf 16577798375) (lf 16577798375)) (node (lf 3375425) (lf 936825695555420172) (lf 3375425) (lf 3375425))) (node (node (lf 1237135) (lf 837765192095219736) (lf 9003056054142271029322) (lf 1237135)) (node (lf 6107553867) (lf 860285394489851912) (lf 6107553867) (lf 6107553867)) (node (lf 62129454063665) (lf 1098992666073096272) (lf 62129454063665) (lf 62129454063665)) (node (lf 3277173) (lf 8560280123490093989908) (lf 3277173) (lf 3277173)))) (node (node (node (lf 22541666164743) (lf 107212853674012) (lf 1044926379994775590) (lf 22541666164743)) (node (lf 10994736881380318601250) (lf 927827291588378652) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14832787653) (lf 990873288258060308) (lf 14832787653) (lf 14832787653)) (node (lf 1056891) (lf 1044909887320358920) (lf 1056891) (lf 1056891))) (node (node (lf 26940249612297) (lf 131954482479190) (lf 12348915760) (lf 26940249612297)) (node (lf 169332575715364) (lf 7084387489496965791790) (lf 169332575715364) (lf 169332575715364)) (node (lf 843877) (lf 1098983323848310826) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 7305658327697637818380) (lf 3424537) (lf 3424537))) (node (node (lf 10537361547) (lf 837748701299949584) (lf 1044946176573243466) (lf 10537361547)) (node (lf 11806492703664705503264) (lf 8855419045659984740416) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 13282196226605860028456) (lf 1044942878508122180) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3342663) (lf 738671709997269012) (lf 3342663) (lf 3342663))) (node (node (lf 6510092321) (lf 927847081589604376) (lf 6510092321) (lf 6510092321)) (node (lf 5033730061) (lf 990896930509520904) (lf 5033730061) (lf 5033730061)) (node (lf 8255332403) (lf 127556167499880) (lf 8255332403) (lf 8255332403)) (node (lf 3359103) (lf 101166076002340) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335435) (lf 89619862126608) (lf 882806693040783396) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 131949449314328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100949364644900102929465358) (lf 105015709630476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023543) (lf 9002641686692668473352) (lf 2023543) (lf 2023543))) (node (node (lf 5033385995) (lf 107214061436974) (lf 7674755353052736733222) (lf 5033385995)) (node (lf 91277957943850287122169870) (lf 6862972514117985091624) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133398278219) (lf 1004410480049553444) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023647) (lf 8117450172732132589576) (lf 2023647) (lf 2023647))) (node (node (lf 5570207763) (lf 927820693310210064) (lf 114356457701424) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 9298239972726016966702) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 14966161456) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 7674647252368028483596) (lf 3227943) (lf 3227943))) (node (node (lf 14832345243) (lf 981863890047156240) (lf 8560199085085080240196) (lf 14832345243)) (node (lf 12027664488512300269574) (lf 138546787385430) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584194661) (lf 122608834936902) (lf 7584194661) (lf 7584194661)) (node (lf 3473755) (lf 7305712375291212873748) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9463472261) (lf 10939449368) (lf 8117459195324550135844) (lf 9463472261)) (node (lf 26940786663461) (lf 7084333436405832597532) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465169) (lf 1044912086343999500) (lf 5436465169) (lf 5436465169)) (node (lf 8389615731) (lf 6567779555349635563528) (lf 8389615731) (lf 8389615731))) (node (node (lf 86321394720901) (lf 107214866661434) (lf 882806693443436586) (lf 86321394720901)) (node (lf 62126769446959) (lf 7600923341861002149928) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510321755) (lf 122606553235492) (lf 6510321755) (lf 6510321755)) (node (lf 8657838145) (lf 9003001974662858768392) (lf 8657838145) (lf 8657838145))) (node (node (lf 10182728842672787832836) (lf 702640714760290320) (lf 7748515314347014651954) (lf 10182728842672787832836)) (node (lf 12550758555) (lf 1135007169977974838) (lf 12550758555) (lf 12550758555)) (node (lf 15638241445) (lf 107764958822468) (lf 15638241445) (lf 15638241445)) (node (lf 3424565) (lf 8560172032700990390284) (lf 3424565) (lf 3424565))) (node (node (lf 188431) (lf 1080949679992307736) (lf 8560226107782356140102) (lf 188431)) (node (lf 1712325) (lf 12818677855) (lf 1712325) (lf 1712325)) (node (lf 16040911055) (lf 945870283775557712) (lf 16040911055) (lf 16040911055)) (node (lf 3178857) (lf 882786898073387028) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9597689991) (lf 878297595318222876) (lf 990882085223497764) (lf 9597689991)) (node (lf 101716168319113) (lf 837755299040804892) (lf 101716168319113) (lf 101716168319113)) (node (lf 12470512453668972421186) (lf 122607895740436) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727329366109) (lf 8560036922513145774088) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745222795) (lf 1135012670153392192) (lf 936846584397054000) (lf 11745222795)) (node (lf 133602945163411) (lf 1080956277062631464) (lf 133602945163411) (lf 133602945163411)) (node (lf 1826911) (lf 122606687453222) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 6567779557548658819084) (lf 3293449) (lf 3293449))) (node (node (lf 10330320810210796666888) (lf 783705505771405328) (lf 891820490707484740) (lf 10330320810210796666888)) (node (lf 532543) (lf 927847082126590016) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 891820484734795844) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 1044912086612508684) (lf 3506497) (lf 3506497))) (node (node (lf 1826959) (lf 1080959575597105176) (lf 990906274479308880) (lf 1826959)) (node (lf 129207314800843) (lf 882810539452432392) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192074449) (lf 115455969452114) (lf 132507192074449) (lf 132507192074449)) (node (lf 3424633) (lf 9003056024455457079316) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740061023700435124228) (lf 878304193193394216) (lf 801732000385220646) (lf 9740061023700435124228)) (node (lf 11745452171) (lf 981870486714236956) (lf 11745452171) (lf 11745452171)) (node (lf 16443400341) (lf 81371108990996) (lf 16443400341) (lf 16443400341)) (node (lf 1007727) (lf 7231925392399170682888) (lf 1007727) (lf 1007727))) (node (node (lf 82209907429036952849072136) (lf 131952334995552) (lf 936856480001851440) (lf 82209907429036952849072136)) (node (lf 11437260579116744491030) (lf 9297996778346138517550) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 843811) (lf 122607492284464) (lf 843811) (lf 843811)) (node (lf 3391773) (lf 765688905688498188) (lf 3391773) (lf 3391773))) (node (node (lf 12550627467) (lf 9297996761853464100880) (lf 1044949475108126800) (lf 12550627467)) (node (lf 1153027620231119008) (lf 105561170116672) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175145189) (lf 107759388057668) (lf 16175145189) (lf 16175145189)) (node (lf 3457359) (lf 7674593213570546450452) (lf 3457359) (lf 3457359))) (node (node (lf 105563922071696) (lf 1080969471201902616) (lf 105563922071696) (lf 105563922071696)) (node (lf 6241787973) (lf 1044909887320743944) (lf 6241787973) (lf 6241787973)) (node (lf 16443662547) (lf 1099005860212703327) (lf 16443662547) (lf 16443662547)) (node (lf 3506559) (lf 936838887815643172) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878287698908119056) (lf 1098968476816900132) (lf 77978150488493595035746308)) (node (lf 417827) (lf 113257751363608) (lf 417827) (lf 417827)) (node (lf 7315529741) (lf 1099000913752653832) (lf 7315529741) (lf 7315529741)) (node (lf 16309182643) (lf 6051162634893771505672) (lf 16309182643) (lf 16309182643))) (node (node (lf 11342520455) (lf 92369916461096) (lf 1044936279760633894) (lf 11342520455)) (node (lf 129204361715851) (lf 981870487116922908) (lf 129204361715851) (lf 129204361715851)) (node (lf 1613973) (lf 1004393987374891044) (lf 1613973) (lf 1613973)) (node (lf 115457138689183988937637950) (lf 801715507710803976) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 114908697043081) (lf 138551552344160) (lf 936857579513495600) (lf 114908697043081)) (node (lf 101717107957911) (lf 9298023799943902789678) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925349) (lf 122608700391472) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 801717702841729036) (lf 3359007) (lf 3359007))) (node (node (lf 18143888187405) (lf 864770301345923088) (lf 120958627971164) (lf 18143888187405)) (node (lf 1614019) (lf 113256140816462) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 1004413780866187334) (lf 1925227) (lf 1925227)) (node (lf 3195219) (lf 9002776801278559600660) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1089541) (lf 1134996725959720976) (lf 1044936279626416164) (lf 1089541)) (node (lf 127005338443943) (lf 6862945485923151052828) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405666967695) (lf 891789698409218060) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577781943) (lf 6567707497755597504520) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624254603) (lf 927841589735833654) (lf 9002947947960004640806) (lf 13624254603)) (node (lf 131403384971407) (lf 783718702192640040) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003542139083) (lf 1004413778584485924) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445859000902036996286) (lf 7674755336560062316552) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161191059) (lf 1134986279256260624) (lf 1098999263142838320) (lf 14161191059)) (node (lf 12416630952) (lf 864791192066850870) (lf 12416630952) (lf 12416630952)) (node (lf 7852597349) (lf 1004410480989077554) (lf 7852597349) (lf 7852597349)) (node (lf 3309867) (lf 891813890684928012) (lf 3309867) (lf 3309867))) (node (node (lf 121506572181645) (lf 1134986279256850448) (lf 936856481880997956) (lf 121506572181645)) (node (lf 1035941177349128326) (lf 1135026961187078234) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211047) (lf 1004417079669555274) (lf 7584211047) (lf 7584211047)) (node (lf 3375457) (lf 891813891221798932) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221601413) (lf 131952334995480) (lf 8560199067492894195748) (lf 13221601413)) (node (lf 57727112241161) (lf 783712105122873372) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510223377) (lf 1098983321835044876) (lf 6510223377) (lf 6510223377)) (node (lf 8255135803) (lf 7748371176069194350600) (lf 8255135803) (lf 8255135803))) (node (node (lf 1171471) (lf 105564055715904) (lf 101166479147050) (lf 1171471)) (node (lf 62126769446929) (lf 9298023796645367906344) (lf 62126769446929) (lf 62126769446929)) (node (lf 68725718605853) (lf 122606686961702) (lf 68725718605853) (lf 68725718605853)) (node (lf 3187075) (lf 6124985642184786214924) (lf 3187075) (lf 3187075))) (node (node (lf 1677910035) (lf 7084306408210998558736) (lf 8117459203021131530290) (lf 1677910035)) (node (lf 12953542813) (lf 9298023806540972556346) (lf 12953542813) (lf 12953542813)) (node (lf 1892455) (lf 111063493705802) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 7674755338759085572108) (lf 3522871) (lf 3522871))) (node (node (lf 1319055) (lf 864783491727163416) (lf 8117504252211544850506) (lf 1319055)) (node (lf 15637979273) (lf 1004384089891045384) (lf 15637979273) (lf 15637979273)) (node (lf 62129856946281) (lf 1004423677142073424) (lf 62129856946281) (lf 62129856946281)) (node (lf 3285391) (lf 8117477200926966628372) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 107212853395484) (lf 765703199339659302) (lf 13355835527)) (node (lf 1044936279962468516) (lf 864776896133988380) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14698569875) (lf 1004413777510744084) (lf 14698569875) (lf 14698569875)) (node (lf 14020102025498824900700) (lf 801715503818473480) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 7600842263877932630150) (lf 1080977171206242382) (lf 107764488110128) (lf 7600842263877932630150)) (node (lf 1089973376418857106) (lf 1134999473396580392) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1827035) (lf 882810541734133802) (lf 1827035) (lf 1827035)) (node (lf 3375377) (lf 7748371178268217606156) (lf 3375377) (lf 3375377))) (node (node (lf 1269787) (lf 7084369458605781860368) (lf 107764488437828) (lf 1269787)) (node (lf 1564859) (lf 9298086860234290741312) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 936856487451033668) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 828752501322055700) (lf 3260741) (lf 3260741))) (node (node (lf 4362346525) (lf 1080963973643681816) (lf 1044956067077619804) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 1004411577682149384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153054011731804368) (lf 1044956066809110620) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3219847) (lf 7231871364596804927524) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 878304191582781456) (lf 7453286336677250744356) (lf 1335429)) (node (lf 1466531) (lf 119853210615832) (lf 1466531) (lf 1466531)) (node (lf 7315628045) (lf 860277698176778252) (lf 7315628045) (lf 7315628045)) (node (lf 8389566579) (lf 828739306377019400) (lf 8389566579) (lf 8389566579))) (node (node (lf 756683911430455428) (lf 864786796906020910) (lf 8117450189224807006246) (lf 756683911430455428)) (node (lf 1400973) (lf 1080949679992864796) (lf 1400973) (lf 1400973)) (node (lf 16443482261) (lf 122606552743972) (lf 16443482261) (lf 16443482261)) (node (lf 2105567) (lf 936849886690279432) (lf 2105567) (lf 2105567))) (node (node (lf 936828446616682632) (lf 138551552344184) (lf 1098987168514752560) (lf 936828446616682632)) (node (lf 135802102669463) (lf 1080959575597432878) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925351) (lf 115455096930352) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 936825693676109836) (lf 3178789) (lf 3178789))) (node (node (lf 10478164982626875818004) (lf 8855364976076177129488) (lf 134152767570028) (lf 10478164982626875818004)) (node (lf 1613893) (lf 1135020364117311566) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 945864779774967878) (lf 7181262891) (lf 7181262891)) (node (lf 3342675) (lf 909808493555744788) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4630585349) (lf 107214061027352) (lf 7453367401470543560740) (lf 4630585349)) (node (lf 127005875364007) (lf 8043537106642709839900) (lf 127005875364007) (lf 127005875364007)) (node (lf 8191291231262545068174) (lf 936825694683004940) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13872528070710259515496) (lf 7674512142180183867400) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13624369291) (lf 100066497658934) (lf 101166478655530) (lf 13624369291)) (node (lf 1071961176664260750) (lf 8855256902879259574312) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407790235) (lf 945860936114782244) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067553) (lf 8117504215927661133832) (lf 8658067553) (lf 8658067553))) (node (node (lf 14161240211) (lf 6862891436130552741904) (lf 882806693980307506) (lf 14161240211)) (node (lf 67623924883483) (lf 1080963973643943990) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315693637) (lf 990896933328093234) (lf 7315693637) (lf 7315693637)) (node (lf 3178801) (lf 1044936278015803404) (lf 3178801) (lf 3178801))) (node (node (lf 270363) (lf 756690501989793816) (lf 990899677409542212) (lf 270363)) (node (lf 13356277897) (lf 1135039055815114848) (lf 13356277897) (lf 13356277897)) (node (lf 7449731119) (lf 1044946177043005514) (lf 7449731119) (lf 7449731119)) (node (lf 3490145) (lf 101165002752020) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7231862348606289805445) (lf 138546787147800) (lf 8117504231320823922724) (lf 7231862348606289805445)) (node (lf 57727649128457) (lf 819740899860201500) (lf 57727649128457) (lf 57727649128457)) (node (lf 16174948559) (lf 1004393986301149204) (lf 16174948559) (lf 16174948559)) (node (lf 16846315739) (lf 9002749773083725561864) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301723147) (lf 105564055797824) (lf 936842188229836842) (lf 5301723147)) (node (lf 11216124835161333628944) (lf 92365419888680) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8389369885) (lf 1004410480183771174) (lf 8389369885) (lf 8389369885)) (node (lf 3285391) (lf 7305577262904345001996) (lf 3285391) (lf 3285391))) (node (node (lf 5838921751) (lf 756683908678221840) (lf 9002947954557074407474) (lf 5838921751)) (node (lf 16980074653) (lf 981886981401952314) (lf 16980074653) (lf 16980074653)) (node (lf 7047274535) (lf 127556168122472) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 9002920912068589207564) (lf 3506491) (lf 3506491))) (node (node (lf 1269903) (lf 92367030124568) (lf 8560280153176907939914) (lf 1269903)) (node (lf 1908873) (lf 860280996443275272) (lf 1908873) (lf 1908873)) (node (lf 62129722695729) (lf 114356457824336) (lf 62129722695729) (lf 62129722695729)) (node (lf 3482023) (lf 8560226080294565445652) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 107212853477404) (lf 891803990382477350) (lf 7305658333200028598407)) (node (lf 1400875) (lf 864776898415689756) (lf 1400875) (lf 1400875)) (node (lf 1728709) (lf 945837291984273428) (lf 1728709) (lf 1728709)) (node (lf 17249050845) (lf 909801896485978120) (lf 17249050845) (lf 17249050845))) (node (node (lf 26939175837705) (lf 10939531350) (lf 115461069619248) (lf 26939175837705)) (node (lf 7852154901) (lf 8855256906177794457646) (lf 7852154901) (lf 7852154901)) (node (lf 12987084341976450695200) (lf 1044940128319766570) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326229) (lf 747674507178983436) (lf 3326229) (lf 3326229))) (node (node (lf 6107389979) (lf 819734305072136208) (lf 1098987173078532166) (lf 6107389979)) (node (lf 1441187619047604256) (lf 105561170034752) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13282160193960349040680) (lf 1004418178778546244) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211591) (lf 7674584206371291693076) (lf 3211591) (lf 3211591))) (node (node (lf 6509830169) (lf 1080966172666970136) (lf 6509830169) (lf 6509830169)) (node (lf 5436432397) (lf 945860934235734024) (lf 5436432397) (lf 5436432397)) (node (lf 7852679219) (lf 122610311331932) (lf 7852679219) (lf 7852679219)) (node (lf 3441021) (lf 9002758795676143108132) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335431) (lf 927848735286345744) (lf 8560090981101837107236) (lf 1335431)) (node (lf 15369314469) (lf 131948912312344) (lf 15369314469) (lf 15369314469)) (node (lf 1695823) (lf 105012756086796) (lf 1695823) (lf 1695823)) (node (lf 16980549875) (lf 8117197971152999383048) (lf 16980549875) (lf 16980549875))) (node (node (lf 2885787659) (lf 981880382318559267) (lf 7674737338654227218470) (lf 2885787659)) (node (lf 26941189349415) (lf 9298239962830412316700) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104422856248672278) (lf 122607895871524) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056415) (lf 1098979473275912200) (lf 2056415) (lf 2056415))) (node (node (lf 1204243) (lf 819734300642705424) (lf 945870276460675120) (lf 1204243)) (node (lf 9076653869361651925158) (lf 95665565466670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990891) (lf 127556167467056) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 1098955282677366796) (lf 3326245) (lf 3326245))) (node (node (lf 10537361557) (lf 1080943082923016208) (lf 891820485607211076) (lf 10537361557)) (node (lf 1630279) (lf 1135026961187029078) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 1044943978019749958) (lf 16846250155) (lf 16846250155)) (node (lf 3539287) (lf 1098959680723877908) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2483200005) (lf 105564055535640) (lf 882795694166409252) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 9297915703657241051164) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1712209) (lf 990868890211549196) (lf 1712209) (lf 1712209)) (node (lf 1693423836756623464) (lf 9002677715489687502856) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 9887580933094851559428) (lf 107214598504502) (lf 93465736511530) (lf 9887580933094851559428)) (node (lf 26941189333009) (lf 8855274917277769089064) (lf 26941189333009) (lf 26941189333009)) (node (lf 9224371956933029609626) (lf 1044940127917113380) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034753) (lf 9002956938666584981512) (lf 8658034753) (lf 8658034753))) (node (node (lf 1677893651) (lf 8043483056850111528976) (lf 101167016017970) (lf 1677893651)) (node (lf 12550824107) (lf 1135007169977778230) (lf 12550824107) (lf 12550824107)) (node (lf 6778560549) (lf 122607492759602) (lf 6778560549) (lf 6778560549)) (node (lf 3326257) (lf 7453367388276404027404) (lf 3326257) (lf 3326257))) (node (node (lf 221207) (lf 85767678558232) (lf 1098986069003436100) (lf 221207)) (node (lf 1908935) (lf 122606687084582) (lf 1908935) (lf 1908935)) (node (lf 16175194287) (lf 122609103372362) (lf 16175194287) (lf 16175194287)) (node (lf 3195235) (lf 7674728321559367811092) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2617319431) (lf 756690503801831452) (lf 8560235096289913225252) (lf 2617319431)) (node (lf 101716168335497) (lf 819740902141902876) (lf 101716168335497) (lf 101716168335497)) (node (lf 131955422773392) (lf 860285395295158292) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846119099) (lf 7453232278088559411208) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956871) (lf 1080971125838446656) (lf 101167015542832) (lf 9731956871)) (node (lf 63225878437907) (lf 8855419032465845207080) (lf 63225878437907) (lf 63225878437907)) (node (lf 139103053766813) (lf 1004418176765280294) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178761) (lf 666609717912698892) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 6715398548333900709904) (lf 1044932977333436466) (lf 13745439023113)) (node (lf 2072733) (lf 1080966173204283450) (lf 2072733) (lf 2072733)) (node (lf 15638257863) (lf 134152767570015) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 9002947933666353479692) (lf 3408193) (lf 3408193))) (node (node (lf 1564823) (lf 864786790262095896) (lf 1098989367538319434) (lf 1564823)) (node (lf 5302214667) (lf 1004400582565707784) (lf 5302214667) (lf 5302214667)) (node (lf 111225898279995991999184976) (lf 1099000918584492112) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3252619) (lf 990873289130475540) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13745036271621) (lf 1135014318951071772) (lf 91266713255974) (lf 13745036271621)) (node (lf 10994736874783047434250) (lf 8855364982673246896156) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16443482323) (lf 1004423673115541524) (lf 16443482323) (lf 16443482323)) (node (lf 1056887) (lf 74774038839304) (lf 1056887) (lf 1056887))) (node (node (lf 44533509398537) (lf 13087211606) (lf 134152767569968) (lf 44533509398537)) (node (lf 169332575715348) (lf 837765194645454894) (lf 169332575715348) (lf 169332575715348)) (node (lf 942181) (lf 1098971775352168490) (lf 942181) (lf 942181)) (node (lf 3490073) (lf 7674593209172499939340) (lf 3490073) (lf 3490073))) (node (node (lf 14698127515) (lf 837748701971038224) (lf 111063023321162) (lf 14698127515)) (node (lf 11806492703664705503264) (lf 981890279936835648) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16175145191) (lf 1044942872669577284) (lf 16175145191) (lf 16175145191)) (node (lf 3391821) (lf 9002749779680795328532) (lf 3391821) (lf 3391821))) (node (node (lf 10805813393) (lf 105558888153112) (lf 10805813393) (lf 10805813393)) (node (lf 7315628107) (lf 990866691188293640) (lf 7315628107) (lf 7315628107)) (node (lf 7718199347) (lf 127550597431391) (lf 7718199347) (lf 7718199347)) (node (lf 3383707) (lf 882795691481890852) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597579) (lf 107212048171024) (lf 891813892295540772) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1135039055815114776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929432590) (lf 122607895674892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147479) (lf 6051198663690790535176) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033517067) (lf 95668451344430) (lf 909818391442309158) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 7084333443002902364200) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51133398278171) (lf 891817740586237988) (lf 51133398278171) (lf 51133398278171)) (node (lf 2023615) (lf 8560172030501967134728) (lf 2023615) (lf 2023615))) (node (node (lf 5570453523) (lf 79170608758800) (lf 1098992666072973360) (lf 5570453523)) (node (lf 106115288719529) (lf 1135002771931463726) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990819) (lf 134148203995184) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 8560090967907697573900) (lf 3309863) (lf 3309863))) (node (node (lf 10805813389) (lf 8855419019271705673744) (lf 909834884116725828) (lf 10805813389)) (node (lf 12027736546106338197510) (lf 131949449314390) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389533805) (lf 1098987173548294214) (lf 8389533805) (lf 8389533805)) (node (lf 3490139) (lf 7674647256766074994708) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 13086933016) (lf 891802893421166628) (lf 10000343173)) (node (lf 22542605918217) (lf 783712102841171996) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192783) (lf 1044957718492545036) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389615707) (lf 828752500516749320) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731940485) (lf 102265520914490) (lf 909828291207708714) (lf 9731940485)) (node (lf 62125695688721) (lf 864783493203755048) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725987057755) (lf 1098983323445657636) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050865) (lf 1044909887589253128) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537312403) (lf 9297861653864642740240) (lf 8117450195821876772914) (lf 10537312403)) (node (lf 16845856939) (lf 864793388808405050) (lf 16845856939) (lf 16845856939)) (node (lf 16443547845) (lf 107764488331332) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 882782500026875916) (lf 3359031) (lf 3359031))) (node (node (lf 778263) (lf 85769960259608) (lf 936857581392625734) (lf 778263)) (node (lf 15638077637) (lf 134153237332063) (lf 15638077637) (lf 15638077637)) (node (lf 16040911023) (lf 945870277333106768) (lf 16040911023) (lf 16040911023)) (node (lf 3211625) (lf 9002893894868871446548) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10134560903) (lf 878301993364799516) (lf 9003001990056021557284) (lf 10134560903)) (node (lf 128105521160357) (lf 8855274910680699322396) (lf 128105521160357) (lf 128105521160357)) (node (lf 12470404365078690807826) (lf 882810540257738772) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 114852675792889672658419804) (lf 747672312182259720) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13892706443) (lf 1135014321366990912) (lf 990889780730806320) (lf 13892706443)) (node (lf 133603213598867) (lf 92367030583336) (lf 133603213598867) (lf 133603213598867)) (node (lf 794719) (lf 1098969576328912934) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 828752500785184780) (lf 3326217) (lf 3326217))) (node (node (lf 1261025489527685140) (lf 783705506442493968) (lf 909834889216999492) (lf 1261025489527685140)) (node (lf 516155) (lf 8043708263219759530048) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 1004411581708681284) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 9003056020057410568204) (lf 3522881) (lf 3522881))) (node (node (lf 8191210140627507527822) (lf 95665565057048) (lf 9003002014245277368400) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 882780300131205128) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 141303419314385) (lf 122609640243282) (lf 141303419314385) (lf 141303419314385)) (node (lf 3449251) (lf 1098959680724369428) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740061028098481635332) (lf 864783498371137576) (lf 882806693175001126) (lf 9740061028098481635332)) (node (lf 15772016811) (lf 85768350122012) (lf 15772016811) (lf 15772016811)) (node (lf 1810629) (lf 122605479493652) (lf 1810629) (lf 1810629)) (node (lf 1007711) (lf 7674647250169005228040) (lf 1007711) (lf 1007711))) (node (node (lf 82209907429036952849055752) (lf 131954482479200) (lf 990899676335603760) (lf 82209907429036952849055752)) (node (lf 11437512784544503578662) (lf 864786791738638382) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 942187) (lf 12819300400) (lf 942187) (lf 942187)) (node (lf 3440925) (lf 828755799320117260) (lf 3440925) (lf 3440925))) (node (node (lf 14698111115) (lf 7600923328666862616592) (lf 114361558204496) (lf 14698111115)) (node (lf 1597507) (lf 1135012667535917120) (lf 1597507) (lf 1597507)) (node (lf 132506789388457) (lf 122608700719172) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490127) (lf 747678909252026388) (lf 3490127) (lf 3490127))) (node (node (lf 1335331) (lf 105561169854488) (lf 1335331) (lf 1335331)) (node (lf 7315529797) (lf 105012488142856) (lf 7315529797) (lf 7315529797)) (node (lf 16443662515) (lf 134153237332076) (lf 16443662515) (lf 16443662515)) (node (lf 3539327) (lf 945846087204601892) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p34927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13b626f84eca5bf07d497a522789ce489a96ec25325b94b5e10592d6a547083496f453b8a764a8a946c56325194a9e0f992a686ef1af41bb52b18b1e4ac2955c1fb25554a2e1c5928aa527181c9495269871649a292dc35f24b549b61c5926ca49f0e0c927526789ce499a916c36b2459482e26b920a855b0dac15642b386d60aca10cc209043110d627484348963139c25843e787160f9a1f0c38b07c10f7e1c583dea407083c901442f89d210ba216c4e9085910ce2748432862f0da418b431b86d20c6a18ec36906390d0e1b38342846f082c11b4233841608ca11cc20b04710b8610782e085cb083c172446b871a11aa118c20b04610c561b4831486330da418c42e9841e0ba2171c20f05c50b9e10782e68513083414443a787120e9a1f1c38b07c50f961c583e48973139c25c44b589ce12d2259c4e7096512de27384b6a5f30e2497c53158a824a7a2a1c2090a8549561079254a62714e430d5311877a043a987c11300ca08d2986c15f26171eac37ac7df0de94c260dc818a855f08c411b855d055d4c1e15580e101b2023a982c03907214c0e29c85852603144430d47958f621e523a1c7df0e854bfe2db85e0a5fb08c411980090a0a086297dc6a70552077a97cc06d0ac60e9a97bc0e101ba00921c8c38107210066289801904694bd626f86bd09dd4bce1b580d924594bc60b4818ea5df07a43d9818f0e0b1d8438244f389be13ca976c5b30b621482975c4df0d6a13bc31792e98f561f763ef87dca5cf15642c252e580c200fc0474f4f87e610347a752e38d161a4c33948899112212c03c8824a5c31afc92c92d50a414b7e1c585990a414b760208061011d1ca62c580970a0609dc3dd87530e514b6e0088019011d4b6600a808ea5af018411b52d58ac2157435352d3857e2c1292cc6bf24b14b462a680590ae201fc967c7c10dbb1e9436e52cd8416156411952cb81960a7a964c6ab0c22198a963c1f701820442158c36b05614b160778941128e0af44a852bf855a16fe2df85bb0a4109e6102809704f13d267a492bf1e760fcc7ad52bf9e924afc1f88f3ea58714a41c852c18412094418c8238a57f0fdc7a4cf4d1e92102479b52bda57a39a40788f08a57b03cc07b8e0ea57701240a14ef9849e090c77c52b99cbe39dc1228ebea56f41b41239100a56b0d9c2fd85ff06854ace1fc83f5235d4ac6102809f04f11da63d287688a87150c0268218a55f150430d46ef8ea61bba956c4090816386a32cc50f0a221962903c563240d0a762d58363057e032c14e52ab81b20442954c6b106e54a9e26f86b9089613c2952c7230e1d4a8e29e9036a5430e2427483a6822b027c13b410f822a071c087529f8412012410c529d85720b0c4ad529ba53614d429891b6a53740dc2969038a53309241218fe6a52f3fdc11f906ca52b4a548d3853323c94a56296852f23514a4e098846a86030d8418052918db21d921bbc35d06ed4a3e1c4806701ca0e9a946c305240d4a2e05383e08e571fdc39552899eca08fc7bc528789be13c40c692858f524a0e3f686fc8c93192c3248520a50307ec06c8112a4ff3ff4838823f1ce149f62c885c2846b082c11a526d814e0f8a903c20b240d444688e83f322213d1e7a391a724da46627a3cf4707ea0fcc7aa4f47a39610347a3527b8b2a0f8c1ef801d0c9e148293cc23f20a53a9e74d8eb307e63a9a1bec36506f949de29c8584a4eb06e407d5273871207ec089806701b60e9a938c1fb022949be0b584a2a4db0fec1f98f38a4d716ac15c85da886313a40728430a4d3029c1f252678c9e119425a52659d363acc2068e14a4c7498c8d3840b1ea9498e204840f1e7149867a891dd081a468a92fc75d0f5f1ec43d7525d83f6044a1bbc1f506ed496e323816f066549662d886a6a4af139c1b386570d4d4956303813105c9494e06c925183f6042a927c55100b60e82926c23f24970804924c07d248f1c4436cc7e70db149162db85e4a487041c06252418d7e19ca91fc24d040148f63638762a477092c10047c58fae1f1291cc1e9038213bc38387f70f4d48de0a6861f246b058c31b92338dee1ec43f052318b6a1792917c1c7038a0ac434d831aa45b16dc158522b86c2052c31083030c6e48a639f87f70fb1489e32684b4a44b0e2c91245e9a446050a2f1c5e30d1a17a2912c59901620f8a911c1230242077a90dc5710e33486c38c44318b8210c2910c36b055d487e27485c108691c8627484308dab1b5439047738e3e1db63d287728d8f1b1c3b6521d8eda486e3f287bc8e471f94391478b87ee43fa367c6cf0f151efe2a6839e8d971b2c3df476f8d961dba38dc7e70e350aae1b582aaa4331c6c3f38724a42f1acc31952158fca1c62909c54f0ae103fe07f92118f5a1ba63e786e8817b07dc05e81aca41f054c0a88024a41b139c06d80d7004a119c25a84b30b2a0f8a905c64d02ee12d2904c0cb057603f2903c06d046d48163a487f70fd10dd61ae8374a407049417252018baa17448c551ffa3fe45dc206915ea3ff0fec1fa9166a3fb082c00c85130471084e18283248403080410951fb8416144416d8238a3f30af48fbc2c712b147d68fa90e30baa455a8fac5d10b9a43828f9c06500d2077a8f8c2bd058e258a8f7d1ef23e200a40168ec4a3e347bc70f80331c0947be0158031006e381a8f6c1f506e5) (ReplayFast.packedGroup 6 0x1ea45908a610e864a0c3ea859f016a4c5c3338195032219ec17781b706014ffe3568a9116a607942cf80b50fe549d60f9844b254e1ea43d692830dd24ffca018a61016a49d2a01c6412803167c9aa53ff88961ab416282bf27fe4f2451a93fb15714ffe52386fd15f54ff64d48a9527fa0d145ab53fd975a4fee22393f98d5e1bf29fbc60509694fd620e93f38efa1eb29f8c2d324b54fa60a793e8a7df049417053eda5ea4fae97d8662a7d3138c1af862305a60c043a38686a7cf03340658b0aa6ab1abc9aa53e5a5f613c29f1d2f705614f861c6838b09654f7e07282b0a7bb00540a15323a646062a3c0c7070f014f6e0bd81dea7930c7c1be868b0d1a4f229ecc70503214f5e381874e8fe705a432087f303214f5637a86f8a7a7015c2a792a88dfb133437e53d184fa48829e7c35f0e921b4c199814505a20c629e6c1cf096d4f2e3658502a78f088c15682ab0d364f1a9e4c22305624f1e0ea831aa637039498d46d18da21c9a9e2c6cb0ec94f0e046811280bf017c04753c1a5f64bd29dfc1cf02254cc60fa9330a223444487e53bd8f261eaa373c6e708394eee3cd87a8a77306449dbc7030eb94ed69c18390a733167c9cc53b38d7e49129d8c07107a14e462c185b527214ebe3c887a709e505d60b9817500494eb618882e4a7571e6c3bd53a98f921762985c4f3261605929d3cf111e160fc478653a587ea440a9d1c3d5274316bc20e539f8c061a9a9cec6cb0e214e6e9cd840b07f243ea9cdd0ff07ea444a9ccc0cb0b561bb2373c6e701f54e5e2c192fea72b1334935c6af09e11fae3d687cd0dd21e9c39582c5019616ac93587eb048e03f219ac1690c820cd29c9c1f50d7a13ca9c8c6c10bcd4e3e3ea8756a71b13cc9858162a62f1ae498b92a6a71701c410d8268a71305a49c3c191270b4a0c3d484eca7071c5c3b55381a42213ca9bfc64707aa128a044c089017e043a9bec3732642058a9bdd20f06354de6069841ea6ef195c25c5375817e02e4012537385220974938532d8b524cb29b8c2bb01964db29b7c04301894db61ba933f01f54dae06b8112a6d3036413d9220a693167c35684cf02d618fc1ea86652692128a9b3c6ff0dea057a3f9c6650e0b1c143f95365886e4d8e2c185e2a6c3036c089535f82de128a9aec26f05254d6e06c92c6a6b3018411a53578776044a9aad31709e149d693a8190a6a7156411a5351829a058a9a7c177096d4d362d4841ca69718fc25153498ea61fc299bc1e9266d4d1e0c08657096d4cee99d93458eba4d0e3d784f2a6831aec1ba533f8dd61d7299ec0d924414cee35e8374a673010410c5337a54e4cd69428190a667036498e53318d7a0dd4997d25f09e14cb6066841ca65705a40c8532987fe3c2a993c191250a13c23e9c75f0fa54c9602092c0a6474a0c37953218dee1d723e8c7af0fa11b9e3bc86e6a63f036413d931d8b6e488298dc5c124410a7e2d7829ea6331b3c3b353178cca4bee3ea87a8a5c34a9c90880fca597091c80152c38ed21c22960c53d04314afe87a90e7081a3c22959c7b50f4d017e02e805f03bd4aa6368870881ff112c07f92a68ddb03ec2ec86ed0fa54a762da8432a533004c04752978b6a179a943c6af24f7133497a526f88aa178a931c5b70559498619a87510f6549663a48332a49b04c430382e6a4771f54333523984164b82906c0d5241948be1b592fa8e5308143945209a58208d28f6c4df24710abe10582ae8fff0dac95f47fd83d24a1a3fdc02d24991fe694c929689df1ad427747f7a4c649823fac3fb25651fb601792c28c97192c92c47eb86c64b2a3f3c2c525391f961ae92a8822b163c08a47df8d8217923ebc4e124dd1f3e0e4922e8f7f0e0c3df47b1871649ea3d2c52b247509d6102827484ef081413b479f83e24822278c4df09e10e6e1c1839a87430e0c1d0430386c20c0a110c2030441087e101821e843b080c10e429f86c60a7a17fc36105fd0bf61b082fc86630d7c19842a186c60a823b0c35d23d90dce1ae837286e30d741b8436f86ba0dba230c38508c10e761c1839c873f0e0c1cf445d870a117222fc38508bd128e27084a2883b139420e47078ec21c1a3afc7610ebd1d463b087508e8f1d843a346ed8ec21bb20e0c7b103811c0e3d887028eff1ec43bf47538f621e7a375c7b10dd51bde3d886f6800f1d4c00347378ea61cda38bc7530e2d1b7e3a986de8da31e94368478d8f4a1e323e6c7cf0f991df63e7877c8e7b1f7c39e47938fbe1e4a3eac7ed0fd51e6e3f6879a8eef1fb43bb474b8fda1d2a39dc7ed0e751ed63fb87b48da71fdc36947998fee1e623c8c7f70f211de63fb87788e931fdc3a4473f8fee1cfa3e3c7c70fa905c63eb81708f471f5c3d147338fae1cca372c7d70dc91e0e3f387828e631f9c398470d8fca1c32362c7e50d891e163f287848d0f1ffc34347bb8ff21a1a3dcc7fd0d0d1ede3fd86868f6b1fd434345038f6e140a386c7b50a051c2e3dd85028e131ee428141c18e160702383c70d03811be638481c08da71c1c0e041718df205c2003c6d3000d1b4636880068d9b1b3400346c98d92001a362c6c5000d1bf60f484df09e21ea43f686fd02d2063c3f586410cc61e9c3fb874905de0cce1af8332866b0d7c19a449789c6125a24cc4e30931107e272841e88c70e1423152f589be13ba275c4df09d5)) (q (ReplayFast.packedGroup 6 0x8e428783ff081210341f98dc91bca30ec6d7803d014e041c9348025018a12940d3813286b70d6c2fa870b17ba51a412b8d3c8e171c2c5ff946904ae3542385c3f30f722fac385858b179e51a412b8ce48e170fcc3dc870b0bee2fba3dcc03b17722fa4a34823b0f712fbe1b4836b18d208ec118823328d2004c2878bef07ca12942048bf497c71e5467f470b87e600ec1c08bb9040e140c385876f0e2e2f8c11d820097c752441b4836b046208cca3480510026143c5f18be907c6105c3df4bb9a9220da41b585470a9a08e40308be28beb0d6ca488c991792327c65f8cb928d2153411d8c8d0b9e15bc3de85f507e632922fac381040e2fac644858b17721c321adc20729220d9c1b4836b06b608ec12682310466326464f8cbf19720144009850f0a8e0e041448c890b160fcc65283e3082e1efc3b78bb90a050d6ea4885f506b6356c64f8c69807630b69da820086b70d6c64c8cb907e632942a68383040e2fac644858b0be21c245dcc5f7195e102423b8cb28dcf143c11c45f1805e1da41c8435b8a9a01641c194910d46076c1ad802d0dce2ee46bd82010be21c3c38a871119ce1b1c36e86cb17d61efc03e856f086a03a42e2844308ae359a373c02d07064e0c3f645c787fe10341f982010a9a016438787150e221b1c36e86cb0f7e01fc03e856f03d603342e785c70dcd2fae1b3836b177f166405882888f7308043888d0b0d961e562e7856e8beb0d9c1ad836b1b02367c5df8cbf1bfe0e0401d85f119ea10341f98c471b72029ca3b45f18a9a0164103858b04021c3c38a87110d8e1c3436e86cb0f7e0e842fb85f50be201fc2b785710b52125c35987950f71225e2c5870c8e8b094494f43d7a6861d121d2cccb074a36a41e283bd07ad1bb6230841b8d9e1dc21ebc36906ca0f5c1948d4887af52446c48beb00b20e0c0ed86a3086630b41b5823b078611bc243847f090a524c6e48dbd18d2370c6e9928b0a9a04742f6802b0a4e369424e83f708c61e3c3c386df0ede1b2c03f807d0f7e15bc2b88159019a0f5c20d86b3000e1bb415f88969b53332c1d28da8a48f491c1004da9a9221a8c0ed83bd08fe524c2198dc3291a0fe46d243a5886e0e946d4948d29271a640e8846f08fe12d26d4c437074a11fc6d483eb07860f145f48daf086e1a8c0ed86910392179c0898d0b01ee17544c7c9a30872263aa48c36906d6523e2b1806d047136a66d483ed1bd552361b4836b29170f7c1f0850f002608e21d2c6a303b60da41b5843307460e9411c548980260312a43c421244952162a6839aa907129493454818b9e1682a3fc6f702bd51f61b383690262181c174535d81664d72a3dc7c50b4151e62ff82e2a8ef16641444ccb999651d61b48365064951ce2a6947180b20e82a37c36706d20b8c1708509001a0862a36c04128d7150410c546986d20daca33c0610461502e2d5940aa53b114c94e546586be19043da54638e7e1d529c1d38304015186106820b05594e7e302939ea8bf1904332545d9f5246041789022a7a3009497b93d0a8b7185c30c85be844f4884158827f044e14829d0c0d327415166345869b0bc1515e30f814d093151560f980cd27ea13caa29c61f029a1ad40f7815f0de21bd437b87910f561f8424c84f30c6e0e5c21b856707a151460c0865709694fb635793eca89f035406b8024a67f4cfc1ba544d82d21904199544b8c4e0c72a24c4bd07aa10e48e346238c46053c1815447899a064224bc14d0c3e125aa22c4cf0fe5510e3a587baa88344a475f824920c150fe97d8666a87750eca1ed43d204e0924879543d849e09347fa543b9cd23a4c1258e3ea87313cca1a87470f6550de1e4826ca66b07a40b584c1266a4bd2930c16903d24e543209260a86b052c3108302a86712fc4e054318c7e4d52a17c61f0c6550b60a59420a8573d243fa919b081a4742095c12f0256077aa14c4c9099612f454654278992132c4e05425a4a60f2c95554239e92167c3fa91d0a8431ad49c6c1ef2719507e5c68bad17622e949a48a90a83b07b43f2541ba836269421c8990a837111c21e8b8ca833261c2208b64972726b42208b92a75b47ec9d64b9197222eb2a0bc5c101ca10ca9afc64726bd2e4621c8b90a82b50544d2844513515056223844917594e660f286ad016a4e629d4c7b52751504605a81e5088e4e549fed21101f54f7e0a7862303821d14180538181c208b4158415b83e64e0407e40eb82d20d7c0f293df031603ac07786f90dea056a9efc6ff0df61bd436980ed02b54b46968817b05c12c8602b8220882b10541a88b2109922df298bc5c127bd2c8620a834b082a2c841a8859f168a190498b8b7ca7ef0aac99bc1d506394b4692a93f705c52c8620a8351170110565908987170229bc5be859f016a1ab426781e50fe62d1422492a7262e4cdc3d387a90f5a19f40dc877925061ddc37487cd0bb2175c07c8195082a0b1415f802f027214a458292d104f6107c98d8b6496434ff4590893d28220d144bd5413831e06dc0ad5411899e167c35686410cca1fc43d7940d1349503e09c81e3031d50360f4844527292c861a28b20a8170afc2ec5409857e291a590cb2127f9501e37b8744a80b4d9c0ca540385a64f5e320816906664f5c0c753ff85da39e2590cb2124eb13242678a9096431ab49ff81f308964a9c93a94030f56) (q (ReplayFast.packedGroup 6 0x52fc1fc83bd080a369aa5fd4ad081652faa61c4e90a9e153466992f91b0d53061278d108f031e0420e445b8efe10721ccc45b07321b12a5fc3f91ac952f6274854f0a9a52ee66792f91abd52e62748ce125f2368aa56cdad090e52b2a5bc4e917c615bca5ac0e90b8a115aa59c45707a152c6274854f0a9a52be66c92f91b2952b61fa8d72a95713a497c8cd9076a015c5fc47d18fa21762a4bc40b18c537e624e8c9e9bd317fc09282e69b9b097499c4db189ce13a49454d7980b615441cf4c3f987e35e4a4b8df8987f37346d88c3f080e37e26d8c4e709d24a2c6d883eb08fe37a2a54c1ef294f1ad497a94a5a5d218da37cc7930df1528e0a681ef0d5e4c3497a52a180c64a824c5c0f10832262aa50c4e709d20f841ef801b0a2e11aaa4fc4e709d202c42cc83e6a93b17fc1735497a92e0fcc6d840d1888a2812067c0cf01a21b12a4dc7dd0c6d1d16273947c8d2f1a5c0ec868f0d3a4aec33981250a820d4c3a28a0f863a0c924dcc9b92936283c2668a14a93713042638a1a9b7304946dc4dcd877a3732a4cc11d0bda4aa2a4bc4e709d24a2c61f840d1bf152563e885daa887191ca2193f086e31aec1b85493a71e198aa48c297043d523609292baa8fb0e349494c898ade322403e547798524be460953a78d5e199a9cdd39b274d51be264863328674ba497a53b5841608241335383889e10ca9a1d2e90c6526e64dc943313754a461278794a3fb0c148fd82e49c4f016c10f4dd38ab2350a6e4c74b0665370e6e182ed05de387a6e1ce2705e238f26dec337060a0b826dcc34b05cd36be32684b09b53144411b4da5877a178a6cfc59907c9332e2928ccb1b2f4e741004d89849e401a6a4c54d00b20e7a6a1c305046d34be2a78b20995f15342b84ca98e361b22652c30505c9317e019802d1c21315e10f82cd0e661c72604c36706ca06a465245c78b8e0ecc60485c718be0ecc62b4c818d6e0dcc639cc2d0c65315e6398c5698f71f6431b4c579902315a639cca91a5e32bc63d8c7298bf171c1d98d2505d6317a604cc1b05d6302269cc3f3188131ee2048c7a98af315c1788d3899030bb41758c809a5f31ec1758d34993f047c64f4caf85d610246974ca986ce0d940d58ca58ce20d6264fc5f708c5322615f821e98a71adc3198375185b1d7c3f145f58daa1daa1d9c5f5185a314c1d98c0e8f1b1d9c1c843b3a8fa32bc64c836706d20dac17082e3022e006c2f585170512322465c858b0f1a0e040e882030e1215442a783ff193e32dc1d98ca88f1b1e34231849b07e649a46524c5386ce0da417082e30a2e0dac00d82890bd651bc6298c2d1a860a446104d4385220e040e88203183a305412e825f0b162f0461d87ed0a9e4b0a629c291188130b661685330a5a35ea616cd490a5e36046ff45f585a230b429b85350be930b66a18d47185a51d41788c529aab003400d80c498a70d9c1b48d54985b314c01d81d1047a30b26aad4791aa936061b3836928f1352e00d82e09a930b442fa4d4786ce0da49f74d4385a20d9c1b493ef0bea0bc462f4cf58a9a01642b7807d08860e7a665c54d0b9a15ba659c07d259e15ba64ac5d50add3246648802f00523082648cbdd006a2f021d2c54d0add0b5e15f82c713ad074666583a505ae074262dc0e901892f8e0178391252201f216bc36906d64b3412c8d3d06d20dac966825919fe096c5ec8255192a00ec11d85590472014429b82010e2a1b7403e80f7079235220e8c3a5199652440e88c91196632fc67a823b04a234f46a18bb907021534691820717c60b5c2c3870d0bde17dc6aa84711a950b5ea488d4317b201641038d3d005e0e046c48d5505ae0244362811f1a9611f408d8c5a85af350c363839f082e1c8c103836706d60a246c083e319ca1c346a3809f25620b5c3624d89a922350c5ec80590d8e081c69e802f070217bc6c48c5b0e1a36041038bd92922350c02c8d3d005e0e0404886c5023e11cc6a54be38f7a2f8a6c4c5ef040e0e0408d83910ec61b1c38686c5012236061b3836b0512350c672839f0b1e105c1f18d469a531db43844d0b86ce0da44bc82d312d933ee0148bce99eb082c1b4836b25f92f8e6a88d430a9a2f8a65fcdf51aea10341488c3a996732cc6ba852f1be932ce29285291af53246129946883a30e940e88c910a5614a464c4c919aea14dc65b41d1874a07446654c8d8e861be25fac11f0d892fbe0a6942f17d748cc0af4be980b201fa5e7c0ef00f92f2628b861a8b8f51d464a41d786d20d9419141d183a22ee45e781d7196e0d6e1768d3283af2ee4a4885c7193e32e464885ef03ae0d6c5e445c7977252441b4836b05da00ec69485c71a692f3e64c82ed1a490d6e2a6820707020fcc6528beb1912162c2f8870883af51a412b8c9483a307440eb949106d20dac1ad85f51772324469a803b0b8f171c118823b040208ec2a687110d9615bc2e78cfa8b8f00ec0308bd5049a171a5dcc36706d20dac3dcc2e305c21444385c015047117d61b383691b0251e4692435b86ce0da469494791b3d075e1b383691bf651e469941d185a20d6c6ba81d117f652446cb8059196e00ec6fa836906d6345c12482010e1e1c5436386dd00fa03a4077840907e630ec6f28daf014e075c11c8009035603120ebc50f0a8e49b420b839e83a337d41b4836b23fa082c0eb81d100c2) (ReplayFast.packedGroup 6 0x1b2c3b187850b960e0c02984810f8e15bc11d8327060a2b5c65a8c931bf2081c2fb8ca70e1a161c63b4ad784960bac67e47c78b9e102468a46f98d6a4cd230ac6150b963404127824b17b601d464b46158a52014c2b386150df22ea230ac52900a6159c30a8c670df300e41c887650d9615bc2e78d008c2b1bbc20486148ddf14a46344615891e32d22e5c5670b96262c5d48c671826321c021848919c20bb4a6e8cc88b97337430a8cd70dde333c2b385cb0a520e443b186f919b2120467085ed0f8e0fcc66947c780aa0e0c029949f198a225c66e46f98dde333c27384e907e2334c9458cdd081e304a377c3bd08fe336466a83eb19a636c4609840719b91856273838d2526332423882ef19c1172e01c803b1752321a2b4c06104ae0c146a1851105c604de18286a503ba04da27ec43b1591127e66182eb1a7512766a4847d8eda1c5204cc0f11a19015602a8527297214a423e405580aa127427d85430132094466640998756334202ac49f09d213f497c8099070201545e687ed0eca1b2c0299291198d13f604c838100aa2f343f687650d96014c24f92911a1113ee27494ac893b127402a8bcd00a6127c27cc02d0a564a443e18717247d127e27494c6893b13a468492f9198d11f62428098827b4a94958409989d252ea049c02d247d01561dc80550796363202ac3b91a12175434784370ace1a842f38cd10132015428784e700ea328c12580931316319ca3b847d091e31dc5f38d951b0e127456b82571999024e1dc809919a201d4651806100aa144435281dd05d6024c666830504ae0b8c09bc337055d02661dc809919463344a5c80550a22159c09b809919460bc4a5c413798ce0bb40498ccd060a480a04cccd100aa1414129933880ab015404c809280ab33349508cd104ae4d6402a8137194601d417794b8826f0bac02accd104ae1a840ee85671316319ca3b8c7f24423634a4f8d9d07da361a029c5670a8e153c2a68053179a4a8402a8ba918ce531409e809305da04da09ec5470a9e15340298bcd013302646664137891252e204cd2a11b2101562a7854d00a62f342a38cd101325314129933900ea1424a5c82ef199a0154049409985d6024c6a28ccc80eb094ca3640558d420774668830505ca0b8c00a8337244208e2029c54d0a9e159c04c94b900a6262c5d48c6728ee531402182ed29ba024a029c54d0a9e0264a5c94e1297a00bc5db854b09ea13e426e84e705de0e443b1876b0ece1e1437786df0f8e024c3a28be700a60474230813d08c606140b580550ad2185432d84c709b652c2029c54f0a9a0264a5c82ef01261d145f394e1297a00bc27a83910ec61e1427c813708c605642a6854f29c252f404c94b905e2531409b8053176e055c26e854b09f200bc27a83910ec61e1417780930e8a2f9c23084990f2e1c1c3c987650d96152427d84fd02da128436287b700ea18b4a6c85cb0ae9024e2748d2a80a700bc27a83910ec615342a784fb09fa014c3628093052251da04cc54d0a9e5384a5e802f176e152c27a84f909f613f426e84e9091252fc2408471072252c45f38763023a1e142308463093a127ca61949f0df205640ab84990f2e1c1c02986c5013233aa37cc54f0a9a11c45f38481296213e424494bf023a5384a5e802f09ea0e443b1878508c6127c230876b0dbe1bbc5db854b09ba04f426080550ad2286202ac08300fe079402a80530df21262a70c54d0a9e3334a7183ab0a9a153ca708485297153862a6854f05e25384a6254e38ace121c63354e199a22eee1288542976f13a45dd92f9176d36466688d4584ae01846a14d2b9a564be46644be789d2335c97c8d90979b13a45f392f9179933362748d4525f23332a3bc4e928ed4b5e12b92d6a9bf485436b54d38086534aa62c4e92989537609294d3834a050a972c48918cd33ce36f877498ff041c9724c6798ce31fa64ac52b04963252633c98b181a139c2748c6707da31b41de83f318c531de27384e9014e0f9a633d28b18cd2ea61488ba88d2f120c34b4ba98d2e262c2418c0c81ff07cc07f4897840a149444b4697931631dc5d4829106ae1a5c60f4ba998ee262c5d4848919e537a6145922099e733cc1488c4a99e7537432e94d29753262c61f86a10d1e17846f48ba919e653761488c389753139ca6e8ba899e737a467994dd8b9e534e1488c44a943057c990d32106e537a61488c1899e712f45d74c7793160a446064c31877a30c24c5c98b19e631dc23f8de898ef262c679840f18ed37a62068c6299e7262c2418cf29bbf03a422b4ceb99d64be46624cf3890e534a4c5cc3f18fe262c29484871afd262e61f898b18fe52846ef949f19e6536427384e907be161c2438d7f006a37a43b183909bd308146f454db852e315aa6cc4e90a9e1534a6354d78036050a6f4c3850e461c3413c85f70bda0cb469b8de91c051fee02b87faa9ab0bdc39e874ca9a710342078d72a9a304940a147a580661e92a67c4191af153365a182bf15e9525e9e283909317262c2419496a997153c02b8247043d48fe295923ea99314ac10054c79b3a4be466e54c58a9e1534a56cc8725f2328aa4bc98b18ce11fc1fa8c62931752b463b8c671316525c63b54bf89d2153c2a68c4f25f231924c5c46f18e212741de8c6d016607740e584e709d20eac1e28c65178e04344c554ada95a)))) (q (q (ReplayFast.packedGroup 6 0x1ce30886ab019a13940f586330fc21f6437b877f038251943da815f02c6107408c809d0c7e04e409d807302e21b32a74c33905cd539e52a94e583de18840a586b509e61eaca70c6f50e861f74a7054e38c824fa28f1d1e30b9e4792a70ccdd02be0bbc31954df8dae01f2a6ec5cf234d3f3e7e794d98baa17447ed4fcf9fa2173c7e754c78d56184431954c58d6a07bc27954c39fde3f8e7b182ef1fc5530636e8726a49f486410f476d8e3e1db492754bf82720be2a5ec2970e5152eea5e85d1297552f683085d520a5390e1f98e42a977173c828546380b22f8aa1ad43528c60dcaa5cc0f717c552de0158e40a9370dcca4d8758a96307b49a254ad827251de98684f29ebf3d7c76a82ef1e3d51560af9447836e062aa18c54f0add50360fa9344a80b075408553fda5be4f7e92f8760a68b1af49a28760a59f4b3c03e53db83f60df29e8ce9501de3cc29d7c5c108ad4eb609c9452a7471144089539982724e560f19404a573093c95c5383a94a13ca9bfc42324491c76372871ca6db4db427953718c4218da822d04520660fdc817504587e61024822536d8f561884a4d47cba5d213ca2ebc5d70c6e1f743e5532581b20aaa985c7ad0f9a175a97ec2a50b853b8e771902f07f63b82771c40d07e63b8a972c3ff080e3b82962c1c3039e042a8ebd1b723ae0fd47b052b1805e015ca6592a5a9be01f294ec42324d94a4e0a6938ca52307dc0854c8980ae1d8c3b58765242a1b7c3658c8885d3142428283051a860054174520d839e483291fd46127a1089e2df8226a417138c9ef520383de4c2a8efc1f126d9425e29292909f9b12fca184fa1888251527cfc06927593e760f494469bf311249cc4dc183e24dc241fc1e9107d2b5e0f98ad69b2314a49824d8d81a64e8a6c3c16f26fd35ae10492fc89df137c2774d4d8d6a48aa6a2c6c106f933360a98ccc9a5f091c6974d3b8b6a4e0a62fc03b18bd34ae0f493948fdb0e043f64115840a04523b0c6bd0ec11a5e09a86969a23036c94e4cdb89ce482a2e5c5cb19b534360e181cf022134062a6854f212d33f604b858b04ed33ae2a985550d4d3376310830099b31ae42cf943f2819335e0bb84b499ab1a6c34a860925d9334e0e681c50359333e2c883e680cf019c0ef4ccd84520c6a664c1f701ae077a663c54f043d331666282eb05e2453a662cfd305da3e7a63fcc7f05da0bac7e14c7f9f3a0bc48a44c7798ee45641788fa098ef0bb41758fdc986709849924c13a73e0b9a608c4e901b6077a41fc4c125e920f641e883f0a412f6e0f381f103da24425e6c2d305ed2ede7e6904f05e2477a5dac5b90a412b5e15f80cb08964ff495347c7819a110c2d4841e8e0f02bc25483e48ddf1a3434a86728d4b139c9ed4615897a4a9a2f9c1e9031d15c60f4819089f31ad4a1744a18d6a07bc9d7849687430bc41778c92826f178422b4075890a04dc03a8d7e83a717fc30d4075826e121403a8c9d03a635ac02983cb17c213e468341d3826e121427384e90ace074c4c58c2507da4a2c6b241d3826e01d42428c9d00aa074c01b8cca80eb12142b381d3026e172c6a0807517c21a840ee868f03961f1c1288045184a12841458d070216178491092c483a704dc2e581d3074201d45f0824f1a0d0e8611d854283a704dc2428c9d0496121468341378742074c11d832b0b96074c11d83a1026e12042b3848918ce00e429483910ec62edc30a84a115ae08ec2e580550706014c0ee81cb09ce13a46088c93191e32d412782070bee0fe45e5870d194e01841e5858702220f9c005808e894304dc35286a103ba076434e87c700120a2c1a99221255e144490441378bfe0c1417282e3002a04da1d0c1d30b960e8464b807517b6093c68043a183a6092c68041d38dde185402a85290b96159c0e98c11183e2ea403a825100722f0c1c887630ed61d9436386df0d962f320e9c0550b96074c64b83a100ea2f6a1d0c0530a52159c4c5803107221d9436585710ade1acc3b586df0ec61b1c30580591a9233d41d08be30b5250bc06684810fc235343bf83f90839074e02a80530a52159c4c5803107221d9436585710ade1acc3b586df0ec61e143638bb7023a185430585cb09ba304c5da81d3179601646a48be907422f8c2d4815702b21254a1780cd0fb21f8c38387b5094217cc23141d3826a072c0e984e904ae0f2c2408cad196a06b40c48a2b087e28c2609c0550a52159c4c5803107221d94365876b0dbe1d8c36386150b9601d41288bcd0902102c5fc4bcd80a615c42b786b3026a182c0e581d300b22fa467a83a102b250bc3f084810f5e06b4279813914612ede30a80550a5211c430585cb00a6159c619898b00620e443b1876b0eca1b1c36f87170d962edc2b8856f0d662f34658807517e601645f483a1092e2f9ea1787910fb12f363d28d10976f11c45db8cb1049634425dbc07529822fca30ac0550c2a2edc01c852907221d9436584710b96014c5e68be717e601d41e58cb1192a37025f3c52907221d94365876b0dbe1d8c363805300b2093c67a94b71b812f362388d10976f159c97246158ace4b945db861517ce2f3465e4be78a5200e41c8876b0e2e080465e4bcd849634725dbc6150b9601146a987c78a822eda30ac5cb0c2a1f1c2a08045176f094410c47c78ace18542448c670072015429483910eca) (ReplayFast.packedGroup 6 0x2fbc5755541a50a062a9f4c7a9036e4a0c0c64beb8d5655025e6c61f029a2fac31b4b2f82e22cbc5e681eb12f226ac4cb86410d564fa25e6c15f2aba1bcc355873b179a2d62597c96d16762cbc0f586ab17dd571630881391fbd510e31084e52885569e0f195a6ab870534a7d55c188ca12e2181c1e90605562e26a958aab7f0c1466253c983de55543d587dd0d2a1a6c25093c9285d53860a5862129c15296aaa861f294956f625d8492a7ef0834105820f27ed396672c82491fd11e060b58780ab77079c1b955b98416082413255b78b0609b2adac1f3088213ca17ec14b179a0b4c17e8738ab67144428b85c2aa0704e4a81558d89ca361c323958caa07078c1b987590eba1bd43819502ab63063c382c705259155760a586212ab90fe60c7818b080a0fe49d055af86320c5c0a98234ab371abc09c959aab5b075408955ab829a4f52ad4cf77047a3e02ad3c13917d556963d592f4ab47075408841cd839a0c72639d41d0c2231ca9e4c4592791568635581e92b21567e28c85c2839b07341a1559d8c2e19caab0c59f2ac1501e09c82d302be501c66e4e8583de052c35994e502721754742815eab371334ac955998086050aacbc20b041e0c5aacad2e90c69564e0f192f50f561ea437a92832a07540c0af5591899a1844ab3558f83de04e40c781b7261956363cd87baa49300b49248092976b0c7c9ed45bd8b7a2ed2ac5c46519ad56260f69588a95b052c0f794acab1304e4a5053c98c1618227b5c20f071a181c29047cf863e4f2411187ce98f70f2413447919ed650d233bc79118f518e6106820b264918d631c86770c69561e30f8636aacb01e4ab255818d5e5602ac2c0e703bd560e264932f0fc9560626484eaaaff1324abec6b50c2213ac5cbc7ab0f521f743ea8633166319ec9644a85950a2cc4aba8b96aaf7053456953ab9b0e4eac6c64a599532539452c55798c7e05ac33195778e0a063a820c14d208155d60b5952caae7023413492f907a155c6038839707a155be3ee87d52a814e9e30893a6aa831844aa043018e860c02ab6c6112ad13976125823d1cb95596357938ca1475594851556b88aa15f42f1536d83d24db2ab4c6ab099207bcab3d3ed0cf651ba851d051047a428a9d3c6ab274d4c3e9ac930ea74f13240f793a6aacb092c1228fe89fdb093c12182491fd9558e35e81ed09924cbca0e53cba7960e929a7c4d7269d558635a8611099218cc33d865eaabf24e421c8932aabb2fac319555b8c824f3aaacc4cb0ff9555e223843d1611555635a84f2aaa71aaca3242fd8e7e0bf29f2c01b002a039a198c4c927ca4b2217ec74905fa0a5c19855518bc60f2c136530da61a13b2aa7c6b52a9153fe09c941282bb03bc0ae47fd82721ad43fe94768be707ac09c80b529fd057609c8d2b099a1eac3d486f5250605740db85f2a70b132c9c28194aa9b12dc9e0c46d09713dce1248f72a74f4f049d3543f8d6a1844a1f554b899602d47a8543f899a50fc695538ba71650b2aa4c1ef09e61ea4941813928ee480c0db80ef0315510e1b09442a5df4bbc278554783de07ac4a7553d8d6a2b8a7b5c24f04923daa63bcc771ed73daca9e9062998b331482a8f6f05de4042679ccf300f950d66e19434aa8b05a4aa1c14d2a555506330867b0c6554fe0b4952aaa7b0bbc17890169d0b1bdc3f093709c97392c1768e84aa7705a4a9655398dd203e2a9bd283032554d635e950983ea54223fec1b70ff954ce81a82491d3d54bea97824f04963912a98c14b19b91b6603e86c98db21b22a97d05104923ac29efc6bd27bd54b60a5952b82724c8aa1cc1ef287154a635c84f2aa4f1ae427981ef097a27e2993d32716c22d046c38b72a64f1ae42754f6b98ee3dca63fcc7f1ed54c8e0f1932302bd188e26593268baf1acc2eb457184d2188c136430389e21eac3d4874325060c0c0db85708c47088c19243d787ae188aa8ad5150749549602c92cfa59e0e92a91c6b9261613caa90c7d9285d4f569ea815ea64307b409c932102c1547e09681dea47748ec3ab5233a466058aa8ed1ff1e623c941f98f289d573afc75583fb1c31546e016809300b24922a8cc6dd00f9545e35a8163246618caa8ac7bd2a2748547135511827253faa87c3cb29f151eea3d8712a423484407c4e278aa2389aa86d1d31eba0fd48d954e9825a53a2a85c7310e220802a84c4cb27bf4f7c2785157a2ae0bac7ed4dc38422370c71b82eb1d1105960b28e32aa0f0bc473055058f32361a0d7c6310327064c0d781948c63184435686ff0e061f743f892c90cce19ec31841b1806e08020b2c2eb1d0905860b281b102c1504e0f284cd1a5653fc3d587a901de1bd49419412aa0706dc0c7550185a20bdaa7fc4cd1a564a140ca46318b9e18c2947d2f9251e0aaaa7ec3cb022153ee35b9040a9f348048bf85cf22f953de35c933495972b2c21c8adca6fb4df474982451ca54df61278243210d41060f6937c9ed741047b582ef201953d6926831ca9e740dc77583f520914b96972903708023baaa78c4cd27f92d8e5bd843916c553be0c08342a08b4114824903707e24172a76c06d046938e671c82451c9553ae2048ee08e33153ca6587190add50d66e18e4ea6871adc0f694348d9b07b4a4d441593fa4ff450b4171829a052c597413b8c224d0c27941198c2250ba04ec4151765)) (q (ReplayFast.packedGroup 6 0xf5c359862126e248a417f4b4d857a2ca49fe8b1687af581422283d696530af4a4d862115da574c51c4a118716567c502c0db085d1cee5918b29088a45fa037c3c9021e0a440374677acae2e02037c3b7079256b4037810f018202cc9df83c30d1a1a8c350869519d6579c34d82652cce567c2e1927d0a364dd433b8bb5063a0b4409882d9024a12e41ac8a050e751ff65b78b4f2c7d1cee2b390a126461ff430586350fb21f6c3a4873b169a2844b1a961313f94c8e35a86b716f542865c89608940b04c409282d114093e8e4eb89f713ea27ac4fc83632c65281634a868d0d461a84675927d0972159c50286b30ffa182c31a87e10fb21f6c3d787490e762d3450896352ca61114a944b4da846584cb0a4a1182720bda3fec68d0d461a8434a8ceb24fa159c34d86ef097628443fe96352c26594cb114a1194222d8c53596532c6d28469fe96148ffb078ca818b630ff92816b02963d16de574c09c964709822dda33bc3c9021e1a3435186a10d2a33acaf396670b86146cacf83b72b5a01bc9ba927d2b66099406080b3277e0f0c2c080e904760c941b68353068a186c1718677059e1cd436e80e90d2a2eac7d184b90266136c09a8b4d140a2844a248a16969b05c4850932302d605a45a650a1951e514c5404fa388e650d463f805900fa00bc016802b1ed12eae5d68a1d152a566c5d94677ab661a3435186a10d2a33ac2e1834505c60d4c30d83c9021e146cacf83b72b5a01bc9ba927d0ced2cae1768fa2950b10ec53a46778792043c06080b3277e56b41e1856701d21a542d18677097204cc26d8135214226e459586b3150a187c0a694530c6e59743f081e328fd2a165429671099229fa595d41f09922cf45d59575153119de1e183c90ace1164239846708da59b435990a1137259bc33b8a8508762caa33bc61f0cee125ab38c4cf150959be1e48cc4a14342842e891af2156417475d85370ff5428694a8eaf209e1fec850566da83e1114662549b8d6e526ab35c2bd03da079c4d856698b3e29c2594c59f165101be06b806eaccf09941e4810f2b5a0edc2c0868d0d461a8434a8ceb0d3616e406d842f24ba01bc1c583252c620c72ae5c6950d3611a4ae54db99b725232b32d57f281a1adcb1a8b99175e187c639561b82060424b0d50978a9a425ab31c0592cc300b4925565fac6a2e64b138a8e8d9b1adc366565d94fe297454994e314a5596e03495eeacb3132c25e8a88acaf58145b794f11765594e0fa9652acab2dec9a18b34882b58d4a138414aca707a40f789b2aca3593c15e859f1631593e2cf8b7eac9b1a8c35085e8ac37082405c80bf0d461a8434d832504a25914907831d2a3e4dd2904c5930511283e06b959f280a5874507826d04d6482410a964d2bdd283eacf94052c3a1a8c34a86a10d1a1a6c1928a0f25aa0944b0d4a0f84d2283c10a964d85b2513ab25d61514d559260fb80c10215591e35c9592a80b0714a02564581ae054c037563dac7a2872b0cc5052c31590e00b8013001208a4907806eac8357bc1344a0f941e09aa4f1c9e3057a274a904c6a30d36154c904826aac7f2e7caa18a1c96df2dbc537563d93fe0af44ef563ba81a5814b1a96150d6e04e4b06563984d2151410585bcac471ad497a87a70f521d249419623284558de12c8325063a0b4409282d9092612ec3fec7fd281a5814b1a96150d6e540a3fec7fd2c6a29ac09c96219f8a3f441f98fb68ffb13b43d387a90e924a0c3fe86b92c42508e52d925b14d11ff6b0484150ffa29b259bc6950d3609a4136820b2bde009418281330912121c30485450b792cce59b8b351666131ca115635942e27ec15e89da96572cacaae8a72ac67187cac65631841e148416e9374ac5f236c30888deab5b0714ad6562d83c658ae09c93d6ac5327ec0f18a6aac4f0534ac453c98d6a4f22b12c32504a20c72b11c6b52c43064c99a813913f1587e10b8544ac3b08341048292ac37170c2c98292a76f56ec0cad3b703292d8e5b1844508762d825b7ca47057a2a521ebcb8116fa2dbc5378b270d7207a41eb5615ac2a2a3ab0cc5070b85585e5bf8a710df22de2b0ac2bd14852d3e0b58169169d584e9fe876109761d6437787dd2b99584630c86eeac1f45fc8b0917187e645c2b06c1e72b764edc0c553b983ce4ee4add559f8a26567aaf7c6a30d2a1a8434695eeac170d0c1ac5609975a50345c056078b220f8aabfcb7b2afe2e0ab02cbad16fa0af458b560396e256845335601a81a55f45b855ff8bfe4abaafecaff16ba36345b455fb8d461a84afcc0a30142077aafbc44708722522afac0090016039aaf9c12d06720b82af8c98928ca25caaf7d2d504710c0e3108302abdb2e0cad08a6c8aa7154c2ae826aabd718444f055e9943e56844de55e788aa4d8aaf2ca012b4226ca9dfc1c3277d578e2c8926cabc3049c0a155df91a610e446255dda56a186aaedc48108da3352aecc1ef2acd1e061ea814d0f01575e0f181392b612326106820f119253bc45c55d58d56132497a55d389964ff2ae8c43909d9573e3579592ab9b182c31a55a3838a568aaaec13903c61aac308955cab97185c30453a381b602349d155b18c7e131c0b595b0aacf184435a9566ab9324bc49686410c4257228f6c4c102d647b2a8bc14b0c4207bc30894e501ee545aae4d4e10f6d571e35a959095d7) (q (ReplayFast.packedGroup 6 0xb4ca264aed95da557458c54f7962e0afc5d654e7934e24844b5955d127152b64b282bd13552c8e3088b22a83f507c915548992b6258449586bb28ff04e4a21d589036e5832a11c61f029a508c4c2893b0d6e5622a11c2bd0d6624c4ad38636a83f25bc49e953b12f54fc658790a1a7e225727d1d0a11f452c3e58782bf05762db29c1c6b503de48dc30f80f7270547c62229522a14347c416390a0961f2bfc1638b0e9f473e8c4d153f193020af44cb53a793f64dce15d89daa6db2c5c15d8b7ca5a727fc15d89dea3e32dec15d8b149a9b35348f88b8105762c6a8f8d1f125a535366a689a8a48f1ad492381f309e61eac3ee9371264f279c15f89d2a48f1ad4488936d122d48ae50e89df057e24927ead24700fd0b5e7ea82d712360af448a5229930a56ec49d50a1857e2c024b4c63726e2187c4b44fd593fa248c15d89dc9f9b276c50b82bf12413e8e4af82bd130535368f88986999b09dc90c8e26803b003c00e80c498af0df40e2831a976b0c7c1a282e096e70024a444b6f9aaa0b9a5a7c6950d1a56725a6cbad1766133454a4b3d934a26b4266893c966f17f49574b33933a2e8c15f8b1280df02340374b298d562dfa593c05b18ad2c8e09c864105f9297635186a10252547a529cfd520b60bac8a84a4ba3163cbc2069164942702b49044a0f8ba2479a20ac6b706e50c0e23884b480df01bc181810f082a2932503d26724d11056181806f0d1a292c181810f2bce01bc148810f277e0c9414780c10d2a281a181d5e708a2567c21b841500de1a543468a0f06a207ec5da835317560c0c1348209042a0a44962810b01aa513cb038a6114262cd450b8a8f2aba2eba509cbab1426287c4dc957c9427539c0f795550f524a0c5094303886e1a8c350821b2cb657bc06b810b03be02cc0b38303166a285ca968a8e86071ad452989e7137a509c1814a538d6a539ca1c81ef2b222cea507d5e7086e1054b049323141e0d5cb324a0f941e27f45368b7b0996294609c9592941f5034b2f441580de10540878a0f149b0a441364a0f80de10543468a0f14972ed492e937301ae5902508c55b074d283e0378415021e4efc192828f0182579c34a8291140f09a4109822906860d6450386950d1a55cc23f84850ce5281e08780b9277e56b40448a0f1422281c1e84a0f84d2082c08780b9277e56b4044838907564dd459b95cb08e258e2503c46f166d1ff602c8be322cd154e1fa8fbc882b1144af384150aa601bc93e826d077a0a44a8e4415abce1144b0c95b3077a10dc03780e904761a542d1869b082a07dc1a880c12c920c94962940501aa283c17d960724120a4c128962506ae36e4926861b035a12e425d87fd0d66281cb1a940d1f45281e5039651149618448eb4a4b96fe0af458c4a078d6658040f792f50c3e514c0a687ab271a1e4c3ee802b093218dc02c85cf0ad601f45f186d72126485469747fdac0a58f4a0681ef170a2ddc2cf8fcc882b579c228959f077a10dc34a868d0b4610540fd8bb506a60d143fe8209042a0a44962810b01aa513cb038a6109b6281c52589b92855292e35984db149629345298a7514ba510c5434a4d83c62ccca70955d0e9a2e9c9f88b54949707bca9487a70f521de494194e5142628e45268d8d14a1284e265958e940f507c5258a07142628849a489be94c3119c25c4a4b8d7207bc5258a611532190493a9400949752b4acd8b3c8ffb579c22895b305c6586430d806f01d208ec13495ef0012014400a814318ee50d42e792490f03419439dcf7505de406220ad5e708a2567cad983b1077a10dc34a85a30d361054108961b258a5014b1282d1291a1cec59186b3164e0b9c926801b2c0e12e452587fd14d62c045b08b7316d6078c1b184e501a61e023fed6532aaa1eac3d387dd0e921ff2593d5e716461144ad983bd069a4abc59395e52c692c9e5938a6b16fe593cae24b27964e29c4b3493a6964f4eb4b014b23ac0a58f45b7813913c7132cb23473b8d7659ac1b993450eb258d4b0a873d02720bca20ac3252bce1144acf83bd086e01bc35186950d421a342d1826904164b54114830b0b86164c14980b3020604249ba81df0d4a059c0bc963b0e761acc20a874f0fc2278c525d6351366132c7d149e38ffa29acaa18b6a8ffb594caaa87a70ef257f4a2984f902720bbca114677ab9a31da20ac7af0ea61dfc99395fd2a4e58d4aa18a6a85ff0bfc2ea85cf1d650bfe75885d11d7d01beaf386a30d2a1a84346869b0ace33ac1e4858107860edc08795ad277e02cc060806f04b24f6c50882ff06b2105466683192c6249342c884b90cee1ff44f189fd168629b4aa28b6c93c7584c35b965e8e7758145b794f716ed19deb0785d122ce0fa48bb44158436043c06080b32bde035c08981e1082a19dc5bd89fd1702353459246778cee584cb2a96348cef5814ae98b6e882b105433b86b30e7658d44f189b3088a132c181473b8d6648ac5918a4b088a556233bd63d16de2d14a9d8b26882b0af45948b4d148e132cb0242ff869a0bfa1ebc5ff05c90bfe34d83c9021e56b4037820b04b2579c1db8a1107ae02241e185810ace0bfa1ebcccd06320b649ba42ff8d1a4f6c10d810f01824efcaf7801501ae050c08981e105fe105433b96552bda35349fe8a55099a2cea17fc695051e0d0caee82d124aa124c25d8b4d0e76) (ReplayFast.packedGroup 6 0x4f2453355c183e6188aad2c6190a8956460f9959106b20604b0b959f8992559aac8c1f30d6a13cc3d9875f02e155d603781fd013a02cc3f992290b6a4d140f986b509e61eb4374953900e209a4192830b2bf60312a9cc1f301f254e406680cb13b1556e0fa84f2a68b48a404e930d013a29349149345013a556621b85e2a68b0a4491493452a1e0274986550f864a02ec91485b5013a01bc134822901ce0664134830b0d461a840cf81dea68b01bc3f980b32ca64d144989559123552b60f99344a48f52b44c452298fe60274059806f0d1a48a41a8924706fa0a441a2835303c209b4038950f1f3a111ca9cc6b509e650843d681bd2a71543ea8786b52ae9522635a84df2aaa480ca1087a7027206f40db892f2ab624fa923d489088e48a4a44831f2b3e1fcc03781f306a21ad492395a5137a56441a98a1eab4f2dccb2055a586a20afc2e789b1287e0d4c4f0559f86a21fcc22381f301665394acf82bf2ab22952acfd4e503e6556451c5489a45201bc3f994892ac30d4448881e90d6a56441a98926a9130c7c1a89561291156760f786b52b223a144b8556183de1ad4222893b12da538426595a4a9130c7c1a880b303de5394aac892ca4531fcc03782d703de48a4a4484472aaa1eac3d487dd0faa4d141ab84472ac1522635a80b3291148a603782d70fe6567403782d703de1fcc35a80b3245155fe136826700c257baab0cae92ac255faacec3572a4707bc35a9523130a262430895d50b3e1324a3787a90cf6560e3ea865eaa4755b4a565489a4b2508c223943983de556292cc2c7057651fc52246cd8d9a0b1c92c5229a91250e49149447888a2612914c2bd245224ec3ae81392b121c0ca23543983de1ad4aaa87b30ebe48a4a91955912614e2e35a938b2871506e4c389ad283655ce0fa86bd2b055546264932eaa6f261ca9a893caa0301c45264a57930e26b459e81f50d7a1f943ae87af283613c23f9c06f0fe62494969844713e20d4c51049f186a226fc35786fd068a27c23f9c06f0d2a1fcc52b83511a9a111c2d885b524da510c1ab82fca88707bc357956309922c145b284f10f4e1de46c68b77270b05dc5d5c4d5096d295e9c28353013a1fcc5d58447270a295c18f93e985225542986c3cb0bc5295e2da93e70b6207bc26f809d016601bc34a8b73003a49b4af7930d14f221d45238a9914ae0d8c357927502962c9427880710f4e09a43bc86d3042e36340b392ed2b822a2a986c13926192eae9c287f301660d4c0f7959f17554e163f981ef013a02cc0378d4d23e204e42f1843727094e0ea9b87a8a61b132c908c1ef09da4fa498651f194de0aec52347f380de1fcc1a88d4d130e16d4a0d956306ae26b23f9c1ef013a02cc037893d23e21fcc1a985e3135a10dca8847f380de24f48f881ef01660d141a987f2a3e304e4059806f130e1af4a214b25a42213c217ecb1f05762e1204ec5832ae61a3404e91f106fa07140f08353068a0d44059806f0d362c947e694f727062c545a88a8f175e05a409c86110c82062c17e86ff166a1cf4a808318a7070afc5218af7163204e40b4818b099e18c2592d5730d1a02748f8837d03c20d4c1a28351016656745928f9d8d6a2e844de89ef143e05a426686410e0a3e725d0c2bf089626c44ea86fd13c12c9635a856727062c945d0959115012c9635a82bf089654a4aa487ab164a2922aced57323e20d4c1a8806f2b3a48aaacfc2bf0896291ca888b1e95e30afc578559d97561ae415f844b2a92291aab9c583013a47c403780b30d1a0d441a2835306fa07843f995731f9a268c49c89a702721acc308958f97de2652ab9c0b30d1a0d441a2835306fa07843f986b52ae655d649d9591135555ce059868d06a20d141a9837d03c21fcc2b384450d6a529427995730f562c9449f5573ab42266a3f9d22b1352269449e897b135a2cf435c95110ba21fcaa9dc1252b31529635a94a4a3e301bc2c18d4d2a7647c2aabc0e714b955166aa9598aa77160c2b3953b05ad550e0cf81fcaa5b132c9c45523ab76547e15e892aa3e301bc2c18fa300de160c16b8d4d0ace168ca8f90a1130a07bca95861f0c6e1f843d791f10ba213caa8fc5830ace1d84b098759295a2c963ee86110c691b363668b24a84729b4576c2bf14792ba65c182bf160d25a6310949a92cf0aecaab94b092af259c4ab896c8d9b0afc574409d8b0602720b8c1f108290276037809d06a20b5c6a685670b460d2c1ab8fa32a5a1ad426f90a10c3e18dc36695f10fb10276a11831f00de02744b485670166168c1a2835302e23f34923844b2bd105c6a8f8aed057e05c4547551f83d61ad49c1951f057e05c4540551faa4628fa576caed148525a60379423063e02742b380b30b460d141a994e70d6a25a43f087d90e061bdc3a4951f06c6550c48895a1124d550e35a84df03de5154a0fd5c9127d0276059941f06da0d141a983790139507e1a2941ea84701bc6a6856701660b5ca9d856728465222a9dcfa32a5b4e0c5875423a8464282a95c6b70d662612a93c821057a204292cc2bb15dd255e15e8956965f1884a6381690c820b4c92c87d882e305c409c952b165e05a43088b58a9c728e451d8a4929c628faa91c1392a461844aae8aeaaa472bcca9d8afc813b48ac04e82bf148e2bc4a9d8afaa8ab078c09c9454aa3f24ac4ac895712ca))))) (q (q (q (ReplayFast.packedGroup 6 0x7860f0835706011d060a69233285d0c0603781e106a20b5c1808d4d1f461d04ab693e88e831ad40f58351058e112c57495550f561f74308942f161d0c060f0835700de07841a88d4d1f460d44a9182d683c301bc34a868d0d360c043a0831f06fa0d141a981e10386071418c82d1249a24dc3a6922b1f9a1ad47ce8ba101e626f44f786fd143d1d363a6895712de0afc54b8a5f151e184432093ed097612fc25a8a8892df290c5249567097612fc25a8a4092af502454a474d8e9a255c09c896f16a22ebc9eb95b1097612d4599496f8d6a274a4abc2bf0272255c58c8af70c225354a2649578d66112caa4474da9ee04e44ab8b570e9a2eca4abc2bf0d72112c57d86fd163d24de49b922b122224644938fcd0c22190426693ec926f24dc4ab896f135656844d14937927a24fc49c9567097612fc25a893692df255c359813912de12ec25a89e3134e56c44ce49e3ab3613044d0496fab26269c9eb897692af25ec4d68b3d2c551d063a0806f05ae25bc4ab8d4d28463e8c99189d3888e55224b7c95700de0b5c6a687410d6e0aec522932101de49624abc06f05ae1d041639423027235343598fa30896480c07794388e871aac93d474180de1d0449d806f1a9a0b5ca9589852c4e42823a0c06f05ae1d0409c89e31f451d06a8f8930860301bc2d18957068a0d4c4b783010e824c9c1b086210e8626f44f78a1f05a619043558e848e870afc4e947418e821d0c52a8b3b2b422cd23a1c1eb0d660afc51c8af30272184457547418b460d843108b2315e22a5c52f86ab05a61904a9887410e861d2c3db81bb06652bc65788b592a2e2d42578c13902962bc2591c5a30d660afca7182bf2aba052c57e813915e30b4c0b480eb2a6219fc6e48740860348ac1808af116710c060f58301057e2a545ab8bb302720b4c3a6cb4d27ad0c060a58afb148e2c7c1698139289a03ac3a68683060125be2d1896f1646248c48b89111232249c35983610c420b4c3208e85a89a1d343a587430f7606fc66e4b2392de2c8c4b6892d2b3a25aa591c96f1d0a24ec4b08979164626aa742c5a31d094c362cf945e9d0b25bca7386b306c2137c0f78e85283d25be915896f127a25ec4d681e302720b4c59e93d692af01bc6a682d70d9a4d0c986834d03d6052c4ab94230272057c378873f2a620b4ca66530da68601bc16b8d4d0d9a07ac986895715d14d0e03782d70d9a35349a1834d165e052c4ab8931280e25ca9a1c6cd2a56491c3108c732aba24c2986c6ab0c4231ccaae942292af1884a4d8567029653ec9a1807104364c32366c6cd12ad2ca617080152aad1fce4f082bb1401051e5b38b07087a543a04ec14706a21fcc037809d035f27ec9b98920813b02740d785e30796051c1ab81af013a178c21b8147018602ec03787f306a24e2c59485b10b6a49b434a938528aa483c1488199033e09a41149574ab230aec58c934516194e164c1895f131a269ca0e875d0efe36349c2899ca8ab233c15d889aa717207c44e82bb11a54c36192826a9653051c04e835105224e2a589c6b716511c0606680cb161119de9b689a4854300f40624147813a06bc9868147013a293418f809d00de2dccaf78271852209a20cac64112ed051e3f98b1313f606bc04e85e307962c4c3f981af032a29ac09c945526da16d45b080cd09ca027403785e305224e2c46888cd160207f40f584371aaa56645b980b30b4609b4134957f0436084cafd9575018a059c013834d03162d0437f86fb0e0203ac3ee872b0ef21ba40a3814d02920a849bc80f904e2001c33b877528e52c4ea2a87f30576276ca2a82bb03e206bc2d885b524da1fcc059869526da290c35b8139276e583425d84c502ce12dc58953b782724eda0cac7f3032a27ec0ca87f314d61fcca2a936d032a07ac5bf86ab0c22558609c8bef16d506563f99455016607c415d89db1486065458c545580de1fcc05995611306248449c8bdb082a1d643ae86f50e065152abfc26d061609a2abac6a30d4257ecac2556180de1fcc4d25559829a4e620cad41d0272133c0ca4b8b887a2e2aa9cc5d50ba247aa9a2c6110d5607c43f28c2d285d2cc659894c6835f06bc03787f306a23e8a0d7c1af06a64d129c5c3252afd496635b9258965f07b40f18930835f06bc9c549d3936227844ea8b2f13a54e2e03787f31f9948a63ec94c6835f01bc3f9922927163554acc9345035e2a3c5d781390c2255742678b35063e3ec42408faa835f02cc15f8a43035e2c629f4cae905762c729c5c06f0fe648a40598fcd134624e44d381af8272133c0d7534580de1fcc7d15229a9ee26923f9d38b088e48a404e93e905224d1418f938b03e60d4491485b50fe61ad404e80b300de13cc3d686e92a7201c4ad3538ba4520274aac938aaa0310e44c9538ba45202749f48291268a0c7c3f9809d016601bcab0835103de4e2c496951106a625c29e4c1f32aa94d1604e92290b6a4d1422393c903e61fcc35a80b309e61eb437495012a714f2614893c8aa1f2d9c6c68b78a79302cc3f992290b6a4d140f986b509e61eb4374953900e2543c9e45509857654244d853c9852202cc3f992290b6a4d140f986b509e61eb4374953900e201bc0fe809d0d461a84134820b064a084c114830b2bf6039c0ef95750b62011c008816701661ad42d99591281a569429095c11366) (ReplayFast.packedGroup 6 0x1996abb86648f7705ec53047518aa22c9a3a7c44517211d2e3a795ba8e8702d49c447398c223a5c0778f328e6b1d0c3f2413b8d6a04ea397c4c909e11c0630886878d6a1f2c27c46778b22108c1ef462382d205c622381708b1b1a8c35085930512284c05481de88b70d7c31082d30d0e1d1c3a8833399ba06dc1994331a7d20b1c57441e189a619ca0b8c1f30c4505767a4942b0fea103c205919e813b10e440b406f813a0d5c03741499b1a4fccae841478c221d2ca0e406f813a0d440f0806f02ba051c0a487f325a61cbc32093650d5605c44fd81f306610fe697d92c882e31aac15d81f1082a55444ed4149924e246c490892526ca1aac26481f5265e10520a3c1e126ca02741fc814906a2051c49b8b1303c205742da85a302e22d0446688d116c20d7c17bc07316d505c630887010576507457b8b090eba1d5c320877f0faa4b242c68660828f0fe4223809d07f20524a5681eb2aaa1e9c3bc835103c216d4ab686b50d2a168c0a38b6702ee3e841e98baa829307ac04e835103c216d403786950b4619dc223817105ee4f9c0a486af09920f4c9fa84f087f302741a881e10b6a01bc1fc936508b62624ab6898288b71a542d1940d134e257c4c69385283a034c1e9845b0eb90fe6a0d867682bb0d2c04e41498cee111ca218170813b05741a9815d03c201bc2c185e3086e02740a492d30e7207941a6872f02d20fe44fd86b50c4702d431143f985761adca8489da829324844889535123502760f0815d0b06178c21b806f013a58742da85b30b62168c0a4884d07f21cd43dd87e914d6299435a8fa107a60f54534884f0a42134c5a7484f8d2a085c1498a1309a612da3f4c2bb12ce290a39ac1390e6a553c5a08b6109ca03ac0a68b6a8e6b04e415d86b729622bdc0b480b52c190fe633b91f1099602d409c9210829307842c185e3086e16d42e2806f04762cbc3f4884d029224e4a588930829304e41fc8983059e1ad4a3b92030e6a132c9088149005254621fcc1390d6e56eca58875d12be26344bb87030efe05a41fc484d869a05723f4d5370ced1eee43182bb10b91d3e267923a8e9730b431a4743985a531a39cc9b3057626c2397c9eb0576275237ec2e100362ca2309c2d303821d3ca26458d87ee107217ecf2b01de3a3a17bc99116160aec5b2417185fa26b20aec1e10b6a01bc0ae817105ee286449089bb1406276c38081e509ca0d8c1a28a1b13761a5434685a30d3627b40b486410b1a279418f837d279e070c0e287e906324b2492684bb096a26e22c6c6410d56188416987bb0e96513217bc17103c216d42c6861305ee10f453a461383c205740b8858d0b6a184c37e85a305ee29d4521886d10d20d8c53f80738c3e053403942f783c205740b8858d0c261bf435581eb0d1a1a6c09c861117de1cbc18f837d068a071418c82d105ee1ce43a4944d16951cbe0f0815d02e2163430986fd0d5607ac09c861117de557459646fd952216d45c684e502720d145a980eb029a2e6a309c5b5171e13945498139068a2d54075814d173916360b8806f134a269c49c86ab027218440f1958e82e305740f081710dfa163430985b52b4226d430886af2b6a1eac3ee84f9136d184e22389f08b1b1bf40f085b50b8a28844f08a09088e0d8c06586b5109a213c346823b0d2a168c34d95b51f421e9c1e987490b1a27a418f837d068a070c0e289f306320b44926925b097228522c6c6b52b6a1e9c3bc841f0f561f747d084df0c424dc43da86330a9a1634306861327951bf60f085b500de24444928927123a1ad421c86fd068a24620b8c15d02e21cbc3a184470d6a07bc34681e10b6a1a542d195550f561f74ad086112a2e50bc4998fa107a625bc18f837d0386559c25d84bf096e29f24b7c1ef2aaa1ad43d587dd0c2250bc52749338c2250bc53947438e5e1ad40b881ef0d1a05740f085b50d2a168c34d84472aaa1d0c3d38a7b0e923e841e98a59063e0df41a281c3038a298c18c82d1249a496c25c8a8c8e871cbc35a954902e11cbe0b8815d03c216d49f3872f088e53fc52383630b6a53fc53c86af0d2a168c7d083d307aa2a2c3a1814d15051d0e0f786af09e61e9c26f89d30da51cbe2da806f15322e4c1a28b5b03de02d4a96417182ba0db40f085b50b8a01bc11d82cf0e5e1b1c0b887432b4224ac49980d30c22557c35a81ef0b461a6caaa94e50f561e9c49687dd0ef20c7ca178635083e51cc1a294888e8716d449f81392a021ad40f79477029a266a0b8c06f127a26b459e81392b9d05760f085b500de1d0c0ae93a700de07842da874302ba4db458989372b2218440f5956114d5057603781e10b6a1d0c0ae896f0fe605c44fa89b30882184469587ab0fba2762110c05b0441276627c89f682e30aec0b889b113b21d7422087af1a5525be03781e10b6a1d0c0ae86b512ae25bc4f18a652b6a18443d587dd285e299a4f1c06f03c216d43a1815d2ca6255cae3896e93a7059caa6496f8d6a594c5b38a71088204e4a3b814d16e1255e22394ac82bb594c96991f105fa255ca0c815d2a21255e26686af02724edc07994128e871d0c4c189a512422c4c49c962713291d0eb29874312362444493891d0fca1d743d784391a551d0e3a18931131256844c347438d7a0dcc3ae87af14ae52c4a8087432abd24de5bf874d85762c62180cbbf0525)) (q (ReplayFast.packedGroup 6 0x2e1c47781bf0d2a16f4232929d0972073c21741bf89c6137c5cd8a0b09ca2e1c1cd844d086e1c840e381be8c9f193c3298520873710ac27084df09c62e541ee88ef07360e2c2268063086e282c5cd81bf0386071c93385bd0a420e8c21941bf89c6137c3418b6b086e06fc0389361132a112403c8b9927222b3a341c683036a19e427184df086e18dc0df87e300e21d7c1ba80f726c2265220dc0db08650e6e3b8844d18b6129420d83c3073635b41ff8ddc87371dc42268c5b094a4a7420d83cf07864b3c3c1839aa59f357491a8be487371394271839b073a13d4000805925fa2f7a20dd29d09ca138c6cc8ddb259e0f146bb853325fa496c000841aa59f376c94e8d9909ca138c5fe805924b6106e20d839ca53b0eac1dc83b717fa35dc6ed9235805e32ee29992fc837f1a0c0da81bf0cf248d2641c59f1af9113621b8567089a173427184df0bc62e6262dc4e109c6137c5ca4bbd808e029c06247838836496a226c783177a1e1c3b792cb08992ef63b8925b08de37723c1cd7d0ee2149c3c192fd24b600bc3c38c010ede4b2c1dc8d9a8f070ff46ee846d1bd9018e1c98062889b0eac6cd40638a0e1dc427284df00c62ef46be840707da308c6b194831ada496c3c3878318b635dc29e8c9b1976320c2264c5b8ee2018c5de8d7d080e308c28383ed1ac6520c6b680a724b606ac3c3878309ca137c2b385cd0a8a11340228c5a997703a405381ab253a03125dec0631ae213762018d7c80c7018c26e452387fe37b226ec3ff07fa37b2215c4e509c6137c5c34063880232ec3b8850d0a16141c29184dd25f64b3c97e925b004e00bc01c87870ede4b2c1ff83e918fa366c5de8c011b6a069c03180a724da0094090842aa59f12ec28383ff07d24b3a97dc3ff188532ee3b883ff0a4632ec01d92fd25f5018e27284e300a2018c1ce8d9aa5f70ff497d4cbb997637da97dc40107d24bea97ec3912632496a97dc507259f37b46218db52906377265dc53d197510ae01e92690856029c25481df020a031294ec04305e2318292dc5ed09c2138c22e5259814e0092641c5d11a091dc63b892591b051dc61e18dfd24b6320c2378de1253a1dc436792a8a59713942719484a5634c64954c4e109c6047422f529d89c60f141d58c0528e6368293dc6c728e549e602c839ca4b749642438d82a4b30ffc700524b805a0314074924aa4771c5c0495237aa524ef424c52338d7213c2915d3390a0a4d6290ec1f527bd48465df8720a40b07ec9d151f383d601e491b4d9f8162367a805d1f304713e6e80582f105da3e6a901c611124d47c609c80b52729402e7b482ef2015467e9cf82e2a27b0bbc7f950a39fae3ef41f88fcaa143489484383e2a13f48741d2508781ba488283acfbf05d64512165d50b0595410e2ac82369f9b1aac3208335240a198a14fc5fb0bf21a9a069c0d3053d3e7e14793328bb316a422185d89f3b07c499f80fc9e9b0b1c9a04f498d7207cc22584f281073b141778edc8103020c0008080954b3d24552895105762b0a2afc55f0d4d3d267a482c7057a25027a4ca9f057e251a7a3cac512a60b1c5714f37847a421a159c20b05651f4e0f887d29e5307c41ba4b3da1e62cf47fa4ef58d62524ca0e4e858d2a1a242f04e818aee15f43244e75a1ce43c420490f49cbb1a5434485e49c7312ec277431786560c5a2bfc32b063115e62bc857f0c9101d603a8c3e9bf301642e78525049e4b3a6e4c1b9083933765118a33057a28a2616c11d023644f24b7cba3175e131c547496792de259a5d5c1291f3d2e8615f8df89517164c5454a158a6e2852589c6b516252cbe0f58b2e97271acc9914b5b8b5e4de25acc64f2b152d5e326934e969b158ca764b4b8b224a721ccc38307312d06355946e967b09048354b39880e0fb479443ef9e8e0fbc1ff840707da3cda596cb2d16672ccc1ff84071e492cce795840d22c12cb68bf916708023cc2594c3ed22bd2c9e1e785e2964716441ef43ef96460fbc200919e96473cfc1f48f4c95e7428c5794b0f80c227b2585c0af095a060a584c405081643f2565cacb09fb111427e4af39ffa446c120907095e311540874aeb81b2042a52bcb6527422c122aec55d046525be4b782b505862c523e8c6b90fa126de52b89b692cf259c5604ae9939a271c15e89c2951b1ae498584f09517157497e4a899cd243cc123906a94fb510453cce77049a4012539d0a524f23aca531c43b17191f4e3e993408fe707d43f94a619582079c51847f383d228a23e9c7d30fe5296602d92a894af3fb472e8e38949f530403e4a418a66418a51cc52b23d5278e51c8e3f13c63a4a51cca391fca091c8134a39849a08fc8434a219d4e0fa41ff8eac942b14bc294906094130fa41ff904893e714ac2988537236527c61f4909e93db157411a49e9a0a60fcc82149e587e63fea4f1c2411ca5276612392b093a717b42f78e80936f26e473a89b71c7526e64dc92cb1fc126e6126823f20e926de12682411ca126d60f4938693230ae44eb496f96f60ae4580496795ba0af455149378b7249a4502493380b2015c77a491d80b2015c84d486d80b2015c837485d806e38aa427c52f25351fd61f683ff21f51f2e3e587f4909b3cc41f79176902f1114b2c47f5aca658a23f9c6bb0bb11f463e884ec8fd307d435e933a8f97594c0f681e71375) (q (ReplayFast.packedGroup 6 0x1f46222859f0fa13b8e77194f2a6334c642315355801a002c0ce8182a69f0b1c56053438d6a05c299dd33b15b94cfe22985e29f370c6c34593da9b6710341fa8db28b2f13340f49354867f165c19f8288979f3e6c5e74879910a21e415e887ea677253c15f8aa2a65f53c4494532790fe202415d8878a64757e4ac2530d93860afc4894c698a6e31a250aca15058a0b0c48d530ba7fa253a5c1c9ab05822e0a8fad30b139945368fa914ca09340bc81b83e9209140be1ff83ed205d2f2698b9607261916ee2838bc8850f0a1c2dd933ca64324ec15d8a44a61b4894156530b92460b044fe4a159226271c16389cc93e727cc50a90370a4a40d297ed2fd0baa537297ed1a50ba246ca5a8c33316a13d1e7a392fd058a0b0c4c352fd93520b045c052fba62e4892967cac315ca53c466e4cc7954e0afc4a94005852e162c663800504ed4a7612e946ca4b3101c7794bdd97ba3d745ee92591ea5493e1ff924ea4b32f741ff8f3ca49f0fb48ce52498f76136a7f3d2491fce091481a5249849608f48484dad8a2e36b23f3c7e724920adc15a8984a49325841608b02a45310f456451eb81b603541f14f379e6e3f9412290269e6f092c79b514b8b6e01ba89cc295169941d65a6931b25f13d6e1da85e2898307a426084f09c3b1afc97f4df38892502a6f7d0e505d63e5a5e7cbcf20713766228841a9b8f0a0c6d8c655068536b613f87fe9b2b48849ac4d679ace1034203913b0792359c20690d9228210342038d6722760ec41e59139083239f2392c7250e620b323b9cd490ee6532a20cc029083135ee2ca84a707c935d66cf931b07c135ce055842507c1359e1de8407081e11fc8a54d618d8e3522646c22305611e760a58c8d2a61199e30886668efb0934a8d46478c8e25541638ac68c8f0b0c162898889470a5c67e41b3852e532a0b7c3d50c8e05bc6c384a30f3a06cc3be841c9407088c19540d181a2285c21d8a0281a310e40684d5b897a0f542514d3d8c4a30e2251c4f12776128a3c5c3f30f1534c69e287ec9a4b0bbc8034d158d5a4c32681cc33052533b636093da99cf015c65ac52917c532be11f8e6899330afc2d58c918d723d24225949497f32fe47b08f4107fe3d5a61cc32b0635308620284031e7d2fe65fc8401081a47925fcd1b7080e46a25eecbdd080210348f04bdda366101c8d2489787fe225a5e7c2111f3641d25d4c5370a564592577c52f0a5214cc8f54a418a52290254dc401081a414a393c50f0a0e161228ac5130a1616121ddc5150a1a1612159c20d056509d697685e0843f32a410f421d877630841488d0303a22a6c3938bdd0486015c1dd83b31a4a35ec61c8ce70b162ea464c8531005a08043878723242a09d4169821c95370eec1d98d251a0630e45d48d7b06ce1a8c348836906d635d42f085cf15f20b4c57747278e4e340c61c8ba906ce0dac69e8263153a30e41dd83b31a4a340c5d4836906d60b4c54d47278776308468181d1047a0a4464c43bb9872340c0e880b305260eec121824517ba30cc6ba43bb9872339c6bd8d03175233f439386dd016607441dd8bdd1922015c5e743bb9872339c6bd8d03175233f4392871b03a2389c6ad8731077635d42e78bf9059930e61478c2106d60d9c5df8d6107f635ea5fcc0f3076a359a5d4c1d1052e339a44bc38f0fee10041fe8f5a80eb07b40f889208003000403a8db11872101c6f740759b5a37bc1f680019b8e0ef46b98001196a0f245d48039187e014c294838107221d8c5fc80751be634c470e8dad293e33b444b8dee97f30ef46b984e709d22fe404883e1249d2fe61de8d73000232d41e48ba9007232bc1c082030d8a52ac02d8d9494b3081404b86c49317080c52c441981de37e2000c98b187e14ac6ec80010832371c2ea8d148833262c6ec8c3f08324b3c6b984e90782115c5fc80e9245249224c5d2cf078635ca20cd2cf1ae6106429583c3187d10662e292cf1ae649640008c3f077e371c20c8bf9005a48a410087150dba01f407b8d1488334b3c6b985c524b24a74000c98b259e35cc6d88dad00a615bc3de87c30d8e1c5c100809300022fe41d78d950f7e10641de8dc6a4b337649678d73078e49645fc52cf9316139c274928b249f36b470ec3f31bdd262e61c8e1d17f2493c6b9898b090a0bc46f9529d878e30fa4c5c3c71315493e61c840d1bdd387670e8df30a6a30e4927925984923452927d2290066080438a86dd00fa03bc68a4e1d9c3a30e2914c4e900ae0164a574e1d9bde10342428d72995f047408d8cae9bb330fc1258d149a6317bc2f68caf9a621d146ec4c5b888a48ca5cdc6b10fca1d64ab78756970f04742f684628f07011c0624771a49e09da39fc52b049a024c9ce8cae8d07273409c8a3286670b4c3108641066648a233fc6c10bc10cce39f8749066519e626681e927d9194e7a4925f1e9913767068e1d05da381a245c1fb278505ee0bf817a889b00f492c43038272280a0ddd3d90cc50646331938f0829018e0c88063090a11320dac1cf0605064603184df09c613845ca84d309aa29fc5ce848b0976182c33f81bb036a19e433187f10e06064420084071af9113622684dc8a47253c2248adc89bb148c6b8444d87fa13720bdc17b00490e6e216842f0d2a4f320dfc18126ed018e1cd844d00c61dc427284e109c6137c21b88f1172a) (ReplayFast.packedGroup 6 0x1474285861b105e212c450809d0d6222a244ec87d11f6240c25f93fc905f1474285861b0d561844417889d0c3e50bc63987e30ebe1d84422489d8a3a142c28c8513107a218e30886ab070e0e3463988a503da19ec432819110fa12ec24981350986218a417c611013a20bc44e889503de187c5a048a9a83a1d743d788a510ea21f448188fb097e4b7a452c023070e00441c681852a06050cade48918a3a142c28c85130c3e20f2440c0d9191921f626a936c8ea71dfc3a9843b07aa37249a54877885a113c4854873829a23e2432c61f10cd218e5f788ec90c3560c3d4483b885a20ea42fd0e721d60fcc87a485995ae206a41ac49b09b520ce14983450511207e0df84da902702d456b48078356490a3cdc6af23d91dee1a8801e827b04f41004743a4f61d8a33ac5370401165e2998be2898312ec26484bd121e4e1c47d42218aa2088207ec06f01f90d3e79b8b3c831f12f49d5401f803e063c0b7c389071605ba0c7c59711be063caef88c511a6165c46f809d112212f41ea8d8d27561dec3bc88bb0f361e9c1a787d70cea130200fc8d30b2e237c403938711961d0c059809d003e235c4488813097a2b5a403c7430166007c46b8813013a224425d8ad711a51d0e469801f11ae204c04e889126ca12ec56b88130b2e237c26c80b510c5007e403881311a6207c0f9801f0976027444887430292232a3a1c59711be207c0f984bb07160e340df8cdb11761d0c431401fa6ca165c46f801f00220d5c06248078cca23122cbc8330b2e201c32d962e8b2f234c2cb8863097612fc9c2483391a60e241c58437103e204c50295de903f10dc225844111ae20a4462480791a61abc40393eb103d19962da838b07121992414c38907164dca40fd58111a5201e1c5838d0c824de2332c44f0859165e1c48665100e165c68888d6900f234c0f486af099e0274448838b071a2314aef84f10f4e1ea43bc92830faa36349d088cb037e22ec99583fb28bd199646981e90d5e133c0c2865b003e0e1c008838b071a204c062844702ba13c426d87a9037e4a0c9c588ba8b2f0274448838907162e84409816f88a228120a7c38707120e2c8dc919107e646fa04ed377013a053c0b78665118a218c46f880711ae207c45d86410b3e10ec2cb88d2903f05bc04e814f0cca237c40388d726ee2314431838b071a06fc9a488ca900f053c04e816f0cca218c469933304de237c4039261263e22ea403c14f013a05bc33293772bbd199600880230286199443a884b0272243c28e850b0c360e1c1c688f7092612eca5189028ccb0d14332882b10a220d432086110cf22112332c51d0a16186ca1280110046050c1c3838d092612ec1a2937701663e7c332886510e621dc21d957d10dd19960f18139273206dc0a688bd11f223d432086ab0b3e19920b7c35311a64ddc4628439029e218c265834d1176201c9d9816e900f4ddc4628439029e218c265809d069a22ec22a816f91ae16a435c816f031f232c0b1c4d3270d053e04e80d92c920f2c963409d91b6053c0b1809d26ee0d44432886f088220aca72887482c7053c46d91f302c60d444154163831e058c3f7c35510e9058e0c7809d03d612ec3f787cf06aa219c42c814d00f2058c37a87ab09de21ba3f7c35510bd063e1a2818f06a221820c7c18f0df70d4443a418f831e184e1a88876831f12ec32086ab0c224b243f787dd06a250bc433414f91b647cc04e84bb26ee07944038345029e184c40f88a9114a1394066813906be05a40c786fb0da60534456481f8a3a07949bb850b0f9e4b6c30d881f00f2220443e888309ca03341af8169027256aa40fc50b002208640c280230286147417394348c27053c04e814b03ca12ec09c9367016a064a0a7c09d26ee053c066883a829f0d1404e84bb029e20cc3e792db106a05a4428864103ca061428e80230a16004417381430432212c30d86ab0c2250d40dd80ef1bde401a0a7d3770c260d140a781691069184e26f84e511c9053e1a2836103ca214441a86130a3a142c28c8513029e20f2407c69b0559201e1a988da813b207c1a88807105202741a293f9101d02769bb809ca71305a4a07482986a620a28aad05f05d645528f9c8db06a247ca47fc8ff12061ae448548ff8d661ad447f51c787e6471a8f9c01f002203149b251278d6615b48f950dfa1be449c1769000a70f0e2c1c68dae951b19042cb48db91a6204c9bb88c5087a0e2c1c681f3270e12ec46d88cb037e22ec54688df0d5e13c43d4928327124e2e05a932a951b2a3435f938b27654e2626a886291b74ddc46293870976204c0f9843d019a236c27893890f4d0d3e1a7886291b71ad446d5389a6ee23141ea87790f3210746c3867d11761f5c1a58862a70f204c0f99377118a10f4546801f00224e1c9b280c526da232c9c4938b87924bfa9c4c4bd26ee231435484f106961e9ca8288baa70f204c21e801f00220e2ca2488cb26da218c062954aa70b4db44654a8d91ae204c9bb88c50b52110c066838707120e2c469845703e61ae49c2938711be167c26483ef151a02cc2b393b116494e1e9bb88c5071a336c1a688cb117612f40b75385803e0e1c008838b018a0fba9bbc5c126ed4de645d863f037e232a9bbc3890716039421a53738b6a10b29b6c17727c14d961c3838b02b9487e072921ea6b35274926812d244d)))) (q (q (ReplayFast.packedGroup 6 0x27c2c78ccc90371b24197879d28c21a6c9fb881b064a082c104826500e220dca1688d89037147c107802104121434007835106a6050c30d8cc49003518434d93f70566229c41c94e511d11e76a06832e88b70acc105820d24c6239a197c6c90566238c3f788fd0b521394107820b041a18e4a3082ab103a10fc34d8695018e073c9fb8343115e22fc1b08843120207ac359845b05a642ec197879c8fdf082c10692628fcf1b24105820d24c61b2415986390fce1fbc21f88210882239a3f7c20b047608241dd8af28fcf1b2431c823b0412082c106800f11fa2074162843f260e49fa21fc6c905661f9c21f881c8fcf1b24159844b0886238a21fc43f10291f661de815c856703942e082b281f3187c07c47d79f2a401417590e282c304e403c81608d93226c3ec87d710b61b2444786bd0fce228c1a6888d2c3a05a405993b88fcf1f5c32d88a310b61b243f347d98fae1fbc42d401d803a58723ebc89b0fae0d5c26488a28faf0d2c4468357114619043eb87570faa1f623f7c4cb11351f9e3f3889909b20d623f3c7d70eae1f54263863f0fb34b2444f47d78d92223ca0e882c8d930d144468893105a05341a8961d10b602cca9f434f87760d3a26cc18109b119f697d932485b30b641a146658d6a4dc2309c5c12c0d17de0d3859d814e4dba28ec5370a52400a28cd11f1f2214561788ffc8a27274c74485f71d6d142e2a8898a83cf07a40f381e513051366107820d0cae0d0a260c7e715490e2e78690fb081a44521c4ca1523e90e1e299839086ff016465a435f995e41aa0c7c6af25e905be892878b2225058e8eb8f4f23420fec7a040f986be1acc07c414f8d9201fa0a4c1ed1e9903e62d4958c813b10e40c7401fa296006633f83c90fbd004600889030022053c412801f11d611040b7809d1142212c0f5801902c623ec2608148803f007c33288fe803f0044425814f104a07ac00f84f32b6a3d2421b837f11d5007e0b7801f0022053c41280190f5a1ba41c388eb0982111c07c80b50fdd03e6008814f104a05bc04e88a10196212c0f58389071603e407d8ad7111201bc43b43878f4e1de4008816f013a22840a788250032058c47d84411b1905be0088903029e00440b788eb104a503421b844b06ff20a4485416f8022053c4128903088250320a7c0111206053c0b788a1281a02720b7c0110032058c47d8389029e0d4c00f86bd2ab61e9c3bc816f057a242c6888d8d11d505be0a7801906a6007c35e955b0f661d7c008884b03de0dd20a7c01107120e2c21b8a05087223aa07ec1ef28ed004630986b5002200640b1851d0a1614641c38513071220f4476837f11ea03f40b783d10ace1454222823b298a1ea43bb84d911c216a41ea8fa1070e11141c5838907a2159c26c88e107aa46641f7814f1d4e02cc02c87d70b3a2f8a26cc38907164ddc50288951932206a0b7c8f502c623b421b94c50f4e1e6425e867d09b2219c3ec937702de2254409881a8fb323846c3834d117919f61e4867c8faf12f420983d50fae238233ec4bd11ea0e1c1c5815d016619f43ebd37702de216444a467d871623d447083d5239e47442e7911281fb0f2c038801106fe23d430985190a26142c28e883d03de00640b188ed07120e2c22294c50f5a1ba433e88e126ee2814217842d10364b6c06380fc8cfb1114a6287a70ef20f549a68643837a50821bfc6130a32144c008850b0a3a20f40f7801902c623b440086b506fe0e1c1c4838b0cfa0f2c41488e1097a512421c83d525ea13648dc91990f4e219c1e784830f321f5c8e48fc50c8a190c3a1c5291b221534961467d8c26146428980110a16147441e81ef0032058c47686b50e8612ec26c92f510ce1eac3d3816b0fba1de43ec843708aa113c40d88e1019a0f546ad867d08391f660f786b5070e0e2441483d111c2159c21c8d5b0cf618da3a1c16311da0e2c3a18829289223823a1c38707120e2c22783c911c212f41ea91bb23363aa43a191ce8c270044478438d80de10b21aac1f50d0d004600c80110c2621143ec9387108212f41aa93fd003d008e0fb80c115d5004630980190fb2008c1c38011071a050c41584930c1621149c388410d6a20fc3d587dd09f11f663098019097621149fe8353003d184e0a6861f0032184c00f86b72c4e07b435b8387071a0dcca5087590eba04d43ee87af0c66182c24984bb09b24b7c43746fb8f5638e2309c35300330064483851d0a16186c00c890f0df61f6425d885110e61ad40f792f50f561bd40af81390c251f66011838700220e34249877b86a2050a37dc019121e2144439851d0a16186c1c3838d003e1adc0f6837329421d7409a87af092612ec96f8906803320bc00c884b108a2244a6387e10f5e1f64355836307120e2c26f95a1105621f4420863f097e1ed427585a30b5e10dc41d40198a3a142c30d801910c6007c37d877b03de0d4443247438e861fb2432c6ab00460e1c008838d0286219424994c7097650ca3bdc01910de1dec431c0190a3a142c30d8863113a21d200cc51d0a16186c00c801f0d62229200cc51d0a16186c0088023030a050cacd882f052a22a400c89030022008c0c281430272142c10c81e30d5618447cb8bef2b52220a454c387071a124c25d959b0272078c454831f115a557445848ad916e500c1a288c091533ec43088902905f) (q (ReplayFast.packedGroup 6 0x36dc1f58dd08eb7139c274928b0eb61f1c201840f18611f1e3ad8c45080a0ef46e8475b8eb635fc2078c248eb710242058c448e97036c228935708651cee173831c8e4b1afc2f245db8e760bc4595455f807a017a230c6110b3e1d2a1b8c2bb05822a8a18bc53d0e4907fe09294d280d70474230401d8a72074a00bc01d03fe205400b401d86e2005c00e820f04161a2c360806b062e22f2035c09f052a01aa1ddc40f22050dc60ff8017089e4d8a1b7cedf1e660bb478c434f85e23e621a3c6ad0b3e37ca03bcd2f05f60c9200bc0170412082c0078077068e0eec4044347869e01dc41088230d660824105836f068e20441b8826900e22064820880486e301dc410836f069e208c1a3881106e21d643ee86b30ace561c40c4347863e202c1a38353104d0d1e00e820f0042082400783330c22203480383470abd0dbe1a7807710461fbc18f880b06a60d14413833310190d3e03b834f2b720f3c9da434f8412082c1a7880880ef22fc03b88b506de176c18f93b50ace1f1a2edc0170412082c00788870777023c1dd436f80ee21244848871013e032c00e81ff11b21aec45c832b047622ec4644077918e08ec438801d03fe083c01082090416003c1b785db00ee22ca2edc36f003a21c440d88c700e2176c46a95c311e5176e22482b311850dbe438881b118e027c06582090416211c41b86b303e20dbc3ad87cd0bb609a403888c988923e722edc09f0b56159c22485da918f206c438801d065622e2438c09f0fde0afc484835306a2243443895a111f922fe40d88be918b0d4406248c3841e0824460d0dd223e0bb47fe48bf85f600743f78325117122f619188b89177083c01082090416003c03bc077200e3fcc1778f65028606940d48edb2002103c8024077882e01dc6f78c69090e441203bc07705da0bc429a90691f12050c0d28f0701e243741008c690e1e43643638d790752436a459c20f041222ca45cc20f041222de87b8ff505da435a40ac44f2461007628f850d0c360d5c00e443d83e603ea0ffc1ff087a2052459ce3b27fe399a21ec43d088e238a40ec1e5099e4e2a40ac81503fe10e440e48138996204a40dc3510039200e30f94c68c773e5c7c482ed1ec9157e0a18dee86ab052c0a6855e83ff00741a8835503fe20743f4881083ff07fc31d87e906ae241231dc35711b907fe04f88b703fe137c357879f118618ec2d788b28f3f132499841ff813e082410588cf11c61ac46e08f2901661d743aa86eb0efe1cac3cf93a116b6034c038802907a607fc40d823f24fe0efc77141ff91de027c2d7880306c607fc110871f12021b740398be8916f027c45b88cf11c61ac427285af1e521d5445c834b117d22e6a328621120122de3f488b7069622e21aac09f06a20d5415d88c3119e13942d7834b06ae22e446e86410d5e22ca45bc33311b122ce04f8363118e236430f92b327910d5640e881106ae209c40c88230c220d52035c06b264e0ad4408406b813e0a5415b932680cf01ac03348b18992316a457c0e300491f4622295348edb112c0f992e08e4b097c94f463f8e4a33f21cfcd29073d15d608e8462897f49b40df418f8c7e12fc3da87a7031d15ce26487d08abf1db411044f58aea13d42b9455b8ab6157a234c4690bfe04ca008c01127c522b60088dac889b0044226464f8022193a13ac01104e905ee008817a82eb00440ba4579802215e2455c01126f522a60088e80914f0044b2148a5802258c22dec0110b79228e00895da9143004466a489f8022516a44ec011247d226e008944e844f004411345bf802216fa44cc01126e9225e00892ec912b004491c47ff80221ffa324c0110c91224e008920e8ea70044906402580220092290c0110a41197e26185a90b3e1ab431f87530fe2197a448d2251aea2c8c843408381063bb2447c2a5052522366928ff291170d4c195488987f610348454879a44e0d623f3c1f10fcd201e01e88068f3b1e7443c4883886e225a43fc23d195d078632681e08ca707d4329487d8d6e589a16cc17905b119d601d867490f716dc64648778a6e290243ac6c1248901d60fa807490e7094c915486f80c631aa433c0631ad121960318bec90c7018c6e5485b80c6371242cc0631a5921460318caa9097018c617484580c6373a420c0631b7d20fe0318dd4907b018c6c5483b80220a5404f92f690731aac5cb474b8d621d2a418c1e925dd20be0f98b24898f131cabc482d871e2882415c937083520a60f693b68be7111c2f94825899233621b0c3612415206e7f689b890034c6c94747ef813e1fbc15d82bf11a91fbea93809e8e43036c39047e785760dd23e3c09f1202208c64c89088f3b027c15a82b911a91b2626293aa8c7718ec31f86411191116e2c1826888830fdc74e443f8eba1dfc9d043bb877626da04fc6c904160834992809e865f0aac34681c706f90ace104820b079631ea04fc09f0d920acc3f78456813f1b24197809f0c7210fc22d84410fde208204fc32f0d92027c31c94610d364fdc405880529ca208a04fc79d065e1f9c364820f04160834a3082ab0d2a073c1a1809f10f621fc1a8835310aa4fe4445409f8d920cbc40094610d364fdc106820b0b46498c40d88b30d7220c445a94c50f4e3e843bc87c7013e22ac27cd4c50f561f7427c814d05de03f204fc7e7041e082c10690bb20f6) (ReplayFast.packedGroup 6 0x12c2461c68b0d36179245fc18303b922f64af82b5130522e619e829289ff0bc46f7446389fe161c231849b07cd2256a288bbe910f0e0c1c2910890e3499c1f3484985860ae4583449f893e0b92423c2b705822bfa41bd24d268e51f2413c3650d82139a410c1df0ce60d9c1ac481182fa05e40124809a2221fd63fa911507d2440a402c45324611f1e0a88132821b226c086475ba98a497c1bb469d84221a74124824b1d8101a6034806503b904c60988607194901ae2f6806a8e9f149c90947458a664c1239dc24f0a9e3222353c03f0bd11a860728d3a8cf3190433c469da00e44ac1268e788d2f0f8c1f0859509690a96152920880cf07740ba85e880030004033405f8002017a2afc0010abd156e000855a8d1f00048cf45e9800217a2325c0012645172e0008c128ad30004afc429f80020a7a27dc001201513a60008cc889cf0004675449f80024e7a095c00102550f6e000922e87430004325439980022252191c00125a9096e000922283bf000435341dd8002077a0ddc1690c8206ea0ecc2b5056e26020e5c06104b64d4a09bc74f14c502662a8870c80f707bc30f94a680ab1c4436583a480a714242c24001800202641dc839700a500063ad800100aa06ac424807b0d4207740ec81cb0d3a0c8c284813704ba01041458351069648841908873063a0b9c00a94fd011d04de03d83230a7a02643ad800100aa06ac35081dd0d1e072c27485e1026d0c8e02a884900f61a840ec868f0d3a0e6412f835106960864191800d0792179497385850a221cea1ccc68f109201ec35085e11b9a02643ad800100aa06ac0ee81cb09d204de08594b281331d6c23f800080ab04dc424807b0d2e221c35081dd0d1e0a2c910805504ba30cc1dc8873187e17846ce8d0919a2173c122868280ab04dc3ad800108fe014e1d08c3f00aa014c424807b0d2e21c442380991c06300c68e8d7f0a4e0f6a04cc84900f61a5c423805505160a4444387c701322f846838805184a33a41c2811d0da10266292805500f60a441cc8d0918322f4c1d88811048e02645f1439987021494029807b05160a4443887c707b6301c1cc8bc317a217b4a5e43db848a22e21d0c07b05220edc1e18d9d185210346af4137826e30fc03d884904be1d6c00084e7074104de09b83db0ace0e5c3ad800108fe0f421edc07b10921d6c00084e704ba0e8644584da8733139c5eb947d17e504de03d83cb0ace1a840ee868f039613a4148810b026d0d8636382031af20f6c1cc407b8eb600042418871093e172c626811d19861d1427d83850742139c274807b079e0f141e58569187e32746568c8700a6202401c8d910406016c3b186c50e1a1b1c0488587299e0f9c653407b8b9631344388cc309f61d6c0008bcb00b200ac647836100f61b7c3b5838708fe327203dc07f00f6093c07b8c3f079232b21b0c5cb191e31345e5802b09f60164438849f023a330c3a28397070a0e8442487c70eb60004274815908fe327429983910ec61dac3b287850dbe1b2c2ba806b06c2321c1828821064e30fc1e8823b17c652d41d24361a42a1b1c02c82030aa2090c6bc86c500fa2c84066816d82da0d822e5c8710b9621241788c670786230c29a83cf09f6231c02c83a1079222fc4108c4f106e3152410c259104d172e3ad800108fe230c2e583cf118e31a443888bc8b9721c461f85cb049634822e5cc69118513ee43884e909f6232497c83b70772172c61f8c67118e08fc029880905e200dc1d588c30fda322469044fb90e2127c1c28cc30e8a328c27d83b7077230fc5e5880910421d8c3f683ab1939208602982030e1a208465e48c990e231941788da2918f21c460382f1178d230e4388d8505e2318a45fcc6d10e2375c1788cac8ad315a442448bd8492348245dc2591ba522e664487ec8da3025c10280570da121264248c970522307c6a9875b0002103423f8d40909321c46ac875b00020bc42418c5c8f8f21243e382ef10e235623e3c849026a0b443ad80011172212445d8c3f00a60bbc08d82070d4207743e3825d253a0a2c2a193390522488467c8d850a0a312c6908873012e0e0401c92a119c2368c14b824500b6087a3e3c8490eb6000424088bb187e0bbc1688c07117a08ec1288ce11a420a4462580ef051633e43e382970b9e18fa45ec2ef05a2150c14888bc91770bbc16888bb04be0a442a18871117b312c3e3840d1b0922ee09a82d10eb622e4000484985a21d6c000884918ba221c45cc481074122d61248c68910f319c35081dd039630cc12f828b178e0a44443922118a2303462a810b052e090c07789408da31b4425148b380124f72443c53d0d42077462782550ab208640048de9046921c63ad8481000121263ad84830001211e4238039005e2f1a423cc6300562f8241bc24329711a5e18b8696904f0c14193482385f60b9224fc4e7074251f424f8c708e8b17b42f78745196120862c4858b194e527c64547458e8a324a40dc1f50c3e1cd2374c7ad0dd210f240cc14d01f91fbe0f786868f8f34dc1778e02893f378c1788cb087430e846428c4d05da31621d0c3a1093d1d6e3ad87ef07e20fdc3e383bd1afd1fbe3f783bd0f8d204602b805900a91fbe3f78db6901b48ec3e1480b95c2184456f48098a4e14ac66148059ade1d1469347ef88120fdc6b247c78f8e100c1fb8da68f8f))) (q (ReplayFast.packedGroup 6 0x517421c8d0681a71f2c0698b6b196227ea069c0d3148620a44ed472b921e317446746f9904e0834af3926f039602e410780bf11261154461831b249a15f410c872b277e397406094d119da02cc1b4828f06b24ccc35f87250732581c2ff84b90ce612ec46783c3101231949fe86f90872517237cca6516ca1be45af4c6598ca27ac5b58cb1aab229aa632c2b51962276c58b86b71051233ea2e8c6527fa2b7c51889cb10fa2b3a395c0b9041e02fc4498369020e1cac4674bf3a05e0fb4124823d1cad209e22a95e7065649bc0fd81cb17e6083472e81130fbe209c06b85b118e315f44524bf3841a0c1418480b9041e02fc082810702022fcc63841cb88aa072a681c3df07c2143c620c01304692c3e19b829293eb489414941cb93ea33b4af3820d2b46043c46185e306362c3c0e58725263e4d6c1ac49f5841a0c1497995e706561b040fd834508aa043c2f18c411a051cae1078105020201844fa81dc8607408c634916081a70dcc3aa872b056a034c7c5830314e9341e5b28b672b42299267ec24b22f933e657389d1146e1ad45284ce194622b844e5962d15692d565d38b8f16324eac5aa4b5b96b62dfa656d59b13fd27e650d887d1739064635581909157565c45549f5825a22624f5c9f913d627ec4eb809d13e925a64b490bc992745fc8b0840922f52d3e87a83ff21cd25a68ae875120fd0836af3820c91d70a2cb05480585020d0a310d089218e45b43a890f4841b2bc4937862119260f0c96680bf0182159c35f8805195a33b422a85772ad60f3c39285b104320d7c4b4820d11d525a63e582190a42185c5a784bb090625a4a2e93fd18c9324e22a93b2955b0d3414446218c423e7c5784aab87e645ca310caf10522338493780c10ace32b4676862091d7146c04f926d11d518863e5890f12d2317464993fd158a2aac31094a892d32ab4560896915bd33ae8c3916307fe45ea670d26f259a32b46704ce9825a0772670c3cf06bd23ae4758809052e420c84483ff20fd2bc66668af099b709fc9994c41ab4616342f24c35986a10242058c40986b37ac2068c3499b3346c66ac40d182d33467d28f2522ce44bc85e907f22d24574018811b0b1614b42854ccd879e49ba0bcc1791481332602b854f29b5330e745840d1d2932f61de951c95134df45444cb3955a2b8456f8333156932c652182b5146132bea478268995b579c19348f182f6009426d88f09957328c653cc9d1c260fcc70d4ca39c560bbc73e4c9d881a0fd475640ad815a0a22603cc071ce641cc11f900099334f0426d4c978492416a649c9c729e226ba52ec4c9099629c2430c33f052513c6357886109e115e62bc81de8ea30a5c3a844ff826a13fa43fca5d05c10d7e1af8ff51c7e090c7f2435f86be21fc1248e52991f0cec1714c8d815e0f82645c069046921c64388520905b30fc753882d07da3a62603cc071cb608f47244c898676172a643cb4d07a131eeb088c7a990b086c119832383a20c8a63dcb4f112d298629388d88fe71fcc5304c73897a132c5174c5d89923172638c369112600940ee812d063931b647981dc98d70c1c0ee4c6785e244aa632cabd08722b02631cad5098a28c262ec4cf14612b6601c8ec4959b2b34a248ad8961f16dc5874c5ba23e3e4417790dc98b33fdc88282ed21b131561b381dc98a31fe47354c4f8a1e0e9a626c3ed1e95312e295802d1895236612388d898970934a924c45a14a27c64f89092987f20b47504c31814e12a41f04c2fa11a0fcc84e4ba583f64c3a59cc3e307dd142e1c1850a8bdf17bc82a484d967221325c6cae10fd22b1a2aac5550c512d4e5d28b8d16a64eac58b4c2980723d92612cf071ace438a60fc1eb127130661e4887498274cdc9164c0d91f20c725e8cbd104c9301e12482431fd5300e273927697e702149b54bed956a190457046378d6618da5f0c6b50d562eba481c5330a6e213c8324651868619444814bd78a720a7c30d4bd398fe2f3ca31943497a3156427d459b8ca20d0a255c6930b350d061a084ab26a9166e2cd88f89797195ca774bc78d7e17825e1c17903ba04a41a148f3802623ca5cbc877179d2d6e3088b7c96472c8c24f4b518392076c0854b41966a08e259ec29f255d2cd618f826c93cf287c50e89ef0666279a4b7d42912dd2cae5d68b51166908c60348230964b07dc0d64b2386260c241354aeb8d260cec18e4aa5864613ea531c69702b9240633589009483042408181dc944323e40ef423780ca08da50ad02b20120bbc7b341bf837e136a47ad02911ea3eba4e9d24902b926e626694a293170a8c18e4937a68e06fe23681be921f28dc56395d315c1243618681de921704cc0124909a2860bac7de490788aa07f2482c1ef1235240e32a8520920319bc0ef45538aa63f2a47fcecd1dae0fcc76848fb834607f247cc6270c4a148247bc44511ed16562ca81de91ef111c4c748f585d644da479c01b02a923c6095849291df26b44d2959b127923b634886a30bc123ae85f90bd07d24302474c3c9021d239e91283ee91cb136c32793c091c7086c0e881dd112613ea3fec7fd22d9238621a845691bf14ac46ecd31074904460fd811091b70c14a4748d980ae153c65948d7864608e2446c125004913fe27f888c91ab145c17148d38b5e3e82467c8c30635232e05781dc919305ec25a48c78c9e) (q (ReplayFast.packedGroup 6 0x68c0ce81dc80bb0f3c02e414b82f612e2082c64f096902162e6912480c3067c0cc81dc80bb0f1402e405f8d3612aa02ec05f00e20214193805d01a6041c080806127b60a443468105077210cc14782af1e6e2b2ca7c8af2820b017c19380b9020904ae282930080c30174042832700c2017c06083b9020e034c07480b3051e0a446af82af29f23cdc1618c71155e25a4310814b08124e62030c05f00ba041c04283270731017602f803d169e231409583cb00be00f4047806100ba2642095c3cb010a0c9c87690e700be00f467f8b4f018a066c1fe90f0820b439c87a83990812201c878408582560ee402f8ae9020e0da4080810501821a9c05c808501a600f41478291062a0d4c286802102a233a435281dd10563234478860b09b622142638acb28522b34abe8cf8910b22147e794bb05d6092c8a6488589b625bc822824b14a514361a980d31132082c286820f0a3e186c6628d8b18ee1754442431580be02e4080810501a60da401e832b0f3a22644498ce9062a0c6434d86271b2905ce17395b30b9504ae574805f06d2041c0428105020203043538c6506a602e401e82911a7a2264449812b0d4a05cc24985bb07ca202269ec50d041e147c30d863a98cb0cac1cc4ae995d2017c01e808f06a22dca574c05f007a023c0308017169e224c632832b1a7a0c5457482e69a3b31a47fa4ae986962dca161cae90586277415a89fc99d304a46744af395e634724c8cb2709820a3c15542c3858626426c5cc7704960914a6148ff91fe272a6c3c1771b0d131e4e58add15c228c456a86ad03c6131a47fc8ff135d361e26a8b24938b3eb481382eb226923fe4e293f913a1154e47f855307f610347da4d8592ea24d44cd93f91329354e6a982929aeb3db482582ef201d35be26a83de9acb16541ef4d5f855e4c920b9c36911261a940ee817309b531561eb85ff025b04b40948c5505c5017e1e5805e998f16541f24c8f9f1643dc17790d697c310347ca48bf86ca0de41a288be87772f8478583bb21fd2f865f0840908163c525f0d125081a3c421c5ccd706b10446647838a80bf0f1402f8d87022203546ba8d5f1ade361c02f92ab1abe044406a8d8480bf2cb466387f703962d3c6c383651abe30fc6b2804126724b7494e850717922fe4383805f06a607e46588be10c22336c57089d11b1620645694d65998e1fdc2418b4f1b0e357c6c28d5f198e1fdc6b28bc8953740c454d8ee49b171a0c986813912520afc5114d8786562cb26bfc24b18d1343614590b2998f0f146638b2c97e72fcc7c54cc7878a0cac1b28d7f198e3434ad181fb1821331e1958c3f1afe357c5a783b9282e072c6c2929d17f20d4c2918cdb0c22331a6c2c2930b3220ca6bfcd5f244a36140888d7f23d536166af9225169e0f8c6bfc50726720a4a6bcc345177d0a7ead9829e8b2b16442ca4d7581b604426b7d3390a0e0f8a6b4c2dd06391ec6b0387b09927324c01c80351d91359619384812b7d357e1e283ee8a47148c223844512a1356e2958d9698cf319c8014d5985e23e426a9c27b06b133f667e90228b1b10bc2169417038e07542c64d419f220bc488f44c78272131a633cc671f2518ee27f863a9a6f29949d08a3c9a5b30742068d50857b2acc15e8a9c806700ec019488991123bca66ec40d225128861b48a20991f323c9d28f148f631ec40ef4c8f87e634b2638cc8f18e20b0c66e4b8988722e22698d6071af6077a696c3fb1e15347668e8ae29a53489499e4d27a25a34967ca82ef21c53486a0b922499d70b146754ad9806a2b62019c033006e3b32647cc8f14d934765578add285a2732688c69b0d2a18242de4d098d86495a029c51100a5341e23288c699db2b1c15e8aa88f3b18e43ce4ceb8586260a120c241220132c66638cb099b7336c15c82c512c9336e4d582b71639333651a8adf15ce498455c4cc7998e0ae41628962998f2c6c15b89a89963331c5714c939e1600c47c64c8f99ba0ad45224c7199ba0ae451e4241a0da09047fb42afa8d20184a3380d9055d319600692d8987f0f2c5934c2f9f26400c17590e0859714ac12582ca97e70bac86b44f98d6a13e2008d461002122b628388ac844f18e411347ff8c721ffa302c605191d2f863598be0974b07a4943444388864cb231cc639002d20e60458087011a005c012432384360c8a10fc203043d1f4e30888388e330b1c3e946678d56199a2afc2470e3106867c58ff505e243da0cdc1a10336157a5afc2f123512d3e005929895e3039c0ee4a7394e60ffc8b84a73a2ee0fa48bf457f9f1a3fdc17590d888ab44147fb82f11f190836204911881a7579c578828f266649bc2bb8455041a230c0698ccd2b5a0c745d2857e93e344647578249209d209e18c959711251d2e25c8475096d1be61498b0f0511155e2ab8bf313e2090c61f45579d4e29cc1218c2e8397072c78a93291e1d072e0e590fd08a7103488e41cb880e100488140d381a6579c688820d0b6a4cfc22988c30fbe1be43a58b4d19b601b42ab8c7103951d2e18d81c50e951be6182830718710e665a790ec81a708340e5882724de33b405c820f017e224c06080b32bce0da4a6884550afa397446182190636086c37c931f05b6225c1cc861b0bca1aa4069472b9d1e092481140d38e560f0c06988cf99d6324c1fe840322cd034e25d80d327fa) (ReplayFast.packedGroup 6 0x3c47884feba9a23faa7f6c225113923861d488e09fd7050c1ac81231b613f2e0068d43994a14446a14dd3960e4e845b348779ba621dc81c852720693f167fc8c6921f13ec6184833b03bd22be4578445088e26aa7cfc0df08653e768808c692005131e263903090730d9c170408b811620e47ccc27d1e193e4e82a8c6923513e267dd82eb2281113600b8d5508990236046805c82f30d9c0bc4f6d86f61b0a7b3c61119b7336c5548ae5057e25524a1c943128a0ccc4aa43318662491a7a8ceb9048642a2310cc690c4139f675182ed1cf93d3e8039079047e39e27a6c0f701e638425d3c4c5174d245e48b896b92d626927a0c243047a39126c4d4f5092516365df858c945f00249604a2ba5f62efa43fc9b7060a1e4234ec69d20c63624727465f946628d451b8a2b145e184432f47b98f721a3c154887e9e6f3a8c0778f4092f70d9418f84fb04d11e463c8863a92d724f44d693f912f5245e48b896b29ca24b4ad089709c0b38940798e049e5356844cd93ad124d270e4e1891295072a0c51a89bf15322a440a695649e3f28b43f78a309e1b20ec15548ef91de2492762c2c51d893bc64d78a31094228b2776c1e909e53b7e5738adf099a28d2657c24f04963922512ca25146a289c1998a368dd30c7c65744eb8dd213aa76dcee91eb235fc79d496b934e25ac1998976922f245c49289190666249a757d1191ea203bc7574ed1863e5902762ca45056e28ca319c6b50c653ade16282b716293ab6127824b1c811cee39d87ec8337066c1e84ea9805e00e470f4e399c7246b2746cff7220209347354e818176030c0124e65860a1ee2501ca030649395eacc95450242048c5204e5398d238e68c9877d1d39384e1868324972f2e5c5e94e0381de3bb26f9d48f07a12bc6034830b15e123de128928c8d4f23dc3534def91f2378a6f5c325065637a6111826896132c2478583fd1e1d17d62fa8d2e9bc7523495d8121063930367128e6705de39e24c7c5bb181a0c92407c80f131d377ea978ffd223609347384dd798d23ff26b4d00122460934739498f8ffe0aac0ea8d69107526367db8c691edd1a9e353898d0876263a214c42907a122be4d38449175d170e2e181de81bf037c4574c63a34631a48274aa198e6318a2d5c68d0ac916a62d585a91541170e19185c29bab224c18e4dd390ee14d429591b4884f0b8434782e319d2109cad94b0b802a350a097c12f161537467279063048e3fba6e7c2e32b661a3a096c12d05c90fd61fa840d23a537369568ea1081e38426e0c1a91b4d36de227929699f341b411090f899a300341734cc38792072a610c8970bc92a7e00a80e719d12a2634b8aaa938725544a7959b125123b62068e9c91bf397c14b8e648c1f3b240788f90887f2a7c2f1843704d62a2430780d30b8a0ec4589843f1496369c95f93d1090630846e08e8b0832457221fc60f153e09ac54485e3086e0ec4227945911da034c2e2828f24c6330c1e9926d074210fc14889c319f2237a4e1c0d30c1e2a7c1358a890bc610dc589844f051e498c2e28cc307a65164476926d074210fc4e181eb154e550c0598cd1035630c45b9890f0c9605149cc9567146133e620491651b6e3a2a668cdcd210a0a5c8614cc390be330c8c5916721123a548638a9b19a1330e6618cf922ca36de83f90bd1b1714946684cf995360fcc8ba9081217e334614b855e99873a2c62bc3f31d19203640683a49627251ca06894e957b251c4a7932f12a92a7e307858307922cb4069829106be0e6446784bb153e2c4c6348abd20512c4e8b080f71d152af61ff8d8a953f4c2c4a347e79986383a307c6c106fa071c91681f9038617143f3826b15123a14a2c85e30cfe315c22783b10b620d4c1a28cb311a62efc93683e31496369c048801b0976120424182e119f2372c610860f19a1234e64c8aaa8fcf1b041e485e5246216c4596926d14e51e7e177912e887f36dc3cf894f15be2a8c5648ac1162610fc3f3479f8f3e1abc4a38a9f11a62af26e6d163230a3a4484285290abd36de4aa8ae1158e111c3f44da79b4e36dc205840d230d36de79884091e592aae6e68db708122aaa6e6d167230e0fc48bb446788ce335a46fd16d2316459c74a88df2051372e8c79169081a3cca6e4c1e5124137160f981e9122137065258c211e4936fe30b86190a4136de8b183f722bd36b62b480c49b4f459c8b1840f1e49308654d8a1107221d94365856f0a9e30847784da39386244a68ecd1d21cd367674b82f11c51365e21280e69387271c15d89c2954f2b1415d8aa69b2b10347354d91808a4b026c6cbcb09b5362e63490229abf57dc914894e9a7b103c7954b29a8f60802539ca7322ce2ca48b04c21881a42225c5c3f122292bce1918c8a92df25bc8984ae9a0860d7a071c43301c64d4a17ed2bd05fa43b2566d5af25992abe20b8dde953714a4297918a942300bc01c8e28932307b49a0459780b2165a4b7d18105da408a4b4c06926a523c667482e6918b16f42164375a6820dd45c98bac871751441c5488599a60c72441ced505d63c7a3fbc7f70d4b220c35246a788922e2a352cc21235e101c79d46219e360bb47a044ab895640ca2f7cb65160a2ddc9d58b448a1b17bc80844c7a3520bb489d44aba3620bb489f4315860e0ce40ee42afa5ca2a6a0cec5c11421066e21892f882f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23344fd807316c102769fe8839013904be1a8832b064a16dc5018de905160ab204ed3fd09da02743e985ee81530f241e5801701520c94195812f02ce0a442a28269060a31420b3c12f079202a4195832506d2241c1e5844f06aa124c27580a7251612b40b344eb87960f24054832b064a04bc2e2844f0762241c1aa8493106e08ec148887686ab0da4236881f014e30c40b3c0c5008a3c1c134412f879202a419594591d0a0c941b4812f0d7e078433989010cee452c088412f879202a419594591d0a0c941b48907089e04bc0ef85b122960eec192836902224dfc3838d311b1a02ac635412f879202a41959459120e0c941d883cb089e10dc00b812f140637a443d88ad0b56304c10b821510760b74290412f8d520cac11d8167092611640ae9225052609440978a5d07762a641aa85a3099e27e448243559336133c81c412f825e181c1dd41678d520cac11d832506d212ec23684db06b2207c0c0922505262f2c128830703ba031c09787cb0c0e221c0b384eb016a0d544dd44eba3be3c5c2758b5a82cf059c1aa8a911526290c53a8a7f10d201ce1b185af00e5181e3e5860702ce4b4c32189fb14364d145054643a7fa5684500460786aa168e52182bb14d50d569fe84ed14e21f4c5374167827202d49cc8ecf06aa3b1a097cfef130624e4a81892081530f241e5844f0d8219fc97f812f01522dcc1488ed081530d1433f914b0d824bfc1dd831f0b620d9400b837901520a4c10b86fd114504be1e4867f06a616c436092ff1d0a0ec41e5844f086e171400b812f0a8a09d40568b7313da26dc1a289c301660c9c1b288ff10ee0de416883070c0e192c2498167097633844da8a83146e184478f40ad85260d149bf80ad19320572097c291068a0f2433f85b306a616c42d186c125fe3a141b2844f08560f2c21b83790c86124c9268459077605741e9812f07c602ac64581dd028a1bc43f788ff1cb625ac05a90c28fdf1fbc6e680791dbd190e1e483cb195612ec19383c9079610dc32183d30e0e0f8c05581dd028a0c1c37887ef11fe25ac05a89bb138255f44df496b9be63d7c77c82451c111fbe8f88a830fde28c452182b718191fbeabe86b51f4229ea378c6f11d56248449389190cf22442378c96b1b0a187c378900b0fde24e2378c1e302723ca40af8977134e554c3784643897604442a981630c8623fc75582b72bd6277a755d20312d5190e09c907920162a0c75590230c2218b464e8643152532ae1938437060a2bcc3838caa981b01e46064cab8222154c0b18cab05de41e447f824f1ebe0fd48a050798272402c54180790c2228da805d00b12d541a603a883913f53f6e1fe910298a33a1435f8673114617823fccc510ff2390411e8e549ea3433404b8f3e9dab3f6c2068ed4905f3dfc2068ec68c87190c4174ead839e4c7274ccead2a65396e7a8824f048a396a220cea108823a627e3c40907e63f1a811cea11d320fec708451d8a3a3fdc29591009fd338948118e789efb429c7f482f11ef93c1e6f48af090db21b45f14ef39de603bc72a4df39d923c5c1778f06833737cc0cd8268920b24145bf4b719dca3d5c1788ed2920b2e145b884a1140120e60f98904893f20e424f4f79a0f23de4177906891bb1a5c259487790ee31dc63f8bcf11ba50d20cbc197028544be98e823705592f6e73580f11e152d1e5e5830924ad26ce5ed89b2832b2d1c0ca89a69b1b36341ac51139c923af41768e82a2230154100472b8e5643b267eccfd21d9442615b8b04a17f121ca2e4eb9a56a0d6264bcc971d7140e649c84c9127d3bc61a8832a98db3ad47ab80ef223d31766af8c628c4331a431080ef1cf92de619182388b571a2c2d5490b879e10fa0bac17512152d9e29490be968f24844c18ef5134d02765a38b0716ce02745bc4a5da81a29725d3cc5d207228da543cba728522a4c2618a86976312141e849a183b22572054c289015a02a4636499d9342267426189a6953349d454c84cb176115960ef85650c9d3b7e76f8ef118ba40e62658ae0933740e44cd509d81de3b4a7f7d3fd1236261caec89889d5f3abc84e8fee9343132425e89a0a1d7092c1278e1ea1bb1acc3568a98a1b701c49a850d7acb22a3a534ca6b097a29a2861d427137532261218c88a17f00bc39d4005848a0012226cb7308992e9e2658ba68b4f1a242d3446789aa119a456c6391159332625d815c911b083c44648fd802e034c47e4b238d162c8a0c7c4e1031d0e7e1c1839e9913173c66448e38416238a368c0290da11d0e1c187428b4f1a5464445a58b4a169c38650bb8af614822b1c57b07a2158c1344df39be609a2844c3b9211142a600594d68283050409f8024a13b03dc0798e16a1130edc1365087888e511a804d00920f137160f78dc487b718a41ed50858a221894ad75081a70208b434d88aaa0f70afc4b94d619ac21d8a839c5f3146941ae97380530ffd418e02e943aa09750ec973835e94cb23e429085bd0af608ac1d1856494b7115c353945c81f3296c5348a6514ce03e4536504399d20b82820d5471b892e9e2678ba6a07324fc4c4892710fa26b2811c2f11c753f668aa8fd8903f207c1ac500f878626da576c2c715d9402e308893e97cf1814af98aa48933187c0a68be7093140267bc82f11fc12e0e1e282688c8f191c5c18ae49b8f371c1ac4fef9ce6) (ReplayFast.packedGroup 6 0x8ac44c86510f8e11bc2a241338ee2020405c8269041656b49df8089064a07ec940925d12f6304444d850f07c604cc237819a91ab1a543a54889823a09e2436c5cd11b11dc61d8877090d30dec5f3477190d20c7c0fd808104d21dc49629253021601a4430837b11ad1dc60818869063e07ec04080e9068a410c1de94350c762f3c017877086ff418481f837f1c9921a61d883bd010209a411d80e904262e5a427c5cf059920de63b85cf0bb51dc6a1a8c7718fe1df46fc8780898b435cb2c84c48ea32efc6cf834d1a111d0e4308aa48dcb175450746d981ae036c62791ea81030a4404045a1823609e2040d2c501022c9423f85a10102043c6c392911ae604422d0d2c501022c940878d87252235cc128823b0b4203a423f83b11152154c0b1802b126601f436f876b070e235479e45a1a58a0204592810f1b0e4a446b9818504a208ec074847f07620a2c454816300521b641fa840d0b42222236cc029123a01f436d86df0dca1dac05b83871ea116862e78a6084f30e0c02c86d880b70a5c02d877081f314b4292912a81034c4411d8251010207ec18f835302164b14a029253021e08241d882790926495407c82150ea503e60748a870e86168457780f88e873af474182ef1c6109e61bd831f08da07ec608820901a608541a2889b1b9e04ca040d405258a020413c83bb04a20a2c99280d306b209441928aeb13861b0c03781de84f30944040828b264a0d64196810f0476034c074832508a20ec417d8f6d1b1a06fc7d8927d00de151c649827915de0e443b1921510da3944289c2211cd909e68588f0b20da39ac881858b04f2486459040f997c6016402b909881030d34a0292c504a20c9404089c31b11020633784d308da0c94128810f047611441d8808101f20c246b2811081f303a46128df31ef226fc177910f220a016c41b40818cd619bc26984bb064a09441459325069a085c32d810f086e082411d806f12022884184858701a603a407c87510102398471b8ea51d46144c76082030e8503e6b25940d01f229ba3a8c0811946213c177882f1c5a38d476a8e230b9e1d42427ce0d1ace3a1a040c08115de2f8c499840d12390206434884f027230b4040484f9f06213c7de49e98b2a47aa4e1c69306124b8c47549bf97c23e324dacf411cb126760e78a132421266ea1a8c77049a091c7f18dd092ef512c1d3486181aa21824b5c2910b8d241e4f490309153329c81147c59d323a3209bc137172118de97486368b4322a487f408181021b5c36d87c5120e0e0c02c89770b42173c79e896b219525de02c83831e7e43344b5c02914b1241e8ca9481232d241671c9032920743fc8d685cf235d235679a8df91e7d22a674e91931e7646b420c91ae89d713ac2e78a5291472f4413648a1979e33141ff85db8bb6456c83282eb1fbd225e481929a80db082c0368024897312e434a8564815f02bc1f1487b9516077a43cca85151d21de577886990d246d429691b290d3149429391b6909f3dec6448fba907344a475f8243215920de73c8cb522551fbe75a8e4505da39fa2d1c5a322260164255911318d22f8c427905c8fa731a472991ac8e77390c7264707895232321fac3f507f6467237ecd610fd91bc63788f3d1eba10247ac46f18de246cc20591e68de3103c20691ac8c97514443c4643995e325a303ce871c9a0bb476145b19c963b022d5d05b23d20bb48a845a3a28e40f417691c28afb0d9496292530461146658788d50df113b644c9404898b13145d144eba0ba3f5c175915288cb132c534438b8dea1e4c9a8957128ad01d603a883886ab01d483481eb13050b761778f94850b2b742cf8ae08507075409980de832b4104aa389ca8323078c6e4409d956e2a7415f894480e7027400b848300e604be35f8673015b22a47424073815a160c2f1809d00e604941e5844f015a160c23984831d0a07fc5da8213071609a46dc851707be0572039c09d02ce0f2c2278437015a160c2398483002e587c74294591142182433f8325071601cc1348293045208ac097852082cf0694aa2412f850a0a0c0a0835880e7516474285c504a20a441458c13039a01cc4ce83bb1b9a03bc0978f3d1e7e3bcc6c58f00825f2bbc204802f1eba1cec77d40ad813a11cc056801706560c9c43a83510fbe178c85485b10b6615f418b88330a42228416e9598815b02741e4832b0cfe16c436092ff28b23a1419383512a8a22cc05689ed1bc5027604e812f06a64d8c195412f813a178c2c1832b06a204bc04e85e30b060cac3609231118621d41e781d71aca2a1c26d83ef16e636449a98c0718b904be00b809d0bc615f42c1832b0d82397446181d703be225c2328b590bc6160c19388c3002e15f419586c11cba075c0ef88970c120c1416d85b124620f3c0978d9124da059c6af85571011059e28c8f7d1e8226347c988ff20f23a9a097c5e30b060cac36092311cba230c0eb81df07de4894b03829300164b02054c045043102760548357079202a41a8832b28b23a1411d832507620f2c2e28017013a02ec06188930356124c097947d02cd04be2338025114e0194138409d879202a41a8832b28b208ec19283b10796113c21b85c5025e02746698493069649340b3c31d04a221da04ec4bb09aa0d2c039c09d16aa2d4c308819500e601d439a867b032101ce5b588d11602)) (q (ReplayFast.packedGroup 6 0x29d61038bf494e310245c540778ec6485403b482194da2bb4498469f8906069424486990d461a4434f8365104129aea3a83c503a2086c1e1826a94d306942ce4a6783a20d9c1b4836b06ca1b34533829719e2338c67785cf05a62d0c15d8d0a94cf0da41b2836b0d9a074452e82d317aa34d469985250b9e157a52ec36706d60d9457c91f715e91b9e3738288945f091c90d8d2e944302fc9624a13a1b23e341779104898712f42618ae08b2f31a471f901f0b2e40aa507ca0f1c7e409c80e8ce71fc9283e5d48c691d161fec83f41978246065a501c081065528061de849293f33a5c1768e7a9393020413648cb841633a418888cb0049270e14a8234937f189c19342338d261a2c1918232936b1a2c184849e929b0924b30405181d2226402896609293356c64a48e9a1ca25348ac89bf1292406c872894d22b223a46bf914491d325348ac8949203623a41e08e89101a0ea48a448e991d243948a780f7136926fe2e7915a91d323a48a289bf1d120f2c8a783ff22b526fe4a4901b129a456447491450efa45248ad83ff0762453a474c8e9136b0f1474448e99292406c4a691590efa23a24a6d0e5079e3a244a689492036092429b83c9076e453c8a4897b81ee598a406c52b049a203202ac52b00aa06c24a6c3c322892526148915b1ace3c8a4a0c255121b28bc9a9486d81e221b2482c25f258123a61d5914891cb097402e48dd84ba020246cc6c10655235e128832a8dfb44a473b86fd2219229e8918e730dfa442a21ed595298903ee07d843d06a9229681083f32051196612f865890f714c4594477ba1463f1c7dc83f71f691c3619288a70655169677390592076415c20c8e46883b08ec83140cf823a00ac2a686c70f0a16943868d490aea0f64067841c8e031b0497f465f83022f2c5d581dc837b14242828b0b194905ae92a945125a101ce069807282b726d493f4127837a056a086c1ef0e0103f602e810e80430d0c3bd805d03f603f408580d5021e10dc06d92c502d6120c09a812711ba00841a980d310c250a41a288ff2b26197a010c021021903f60b58483068604d40fd836501660694a6985e90246049c06d80d310c221ec56580fc90f7273c4d795a1266a274491389c881fb07bc40c80fd09e628b40db954082d72b7c241834306a2034c56e86b3139604d40fd8365028617a45188123024e031c06c80db03c62a8c2158acf06c605345f793d5101605ac9138ad482270174089486190c21ae4a9e486195ba1acc56f410d80ba0d0c0fd813f10c20694086486180ba0d0c0fd8365027e226c099810a868721ec1a88365007e010c96281fb280a304408592530092002c0698353052620cc430832706f60d145df850f0a0e1c9c2d189b7007e010c962810f0092012c007800b01d223941a1487b86ca00fc244808090d3423492c9092907300cc56c481f9b6634e461547d38a6a14dc8b447b185260a041ac46c996ba2bfc59f8b690d92299a02dc55100b51e068d3919907ee468a3b8c409238d0f56069894b01a6178c21b894f0ee2255435f83530bc24bfc4a385b512824e4c4a487a70ef24e841e983d5129a2d5cae989288ee3196c06989550bc6254c30f877101a610dc3d79581129d1dc63f094c68ea3095c02e474383be0c24347465984aa098421f464b805a3f522d5d0e11cce09347f94233861a08ca2d1c30d10f5131698b85c1121912ae55a8ac915464eac56a437fa57220e2152c91d196904ce0d28e568103020409988e8810304cc08781332c3a5014962808106fe0a9412884ab06a60c946f18483138512ae0408133258a5014b0e837f054a0a2c10b92bb04a212ac9028483098913a678b840d2209131609390a9258a0ef453144ab80920c947f58dee86ff13a4b2480d502810a96099829304d2020406990a906fe0d4c1a68325054a37a4186875112021f621bfc133052609a4962808101a63db41bf8479095607ec18f925124a61d0a255c4db064a0d6440f830d26fe495a1bfc081215204cc14992c5047603a41de8451244a0d0e23983b111ba2a1c9cd89050fa640f476d837f20b6106472442d983be0c3446b4133810208ec0d281ff2b3242a472b81270246048414882d903f60d141a98c11026642a4074848307860edc46e8a870b4504ce1bd81fb18224a0418f826902662a9432c848311b90b660d295990242048c45981ff064a0d0c12c82d9063a120c971434384760694acc812703fe048c1488483090e192c1a190df11820ff462c434381a60d0c26285ab095635fc1ff905c898b13141fe92fc8687034c2638c6318d252ec2624081810223a4040825904be08ec069828f264a0d0c3b8831f06f60d149028dcf112e0edc3c047718ee20d3404083250af616041a18259051e4c9405c825f04760f241db964510d2083c184924d114a124c28b866f120216f43d8806f101121a644b878181d22f4a3b8c08104b20c941e483b7277e56b4b2282d886870f0c04042d9851e0304192835915d60d0c16c820f113102063b8810f01820202099d3bf03f64a044bd4081810209a4099835304260204134820b0ee24efc099835304760c9411488990f8e11bc6628bcf18d20ffc3c040858baa0212099c1330ee2020413488d9060a07ec940886891b304cc040819b842609a2099c771010204cc18f8359277e0a3c134820b0452) (q (ReplayFast.packedGroup 6 0x81e1548251016e061494f9315037a012434a84832c9a065c377837911d506ce8d99103049e4334102933d2442254497e8bab1f7a012441d811707622da20bdc2911e7e007488191b3048e015c01490cd01de4a940d940b7816e0a4479f40b782f6440c12e8ea104a2424c00e91b3051600a407780b3219a3d440d9871d016d05ee00e91b305223cfc0bd8fbd253e0a2c02e9103219a3d4475080ef005202dc37092150366424c0de914308e646ac53a805920ea465a0bdc05d05163a840bd91430236081c1488f3f006200748d990cd1ea2440c12780ef016e1b8437192150e6206cc8498277052a2d345b44277a366440c866872301de093c0188277059a140497e8a59034701641d8919682f70a4479f801d0516440c8668f5100ba081401891b31d42093c07780b70dc248540d9909302624a348d58889232d0076619825f120a150c6c88009001a009c2d0801d1d423cfc1459103219a3d4407780b70dc248540bd91431a86424c5aa8b5a82f7097c2a1801d02f646dc177872482f7097c2a18d91003a3cfc6198ea1220603bc2d08481235e222c98180d31de240e200ecc3304be364400e8e1b02f612042058eba82f730cc12f8d91003a386c1458e7717fe1c942d08905001a002c0048ec3255a32742008ebb1d660bbc7438d4311be2f240bd84252bea0f8c069872682f7097c6c88c3302f6068c49580d324a231c20d1c25f1446150c0398b0a82f7068c1a5817b060e410a00ec905001a097c2998933293a00741a4832a9267097c2a18d91120a14cc00685a71986097c29e85431b220a2c1e480fd174514ce299825f1b22150c1e4891d89021fda299c3b70e4a097c6c88543062e14f44998bb51716247469380ef0a652e2e03992e692673c841778f608a6714cc1778be3048641f22d0c5a10e4b097c18b8d911dae150c7de840107923f422d0c18504be2414013800d001236442a1853d076e2e5c1458bb509022e2c2d0935325ce16dc98e83c90fbe1c940e78e5d11d516866c88c330b42386c78a8f051df63d14499824316aa1c7c36e807d07922ea22d0c1891d76470486990ab224a454c1028097048603bc2d04bb587922fe25d5c13912252e5e0c289050012097c29e8b9711764d4c97385b707921c943ef8e5d05163ab44754b978516097c6c88543172e440c78a8401079244725cbc25f1b22182c2a1853d079203f45cb8ba380e62e8a5d4c0ef01ee3d525d1c58520d613041b2837b09cd2e5e34a8e5d055a0cac6588b9186a63d9a2eec5df0bba2f5a5c5d49d069a00725b4c279232d2d761e483ee96b70edc8cb4b5981a627324a8c3d512a12d5e210926c96ab01642a8824329212d4e0398456967f31b407880f71e2d2bc6018802b00723842549cb07158e0adc4c44a85811a023a3d7cb5111b902661c1809887f72a4c7b7802b1c890fd63d78eec87af0c141eb432d865a101c1d583bd23790cb623f8f5908060ef47a9424187ea0fcc1fd813d1e7a0ef4542413d87ea0fcc1f68b29234a08745788aef0a622cfc8da848f1f7600dc175914122ca0a3c2ff90cb027a042408188f1062a04b209ec5ff035608446aa949d194a0cb4120813c967f0fd41f98aef16522cfc1788fba967f120c5784b2988fe2bc61fa83ed07e60fdc5784aef87ea0fb41f983f715de2bc68ed83bd23592bbe1fa83f308fe40d41fa83f307f60a4479e43f595e23d2c57783f495e32bbc8ce8409239e120c7e48291208e120417891d495df2bbc1de91c895df493c201847f239d2a16542840718992a165428f5294eb0e1453a49e986ce2f0a3b8c3ff0ee126d60ed89e89073144457748058d3626d234cc38f107105f60be880486ab01d41aa419183d206422d3c6990b4d263e0e9898e86ef0da4578437586ee0dd245fc351117d2c8e34d8b22964b08ec82546e98dd209b20c7c6af031d09067f38240961708ec7624aef8a12341a3dccbb90f712bae34f8e5695b306e40b8493787a624da53bce8501a6005c35f86730c2e09d24a1c94312a521e643c8445087229da55bc3ff07fa0fa48e84aaf8b0242ea556c08d16a12a96134832a8e430edc7fc42278b7a1c8206cc0d9044d2a66854888c952700b401b8e2e95232a44828852920612a46295853723492a2e5568292921b097c486473f8e7e3f4c7ef8a8b07fe3efa39fc3cb1c6e0ec47e18a931fbe2a2c7df873f1f2e00bc2e78df9155e2a62545c3c315160f1471b4a8b9f2e2a2c07b8a9095173f745458ed9156e1df45524ab787563f0a548c3bd1fa52a2e7ee8fdf08323f0c20383a91fa51cfe5488e371fbe3e5c39f8ed9156e3f742f184191f8610345454ab787863f7c39f8ed9081a3efa39fc73f154b0a447bb473f8e7e3efc1e18a911c6e17147ee85e3101a0ea47e1473f9fbe0ffc7e9873f15270f247ee473f95221cfc71b4a91879e2a947e18a9115252a961e78f5a95272a4c7bb8fbf079e3f742e28f97153b00ec295824b22212a66294824f213e352239fc5c5101a0ec47e1464b849a0164016864b0402598439f880d03d61c3c3598bef24f52a4e7cb805d0476094c7c08fdf079e3f742a785250b9e15bc3de8723242a00147c3828d1db2101c2068fd307823efa548c3c10bc52a2e1d48fbe950b0fec8e445e78d221a8c2f34a6181e2298211bc1d5063208da541c69519ae333a53dd353087d) (ReplayFast.packedGroup 6 0x13941488c4889cb20fc2068d83077e37f420c8d1e873b0e7468f447d89ca138c93c439d907e1b546c1847d0a620e741d88da0900f092410046d588fa00b4298883f077e37f412686d50e1e080236ac83f077e37f427286c71a920ea46d0447d980a11f462483c5081a360a23ec83f08fa0f046c1447d907e0fcc6dd80a70812201c6f8439d80761394271824900b2080423e839c8843173c54e41a7907e347c2048df119ee011429780a71696069c06280e9267a042436a8da108422d5c383850f00020e9a36ac02f09ca138c02c8df9073a37f43ba86d516aa337c4868d56834f00bc0d3873f08da3784954878d8d9e1e32434c40110d124ce577950c87674c0c33683b292170f241e18b2c92033a5474784071c1d23c612091e091d30bac17888e891cb33145e783fd1fb123765a6824491970edc1e180e312150d2626683489147184409c873e9113159c1224849851e03f22b5d2c511d512863569444819f07bc0a6861f0d6654a491b938d0f561e9c02c87dd0ef2053430f81ef246e1284359942f294a20649c685ed0ad600ac06794de903f352402c8cf28f5f1f2c9754771a1d243d48768e6921e63fd42e6880c8c0b08ac114864905b10d3e50a834f0e7e0bac474434f85da0d3a1c2c2051f2a39dc8948f15224241dc0188d2f00ae025c1c28ca88313398c83390b7217242d477e818921651776182860488031774200840d2149177677d83ff1ded044e08985dc8e87044c465473182262722394c1131405197e089865e8103044c0404133822604ca392c11317cd1c8e0898742862b044c18a44c5822613122d1c1130b450b6608982d88973044c25c471d8226228a376c11320851b8e0898c8a8dc3044c6e745658226159236dc1131b59170e08985c2884f044c21346d182262bca366c11312d11a8e08988f08d3f044c6634691822633a2030c11300c116560898594853f044c14f468f82262402315c1131679184e0898b228bd3044c5204231822608c2034c11300d1019e08980668003044c000455b8226156a2f3c1130d1d175608985e88b97044c2e54569822615a227dc11309f5174e0898c1089cf044c27343a182260e8212dc11304b5077e08981de83bb044c0ee45c7a582150c0048a7a8b4307ec36144f18c5613c22bcc4cd03d234ac942932a82e7044c0b9801b153d14ce2df933c8a0321246764411969e0a821d9c113180619a4981437f8016006c008436b80160daa1a4c7a925061e9c3a4834926550dae00d8f9886d30a2c98d40119fda00421b3c3c9248903ce09c84cd29fe2e94079938286cb516408986bf0af217821adc14d0d7a56221a4d35d06690c0608984e7064609aa16acf731c650aa61de9100848b08ec02e8244852f0ccc54a424784760172122c247052e0914206837e848b091c4db823b048a093c12185432121091612389b704760aa412285431ca90aa64db823b0a863a7a14bc297048e26dc154824505223822154c9b70522386214bc247136e0a4477c4247936e091c14b82911e250a5e1238297047626dc2a18cdd256d091e14b89b7048e0aa41488eee85530a5c11d89b70a864adc123840d20ed0a5e4db82970522382a14bc9b7047639dc2a18d9484ef09440de8218844b1dc48e583f123b9038e2da941701c50876a18821b8f7a001639192150009081e12a92e683cf184c99e41db8a9e28ba0ebc113008e36b20e8c2251e19072608988dd04d506ce80283ed1ff5068e2db93ae831300a42e68a60830f079c59789b28227068c0c381db03920dac1b281b303120ef408985e7098106ce53581868347068c1488d1b182e06cc2078d12836711fc0c341a3831233fc0c381d104360da41b28b83065106261e181878312068c0c38c16834706240eb81b283130624059818683130dac1b38189177e207c10e41898526081c10e8189182a1034678418991ca1a8c34881890ace17840e882970a9e0874294838106ce0da41b5836516a2297436682d303462f045ff8bd50e5217ac17141a38d461a440c485670bc208740e889d901de0ecc5334189834606242e381b3816608741b3836b0602207a0c4c189052206cc103cd2d0439075e10e829119b106ce12f81d6834706240d18d1b043a06240d1869f19a9068e34f8aad1a8e08741c0836906d60d940d1853d062e4a7c619828b0cb21b3460e8d5103a2348c672820717b1068e0d1869f1a8e08740d9840d04ee37fc1768cb884ef351c69a41b39836303c1768c4683471a7c10e848f1869062610e8189034606cc604840b1bc906ce0d18d471a6606240598d17043a0e040e886a30d220da41b58365036632dc2f08df51a9e075c145825d0f5e33bc5fd86cd040f0b5436841b39bf6068c6a3835a834732fc65b8c79034637ec6c082eb1a65068e65f8cb705e231e20c4cc3b030f1a7c4b5417b8dda51c208ac559159903c68a5867e81bf037c217408f9e2a03c488e40418082023a05bc28b016e239475040b785223cfc01490cd040a3d4400e91b302f6424c1289103049e03bc05b8d6b169a0c148cb914304f2046c08f8fbd08e646aa05bc01d236605ec8499103049e09441488f3f01de0f540148f51219a02dc0c282950366081c7de8189030e04540d192fd0d05068e88180ef0052068c03e41158dae1b6c3918733022a0b3416485d30baa0dcc20887770ead)))) (q (q (ReplayFast.packedGroup 6 0xdc445e894e907f24a451a89af146628b451b90dd0c2207ac5f7483d824a36f23dbd3130a721afc610423fa0ee39dc11f90048f6b020413247a389922b523d0c0171d0205543cac1fd0db51e261288b4c8f033b8476682eb1e3519ce149834b03522efc0ae4491891a1244339446988d2186a3b7cf831f66016c7bd4719914a4072369c40907fe413a34fc02d10b91a161ff865d98d24012047cba9011d183e30780f72139196670190068c1340e42dfc4cb099e269a2dcd2a30b321be4304459d844a1e022aec4831b4d156e5be82bb13490b16576951e824f0b1422586b500f2049ca104529954e0b0488444f78492090c7b144e584262a92271c59303bd0c8e184831304c90c6e7dc8fbd081e3b320b9c9e3141d04a60b984e50bfe53a410784e3063617a4094815311310c6e33884e5090a0c6c22f8309119d0c6e336867102e619a427284e30522121430c808d0bfe083c2df831b060a0c8c13483d10656156c939432381a6139c294431b811a56b434d80d306360c8c27b8529a4ee01bc10644f784da321a271c4850ce205743fb834d02e617fca748671249a0b9c00d84510d2d05ce27286710cda17fc2718485069a0b9c9ac801b02e60c242944173869a19c49ac848509c605cc1498d9f02b905ce2ff834d05ce003424284e309ca19c42a0828b04324f1c0b984f704d60f2c3fb44f787921fda0b9c20f0bfe19b42428541069a0b9c006821909ee0d4c1ab84e50cd20c8c189852108be16e40fe81728a531a7c0ae44f78cb209d2272c34d28f1138e1a685ff06ae2dba270c3230469137e14a809f0b7d08ce11982448007000c9d444d780065192075c00301d5134600187b68383000c0e0449d80061b4a23ec0030f69117e336866903bd11761e4820c885709b4709826887ef0fdc6148ff687ef00ec01b8f8c841b083488e8fdb2249083610690fd080643fa106c3ff04190fc67c68f8f07e63e521d4c88d104d0e761ce806904d10e762b8957f03ba02ac6cb40ad802e02b2138c63b060a0682080c10104e107e68c4902505da44ca0d3c5b7210a157421f41778a9a41ba083cf530b9e3d52031c3051909000e03183b700c6000c1e4883c80c7000c031883d020e0ef46ae41078006018c6cc839d03f232841268c6880c7018c1d583b110cd018e1ce81070762218c031886f034e05da031c39d0762218c0fc885108e6018a1cec003073a2f941d88864873b000c1dc83cb1079069e95887ec830b14942af40638a5200bc1c887630f0a018c27084e31afe343c22f811729a5000e00181a71a1e06146ee83cb17e211f436387bd212e0f246ed41f98522018a0d3c471020d0616083800302ef11c44204003830a000c0838177091231820bbd2a90f0e1dbc001886708fa0ea2001c0030ec61b1c0bb400389c2138c0d3845f08ba000c27b8390834f1e1c3b78177a59605dc23e83f1079221920bbc3cb079e218a031c1a700c60e74206840b1bd9018e24e839d09c6137c0318a7f0856114405a899480c7134424e806309c2138c26f8b950856135c2278b9d19062e62031c4d1093a0fdc6b884bb073a018c34284e109c6137c5ca842b02ee103c2278451035a2e644ca81f90e322daa268c3bd093b061443343f78912041a1f8d2cb08fa2ff21cec1851846216c0d3c481020d0616242810789ca0ef40838795030a24340d3839d081229a41f88db4873b1e540c2890d020e069c42c8dec834f1e540c2839d034e212c63a840918f906160838795093a069c27084df184635f46b8865d07ee358c05387890f4213440c2859d018a20fc63047898d8e13941ce847d076235721cec39d108a2f7a1cec789020e1e543d18ded17ee0e7463a885987e629a46d5439d8f2a13940d38039076a364c1ce83cd1bcd21161e584e48f47139420483cb18011e263ca890c820f1e5408388450f2a127442c8c231afa35c4630878908e635b23c4c1a70cba139427084df24b61e243d184d1030a2baa42cc859005e13940d384090762364c23e923d070d216663e84e5093a310c021810300e221646ee96492bc1216691a81a6909725a44a8885909c92116425807101a61e54272896b1afa34fc0408d05108a137c2e7824f15b925ae27281a712d2254442cc40910b125464a884e492d311f491e874492a30ec46cd48598762364a425c795020f1394425890d020e2162486c49d10b7310c2048c3690b32fdc2048c009097139424e8c23020e2f7a422c3c91aed20fe02282f119351e5641f8795090631840d382f10522326a41fc48309ca0f2c27281a7107e32ec42583b11089212e0d3883f1976212c2368c6e90971d1423687630d8e11f45f8484588da363a41fc02f00722f123cac49d1846120c605849d0072069c27283b1184e0e741e48c3c89cb069c24e884b09ca2144178886f05da07fc42c44e5893a0a44425449d89ca21142068867081e11fc42d4093893a024a272c4e5077a0f241d883cb1afa35746bb8bdf08323412272c4e50762069c01a840d073a366a272c3c9081a37da1d4c3cb17bd0e761c3923d25950dc61b88ac1056e2c020d3ce0109ca20fc0d383b51809069e41f84e50752360c0d3840d1891069e41f84e50f2a36ec1d48d83073a3304a4381a68f2b139441f83f30752360a272c4e51b411b5629282450f2913962728c05079620fa272c39d1982) (ReplayFast.packedGroup 6 0xdec35f8359117219bc335936303fa113c1bb466f88b62362335c32b010916e611580490096010c005848908e6120c2a285b902b91886515815c8b6b10643fb83590512239c335866f0989169624187f68abb0f2420cc59907dd055601f855d009219fc13485b50dca08ec0258043004e00340058009052620f4192835106a60d1437382a30912120c23987f7086e245c32c83b102aa22fc24d86210b4a1b3c64f900d1c7a3b7480b841920311b3e3c386cf0d961d9c1c3902d206a390484b90368cb33cdc63486591c9d19fe021804b0b6a01242ae858305261b9412c87a3262e19fa3d1c0430092012c14987a30b32120c0ae47a38b6a010c024800b10660c92372c343064916d601f80490aba09b4021890a8abb012401f8043001216d4193855d05260d14137835306a21b9421b92bd24e2250a372ccb311fe333451294e52b362ac2079c0eb157603cc55a45b5864202122aecae928750216021804b0ab900d601a8c5f1c8200a477040338dca0212018c0331dc200c47b445858b6e16cc2da8c412c0d139e29e84e70b091e8656e93fd15851e7e2db85b527c91e6e3cf91688c674ba4319467f88ae239a089c1130cfd1e56454824f12651c16320870525e11dbe1758e248e6309c480440df886e037a28acd3d22fd032e448948a804b0094236802508de083203fcddf18d101ae0358f9108e60092035c06b1ffa04d403f8d4080d7032c2a1806b223600946c8846d0a2905b6240820c804b009488f807f890a05b2012c0251ffa01fc2438d5888a70f0c6ef407f804a3ff43058d4121fa182c46081ff08a63c3a01cc1bd25cd009630580cb004a01ac88d80391f22032c035807e804b032c23f90ed004a145236fc291039505b624090fd2232102488e40cb878a43f402e823b1bae1dbc02e407fa2360c5c876406ba1fa39c42b383d121da1dc47c887310c16316c3f6876b0dbe1d8c3c29215005e159c1c082d111ee1e548388245222e080c2fa8057299604745c3806b196a1b1403f80cb03d605b23cad25511ee0bec69790708e631cc488f4771890608322fac5f50fd9145688c8f0f081e447201cd117223e43b428a811d079e39c487e8039070214f412f83b70152441c787874500b21d8c52c8d0c8edf0974876473185223c3c88e840d090a43f22e5d4e51675165e80282ed21c5162641b863a89db00a4292886c83a704a40e944df8b2e3a2c80e915d0fa625ea259c0a714e510b64fc8e3e87371204467438589be488216fc03b1d510a0e01c8037296d063e7da8fbd0b121dba0c4cda725162aaa06fc28301bd045e270824481bf11fc237848507560a6c00b86a7072a0e4ca0b81170b1a219c6cf842d01be231416f8d10822f011c14983ab0536011c242846f090e11fc0c783c507860e541c9839b0a46505425982510312045c3088f17080e44b208bc52304a21a9c00b88af06a61bbc1928f9f05f6045c1c2840309d912ce87a840321e10e6e1cd823b0d4e505c2e584b3069a163410c82928b970d2c2c6885089671a9c3048a8710ce0bf41228bbb05250e6e27691248537011c1e2810e831f0a0c023818f06ae0eac1e2810f282a1a9c457941706a23e8c1aa959e85070f0c2f1418f8786063c2f1846f08fe5144243804707560f141ca8393021e005c353839b282e0f742c68293053610cc0e7828324ce05ac5328218853701bc2a1418f8bc612cc543847f008e0eac1e2810f1d5e505435388af282e1b9449d89230322267c4cb89a312c2053430f83630f360a6c0c744b3808e0eac2f183c5021e5054353941706a62e4c16b8fa3088e111440b90872a0624ea023c3c5008d02160429122885f0bc48f243eb88060fac88a404787860ef42f1802507860a441368047077a009424283c32876148c85f41c5852250ea023c291077a034c012848507860eac398943b008e0d5c243885d0ee253e43414047804a0f0ca1d84850e620ef406983ab0182011c565941701b649743b8896729f24b3a023c3bd004a0f0ca1d84850e624efc1d5846f08fe0714261917a804b11fc1de8047004a0eac9df846f038b12d42598695014e106c34b4047877a009424280810a860f0c1d5848708fe0cac1938353008e21fc2614047905602040698bb710fe2b2a012c291090e11bc02381c5018a0f0c2178269002e06640cf835100d20c943ca8024838b0f0c21780130036172c0e2804706f21e820e2c3c3085e02842e581c5166a01840fe4795860a1f1a2e5c5692afe23ca261c4c30f462b6a217c42f008e172c77887948b970de41a886da885f059c0ea83bd0a86011c24283c307563bc45de80c5085e23cc183830b10c90cee0ef833b0b9521be10193d290cf51445df899d096513b62038f1082a30544276458da82e16321a4c94f125225544a2834917492196662899b1abd218e2e782408e97136c742874a90bb218c7d4885d077a3e9242ecfaf10de21945088e291f5a21743b286cb10c63ea47c5909710cd21be43183c91f512196431886490cf0ec47d3486390ce3e9421b886290cf0ffc7d7486587963ea22c7c36b1791016e2c7805a90c73ebc7d4840308fe3eaa42ec52f072100d601a802f0076381a42dcd9d1c7d216627b8e1f047a388216ad0eb05a921462a182929097120403948458b062f1cb088a769083113c2da87de8f17440c3c590fa86e3)) (q (ReplayFast.packedGroup 6 0x243c63895a112cd08ce34593db0a2e143c14880c1011a18a41918dc681e70a3c28b85070966164404680d31eda165411980f30c360202079c0d31eda0a3c06080b3011a0c9c1878b470bd20dcc92e87a10f96243c15e80f318e10dd605c828f0a2e141c25985911af6034c1ba8f6d0b2a1164119c23b0e4e08ca22cc29108b202342dd872888b3034c7b6808d068a16ec39185930c750dd604685070522034c5928d1c86e7023406986d923d61c9c1e8434fa49a0d3a1b2c0d313fa04e4536427784ee00247e5435d83de4bd4942938884df079405a80f283e3068c03741df8b06452c1b2409f852a027c44f845e82ff05241ab814906a205fc0ef84c91582253c0f8835d0cf609ba1aec1df02fe13241b98ac10d620d744a781f1036e1f943aa847d0c3e2b3a1b9c68103be13240bf8ac1129e07c4137c735036d077e0bf814906a225545708447281a2b1a0bfc14901a6077c5708ae5088a0d440698ae502fe2e320efc4c3029212ec264835101a62b7435689cb050a2b040db849f0eb21d5c3c987d508b251445f6880b0cc105fe137850082932e9c067c4bb019e0524550835302fe253c05a89cb158206dc1a686b7156a04e40ef417f86a62b044e581e3036e0dd40bf922708b21e5c3af849e82ff2b240698acb15ba2b0435d89cb02fe0dcc3ac875d0f261dfc22c8daf07a64894b0393a1267a2a8a1bac08d036e2b044e580d30c9a11442dc83750eb21e4c22c93bf0969116622c8497159d16e6069896710924c6a0a4ca31019f12ec2658c730c9a26bc2dc8a33088a05240db89af10a6215c0678a2c829307bc2dc8a33088a54a43d9875f02920d4c51445b9836e2154069924118f624a4305845f088e187431994c48b6b1abc56c94108b47011c1e844d18fba13422d0ca79049e092c726459381020084195457d912a367a2aecdcd1c2e23b475d4533a6c6150a28fd42f25d213ba27bc1a50525138e0fa81f3130d1316004908081c7160c0714225956e08920e8c00903a112ce31c853280830974020409984060262018c699006112be0168806807700ec34f44a181a61682103c53d040d127e0f68414889b147c41c43ed81a61e7a14fc29f0a410fa643f943a879b07ec2be437586da0dd21d7c24b12910d2627b9288868f16dc89743439e9a2f6a1a0c84713410cee124897a8563127c189833a83bf05a4b0641b795be063e1588ae3088a06dc51a818f15ce077c55c82b115c619040f4829a856306dc51a81df157205a40c78ae70d5e034c0b8895283bf063c158895301a60d140ef42b1939e063c57381b720e5063e1a68ab9036e28d40b482b110c22b8c22284cb031e20c2158c353158a1af40698953036e28d41a6862315710a6e264940084df017401141b7836e0d5c57383512ae62b120dbc1b7088e254a0dbc0d3088a2b8a0c6c6af0e5d057e3d587a90dea4a0c0af81b70319077e5718ac515ce2b7c4e784452ac5063e4e781391469061e45980431531060e1de802482ab0ef414d413da01e357a079c59f0941016e02d80a5811a113202dc05d01e6023402d80a50542098c089c3cd0965029602e80f3011a016c08983cb11e1016e15083af078e0294048823b027a095c02d413d9652462a02dc155027a47148e990d500b642b20aacb292251044e09e91d307d246ca079c0f302260f2c012411381e6023415080a50122011c02e823b02aa095c0b383cb077214ac2b38d0103061c4436586d50226472a0c1c6750362063a0aac047079629ca079c08d0542011c02e843702aa12cc21b823b04ae059c079803b07fe25242a78c4481e7060c1f6909301e63ef20c1cfb501e6422a0aac437008e2022089c113237e426c7e080f38a9e03ca089c54d0226016c86780f31f09044e8528f7f01e700dc4a4408592722a3c1a38a42809736c45e583e48093229c87f40438906003c0258043077500fe3128292801f02140aa8049007e012c021800b001e03cc18f8de9052609ec08983c90b69044e007804b0092010c0798155052609ec11181a90c4103ce042832b010a003c025835306f603cc2db9245022601ca079c48301e61a6c007808502aa0c3415881cf0092010c1bd8693098a0a4c13f804b001605741f38473096903ce042804900860de41a8800f052609ec0aa804b001a002c07986950b4e077c0c38341030612bc0ae41df83aa262a0c3c2b106160772079c085008601240aa837b001e0a4c13f804b001613142d18b39086e02141a1804300920d441a9800f052609ec01f804b026a0f24244829304de091447f8195199a20fc1a4865901e61844abd400f810a0124021800b0b260a4c19f800f030e0d0c260883306f6138a0c3c00f010a010c024859300160a4c19f8155007e0c7c03781df030e1ca422f86c2830f021402180490096164c0058293067e003c03781df0d5219cc0aa831f007e04d40c3855d0b722a92312d22502b9157618f82d71a9a159c5e693f0801f012c0218049010a0a4c0aa803f001e0c34312866b04d21574557466b8096010c02480850b2619cc0aa800b026a19ac1a1c343065519ae186829304de130465888331af20d4c1a2872702ba336c12284bb0c2202747e6883e8b270214024804300160a4c19f866b0b26230c1e494588b270a4c0ef8593229620cc195466b8016010c024808501a6012c3398155007e) (q (ReplayFast.packedGroup 6 0xa441458f392192458412e82511d3619648464115811200945a6824505d102260128149030a02248d285e325fa0bfc127824b11123a6c43990308113061408a80890292009465881a723522e442604115822a070e0d38072822b0f3c21f818502924d4c03280130012230c08a92cd0622022412a85070a7a070c37c4255887e06140a4935300ca004c00488c3022a4b3418885590112005c12a85210386250420c4255830a0524044828925820a4c0e1c061018906160c2823b232200948b0825d04c6095c8d392fd20624694548908d074a1ef43e180050e2e43243d2828f1e71061611d91911d3601640c282550e3e1b740e1425587a2061412a908d1d3646440128b550cd506168d391911d36016411d8025206214c40c280ef2cc1061611d91a7206214c40128e9b005a0804387921507a2464479c828f21922d54846825922c105260128295029245848d384a304be097412891a525fa3a6c0c2908c8947128c02e8e9a8947009425191a50bc619ba251c14909464582335c28b2191128e0d391a9062e3edc6c88f39234e0bbc89d82770516128c86442e9a5fa0bfa0e1c025052233ec79c4149829208ec8188295232200948d3853122c2070c3a88263211a469497e9514838708ec8c88e9b07a212bc12c870f2a2642320a4d16106560a548c880252062017474d8249234e14c4257870f242a389c38886cb212e0d1443a91a5034e423497382e9098d03f6a0b83ec8113023433581c301fa022411d8673206203a40128e9b021e02e40a48081234e069c29891a504d212bc3be871323221ccc036884f052a523c46d848908e21f1a0a4c0fd1d3619cc818802504da03a40a4466b81fa19cc81880e9004a023474d866b029209b2335c08d2b5a4efc2e98e9b01fa19cc81880e90102069c8d282690efa4be48c841498cd614c48d340fd804a19cc818805d1d36092406982ff25fa009407e80c10ce640c402e8e9b049205248d1867d0a6a12048d4467d804a19cc818805d1d3603a4335c94d00b219aa33ac08d0102158c0d39273176119ce0468291021d19be97e824f05fd19ae1db91908cc302340d387b48cb303bc64444a3a11a015c014802501de090c52784a28887110c9f992a68c9b19342038405230d193679884031e5919268c68e97205620348b745e581a658d222cc45915ea41ec22c8b428af742f477f840d218d15de13d8bca88671b8406d86ec876706840ff88b6865f0cbc156438d9a4215f21bac25f06550ca67d18d4d0d0e4fc2141c7630b16026211fc2831ed1089651482b7126106d619884cf0589069e24083c30792069c0da87f706ea0edc112823f065216ec3214329a82e0e340378433039e4c4c2dd8a06844b069c0da9302810b13242678084836b14e40d3847106ea005c1e783c30792160c2bb87f7036a21d41a887df108208fc5b989ed2bc620b42ce8225118e357c5438243211d06d62c183c307920cac46741a786ea005c1e783c3079214e40da85830d7e074c1a985e50f6e0cac0d341b586a60f0c1e48375036a0d5c1e78567065208fa0dac375002e14e41d9857b0c920f0c1e487f7076e505c353859d25164894af181b524410ece1ba83b707860f2439387f70766505c321c6a724da16721d9c3c9098208fa1cdc82b25150dd61e483c307360ecc1e48375047d0ece06983b28c7304e442e463386be2b2a20cc419052518a622b87070bd118961e4823e8967115c259458d868a1632310c45f06b1166e8fd859a8b7324a44a784cd12a9164e3218d688aab23742d141918322371460f44df877a4d8a261c16f24da0eea25ac6c11b6d12ce353859c82df12cc0b7405f80be1552259ca710f1512a62838b24892f04e451b42cf859e179a17fc2ff15ca06dc3088add2ad2273217fc9cd15a20bfc56e852310c220641ab868285ff2b7417f8a33092e2b94250d5a1036d0bfe17f83511585125e17f835315850bfe17f8a3316b22b7435e817f2a050bfe0db82ff16b250743ac87570fba1f540bf8b3085ff0d5c572410785fe03bc08342c590420b149904459a3f22be415d89788837505c037841a87db239c14943dd8d1e124a1c6d41707190dd612c83b70792098c9df810f01020f7424483c306ea12042ce4375876e0f0c1e4858306ea0f76053867d00de376424084710d2d0dd650280d1018221e409c84810ef50dce2ce8907090612046348b5f13190ca63e58fa327e20b5c6a69453294a04e42228447127508fe1e183cf041a08fc240832901020e62194c323078608fc1e795ad277e174c0fd8c64847f0f0c10684810786072c14883c3076e0c8c106802505b60ca40e59417079e06ac5b99353047e148a194c3c3041a00940e5823b07861fd42fb82910d0a1152191c3c3041a00941e183cf0646043c3fa928b24da134c0794323804a1a9c1e1884b073108fe3fc83ff047d0b6e4618583076e232c3508d3b01c648c40ea86c118720ca2167c2e107da1bb2071c583169a038a144c51705b60a2215ec863059d0106046804084cb14c451c423381a60b0c09c8c7081e70dd4060808d0172136c1ee84a9051e145c28384b30a1e0a4425d80bf01a603a40798b250466165425085bb057a099497c88e30206137c18142bd8a1e023406980e90e4e1b8c0b942338522141c069808d164a0304147851709661a2c9ed8233036e) (ReplayFast.packedGroup 6 0x1f2c30583bd086e1144244847109020ec4b22834d0522232425186f10aba033c085831b16ce20ba085c02101a6052a067d40d02c617bc3648b930a3d027e0858357019e008404f869b007e0ef42288489090221745558d290465042e0a98481007d027e085809f007d042e01f810b08bd054e1de8e748217033c1ab803f02160084119848910b9042e1de885f077a2d2c95f40cf877a0234085803f0902033c136410b834e00fa067c2911b4d00fe228803f035a054c0858021011a1ca41ab834d011a034c067820f09a60f7c1f0850700160864592420f877a02346d382910792164a0d6c34d06ae054c085803f00420ef404680d309760cac0678da724da0a442544163a96211920a9c08d00421ca40a940cf80421f2c21b80d305fe033c919921d0f522acc51489c725064e220a9c3bd06ae54740b18aeb10ba0a4417887188217054c0468081077a5474046810a82c7463c8b483f322f1054e9128163267a054a0b1c6ef0b22134c1ef4153811a02041ab803f02a612ec1a684d307a600843e5843707c242a442e921d13d60d9409c952927e634da0a9c08d01020ef46d3810b852250da01fc03f021505460a9815082170ef40858aab097647fca8e8357004202340698291079209b420e8ac1139628c443088288217042c09a8021077a02340b184d30e52369c249834d05220d3a0b1c10b06ae0084046872902c61144945416381a600841de845107be0f8414392bf0bca052e09c964a82170ef401f885d090604cc6d3403f811a008439440278b822202010c48f07920ef404680e906a600849ed83510d16009c1489405076200fc18c81872bfe21dc3f380f381e6292c42e805122ba2bc4a9240f397c60164793840d22d902de017839080a3292c95f87e70b9e1ff201fc03f011a0084013829124a607ec08592c504124f6c344835106a60ef41e684fb042a143c44d91eb13a500fe0468021004e0a44a02834527b61aa41a88353091e0f2421b826b1f3605fc02888fe804f00841a293db0d161aa41a88353091e0f24046843704da114c0bf88ff007e009c4558051996629445124027804202341e4826d007e123c1a2817f01a60bfc1de89f303f603a401383cd240e102c081813309021bb45e9403f877a02340218546804f082c010835106a6023422981fb077a224c01392c5052654742e99224804f00849ed868b041602341a9835108a6224c1a28827249a061c24783c9077a27cc0fd80d302061a8c34885ff14021144314885b00a21c62010c353011a008404085bb08a2123c1e4836d077a03a41d88481091206b426180b713e6114c01f802707c602fc01d820118d21c4c220873324960af402c8263238902de1de8353011a00840408451090211c41598541015e0a440ae402188a20d4c24783c9077a023406982ff06a205fc01085bb08e212044818c69004e51ac00580bf258a298a013c353077a023422983e32089008621b848f06a20d4c1a288ff06f60ef41e4887702fe008419381b701a60bfc22881fb06da023407480f305220a2c085925301aa16a40a5816307c626d4283861d061a08641d88027041e02dc61282a505ba44b2152c2ff050a167c27c8ad2841f0bfc2eb94a9050902de2e780b707221dac39b82c9054a237a0b1c1630aa6184424b414b83f602340858211091e0c9c06982ff07920ef4074830904ee26d4499811111520ec42e782a5016d03ce1bd8345091e0d441a98021064e0f241de808d0a8a03cc282820f061249341828a010762136c2b2964509721a54510814a81e702341a9848f06a2114c1bd8021064e11440fd83bd244a0f8c1f082930b2a03cc081830f140212b40ee4505811a123c1de83c910ee008407483b117a5123e1e483bd011a08ec12284510a0a0c9c18585a10bd20a443e2831108120fcc2c98707091e09046bf824f0e75123e24782408b4307ec046810b258a0f24122823b24a61b8c28791eb077a035441982110f2a07ec046810b24a64b141e4824504761b8c28783bd23d60442282c3c9048a08ec0fd808d27b610743458291280a4b1492983cd06321b8c2828511068a334410c455f834e02022acc59f1709151e05f804e898f4174774840d2065128e2518a0b13f6286430f8c80894750344fb868713fd113630d844d150d02be2dd812b07be02bc082448f9ff6093473744538172035492887b0835b07dcb2480c1039e06b2205d18521e2173c8c343118b425102174d05d1dd6102c81b4289abfe23aa131c0b7206e1df48cb425584825432123c9e51fed088e32788c8843b173c292821c83633b94829840f209d05262438004822b08ec0028543000a091c229408980862232002c089076e178c01292fd022a46940028f390292469429291a6829306c414a8025044640c40a49160844708ec14a87a50e261c4439986cb059a50c42b780ef211a151c74d822325ae4582002c28f234a0094044811525fa06c48b091a70a4a0a5498d814925f200120d8c089004a0ee417f824f1d35052612e82511d36157c8464115829240c408a87f707de0a4c5df8b0f22760bac263848f1f6d04560a49031234e04540448255000a236c89d84c705d612247db4005851e432481891a50a4a08ec012908d04d2001438781b100b606947db4255829204548448088830b35e414783ee8293045401291a7234a))))) (q (q (q (ReplayFast.packedGroup 6 0x160c2e3404d82a2013443a8375166645fa0a8c583258105062b385e2822b0504769815302c60544795811504ba097c1288e151ea600945b38ef682c7054408a805d1c2a3cac19382fb09023d5c0b18f1d02963bdc2fa8f53076e3d0c3a28763242a0884121802482c70bbc7ab415b8016004c5424153822a0e3c3fb415182822dc408a838f1239052e1288276828304541c785a4822b3ce42428f39022a050477283c31ea63cac5dd8f55004a3bdc10e828b1e0505061088f39090e2dc2099c4a709b504b628e8f9d0ade1f043e187690e2e0e44a648ff6823f40047399123101a442a085c58304d504161dc83ab25f210fa081c3ff14120ff4157905d0bee3dd2079c53504c9036628c82930502352a06ac0b5031502f6a6287a90faa1eac3ee861117d6173c21e404b827203aa01fc66104d1008e000808d0042008c01f82911c8900fe04680230042030401f804a80ff011c002404b80023ad410882f11c5e54ec3f7403f804200040128023011a011c0d380051afe3ac2011c04b009e00040468155007e1cac0008022807f00fc195803f0096013c000808d277e055400280d3250249740fd86cd02b61c9c8f58c69120d014663480048047014494a83b7004501460d3804b80020554002804b004a013ca5d808d00fd013e14880208097012c069803f05fe00040aa8005004202340128249052254bc7b7890720a61c9c0d386d324d24154a41849b0e8a41343b18785170d012e069803f05fe00040aa8005005e0084060808d004a09241488001000a034ca97890720a61c9c0d3852f0da649a423c849b2a7641342869011023e4c641c8403f82aa00840468001007e157c1e8804b2502497433a87890201012e04680810002157c9df8025004202e4060848105220a3c1928deb09ca1674134830d00de012c310403f8042023401f81a7149900fe010803f0522422201fc00102aa4a5411d802380020014074946322d50086046810f00030f240008693007e00840278023017a03cc0288043021502f602780010d361a2c01f862b0046061c028c02301b2040c000869b007e00841de832b020a21749b4823321ee439c87784930e8a1d8c3c28835170d008e06c80010d361a4c34583bd011a034c07481f70182592401192c501ae036c368824505fe03cc43b80bd069610cc3918627074e014205ec021011a1ca40fb80d9011a008c000868b0d26030496286d10042034c12282ff2c92035c06a9405009e040c01f83bd025a010c05e84bb257e140416189672bb2063a096c2091b8205d206cc04f0412040c046821501b204b40609649280a035406b814102e904b609680d9811a0004349868b01e60204180804f0392085c30183130c260364385412d809e0a4402780010d2600fc010808d0ad5042e0a1812311d503ce02780010d361a2c01f862a809f0004010808d085600fc010804f011a000408585f901e6107406982ff0c161f2c30e8437036e218490b8c810fc228a41fa8ac0809f040c000869b0d261a2c1de808d0182592401194052c3a0a4c06a80d706962efc3ec81a9009e05d4391951c821700843e583bd0a8a000434d861d007e023421b80d306562c9408282ff036e4da40858b0f116e259c09d85008217008409983b3021308cc42e4103807e008404680d30206030408483c9021609b420e82ff036e243c5d3859f0816184423b918e82170a4408141098002180434d868b007e00840468729065618ac989842a820b008401f835882070084238808d0e520ef42368da681e70cac957842a819f04e4514406d93ae04e451e400180da033c000808d00420ef4074848107620f2439488770fce040c11d80f282070ef404680d301d24afc525824f00a20bfa067c48300db00041de815d00da0234067964901aa0422067c001019e00841de808d0e52369a067c10300da000401f8021011a034c29c85410526354c2298359067e367c08282690d86033c92b41058002008419581048207040c0858511007e186a085c08d00421ca40008104821311441f14105877a369a081c06d0002587404692c5007e008429081030bfa04146cf8eb8820701b4000961d0a420234962803f00420ef49338d9f06b219447b581870925033e21185c280db00041de815d007e034c010812c800301b408585170212040c01f80c100420d641478507070a146c32a89e91132000406980cf025b1b0c2ca406d82a600fc060802106b2042c28d80b9017e224c2f4833900da209a000c021007e0d6404684db1b1a060432f812d00025912085c28f004200fc0608359011a042c26d8d8d030213642f4815124aa114425f410b851e0a44010803f01820d640818109077a0234069814b24d2042c0a9831500da082c18e816f0f3a157cabf415380420c92036c03f018200841ac8103021202e405f808d11260c542f481791baa2044036870c829702340c084d9179617a40a8816a821749a4067c3bd1555027e1838c54807f027c010832b019e00fc0d383bd011a1204085842b05220eea085c03f08be027c01f802106560c9434d810b0456082c34680cf077a36fc240859502dd042e04f802106560c9401f81a70252023418e826904120542067c021013e0cac01f86170c320364037845f007e1864010809f064a069c195861701b20234349842b04120854069830d06ae) (ReplayFast.packedGroup 6 0x249a0e4c001134906b60008998835300044d1418f800226120c3c001129d06160008912830300044ae4179800224520b9c00112c5057e000892082ab000448f4151800224920a4c00112a905160008970827b00044d64137800224ea097c001125d045e0008910821f00044964109800224f2080c001127103a600089a881b700044b640d7800226aa069c00112c10346000891a818300044c040bf8002260a05cc001130d023600089348103000449f407f8002115a035c001134d013e00089888043008401fc345065500860008d55293a069c0238b73016611c4010888b0b760d64936837b064e00cc2f192ff022e3a14a2c843709c206dc258831d028a05fc47f84ab2732576451b4033800212ca010c0011aaa5274aa2805d05220a3c5b9888b2636105c0d3812b06b208d412284b50042069c17f83b1174e240c27588a6804f1844472402384d204ac5a08358804300042f18235048a148c17f8ba709d601aa00bc01700030004046810f0182035c03f920501b6009c05c808d0102008430c8617009e19b401f820b0b7a1812010c07f01ae02fc05c9205011a157c040802100461204019804f06b20a3c54384e5179502fe03f80d7240a034405f80d317322eb4547887d16f5035e069802301ae2d8c010887901a202cc09b8b9328fd036e19280b881af02e4046807f0abe00840a8800125020c7c245948f0201034605f80d30046034403f8a17240a27ec04680b91376020450c80e901ae02fc04680b900fe0204069802301a2285c50c920513f626ec30c80da81d3185c06dc4611435035e05f80d300460344000808d017201fc2af80210b46282c30f920513f61f2c1d188430102182c11392a32636179462940bf811a02e403f80810c16008c06980bf01ae11144de920503d2132c4fe8a0d0d7a147c50e40d781b6035c01180d3088a2e7a06dc0d7017e01fc06d92050046034c222835b1701036e01180d3088a2a5206bc08d017201fc040860b0abe008c00080d301b611145d8839701ae2a0206dc1ef004202cc26584ef0272057a06bc6b5093102fe05c808d00fe157c0108151072e034c01180d10102182c09b86b5093211145c4407f81720cac000808d03f64d8405f80d7004201fc000808d250207ec92e81cf0522164c3668c0680ff02e401080db00fe0004046928103f6035c069847f0e4e49b49df86cd01d1036e000808d2502035c2aa8020817f0d4c08484bb004202340008a8701b621ac05f40db821212ec06d88fd0279036e08480db025e008a09ec021011a000405fc0bf0ea64972097c43b099e2e3a084c001011a07ec9b0802301a6132c43c40d782fe034c17f80210166008c06b84451582272c51886bb1051035e011808d0002034c06b925c81d3091404680010aae0c8a06dc0db011a000492e40d781b62b2a05cc0b90046023400080d303f64a0492e835306a249c402793bf06fa114c06d80d7017e1a2c0688879027203a41d4885c81d3008c04680d30e3a08c431940b9809e0084074800102aa04bc09e88cf14e602e4060828f1b1a079c0c38108827b05540008398825f055401080c1011a000413683990002233c1db80010836120c0a440e98046023400080e901be2cb44678a7309a60e6c6cf83b7009e09b483a8172822719348bd40638bba018a056c0d30159017e02f8291025e1afc1b38357025e034c5b9858326a605e409e811282f31afc40a411381a605e415083c7022505e62c180d3087e0d7c1df8d5f009904f635f8357025e034c5b9858326a6017403983bf009a48c409e416b9e9e3fa41788348825f04bc02fc67100bd04be0b5812f178e452c35f92ff06ae0a440bc807304cd05e60698b731d0a2de40698d552b3209c20b5c35701a604bc5b98e8526c61afc97f83c106a60a4422d95b716f20c2c0fe81d6825f011c1ab80d3082204ba08bce85022d04be069805f0d7e4bfc1ab8b731d0a1384425843e80bf21141a9832b187e034c00b835716e60a3c0b5843f177a04bc35f80d3002e14fc63d861704ea017c22f416b8d7e05d4334816b09c105d60698017025d05ae0d392fe82c7160c27295b682a70fe49354151811a00042d141498046034c0a0c8790c72034207ec1ab00b5038e80283ff1fed01fe0228904809b013407e807f0362178c071807f81fa05040a4807f0812013459389f118d1052601285e326c647740bf8249079e3aca0a0c07f01fa0134369905281fb178c0a9802501fa22d45938141090638ba07ec141009a178c9b18f6f02920e3c0a880fd034e0a4c1f78185177e0cdc195896e82a305040268f6f0292034c2fb8150809b178c148804c82a30e3c1f78291120d050659385e30282058c0a8905301c7038c0a9416382820a4482985e3034e10ba0a0c16305220a3c0d58047000a0fcc2f181a702d614c44618025026a0fec25d93630282171417890d11d6a47342c58249095e05d443d81b70e1e126c25286ab0c6a1e148ec87db0aea1f5431e866282d7230c09a83fb0bc6069c0239055000a241c0ba84a502d641320bad2690742136a0b5c1a7112e126c3c68b8682c7178c08a840d02a70f0c00240e38bc614dc1c78b27022a499420680e30802023c3fd40e382a203f407183ec81fb03f40a8c04d0bc503f62f183c30bc60edc07e404d822a013400e8533081a0012026c04d079e)) (q (ReplayFast.packedGroup 6 0x1bc1ee4023a6360dac5e483c906ce0dca00fc03f0522028401e802102c60a940198345063e0b840238441051e0b7400f806300462f3a01fc291014200f401081630066011c147803f00c70f442b188010dd100fe1478021008e028401e8033063e058c14882a5068a0b8422082dd04d2007c1bd823b0762008c01f807f03e24c6c16c813318d2018a01fc5db081231dc63f84eb084206d47b84023807e008a0b1c291088200840238033068a069c152831f05c204c61e488a0820701fc1e84033814200f4005804700421104148828f054a0d640198bcb1b1a2a1c098810326c62a1c2e2823b14a60ec4227928b0325040e13480b3020504c65e581a7026211ac24941319796145c1f290450ef60bc47ec403386b2028401e800b00421104148828f054a0b7401984db0262116c0b1826882630ce465281310a2e166c98d84be82c709640d3816b179206fa019c3590672028401e800b008e00842208291051e0a9416e8163038609a40d3816b26362f2401941c3994a0c142cd931b0385058e050803d00420a440b141c386ce01fc232859d0a2e4a2c1728bca836b06d482f82ef202906d602a82f12385064e822877b00aa464c8dd83f32381040e12c810282d70b24162833111460af2081c4e50ae22f2c16481b5058a0cc415e81390d56575c0c988290c622dd2050c103068a031405380a1008e0084148828f03fa15a4479830706163634155904500b6116c16283310586568415e4103818a00841ac8379063e23cc2b4407794aa2a5c14b8a5e80c735d45e783f30bb5009e3088fd88043011c01081a708820a44152802700be0d341e48062804f00842208291004e0d140d3807307920a94031c05305ce2282013c021034e009c02e844105220a3c03b830108224c6c1e4872720d649b4031882d0492241c8178a090a7501de0e1802080c70bfc27e859f2c4210bc4834021804e008402e844105220a3c0b58311048a0b54240869d008e1f14178874507fe1d8ca9787850762040c26d807708da106c24d8f6d26362e1c03182ef202505ae013816b04460bfc220829104420ec4a5d835f9f9e0bc4a9c91e284470ec42f14221890200820b5c021090205aa03bc5a3089e01dc425416b808e05aa0d9c47701460284187807709b6235421a416b80ba168c21b8027051e040c039841b036e0bfc98d839b06be02f41d14103851e017c1a98301007f4c6c03f4027807e009c2208291008e00842408c6908a901de23b80a3061e1d2c03f4027807e1104148828f054a0b748028ff11eca162c03b81a7020605ac0138fe082d7069c80383b71fee40142968ff90e8a0bbc3b18ff3242a026411085eb1045040e18783bf01c706cc0124077852201742208f65007e008415282dd008e38ec7fb9005200614943f687630eca48543658481200e0bbc7f98d431fc2038c03b94cb1a5e50c4012837906f60d1417d85c5052a109a01fc021052200fc0818481200d040e2208291007e3d9415282dd020609141778d431fe5040e148803f200a14b402e8e3b08823d94015828f1fe2162c01082dd02063f841118091014e3fec1c08fff02d604742f683ad0a163fe21c0c47507e63fda111c29100ba00fc16e8021051e3fc42208f650206182c80284771fee05ac4f2948300e61c9a0b5cff707023f84802852d0b1608147ff85ed02d61c242a8872082d73fdc2f88e3a820722ec89e403f85221104010848105ba01747f4824d02d6319c013c8bb0c750086013803f00421104023805d0522040c111924d0925088e3c8858905fd040e0238072804f00fc0108441008e0a4414782a506560d4c08180730792014c173863b0746009c1ad4103808e4c6c60c872724da00ca000c0010205005e00b8222815f005c05742258002089222cc00108b10ca6000832888ef00043c141b5800206d2042c00101090646000819088cb00043214461800216e222bc00109c507c600081f0853f005c14f41df802e077a229c00127c9114600085be88830004aa2443d802e3a021b8c00106e110ce000855a873b00041ce41a38002068a0ebc00103ad10ae0008a92883700045a941af800206ba162c00105891046000864681f7000407d440b802e37521aac00106a901d6000807482cf00040b3409d80020272200c0010c110fee00b8564868300041a043f98002421a0cac00103290fd600088ee87bf000452d43cd800223821e3c0010db50cc600083308753000448b42a180020a821d1c00119b50e6e000933a873300044574397802e263a1bbc00106ed0e460008abc871300046d1438580022c4a1bec0171b7d0dd60008d5e86cf00043534365800233aa1afc00126190d6e0008cb0869f005c438433f800223ea19bc01711f1019e00b806683b300040ec4323800217da18dc00126dd0c660008f46862700041c4430f80022ef2184c0010a450c0600084c085bb00045b942d780024fc2164c00105ad0b0e0008fa2857b00046a642b38002551a152c0011aa90a1e00094148503005c44940c580020312073c00101cd07f600081fc84ef0004491427580022562133c00112950996000892884c700044a34243800225e211ac00112e508ce000897c846300044ba42278002251210ec0011231083e000892a841700044b242098002256a0fdc00112bd07de000899283df00044bf41e78002) (q (ReplayFast.packedGroup 6 0x1fc1b9404f8096004c1b5801b001622742a18047111d012e04e804f056a02840258351056e02e41ab842b069608d4320836303b202a42d7803b03dd013e025835706a20274027804b06a202741b883570412082c0b9881b0681013e16085290856016c30886ab00f207ac3a083408097027402782c1056e012c1a9834d147a14a457a816926860dc2025c09d009e0adc0258a49148e184435589b100f207ac3a08a3e8097027402782b70582028c582834513be2bec025814d1621028e02781e5013a0adc0518345015a278457e813902d20584379928301a902b61a2809d015a1f843f884cf166102b615b87030dee058440e89d48147027402782c1085656841b8404f8176013c0b980ad0146082a056c35302e608240c0887d02f1013e04e82b5019e02b41a2834d009d02b604e82b5019e02b4068835303cd02b602e80bb0272027405082b5019e038c07583530d7e02b4195885d03b21244a29837081d7038c119806b08a21ad41ae40e381720d4c09e40cf8176033c0a88139035a26e40e440cf813a02ec30886ab019e04e40f18bef06820d1411884cf0e09033e308809d056a016c3558345043a055430f95210c820d8c3a4847d05320cd205dc09d041e042415a822506a6045c040810108025762054c6ab0c3e134408c40a1813a0c041a88353068a0e8c05080a9041e0ae409b40a986b6184405182b9048619e40d440a3ab4207ea050c35b1616568475b409d813a02840548357014502a65118a2905760992051c1b7014202ec30883892ad20dc2050c09d036e0d4c1a88a37135e18441a8826503d606dc1a98a370d5628c4516810d01ee1d0204ec1b7013a0d4c1a280a10152184425086ab139604e45f78ace813b028c04e81b706e21ad41c495a10272564c05d885d097612240ba40c386ea013201dc44f0075028e051832a81772b1c55482bb0291028e1a98345014602a64e88149157604e4abd80ea81470d140db80a32b422ad2051c1b70d56184405080a3027206140bf80b50375028e0db80a102fe1c12050c1e303ca061204ec30106a60d141d181b70c22027433c839a81170b8417180151b5101be37682a70bcd018e9a7818680c309941638a2880b7034415b89d6807f0c4c17f81b7007e0b1c030841106ae099443e8266807f0cac189805d05fe098c01f80630ba201bc8be805b06ae167c208406f87920f0c17e8d910605018e74a918b01ee0f248bf403f84c60cac0db831300ba0bfc2b385cf29f23a541de805b01de00fc1ab8f312052104405486110a82463a030c1ed028e173c5cd405b886e06dc359805b058e0e1202dc437019e2afc40c8ac0807f0bfc2e7832b18d2459a01ec03d04be007c149403d834e0edc1e783c30792160c161931b0b0200f43ff85eb06ce3a3c8b0917f218245ac94a9083050602da01ec58305860f0c1e4931b0476081c1b3830280770b6c2f14033807600cc3f187b3028a04f40f3806b0cca159c03594c5073210e425a81f68077051409e804f03ce127c3ac81ed0d6e5382019c75f0066013c3b0806a80671d1c0a2813d006654c40f34033868a0b4c1194027a092241a010c2df007608fa00fc027004600fc01e801f0332067c148803301760082019c3cb006500fe1e48033803e008c2f185831de1008e01180279de2007a011c01f051e00f401183570356009c12c8033007e4c6c456804708c900fe19882bd05861844ab482c880670f24013c01f051e00f40118357004e182c019807f26360cc415e82c92ad20b0a019c01f06ae02ec061828f007a008c0cc81ab034a0d540198061007e16ec98d883b08ca14fc2344027804e007c0618291051e00f4011835706aa0c94109803f101e0e4c2a2403f85860cc4acf82bc804f007c148828f007a008c1ab81ab034a176c01f807f26360b0c19882bd0992009a01fccc507320a1c2018026807b0d4400f403386a2030c1408324804700cc1e58023008e007c0cc81ab033e0a440b78351064a0e741954033808e007c0d5820c8047007c02381ab08b900861349363089e37ac1bb8324803f007c312801f004208ec22082910046171402f93631d0a0ec401e830f08ee00cc0d980a3096e2a1c08f403d8b8a0fdc7ce812d0a9a3f12011c047004500ce187805b0782038a011c01f00421104148828f054a008c98d803304d200f43eb828f26360a440108269007a007c220857f07fe01fc012403d88820a4400f802104760a9401f8ca507ae145c936845518d22792011c291003e008415282dd007a018c011826880c747f4732403f84761974881403d807a0a4400f844100420b740118269007e0c7c138828f06b22f2c00f85bb24d212040b7403f84d208e4095863a807b1104148801f00420b741a9834d004609a401e95ef047239942b086210c7500f61488021003e1104011826906a61394186803d04e219c422f8b4b041900f60b783f10ce213fa011c0a500b6091c802401f80421104148828f054a011c00f805f06a60d34011803f00c639941708269060e00f40fe83c680c7007c1a9805f054a0a3c14884410042011c0598023007e0b141a6845902d201bc19287cb059204e40c586ff0dea018c186826921b60b5a031c2c502721a3c3108bcf0bb631dc6bf84091ee100fe1a98deb0067095c0454023834e04c412c81a7069a08ec402924d0046) (ReplayFast.packedGroup 6 0xa603886df0016440c1d883c90dfa105c03f4023882e3524886401b9642144a005c00b0036008c01a8b5c8047178c1de800b003600a4088804b0e02008c014832a8047002c011801b1979008e026800b00362132005c03b0016489400d8292803337cc2068a128017017c0059607003200a4195802280bf008c01492c128d6150c20d85e2804700a401183e102b600a4011922507c202ac98e8d03087e0ef42f18023078600a421f88911a05008e61f805f006a10fc0148585003648946d39459178e035495f804b21424c74525850f046e093c26a802280bf00d41e4801b165900d61e18da48037006c1e585e3079e006e00f8035003600a40d38d91076500d602380290036035401d83c9009a364401a824906e900d680e83ff2051006e01d8e85005200d40258047087e006c2db805f00520a3c9108347039e0194287806b24da234a00dc035008e10fc014804b045a08bc14894591d0a00a402585b700be10741479221046e006c035c43d0356119c0c44035808e171401d810501aa439c87a90f321d214bc05b87650d9607141d24029987e00d4adb8291005100d600f802980d600a401a82510516498a014cc3f01aa02b426f806b052a08ec2e2951d007648942bd802922ce3c94077863e805302b461f858326c60354014823b0b8a2a6c01783b1015e3c9ca4b83a4815f00bc2c18a9b005208ec2e2840d01de54948b640ad806a137c035803b015a48949318251257d02b626f8110806b00ec01a84df00d616dc1bf829304fe0f8c0884035987e137c01a858313e601ac9cb86a91c3a0a549b18437005208ec2e2829304f600ec91288a919923b8c40694c905961c4c388921d0e661b2c16684f50ade03b407a84150a9615243ae87550efe107c5a484d7171d02862a7817680e7162ca4c406ba6c60ef401d806b015a27d410b80a100e611c424080ae815b01ac2c18bc728b24d8c2d980ad0ced01ae0358110815b1afc05d81e081434d8c1de92bf00d703742c19363187e03c406580ad22962f1ca2c8355064a038c050806b035e038439a87e50c220844128867b0c3e1d6477a873d09760bd417c94bf05a204d418e8cd314fd038e9b18437281a03762c180f126c610dc61f80cb015a03741e9914b0bc21aa45e3945901c2084412880e306b20d5419284f30f561e9c39e87790076374c52b957d0c2212ec17a82f905a204d444240e381c6032c2c19363187e03c48a58bc7015a03841288211086e03742f086a928b23a141a587cb09e61eac3d3873d0ef20f4c21b832503fa073418a82d1084a0bd46e98d370c2232b2071c58326c630fc07880cb015a0a2c070c293177e0d2c19e832503fa0e7206ec58301e227ec580836311a223348a58bc716fe02fc0509363086e00ec5b085af05ed01ae3a6806a815b137c06580ad02b9032e2c180f1187e56dc085914b178e137c06e80e101c6372c01d92250e0e120c42e8215067e01a417780cb09aa0d6432f80ab01cd032e9b18d7301961d0c78c9137081a1e6a071c4df1b4d03862408b370a8200ec05740dd89be5472050c433162d00a69b183bd0052007c2c180a101e2077c742803b00521bc412a9225052601cc38382890b7635ba050d3630b0602847899129081a0aa2050c01f005302842c1823b00760374120922501c202cc20790f301c6103c0598e93218a292c8c29183005203bc1028097091a0cb413c811d10b9038e5258475230903862c180a12b6e0a4479740dd8b06462a050c3cb26c5015606e80d50142439c1e58a7322ca0f2c0029167203a092c2038f250b9e233c191885d00aa0ee48ae40a181ba0354070916721ce038c85e805d04a6098483f91650a9e0282071c28d1659028610d80a081c30f2c06a40dd878a035206cc2f110b9035606a8e8f019e0ef474540d5819e3a2c21b80471201033e74a80d501b2033c1918c5681b30e3c3f340cf871e1f9c1488e8b10ba033c06ac4091d21033e71f848105e23a5a061c56d192254a4340863681770e841be406386ca018a056c47f1095004e00984c4802b00540e840a9859e109a051c445053502862b386d4813b01c459f406f852601bc06c405b8662184415e404f83fa0772022c4230851008e025801b04f61c041ac401b8036012c98d8023263a498c0e38045052657fc0a58d45009e0f241ea8543036e54741f1850726721ce4487404f838e35142f183cf05fa0e42022c04b00464c6c061801b0096008c98e80e103aa071c0e792630b6e171498d81b703ae0a8406282a5076201146a18d450562243c2ef86110c9212042388a888047012c98d801b009e0a4c23b807f00964c6c56582ff000a008c9818c692975008e025931b0526008c18d83de809f57fc108804b26362b2c17f801b05a206dc02782ab01c2022402d809d032a202ca9487ab0e7a184405082f2813b0d1417f873f01420274518813911fd028651b813913a102761a281b7017a23fa02dc04b26362b2c17f809d036d013eaff804b26362b2c17f81b70296081c027808b068a01842088063287e18442e7918c809f0174025822d045e150c103931b074e040a00dc1b70096002c00d80dd04fa4c6c98e8acb05fe013c02d82190a120b9c1a2809d80c210443f98063099a50fc30881530b9e19ec3d7405b8096037413e931d26362b2c0058013003622741b5888f014e)))) (q (q (ReplayFast.packedGroup 6 0x2fa052cac1026606dc052834b069a28a4563861110490296559813304c607cc052835700d22b1a052cab30266098c35c8623145101d62258075138e030c4ff409fa05203648c7408781d21fa2038c08703ce057c06d844502be01c408b83532a6a0342043c15f01b61114043940d01a1021e0388117068a4fe410e407181b6057c1ab81e706a20d541a5821d00d31904051405d804a09aa02ac02501a90146263840f29d5010e0ea809e808301045c280b9015e010c537805117422c12028c05100822e1405c80af16fa112c0218a6f1a561ea43bb84cd01ba156413780b508262d1408a83d30cae15dc01481a30f760ac498b405180822e1405c80af16fa112c0218a6f099a02cc2bc8ad7168a2c1413d931b16ca24dc2214043815e01045c28b7d08ae22c43d487d509920d2c68a8b4480832df41ab8a6f069a02bc35c80b90c462d12018c0430b82039498b825b00d22272013c28b065d00961e583c5079e009c012805d0082095c12e86a517ba21a40a382af0a9e0ebc2418030804b0174012802707960f141dc8051052616341f6405184ba2cb2012c0250083009c1e583c516590096043802707960f140208257052600941f787f70832163c05884811516016c5fc4027803e01541e583c5079e0a4467e829100a2009a02ac0a5079e01c400f8054814b01741e2823b0522052c07e80a52091052e1fe83ff18d24172013c047000a414c01386d3014b06ac0524001879e0f240004147803a072a0a2c01d077505060a28141003a39aa0a0c003004a051c0a28141029608ec2a18291080e3c2a0a5c291000600942e6813304a2007483684ed1e15051e0a2801d2201051601283ff0005050600e8003004a0ffc003816d08a901de2cf80028017002c03b405b8016016a01fc00b007d04f60058140826f002c194408580160212099c00b05fd04b6005829e824b002c595411f8016279a08ec00b1ed9046e00582068233002c162411180160a12085c00b20d5041600583f88207002c1e640f780160cc207ac00b063103c6005831281db002c18440eb80160b5a074c00b0591039e00582c281c7002c5c940e180160af206ec00b0d85036e005827681af002c12140d3801627ba067c00b1605032e00589dc8193002c54740c58016285a05dc00b031d02de0058136815f002c5c040ad80162dea055c00b1379029e0058b1a813b002c074409b8016036a04cc00b01ad025e00580d2812b002c57c409380162c52048c00b1489023e00589fc8117002c5b6407f80162a0203ec00b152d01ce0058a9480d7002c50f406580162eba02fc00b1639015e134804b262e25dc1934053812e01ca026c2f10055007606f8182801b003414892be801b002c00e890504be00342d3805309ce0b9c1bd834d0d8500e62068ec8803b284c6478291003a10346f9402b807200ac001829109d100e601581a100064414206801f1e2d00de005803880570f0c01580030e7e401c01b912b07560ef41e2910f004a1a74665402ba2561cfc1e285431cf208ec148802b077a009404e800301f21734a9283ab221d00ee5878305011500d60058a1f0b962eca017c00b1436167c50b402d87a200a6005807e8047109422940018786000414885a480030f0c2d2828f0046003c1e180010906167405384f70189000624180230786069c44b83b700520004017800b18d200b411d8249047a049402980cf194a397a017cea10676465a016cc690492181a000c3c3026a000481b402980460f0c01483c3034e225c1ff83b70786100c74e833b232500a61ff84032065008e1e18770800f059c24384830775000e0118003090e12248968483224a001c73b859703fe0f2c5844023800e39dc1e282910396001c1e58e76800f000c00384870051001e011804700464014016800700e20c4489483bd07560094047910d103e10ec62540238016401400391290046072c1d8807f221a105c049402382ce000a003c003000e008c0b38cc28047000c1df848d075a009423d9125080a0fac78a830f071a13da003c00300520a441df848d1e2a00942029124800743d40019129034e44b47ca801d05e24012001c00321ea00d473b802f003e008a001c00308de4482001c0351cee43d401d801d22520eac8868383177641dc2a780570406121489685270a8608ec7ca802b1a3204742f6817b092a013443786c5000e087c2d686d70f7a1dd43c7874f074a33d45c3862d0c8a000a026d0f50076121489685ed006a39dc7ca804d02b2055c00e9129075644345dd907700ae149c2a1823b00563464048805f0dae1ef403e874f074a18b4032809501363c5414690b680cb03242a78057040612740e087c90e5a17643b9839f04e60a7202fc5ed0a4e1b1c3c280990f7e2e1c2c383d9082e126c1f39114809b00d473b90f50076007489483ab221a0e0c5dd907700ae080c242912d0a4e150c11d8f9500562fa436b86c7242a1e143df94731a5e105c17d804d029e024402f91210bda2e1c04c836108c6445202fc0351cee0eac88690f500760074894854304762eec83b8f9500562fa436b92151a5e0bec242912d24aa3492026c11d0236448492a90e2807740147ca82f1090a44b201ac3c5079643d400f81ca8047002c38786c703960ec4011807e805f3e540149103200a14dc017807104020bc453e81a72259) (q (ReplayFast.packedGroup 6 0xbac2ae860b0a56192c3f680011f660ec43fb4067800231a4002821112121e04207913e800f007c00340638002011c2428211000a00ee47485db0e7e0bb46b38eca806f00140128164800f001447482110bb61cfc5e782ed081a3b2a002c007000a0f0c0128211006e00140238007000a0f0c108803b0081001e003800507860844012826d166a01b41344013877a0502003c005008e00142428067000a0844003801d00960a4c587827d00c64fbc0098088800f019c00283c3004a0844000832123de0fa400381330e1e485403483bd06bd01a617d8005078600941088fe918ce34bc3984067800a0f0c1088025033609b2031c211013e0ef442e945d05e2101c799404d8226193428a401788fe11bc1c983bd072a037c00b8a8722f5010e2e7813280730c1402040058002001401c81d3034e013402181bd0081010e1bc804306f604a409585ff29d200941088269063e17741ed8724809b069c012821109c900e600281a7004a08441368037a87600c2002c005003e018a002c039000a018c1088c69047600dc033834904920132033c02504223fa411e950710b100e60028063004a084401c8071048a09a4099804b06be4c5c01440398006013401c400580d608440318067112e009403883c900d200141a187fa80d7018c0358071860a084c036c37906f60d143dc406b80ce084422a8249004a09a40184069a12a0bc47bd4067804a38ac1788ea280c7018c012821118d2216c12481a080c703648b4406184222712006c1a707860c5c0064041848a00c6020835100ce00c4020806300c20acc1a28a270c82028c09940678082018c1a88a3080c301840318a3706a20102031c06100c6019c55d8169029204cc57086b902e1019e1a2804080c704cc020803101da018c13783450be62ad2031c1330b3e061c5468345044d0106031817f01da4874020406380c204cc08880630005018601880ed06a60d5c02081330d7605fc03088290fa202d40c34061808204cc5188061266100c60188351006204cc03889cb08960d141a988fe806303c4020813300e2272c225803080cb10dc3078e0480bf04940324057813a026c04c833301ad00ce0198109021e0ccc097402f86a601c401780c500d6111c1a2835101a64fe4055402f80e20afc001802f0b3e204c1a889c0809f017c033804f0412033c35c805706ae0d3451e862300d9019e02f8b01009f0d14027405f80be0db403380e680bf01a4033805f010e023c52189910eb21f7458688030109023e034805f13221d74375870300ce07b41b6813903f6112405a930901f5021e0338b16810b0d5c02b8b1880d3276c033c06700ad017e034805f00ce024a034c65b00ae024a027c04f00d1015e047805680d302144ed404f80d2013c042c08500ce015a034c35100da021c320819100d2028c521406980da021c034826f03f5021e04b809306a24fec048406d812a2bec13a8af7010a194c57a405780ae2c7a033c08700ce029435a808513ae0d5c036881915fd029604383531609021e033836d2962021a033c44700cd023e042806700ae2c1c329805e810b015c1a9835114920d1457e81692686019a03bc1390045019e02b820b06a6025c10480670fa2083a033c05706ae082a02bc05700ee07a40fa806680ef015c0b9809711621ecc3af84450b3e50fc3b08067841e0d44104405780ae0d440338b050ca6029a033c07700ce021406580cf088e1d6a042c07703e6112c09d86810ae501de02b835100ee255c06740778896019c05e80e880cf0d4402bc057148e01dc0338091089607cc04787a7014a173c2e48085015a0d1451d40ad8d5e190427884d6810b023c3d687cd0109029604787ad0f9a184404287a90faa1eac3ee86af0c5e19ec331408f9e92024203bc0770121019e04886531479015e0f98447016a06342bc87a90f661f543af85b500ae019c070834515f5019e2cf84cd0ccd015e04a8761068a033a027c353163100c60bf93308047000442e4011878600340d0400f866e102a003c0f30401000600080230022059c1a88483000e121c3fb83cb052605742cc800f028604841a28bbf29a222cc8548489032e0d4c2a2804f06f20dec2ea803105460a9c1a783e704d2015c4df83fa809f004400381f904da013c1b7842d01de1182027c01100021072011c023009e0044012800104d9008e0128011000e04d424380011bd6008a027c32b00020044003841d0266010402792010709013e16082c7026500462418487052200446d3402381ce03a4075945301c100460038483090e0a440ae8473001e008c1ab813f009e3bc41288011262e0dac541404f86a2120c24382910fee10dc1aa805b026d008e0038483090e0a440ae87f7001e4aec45981230242023c011804f06f2019a047c483090e0a443fb848906d2106a01fc24500ba00fa045d101081a3c4a03cc10b0a7a0a4a03ac01d257d0106020808b014a01d405f89fb224e2daa03ac04106aa022c05880a500ea15b409394a5018101d604580f100ea01c2020c355011602c405280f5017227fc03c804116ee2df435c80b90c2a12f43d387eb01fe1db43cc8b050166031c0dc80cd16ca023c1e9934b26be2e141a68b44811f1704218921f02060ed4454408b815e038c05680bb0162029404780792526022a058c0b1020a02b2058c1050892) (ReplayFast.packedGroup 5 0x2a019c07d00fe01cc08680c88043008409c82bf0065008601c811e800f007c003800f006e01e42408020807304e4005403786f60de41a2806f063e00e2003c047000d003e000800e80470174020400f804600ec148802500aa003c42e803f010a01b403b81590132021c01b83570c3e480495e80950e6a02ea01fc023004a00ec1458069001e00fc97c8291005a0ef402640238656008c10a821711ae0a44192800f0516024c042806d010e0d540388037086e037c3fb838b0df500de03680e300e2021c053881900b604e41ab80988047000400f8023052600dc01284710902026c04e815c806f01e401284e48047007c003401b8522022a007c023001e007400d8037052219c40a240378006014433880368037000400d400f801e008e011829100e9003e000832b0086085410b88d705220c9400d85bb2bfe4abc1cb800f0bf605f42408cd306b1006e195804311ae0a44012823b064a000c01580f902820ec41de828b19260bec04580a100c20e1c3b19215003610347774061814239ac87c906d19f242c41c1820303b61c6c2c5860d0a05010e00083250656000c02184850902014401bc409006d010e138802504d100ee02a8025004600ec030943d04da010a03ccbcf010610342ed404d809a11fc596404f80f2013a013c027009d012e14a804a80b70a5402d40a7852a04da052c58f009d028e14a812c813b0a542be409b9bd6013a00ac015009d026614a8118812f042c0274095852a03da049c80f009d024614a80a8811f06740274005800a0aba041c0050105022698b804e810f0a540754085852a03a2038c29501cd01b614a80e080d71f3c0274069a636013a033c2ad009d018e002901c80c300148134051800a3fda01dc005205100de0029000804700147fa4021800a01441744007877a11fc06f81b1000b001c0118001004208440038025287604cc00280610075001e0008007034e0f0c00282110261001e0038021006e05fc09980050422018c244848109d5018e0008021006e04cc0038005042220da01bc007000a00941088249049600dc24481670b62181c26e83c3081a39f2003c01d0002007c00384810289018603085cf11e900ee0028bf2806f00ec0d380630492092c01b40638076069c0028025042201ac2d5824d0edd00ee0028025042218ec1248dc280430844012802104da008e0d3800511d2008a010c00100d2007c00282110042069c01d4021804200147c48067081a018a035c005042218ec0d38c2e80d3000401083c3042200142428c7680cf00148ab4063800a220a010c23b00c600040038481003e084401280010042532438a876900ce))) (q (ReplayFast.packedGroup 4 0xc00281a700210016001800504be14f4006804b0516025a002c01f00060f0c1e48004800700040078351004a001c0118003000e003c1a9826d001200bc148800b10ba04e495f8013257a480405b401380660afc1fa8101017a0202005c00f000600240178007068a0d4c00e800b045608a400b400b80422172004c007001e0d4c001826d05220d14035828b00d2002c09e801d005200da001c003000e003c1a98031083a0a2c2a1946b025600244e180388007001c00783450026012c89c8003034200ac647801d003603e4148828b249a015442e8f0921d242bc8778c93110e01642a6820500a5004e0038031083a0a2c034854300174be40164007801e0d4400783530026001c1488025001e005401a831f005e00641a280210016536403280568017002c15f83a88033001c1488013002a00d410b802502820ec400c8481023a16ec0958025014618ac20b8045089a012200cc007004a050400982910006003c00a8035063e0a441a2837906f6024400c403580620c9c0258245060a000c00c812b28d600244e14015800e00ec1288089002600941458067002a023c016400b8016017cacd80348077001c0098031048a00941458039a0ea01a40164013801e0d4c00780070a860c7c148802500260ef406f8345006f04541d48107016a) (q (ReplayFast.packedGroup 2 0x69c00080050006001c1a983510786159c42e80090522046c013802f02720f2417e87f707ea040425d94a90c3e0232003c0010016001c148828b0006046c00183c307921fdc25d83ef001a159c01e80a500da021403d8086801b000c025804e8017000c0d3800980060f0c002809f079251741ff8062800f) (ReplayFast.packedGroup 0 0x183cf0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34927 : (runProg 6 (evenMask 217) (s34927,get4 s34927 0) p34927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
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
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h86 h88 h90 h94 h100 h102 h106 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34927 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3950 u107 107),(R Z7211 u88 88),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5011 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1937 38),(R Z6023 u118 118),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2952 113),(R Z6711 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z166 u36 36),Z4224,(R Z7335 u28 28),(R Z166 u36 36)⟩,⟨(R u86 Z1057 86),(R Z5180 u107 107),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6166,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3241 63),Z6812,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z380,(R (R Z4714 u112 112) u124 124),(R Z7528 u88 88),Z380⟩,⟨(R Z1364 u28 28),(R Z5460 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2519 49),(R (R Z6356 u28 28) u88 88),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3455,Z6936,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z660 79),(R Z4853 u107 107),(R Z7672 u28 28),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5750 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2689 100),Z6566,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3688,Z7067,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4038,(R Z7230 u28 28),(R u65 Z31 65)⟩,⟨Z941,(R (R Z5056 u76 76) u124 124),Z941,Z941⟩,⟨Z2004,Z6062,Z2004,Z2004⟩,⟨(R u63 Z3025 63),Z6732,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4364 u124 124),Z7379,(R u65 Z221 65)⟩,⟨Z1155,Z5214,Z1155,Z1155⟩,⟨Z2314,Z6199,Z2314,Z2314⟩,⟨(R u127 Z3260 127),(R Z6846 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4747 u76 76) u112 112),(R (R Z7555 u88 88) u118 118),(R u65 Z434 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5596 u124 124),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2540 113),(R Z6400 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,(R Z6969 u118 118),Z3506,Z3506⟩⟩,⟨⟨Z712,Z4897,Z7747,Z712⟩,⟨(R Z1789 u36 36),(R Z5861 u107 107),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2775 u22 22),Z6599,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3742,Z7104,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4104 u76 76),Z7264,(R u65 Z64 65)⟩,⟨Z974,Z5097,Z974,Z974⟩,⟨Z2039,(R Z6094 u118 118),Z2039,Z2039⟩,⟨(R u63 Z3128 63),Z6754,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4508 u124 124),(R Z7427 u28 28),(R u86 Z287 86)⟩,⟨Z1199,(R Z5264 u112 112),Z1199,Z1199⟩,⟨Z2352,Z6231,Z2352,Z2352⟩,⟨(R u127 Z3299 127),Z6882,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4769,Z7594,(R u106 Z503 106)⟩,⟨(R u94 Z1483 94),(R Z5659 u112 112),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2576 113),(R Z6456 u28 28),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3574,Z7000,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z741 15),(R Z4920 u76 76),(R Z7792 u118 118),(R u15 Z741 15)⟩,⟨(R u100 Z1857 100),Z5954,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u127 Z2852 127),Z6632,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3799,(R Z7143 u118 118),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4144,(R Z7290 u118 118),(R u65 Z117 65)⟩,⟨Z1012,(R Z5136 u124 124),Z1012,Z1012⟩,⟨(R Z2107 u42 42),Z6131,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3199 u30 30),Z6778,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4628 u107 107),(R Z7498 u88 88),(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),(R Z5309 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6292,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3372,Z6907,Z3372,Z3372⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4810,(R Z7645 u28 28),(R (R Z589 u28 28) u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5728 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),Z6538,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,(R Z7036 u118 118),Z3620,Z3620⟩⟩,⟨⟨Z758,(R Z4965 u76 76),(R Z7830 u118 118),Z758⟩,⟨(R Z1919 u102 102),Z5992,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6671,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3863,(R Z7174 u88 88),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3982,(R Z7215 u28 28),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5035 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1941 38),Z6030,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2961,Z6715,Z2961,Z2961⟩⟩,⟨⟨Z179,(R Z4248 u124 124),(R (R Z7341 u28 28) u118 118),Z179⟩,⟨Z1075,Z5184,Z1075,Z1075⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6174,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3248 127),Z6817,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z394,(R Z4722 u124 124),(R Z7533 u88 88),Z394⟩,⟨Z1371,(R Z5484 u112 112),Z1371,Z1371⟩,⟨(R u113 Z2527 113),(R Z6368 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3463,(R (R Z6947 u28 28) u88 88),Z3463,Z3463⟩⟩,⟨⟨Z689,Z4858,(R Z7684 u28 28),Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5825 u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),Z6574,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3701,(R Z7082 u88 88),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4048,(R (R Z7236 u28 28) u118 118),(R u1 Z36 1)⟩,⟨Z951,Z5062,Z951,Z951⟩,⟨Z2015,Z6068,Z2015,Z2015⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6736 u28 28),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4440,Z7392,(R u65 Z232 65)⟩,⟨Z1174,Z5221,Z1174,Z1174⟩,⟨Z2330,Z6206,Z2330,Z2330⟩,⟨Z3264,Z6859,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z446 65),Z4751,(R (R Z7564 u88 88) u118 118),(R u65 Z446 65)⟩,⟨(R (R Z1445 u76 76) u124 124),Z5607,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u49 Z2544 49),Z6414,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3525,(R Z6974 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u94 Z716 94),(R Z4901 u124 124),Z7753,(R u94 Z716 94)⟩,⟨(R u100 Z1845 100),Z5867,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u63 Z2814 63),Z6614,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3759,(R Z7111 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4114 u76 76) u124 124),(R Z7270 u118 118),(R u65 Z69 65)⟩,⟨Z982,Z5101,Z982,Z982⟩,⟨(R u38 Z2046 38),Z6099,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3151 127),Z6760,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4534,Z7446,(R u15 Z302 15)⟩,⟨(R Z1203 u22 22),(R Z5288 u112 112),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u38 Z2362 38),Z6244,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3319,(R Z6887 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z517 15),Z4776,Z7604,(R u15 Z517 15)⟩,⟨(R u94 Z1530 94),(R Z5683 u112 112),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2595 49),(R Z6466 u28 28),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3589,Z7012,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z745 79),(R Z4932 u76 76),Z7800,(R u79 Z745 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5962,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2866,Z6642,Z2866,Z2866⟩,⟨Z3826,Z7149,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4173 u112 112),(R Z7307 u88 88),(R u65 Z128 65)⟩,⟨(R Z1019 u88 88),Z5143,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u106 Z2119 106),Z6142,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u94 Z3210 94),(R (R Z6794 u28 28) u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z353,(R Z4642 u124 124),(R (R Z7503 u28 28) u88 88),Z353⟩,⟨Z1287,Z5432,Z1287,Z1287⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6312,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3395,Z6913,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z621 15),(R Z4832 u107 107),(R Z7651 u28 28),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5738 u107 107),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2656,Z6543,Z2656,Z2656⟩,⟨Z3639,Z7043,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z762 15),(R Z4990 u76 76),Z7850,(R u15 Z762 15)⟩,⟨(R u38 Z1925 38),Z5998,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z2911 u88 88) u118 118),Z6692,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,⟨Z3873,Z7181,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,Z7220,(R u65 Z23 65)⟩,⟨Z864,(R Z5048 u76 76),Z864,Z864⟩,⟨(R u38 Z1945 38),Z6036,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u26 Z2978 26),Z6721,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z194,Z4328,Z7359,Z194⟩,⟨(R u94 (R u86 Z1119 86) 94),(R (R Z5188 u112 112) u124 124),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨(R u106 Z2182 106),Z6182,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3252 127),(R Z6825 u28 28),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4733 u76 76),(R Z7539 u88 88),(R Z403 u88 88)⟩,⟨Z1381,(R (R Z5497 u107 107) u124 124),Z1381,Z1381⟩,⟨(R u113 Z2531 113),(R Z6380 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3489,(R Z6955 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R Z695 u30 30),(R Z4881 u124 124),Z7734,(R Z695 u30 30)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5835 u124 124),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2738 113),Z6580,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3716,(R Z7088 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4070 u76 76),Z7250,(R u1 Z40 1)⟩,⟨Z964,(R Z5069 u112 112),Z964,Z964⟩,⟨Z2027,Z6076,Z2027,Z2027⟩,⟨(R Z3093 u28 28),Z6744,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4456 u112 112),(R Z7401 u88 88),(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),Z5246,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2342,Z6212,Z2342,Z2342⟩,⟨(R u63 Z3268 63),Z6866,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4757,(R Z7571 u28 28),(R u65 Z452 65)⟩,⟨(R Z1469 u30 30),(R Z5642 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2548 49),Z6436,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3546,(R (R Z6980 u28 28) u118 118),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z727 15),(R Z4906 u76 76),Z7765,(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R Z5871 u112 112) u124 124),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u127 Z2834 127),Z6620,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3763,(R Z7117 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,(R Z4120 u76 76),Z7275,Z88⟩,⟨Z998,Z5122,Z998,Z998⟩,⟨(R u100 Z2063 100),Z6112,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3163 127),(R Z6765 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4539 u112 112),Z7473,(R u15 Z318 15)⟩,⟨Z1235,(R Z5300 u107 107),Z1235,Z1235⟩,⟨(R Z2371 u42 42),Z6260,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3325,Z6893,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z550 79),Z4781,Z7627,(R u79 Z550 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5702 u112 112),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2610 49),(R (R Z6486 u28 28) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3596,Z7018,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z749 79),(R Z4936 u76 76),(R Z7813 u118 118),(R u79 Z749 79)⟩,⟨(R u100 Z1867 100),Z5972,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2875,(R Z6648 u118 118),Z2875,Z2875⟩,⟨Z3831,(R Z7156 u118 118),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z141,Z4178,(R Z7313 u88 88),Z141⟩,⟨Z1037,Z5147,Z1037,Z1037⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6148,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u94 Z3222 94),(R Z6799 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z366,(R (R Z4680 u107 107) u112 112),(R (R Z7508 u28 28) u88 88),Z366⟩,⟨(R u26 Z1308 26),(R Z5441 u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2478,(R Z6342 u118 118),Z2478,Z2478⟩,⟨Z3432,(R Z6920 u28 28),Z3432,Z3432⟩⟩,⟨⟨Z643,Z4837,(R Z7660 u28 28),Z643⟩,⟨(R (R Z1628 u28 28) u30 30),(R Z5742 u107 107),(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩,⟨(R Z2671 u36 36),Z6555,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3647,Z7049,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5000 u76 76) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1929 38),Z6007,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2927 49),Z6699,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3878,(R Z7188 u88 88),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4026 u107 107),(R Z7225 u118 118),(R u65 Z27 65)⟩,⟨(R Z914 u90 90),(R (R (R Z5052 u76 76) u112 112) u124 124),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1978,(R Z6048 u88 88),Z1978,Z1978⟩,⟨(R u106 Z3008 106),Z6728,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z206 1),Z4350,Z7366,(R u1 Z206 1)⟩,⟨Z1133,(R Z5192 u124 124),Z1133,Z1133⟩,⟨(R Z2214 u44 44),Z6194,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3256 127),Z6840,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4739 u76 76),(R Z7548 u88 88),(R u1 Z411 1)⟩,⟨Z1390,(R Z5505 u112 112),Z1390,Z1390⟩,⟨(R u113 Z2535 113),(R (R Z6393 u88 88) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,(R Z6959 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4892 u107 107) u124 124),Z7741,(R u94 Z705 94)⟩,⟨Z1783,(R (R Z5857 u107 107) u112 112),Z1783,Z1783⟩,⟨(R u113 Z2745 113),Z6591,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3733,(R Z7095 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4090 u76 76),Z7256,(R u1 Z44 1)⟩,⟨Z969,Z5089,Z969,Z969⟩,⟨(R u38 Z2032 38),Z6088,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R Z3097 u28 28) u44 44),Z6748,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u86 Z276 86),Z4470,(R Z7410 u88 88),(R u86 Z276 86)⟩,⟨Z1189,(R Z5256 u124 124),Z1189,Z1189⟩,⟨Z2347,(R Z6226 u118 118),Z2347,Z2347⟩,⟨(R u63 Z3272 63),Z6878,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4764 u112 112),Z7588,(R u26 Z471 26)⟩,⟨(R u94 Z1479 94),(R Z5650 u124 124),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2569 113),Z6446,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3563,Z6994,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z732 15),(R Z4916 u76 76),Z7769,(R u15 Z732 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5915,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2846 127),Z6626,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3773,Z7133,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R Z7281 u118 118),(R u1 Z92 1)⟩,⟨Z1005,Z5126,Z1005,Z1005⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨Z3175,Z6772,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z334 79),(R Z4546 u124 124),(R Z7491 u88 88),(R u79 Z334 79)⟩,⟨Z1273,(R Z5305 u124 124),Z1273,Z1273⟩,⟨(R u106 Z2393 106),Z6280,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3352,Z6900,Z3352,Z3352⟩⟩,⟨⟨Z576,Z4801,Z7631,Z576⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5706,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2624 113),(R Z6492 u28 28),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3616,Z7031,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z753 79),(R Z4958 u76 76),Z7822,(R u79 Z753 79)⟩,⟨Z1885,(R Z5982 u28 28),Z1885,Z1885⟩,⟨Z2883,Z6660,Z2883,Z2883⟩,⟨Z3858,Z7169,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z158,Z4194,(R Z7319 u88 88),Z158⟩,⟨(R Z1048 u22 22),(R Z5170 u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2169 106),Z6158,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3235 63),(R Z6805 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z375,(R Z4692 u107 107),(R Z7522 u88 88),Z375⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),Z5451,(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R u49 Z2515 49),Z6348,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3445,Z6929,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z656 79),Z4846,(R Z7666 u28 28),(R u79 Z656 79)⟩,⟨(R u94 Z1644 94),Z5746,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2680,Z6560,Z2680,Z2680⟩,⟨Z3680,(R Z7054 u88 88),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z787 79),(R Z5007 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1933 38),Z6016,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2940 113),(R Z6704 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3882,(R Z7206 u88 88),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3959 u112 112),(R Z7212 u88 88),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5032 u76 76) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1938 38),(R Z6024 u118 118),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2953 113),(R Z6712 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z167 u36 36),(R Z4232 u107 107),(R Z7336 u28 28),(R Z167 u36 36)⟩,⟨(R u86 Z1058 86),(R (R Z5181 u107 107) u124 124),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6167,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3242 63),Z6814,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z383,(R (R Z4716 u112 112) u124 124),(R (R Z7529 u88 88) u118 118),Z383⟩,⟨(R Z1366 u28 28),Z5461,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2524 49),(R Z6362 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,Z6939,Z3456,Z3456⟩⟩,⟨⟨Z669,(R Z4855 u112 112),(R Z7675 u28 28),Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5751,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2692 100),Z6567,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3690,Z7072,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4042 u124 124),(R Z7231 u28 28),(R u65 Z32 65)⟩,⟨Z948,Z5058,Z948,Z948⟩,⟨Z2006,Z6063,Z2006,Z2006⟩,⟨(R u63 Z3037 63),Z6733,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4366,Z7380,(R u65 Z225 65)⟩,⟨Z1167,(R Z5218 u112 112),Z1167,Z1167⟩,⟨Z2319,Z6200,Z2319,Z2319⟩,⟨(R u127 Z3261 127),Z6847,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4748 u76 76),(R Z7561 u88 88),(R u65 Z437 65)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5604 u112 112),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2541,(R Z6402 u28 28),Z2541,Z2541⟩,⟨Z3517,Z6970,Z3517,Z3517⟩⟩,⟨⟨(R u94 Z713 94),(R Z4898 u112 112),Z7750,(R u94 Z713 94)⟩,⟨(R u100 Z1797 100),(R Z5863 u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2806,Z6600,Z2806,Z2806⟩,⟨Z3745,(R Z7105 u118 118),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4106 u76 76) u112 112),Z7265,(R u65 Z66 65)⟩,⟨Z976,(R Z5098 u112 112),Z976,Z976⟩,⟨Z2040,(R Z6095 u118 118),Z2040,Z2040⟩,⟨(R u63 Z3136 63),Z6756,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u86 Z290 86),Z4522,(R Z7430 u28 28),(R u86 Z290 86)⟩,⟨Z1200,Z5265,Z1200,Z1200⟩,⟨(R u38 Z2356 38),Z6232,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z6883 u118 118),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4771,(R Z7595 u118 118),(R (R Z506 u76 76) u90 90)⟩,⟨Z1499,Z5660,Z1499,Z1499⟩,⟨(R u113 Z2577 113),(R Z6458 u28 28),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3575,Z7002,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z742 79),(R Z4922 u76 76),Z7793,(R u79 Z742 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5956,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2855,Z6638,Z2855,Z2855⟩,⟨Z3800,Z7144,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4148,Z7291,(R u65 Z118 65)⟩,⟨Z1016,Z5137,Z1016,Z1016⟩,⟨(R Z2108 u42 42),Z6132,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3200 u30 30),(R Z6779 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4634 u112 112),(R (R Z7499 u88 88) u118 118),(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),(R Z5310 u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6298,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3373,Z6909,Z3373,Z3373⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4811 u124 124),(R Z7648 u28 28),(R (R Z590 u28 28) u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5729,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),Z6539,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,Z7037,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z759 15),(R Z4980 u76 76),Z7831,(R u15 Z759 15)⟩,⟨(R Z1920 u102 102),Z5994,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6672,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,⟨Z3864,Z7175,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3998,Z7217,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5043 u76 76) u107 107) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1942 38),Z6031,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2965,(R Z6717 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u100 Z183 100),Z4250,Z7354,(R u100 Z183 100)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R Z5185 u124 124),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨(R u106 Z2179 106),Z6176,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3249 127),(R Z6819 u28 28),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4724 u124 124),(R Z7535 u88 88),(R Z400 u88 88)⟩,⟨Z1375,(R Z5486 u124 124),Z1375,Z1375⟩,⟨(R u113 Z2528 113),(R Z6370 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3465,(R Z6949 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R Z692 u30 30),Z4878,(R (R Z7685 u28 28) u118 118),(R Z692 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5832 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),Z6575,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3703,(R (R Z7083 u28 28) u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4052 u76 76),(R Z7237 u28 28),(R u1 Z37 1)⟩,⟨Z952,Z5065,Z952,Z952⟩,⟨Z2016,Z6070,Z2016,Z2016⟩,⟨Z3073,Z6738,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z233 65),(R Z4446 u107 107),(R Z7393 u118 118),(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),Z5236,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2331,Z6207,Z2331,Z2331⟩,⟨(R u63 Z3265 63),Z6860,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4753,(R Z7565 u88 88),(R u65 Z447 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z5626 u107 107),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2545 49),Z6416,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3536,(R Z6975 u28 28),Z3536,Z3536⟩⟩,⟨⟨(R u94 Z717 94),Z4902,(R Z7757 u118 118),(R u94 Z717 94)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5868 u124 124),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2815 63),Z6615,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3760,(R Z7114 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4116 u76 76) u124 124),Z7271,(R u65 Z70 65)⟩,⟨Z983,Z5116,Z983,Z983⟩,⟨Z2050,Z6100,Z2050,Z2050⟩,⟨(R u127 Z3152 127),Z6761,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4536,Z7450,(R u15 Z308 15)⟩,⟨(R Z1204 u22 22),Z5289,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u38 Z2363 38),(R Z6246 u28 28),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3320,Z6888,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z518 15),(R Z4778 u107 107),Z7614,(R u15 Z518 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z5694 u107 107) u112 112),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2596 49),(R Z6470 u28 28),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3591,Z7013,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4933 u76 76) u112 112),(R Z7801 u118 118),(R u79 Z746 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5964,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2870,Z6643,Z2870,Z2870⟩,⟨Z3828,(R Z7150 u118 118),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4174 u112 112),(R (R Z7308 u28 28) u88 88),(R u65 Z129 65)⟩,⟨(R Z1021 u88 88),(R Z5144 u112 112),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2135 u107 107),Z6143,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u94 Z3213 94),(R Z6796 u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z356,(R Z4644 u124 124),(R (R Z7504 u28 28) u88 88),Z356⟩,⟨(R u26 Z1296 26),(R Z5437 u107 107),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2475 u44 44),Z6316,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3397,(R Z6915 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z622 15),(R Z4834 u112 112),(R Z7653 u28 28),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5739 u107 107) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2658,Z6544,Z2658,Z2658⟩,⟨Z3641,Z7044,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z763 15),(R Z4991 u76 76),(R Z7852 u118 118),(R u15 Z763 15)⟩,⟨(R u38 Z1926 38),Z6002,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2912,(R Z6694 u118 118),Z2912,Z2912⟩,⟨Z3874,Z7184,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4008,Z7221,(R u65 Z24 65)⟩,⟨(R Z887 u22 22),(R (R Z5049 u76 76) u124 124),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1948 38),Z6040,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u26 Z2980 26),Z6723,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4346 u107 107),(R Z7360 u118 118),(R u1 Z195 1)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z5189 u112 112),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R u106 Z2187 106),Z6184,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3253 127),(R Z6826 u28 28),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4734 u76 76),(R Z7542 u88 88),(R Z404 u88 88)⟩,⟨Z1382,(R Z5499 u112 112),Z1382,Z1382⟩,⟨(R u113 Z2532 113),(R Z6386 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3491,(R Z6956 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R Z696 u30 30),Z4882,Z7737,(R Z696 u30 30)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5837 u124 124),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u113 Z2739 113),Z6587,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3719,(R Z7092 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4072 u76 76),Z7253,(R u1 Z41 1)⟩,⟨Z965,Z5070,Z965,Z965⟩,⟨Z2028,Z6080,Z2028,Z2028⟩,⟨(R (R Z3094 u28 28) u44 44),Z6745,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z247,Z4458,(R Z7404 u88 88),Z247⟩,⟨Z1181,Z5247,Z1181,Z1181⟩,⟨Z2343,Z6218,Z2343,Z2343⟩,⟨(R u63 Z3269 63),(R Z6867 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z455,Z4760,(R Z7574 u28 28),Z455⟩,⟨(R Z1470 u30 30),(R Z5643 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2549 49),Z6438,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3547,(R Z6981 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z728 15),(R Z4910 u76 76),(R Z7766 u118 118),(R u15 Z728 15)⟩,⟨(R u100 Z1850 100),(R Z5872 u124 124),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u127 Z2837 127),(R Z6622 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3764,Z7128,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4121,(R Z7276 u118 118),(R u1 Z89 1)⟩,⟨Z999,(R Z5123 u112 112),Z999,Z999⟩,⟨Z2066,(R Z6114 u88 88),Z2066,Z2066⟩,⟨(R u127 Z3164 127),(R Z6767 u28 28),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4540 u112 112),(R Z7484 u118 118),(R u15 Z320 15)⟩,⟨(R u26 Z1236 26),(R Z5302 u107 107),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u106 Z2380 106),Z6264,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3327,Z6894,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z555 79),(R Z4782 u124 124),(R Z7628 u118 118),(R u79 Z555 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R Z5703 u112 112) u124 124),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2621 113),(R (R Z6488 u28 28) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3613,Z7019,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z750 79),(R Z4953 u76 76),(R Z7815 u118 118),(R u79 Z750 79)⟩,⟨Z1871,(R Z5976 u88 88),Z1871,Z1871⟩,⟨Z2877,Z6650,Z2877,Z2877⟩,⟨Z3832,Z7157,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z146,Z4180,(R Z7316 u88 88),Z146⟩,⟨Z1039,(R Z5166 u107 107),Z1039,Z1039⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6154,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R Z3224 u118 118),(R Z6802 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z369,(R Z4682 u107 107),(R (R Z7509 u28 28) u88 88),Z369⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),Z5442,(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R Z2479 u44 44),(R Z6344 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3433,Z6922,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z645 79),Z4838,(R Z7663 u28 28),(R u79 Z645 79)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5743 u112 112),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R Z2672 u36 36),Z6556,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3649,Z7050,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z767 15),(R Z5001 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1930 38),Z6008,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2929 49),Z6700,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3879,(R Z7202 u88 88),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4028 u107 107),Z7226,(R u65 Z28 65)⟩,⟨Z917,(R (R Z5053 u76 76) u112 112),Z917,Z917⟩,⟨Z1989,Z6050,Z1989,Z1989⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6729 u118 118),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4354 u112 112),(R Z7368 u118 118),(R u1 Z211 1)⟩,⟨Z1139,Z5209,Z1139,Z1139⟩,⟨Z2295,Z6195,Z2295,Z2295⟩,⟨(R u127 Z3257 127),Z6841,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4740 u76 76),(R Z7549 u88 88),(R u1 Z414 1)⟩,⟨Z1392,(R Z5506 u124 124),Z1392,Z1392⟩,⟨(R u113 Z2536 113),(R (R Z6394 u88 88) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3500,Z6961,Z3500,Z3500⟩⟩,⟨⟨Z706,(R Z4893 u107 107),Z7744,Z706⟩,⟨(R Z1786 u36 36),(R (R (R Z5858 u107 107) u112 112) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2750 u118 118),(R Z6595 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3735,Z7097,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4092 u76 76),Z7259,(R u1 Z45 1)⟩,⟨Z970,Z5090,Z970,Z970⟩,⟨(R u38 Z2033 38),Z6090,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3124,(R Z6750 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u86 Z281 86),Z4472,Z7416,(R u86 Z281 86)⟩,⟨Z1190,Z5257,Z1190,Z1190⟩,⟨Z2348,(R Z6227 u118 118),Z2348,Z2348⟩,⟨(R u63 Z3273 63),(R Z6879 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u26 Z473 26),Z4765,Z7590,(R u26 Z473 26)⟩,⟨(R u94 Z1480 94),Z5651,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2570 113),Z6448,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3564,Z6997,Z3564,Z3564⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4917 u76 76) u112 112),Z7772,(R u15 Z734 15)⟩,⟨(R u100 Z1854 100),Z5918,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2847 127),Z6627,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3774,Z7134,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4130,Z7287,(R u1 Z104 1)⟩,⟨Z1006,Z5127,Z1006,Z1006⟩,⟨Z2096,(R Z6122 u28 28),Z2096,Z2096⟩,⟨Z3177,Z6775,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z335 79),(R Z4548 u124 124),(R Z7492 u88 88),(R u79 Z335 79)⟩,⟨Z1274,Z5306,Z1274,Z1274⟩,⟨(R (R Z2398 u102 102) u112 112),Z6284,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3353,(R Z6903 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z586 u28 28),Z4802,(R Z7632 u118 118),(R Z586 u28 28)⟩,⟨Z1553,(R Z5707 u124 124),Z1553,Z1553⟩,⟨(R u113 Z2632 113),Z6534,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,(R Z7032 u118 118),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4962 u76 76) u112 112),Z7827,(R u79 Z754 79)⟩,⟨Z1886,(R Z5984 u28 28),Z1886,Z1886⟩,⟨Z2884,Z6663,Z2884,Z2884⟩,⟨Z3859,(R Z7170 u118 118),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4206,Z7325,(R Z163 u36 36)⟩,⟨(R u86 Z1051 86),Z5171,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2171 106),(R Z6162 u118 118),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3237 63),(R Z6806 u28 28),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z377,(R Z4704 u124 124),(R Z7523 u88 88),Z377⟩,⟨Z1341,(R Z5452 u124 124),Z1341,Z1341⟩,⟨(R u49 Z2516 49),(R Z6350 u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3451,(R Z6930 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z657 79),(R Z4847 u124 124),(R Z7669 u28 28),(R u79 Z657 79)⟩,⟨(R u94 Z1645 94),(R Z5747 u112 112),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u100 Z2683 100),(R Z6562 u118 118),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3682,Z7058,Z3682,Z3682⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5008 u76 76) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1934 38),Z6018,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2943 113),Z6706,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3883,(R Z7207 u88 88),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3974 u76 76),(R (R Z7213 u88 88) u118 118),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5033 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1939 38),Z6027,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2956 113),Z6713,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u100 Z174 100),Z4242,(R Z7339 u28 28),(R u100 Z174 100)⟩,⟨(R u86 Z1059 86),(R Z5182 u107 107),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6168,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3244 63),Z6815,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z390,(R Z4718 u112 112),(R Z7530 u88 88),Z390⟩,⟨Z1369,(R Z5462 u124 124),Z1369,Z1369⟩,⟨(R u113 Z2525 113),(R Z6363 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3458,(R Z6944 u118 118),Z3458,Z3458⟩⟩,⟨⟨Z671,Z4856,(R Z7682 u28 28),Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5752 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2695 u124 124),Z6568,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3697,(R Z7080 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4044 u124 124),(R Z7234 u28 28),(R u65 Z34 65)⟩,⟨Z949,Z5060,Z949,Z949⟩,⟨Z2007,Z6064,Z2007,Z2007⟩,⟨(R u127 Z3057 127),(R Z6734 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4424,(R Z7381 u118 118),(R u65 Z226 65)⟩,⟨Z1168,Z5219,Z1168,Z1168⟩,⟨Z2326,Z6202,Z2326,Z2326⟩,⟨(R u127 Z3262 127),Z6855,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4749 u76 76) u124 124),(R (R Z7562 u88 88) u118 118),(R u65 Z440 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5605,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2542 49),Z6410,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3519,(R Z6972 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4899 u112 112) u124 124),Z7751,(R u94 Z714 94)⟩,⟨(R u100 Z1798 100),(R (R Z5864 u112 112) u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2808 63),Z6602,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3756,(R Z7108 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4108 u76 76) u112 112),Z7268,(R u65 Z67 65)⟩,⟨Z977,Z5099,Z977,Z977⟩,⟨(R u38 Z2044 38),(R Z6096 u118 118),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3138 63),Z6757,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4524,(R Z7431 u28 28),(R Z295 u102 102)⟩,⟨Z1201,(R Z5266 u124 124),Z1201,Z1201⟩,⟨(R u38 Z2357 38),Z6236,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3317,Z6884,Z3317,Z3317⟩⟩,⟨⟨Z512,Z4772,Z7596,Z512⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5661 u124 124),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R Z2593 u118 118),(R Z6460 u28 28),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3578,(R Z7007 u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z743 79),(R Z4925 u76 76),(R Z7794 u118 118),(R u79 Z743 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5959,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2859,Z6639,Z2859,Z2859⟩,⟨Z3813,Z7145,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,(R Z7292 u118 118),(R u65 Z126 65)⟩,⟨(R Z1017 u88 88),Z5140,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u106 Z2115 106),Z6136,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3201 u30 30),(R Z6791 u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4636 u112 112),(R Z7500 u88 88),(R u79 Z346 79)⟩,⟨(R Z1285 u90 90),Z5311,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6302 u28 28),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3375,Z6910,Z3375,Z3375⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4812,(R Z7649 u28 28),(R (R Z591 u28 28) u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5730 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2645,Z6540,Z2645,Z2645⟩,⟨Z3633,(R Z7039 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4987 u76 76) u112 112),(R Z7832 u118 118),(R u15 Z760 15)⟩,⟨(R Z1922 u102 102),Z5995,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6690,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3866,(R Z7176 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,Z7218,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5044 u76 76) u107 107),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1943 38),Z6032,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u26 Z2969 26),Z6718,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u100 Z186 100),Z4322,Z7355,(R u100 Z186 100)⟩,⟨(R u86 Z1108 86),Z5186,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u106 Z2180 106),(R Z6178 u88 88),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3250 127),(R Z6821 u28 28),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z401,Z4726,(R (R Z7537 u88 88) u118 118),Z401⟩,⟨Z1376,(R (R Z5495 u107 107) u112 112),Z1376,Z1376⟩,⟨(R u113 Z2529 113),(R Z6376 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3467,(R Z6951 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z693,(R Z4879 u112 112),(R Z7686 u28 28),Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5833 u112 112) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2717 49),Z6576,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3704,(R Z7085 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4062 u76 76),Z7248,(R u1 Z38 1)⟩,⟨Z960,(R Z5067 u107 107),Z960,Z960⟩,⟨Z2024,Z6074,Z2024,Z2024⟩,⟨Z3082,Z6739,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z237 65),(R Z4448 u107 107),(R Z7395 u118 118),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),(R Z5243 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2339,Z6208,Z2339,Z2339⟩,⟨(R u63 Z3266 63),(R Z6861 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4755,(R (R Z7566 u88 88) u118 118),(R u65 Z449 65)⟩,⟨Z1447,(R (R Z5639 u107 107) u112 112),Z1447,Z1447⟩,⟨(R u49 Z2546 49),Z6423,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3542,(R Z6978 u28 28),Z3542,Z3542⟩⟩,⟨⟨Z719,(R Z4903 u124 124),Z7763,Z719⟩,⟨(R u100 Z1847 100),(R (R Z5869 u112 112) u124 124),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2821 63),Z6616,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3761,(R Z7115 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4117 u76 76),Z7272,(R u65 Z71 65)⟩,⟨Z986,Z5119,Z986,Z986⟩,⟨(R Z2055 u36 36),Z6104,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z3153 127),(R Z6762 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4537 u112 112),(R Z7451 u118 118),(R u15 Z309 15)⟩,⟨(R Z1205 u22 22),(R Z5290 u124 124),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2364,(R Z6248 u28 28),Z2364,Z2364⟩,⟨Z3321,Z6891,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z519 15),Z4779,Z7615,(R u15 Z519 15)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5699,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2597 49),(R Z6480 u28 28),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3593,(R Z7014 u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z747 79),(R Z4934 u76 76),Z7802,(R u79 Z747 79)⟩,⟨(R u100 Z1863 100),Z5968,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2871,Z6644,Z2871,Z2871⟩,⟨Z3829,Z7154,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4175 u112 112),(R Z7310 u88 88),(R u65 Z130 65)⟩,⟨(R Z1022 u88 88),Z5145,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6144,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u94 Z3216 94),(R Z6797 u88 88),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z359,(R Z4676 u107 107),(R (R Z7505 u28 28) u88 88),Z359⟩,⟨(R u26 Z1297 26),(R Z5439 u112 112),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2476 u44 44),Z6336,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3399,Z6916,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z633 15),Z4835,(R (R Z7658 u28 28) u118 118),(R u15 Z633 15)⟩,⟨Z1606,(R Z5740 u107 107),Z1606,Z1606⟩,⟨Z2665,Z6547,Z2665,Z2665⟩,⟨Z3642,Z7045,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4998 u76 76) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1927 38),Z6003,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2920 49),(R Z6695 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3875,Z7185,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4018,Z7223,(R u65 Z25 65)⟩,⟨(R u86 Z902 86),(R Z5050 u76 76),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u38 Z1950 38),Z6042,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z2986 u42 42),Z6724,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4348 u107 107),Z7361,(R u1 Z199 1)⟩,⟨Z1129,(R Z5190 u124 124),Z1129,Z1129⟩,⟨Z2203,(R Z6186 u28 28),Z2203,Z2203⟩,⟨(R u127 Z3254 127),(R (R Z6827 u28 28) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4736 u76 76),(R (R Z7544 u88 88) u118 118),(R Z405 u88 88)⟩,⟨Z1388,(R Z5503 u112 112),Z1388,Z1388⟩,⟨(R u113 Z2533 113),(R Z6388 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,(R (R Z6957 u88 88) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4890 u107 107) u112 112),Z7738,(R Z697 u30 30)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R Z5853 u107 107) u112 112),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u113 Z2743 113),Z6588,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3722,(R (R Z7093 u88 88) u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4076 u76 76),Z7254,(R u1 Z42 1)⟩,⟨Z966,(R Z5071 u124 124),Z966,Z966⟩,⟨Z2029,Z6086,Z2029,Z2029⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6746 u118 118),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4462 u124 124),(R Z7408 u88 88),(R u38 Z262 38)⟩,⟨Z1187,(R Z5254 u112 112),Z1187,Z1187⟩,⟨Z2344,Z6220,Z2344,Z2344⟩,⟨(R u63 Z3270 63),Z6868,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z459,(R Z4762 u107 107),(R Z7575 u28 28),Z459⟩,⟨(R Z1471 u30 30),(R Z5647 u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2550 49),(R Z6442 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3550,Z6992,Z3550,Z3550⟩⟩,⟨⟨(R u15 Z730 15),(R Z4913 u76 76),Z7767,(R u15 Z730 15)⟩,⟨(R u100 Z1851 100),Z5886,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u127 Z2840 127),(R Z6623 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3765,Z7129,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4122,Z7277,(R u1 Z90 1)⟩,⟨Z1000,Z5124,Z1000,Z1000⟩,⟨(R u100 Z2075 100),(R Z6116 u88 88),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z3165 127),Z6769,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4542,(R Z7486 u118 118),(R u79 Z328 79)⟩,⟨(R u26 Z1238 26),(R Z5303 u112 112),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u106 Z2381 106),Z6268,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3328,Z6898,Z3328,Z3328⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4783,Z7629,(R (R Z562 u76 76) u107 107)⟩,⟨(R u94 Z1542 94),(R Z5704 u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2622 113),(R Z6490 u28 28),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3614,(R Z7020 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z751 79),(R Z4954 u76 76),Z7816,(R u79 Z751 79)⟩,⟨(R u38 Z1873 38),Z5978,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2878,Z6651,Z2878,Z2878⟩,⟨Z3847,Z7167,Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z149,(R Z4184 u124 124),(R Z7317 u88 88),Z149⟩,⟨(R Z1045 u22 22),(R Z5168 u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u106 Z2167 106),Z6155,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3232 63),(R Z6803 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z370,(R Z4684 u107 107),(R (R (R Z7510 u28 28) u88 88) u118 118),Z370⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),Z5443,(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨(R u49 Z2509 49),Z6346,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3434,Z6923,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z646 79),(R Z4843 u107 107),(R Z7664 u28 28),(R u79 Z646 79)⟩,⟨(R Z1630 u30 30),Z5744,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2673 u36 36),Z6558,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3651,(R Z7051 u118 118),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z768 15),(R Z5004 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1931 38),Z6014,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2930 49),(R Z6702 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3880,(R (R Z7203 u28 28) u88 88),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4034 u112 112),(R Z7228 u28 28),(R u65 Z29 65)⟩,⟨Z938,(R (R Z5054 u76 76) u124 124),Z938,Z938⟩,⟨Z2001,(R Z6054 u28 28),Z2001,Z2001⟩,⟨Z3018,Z6730,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z212 1),(R Z4356 u112 112),Z7370,(R u1 Z212 1)⟩,⟨Z1153,Z5210,Z1153,Z1153⟩,⟨Z2300,Z6196,Z2300,Z2300⟩,⟨(R u127 Z3258 127),Z6844,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4743 u76 76),(R (R Z7550 u88 88) u118 118),(R u1 Z415 1)⟩,⟨Z1393,Z5507,Z1393,Z1393⟩,⟨(R u113 Z2537 113),(R (R Z6396 u88 88) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3501,Z6964,Z3501,Z3501⟩⟩,⟨⟨(R u94 Z707 94),(R Z4894 u112 112),Z7745,(R u94 Z707 94)⟩,⟨(R Z1787 u36 36),(R (R Z5859 u107 107) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u38 Z2765 38),(R Z6596 u118 118),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3738,Z7098,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4098 u76 76) u107 107),Z7261,(R u65 Z62 65)⟩,⟨Z971,Z5091,Z971,Z971⟩,⟨(R u38 Z2034 38),Z6091,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3125 63),Z6751,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z284,(R Z4492 u107 107),(R Z7424 u28 28),Z284⟩,⟨Z1191,Z5260,Z1191,Z1191⟩,⟨(R u38 Z2350 38),(R Z6228 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3274 63),Z6880,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4766 u124 124),Z7591,(R Z481 u42 42)⟩,⟨(R u94 Z1481 94),(R Z5652 u124 124),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2571 113),(R Z6454 u28 28),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3566,Z6998,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z735 15),(R Z4918 u76 76),Z7779,(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5947 u118 118),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u127 Z2849 127),Z6630,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3793,(R Z7135 u118 118),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4132,(R Z7288 u118 118),(R u65 Z115 65)⟩,⟨Z1010,(R Z5134 u112 112),Z1010,Z1010⟩,⟨(R Z2104 u42 42),(R Z6124 u28 28),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3194,Z6776,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z340 79),Z4550,(R Z7494 u88 88),(R u79 Z340 79)⟩,⟨Z1277,(R Z5307 u112 112),Z1277,Z1277⟩,⟨Z2401,(R Z6288 u118 118),Z2401,Z2401⟩,⟨Z3357,Z6904,Z3357,Z3357⟩⟩,⟨⟨(R Z587 u44 44),(R Z4807 u107 107),(R Z7643 u28 28),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5726 u107 107),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),Z6535,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,(R Z7034 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z755 79),(R Z4963 u76 76),(R Z7828 u118 118),(R u79 Z755 79)⟩,⟨Z1911,Z5990,Z1911,Z1911⟩,⟨Z2891,(R Z6667 u118 118),Z2891,Z2891⟩,⟨Z3860,Z7171,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4208,(R Z7330 u118 118),(R Z164 u36 36)⟩,⟨(R u86 Z1052 86),(R Z5178 u107 107),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2172 106),(R Z6163 u118 118),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3238 63),Z6808,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z378,(R Z4710 u112 112),(R Z7524 u88 88),Z378⟩,⟨(R Z1362 u28 28),Z5453,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u49 Z2517 49),(R Z6352 u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3452,(R Z6932 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z658 79),Z4848,(R Z7670 u28 28),(R u79 Z658 79)⟩,⟨(R Z1657 u88 88),(R (R Z5748 u112 112) u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u100 Z2685 100),(R Z6563 u118 118),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3684,Z7061,Z3684,Z3684⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5009 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u38 Z1935 38),Z6019,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2946 113),Z6707,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3885,(R Z7208 u88 88),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3980,(R Z7214 u88 88),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5034 u76 76) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1940 38),Z6028,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2958 113),Z6714,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4246 u124 124),(R Z7340 u28 28),(R u100 Z177 100)⟩,⟨Z1065,(R Z5183 u112 112),Z1065,Z1065⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6172,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3247 63),(R Z6816 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z392,(R Z4720 u112 112),(R Z7532 u88 88),Z392⟩,⟨Z1370,Z5463,Z1370,Z1370⟩,⟨(R u113 Z2526 113),(R Z6364 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,(R Z6946 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z682,(R Z4857 u124 124),(R (R Z7683 u28 28) u118 118),Z682⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5824 u107 107) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,Z6572,Z2700,Z2700⟩,⟨Z3699,Z7081,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z35,Z4046,(R Z7235 u28 28),Z35⟩,⟨Z950,Z5061,Z950,Z950⟩,⟨Z2013,Z6067,Z2013,Z2013⟩,⟨(R u127 Z3062 127),Z6735,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4438,Z7382,(R u65 Z227 65)⟩,⟨Z1171,(R Z5220 u124 124),Z1171,Z1171⟩,⟨Z2329,Z6204,Z2329,Z2329⟩,⟨(R u127 Z3263 127),Z6856,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4750 u76 76),(R Z7563 u88 88),(R u65 Z441 65)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5606 u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2543 49),Z6412,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3524,(R Z6973 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z715,(R Z4900 u112 112),(R Z7752 u118 118),Z715⟩,⟨(R Z1817 u107 107),(R Z5865 u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2811 63),Z6604,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3758,(R Z7109 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4110 u76 76),Z7269,(R u65 Z68 65)⟩,⟨Z980,(R Z5100 u124 124),Z980,Z980⟩,⟨(R u38 Z2045 38),Z6098,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3140 63),Z6758,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z300,(R Z4530 u107 107),(R (R Z7432 u28 28) u118 118),Z300⟩,⟨Z1202,Z5267,Z1202,Z1202⟩,⟨Z2358,(R Z6240 u88 88),Z2358,Z2358⟩,⟨Z3318,Z6885,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z513 15),Z4773,Z7601,(R u15 Z513 15)⟩,⟨(R u94 Z1529 94),Z5662,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2594,(R Z6462 u28 28),Z2594,Z2594⟩,⟨Z3579,Z7009,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z744 79),(R Z4926 u76 76),Z7799,(R u79 Z744 79)⟩,⟨(R u100 Z1860 100),Z5960,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2860,Z6640,Z2860,Z2860⟩,⟨Z3823,Z7148,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4168 u107 107),(R Z7293 u88 88),(R u65 Z127 65)⟩,⟨(R Z1018 u88 88),(R Z5142 u107 107),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u106 Z2116 106),Z6140,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3203 u30 30),(R Z6793 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z349,Z4638,(R (R Z7502 u28 28) u88 88),Z349⟩,⟨(R Z1286 u90 90),(R Z5312 u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6310,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3392,Z6911,Z3392,Z3392⟩⟩,⟨⟨Z618,Z4827,(R (R Z7650 u28 28) u118 118),Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5731,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2647,Z6542,Z2647,Z2647⟩,⟨Z3637,(R Z7041 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z761 15),(R Z4988 u76 76),(R Z7849 u118 118),(R u15 Z761 15)⟩,⟨Z1923,Z5996,Z1923,Z1923⟩,⟨(R Z2910 u88 88),Z6691,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3868,Z7178,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4004,Z7219,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5047 u76 76) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1944 38),Z6034,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u26 Z2972 26),(R Z6719 u28 28),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z188 u76 76),Z4326,Z7358,(R Z188 u76 76)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z5187 u112 112),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R u106 Z2181 106),(R Z6180 u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3251 127),(R Z6822 u28 28),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4732 u124 124),(R Z7538 u88 88),(R Z402 u88 88)⟩,⟨Z1377,(R Z5496 u107 107),Z1377,Z1377⟩,⟨(R u113 Z2530 113),(R Z6379 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3488,(R Z6952 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R Z694 u30 30),Z4880,(R (R Z7687 u28 28) u118 118),(R Z694 u30 30)⟩,⟨Z1712,(R Z5834 u112 112),Z1712,Z1712⟩,⟨(R u49 Z2719 49),Z6579,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3706,(R Z7087 u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4064 u76 76),Z7249,(R u1 Z39 1)⟩,⟨Z961,Z5068,Z961,Z961⟩,⟨Z2025,Z6075,Z2025,Z2025⟩,⟨(R Z3092 u44 44),Z6741,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4454 u112 112),(R (R Z7399 u28 28) u88 88),(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),Z5244,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2341,Z6210,Z2341,Z2341⟩,⟨(R u63 Z3267 63),Z6865,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4756,(R Z7568 u28 28),(R u65 Z450 65)⟩,⟨Z1467,(R Z5640 u107 107),Z1467,Z1467⟩,⟨(R u49 Z2547 49),Z6434,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3545,(R Z6979 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z726 15),(R Z4904 u76 76),(R Z7764 u118 118),(R u15 Z726 15)⟩,⟨(R u100 Z1848 100),(R Z5870 u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2826 63),Z6618,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3762,(R (R Z7116 u28 28) u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z87,(R Z4119 u76 76),Z7274,Z87⟩,⟨Z989,(R Z5121 u107 107),Z989,Z989⟩,⟨(R u100 Z2062 100),Z6108,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z3162 127),Z6763,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4538 u112 112),(R Z7472 u118 118),(R u15 Z315 15)⟩,⟨(R Z1208 u22 22),(R (R Z5299 u107 107) u112 112),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u38 Z2368 38),Z6256,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3324,Z6892,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z531 15),(R Z4780 u112 112),Z7617,(R u15 Z531 15)⟩,⟨(R u94 Z1536 94),(R Z5700 u124 124),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2598 49),(R Z6482 u28 28),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3595,Z7015,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4935 u76 76) u124 124),Z7812,(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5970,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2872,(R Z6647 u118 118),Z2872,Z2872⟩,⟨Z3830,Z7155,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z139,(R Z4176 u112 112),(R Z7311 u88 88),Z139⟩,⟨Z1023,(R Z5146 u124 124),Z1023,Z1023⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6147,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u94 Z3219 94),(R Z6798 u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z365,(R (R Z4678 u107 107) u112 112),(R (R Z7506 u28 28) u88 88),Z365⟩,⟨(R u26 Z1298 26),Z5440,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2477 u44 44),Z6338,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3420,(R Z6918 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z634 15),(R Z4836 u124 124),(R Z7659 u28 28),(R u15 Z634 15)⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5741 u107 107) u124 124),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2670 u36 36),Z6548,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3644,Z7046,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z765 15),(R Z4999 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1928 38),Z6006,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2921 49),(R Z6696 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3876,Z7187,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,Z7224,(R u65 Z26 65)⟩,⟨(R u86 Z903 86),(R (R Z5051 u76 76) u112 112),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1977,(R Z6046 u88 88),Z1977,Z1977⟩,⟨(R u106 Z2997 106),Z6727,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z200 1),Z4349,Z7363,(R u1 Z200 1)⟩,⟨Z1130,Z5191,Z1130,Z1130⟩,⟨(R Z2212 u44 44),(R Z6188 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3255 127),(R Z6828 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z406,(R Z4738 u76 76),(R Z7546 u88 88),Z406⟩,⟨Z1389,(R (R Z5504 u112 112) u124 124),Z1389,Z1389⟩,⟨(R u113 Z2534 113),(R Z6390 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,(R Z6958 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u94 Z703 94),(R Z4891 u107 107),(R Z7739 u118 118),(R u94 Z703 94)⟩,⟨Z1765,(R Z5856 u107 107),Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6590,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3724,(R Z7094 u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4078 u76 76),(R Z7255 u118 118),(R u1 Z43 1)⟩,⟨Z967,Z5072,Z967,Z967⟩,⟨Z2030,Z6087,Z2030,Z2030⟩,⟨(R (R Z3096 u28 28) u44 44),Z6747,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4464 u124 124),(R (R Z7409 u88 88) u118 118),(R Z268 u22 22)⟩,⟨Z1188,Z5255,Z1188,Z1188⟩,⟨Z2345,Z6222,Z2345,Z2345⟩,⟨(R u63 Z3271 63),Z6873,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u26 Z462 26),Z4763,(R (R Z7576 u28 28) u118 118),(R u26 Z462 26)⟩,⟨(R u94 Z1478 94),(R Z5649 u112 112),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2551 49),(R Z6444 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3551,Z6993,Z3551,Z3551⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4915 u76 76) u107 107),(R Z7768 u118 118),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5890,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2841 127),(R Z6624 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3767,Z7130,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4123,Z7280,(R u1 Z91 1)⟩,⟨Z1004,(R Z5125 u124 124),Z1004,Z1004⟩,⟨(R (R Z2080 u102 102) u112 112),Z6118,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z3166 127),Z6771,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4544,(R (R Z7489 u28 28) u88 88),(R u79 Z331 79)⟩,⟨Z1254,Z5304,Z1254,Z1254⟩,⟨Z2384,Z6272,Z2384,Z2384⟩,⟨Z3351,(R Z6899 u118 118),Z3351,Z3351⟩⟩,⟨⟨Z567,Z4800,(R Z7630 u118 118),Z567⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5705 u124 124),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2623 113),(R Z6491 u28 28),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3615,Z7021,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z752 79),(R Z4955 u76 76),(R Z7817 u118 118),(R u79 Z752 79)⟩,⟨(R u38 Z1875 38),Z5980,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2880,Z6652,Z2880,Z2880⟩,⟨Z3854,(R Z7168 u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z152,Z4188,(R (R Z7318 u88 88) u118 118),Z152⟩,⟨(R Z1046 u22 22),Z5169,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2168 106),Z6156,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3233 63),(R (R Z6804 u88 88) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z372,(R (R Z4688 u107 107) u124 124),(R (R Z7511 u28 28) u88 88),Z372⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R Z5450 u112 112),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u49 Z2511 49),Z6347,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3437,Z6925,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z648 79),(R Z4845 u112 112),(R (R Z7665 u28 28) u118 118),(R u79 Z648 79)⟩,⟨(R Z1631 u28 28),(R Z5745 u124 124),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u100 Z2679 100),Z6559,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3672,Z7052,Z3672,Z3672⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5006 u76 76) u107 107),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1932 38),Z6015,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2932 49),(R Z6703 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3881,(R Z7205 u88 88),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4036 u112 112),(R Z7229 u28 28),(R u65 Z30 65)⟩,⟨Z940,(R Z5055 u76 76),Z940,Z940⟩,⟨Z2002,(R Z6056 u28 28),Z2002,Z2002⟩,⟨(R u63 Z3024 63),Z6731,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4362 u124 124),(R Z7375 u118 118),(R u1 Z213 1)⟩,⟨Z1154,Z5211,Z1154,Z1154⟩,⟨Z2302,Z6198,Z2302,Z2302⟩,⟨(R u127 Z3259 127),Z6845,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4745 u76 76) u107 107),(R Z7551 u88 88),(R u1 Z426 1)⟩,⟨Z1425,(R Z5508 u124 124),Z1425,Z1425⟩,⟨(R u113 Z2538 113),(R Z6399 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3505,Z6968,Z3505,Z3505⟩⟩,⟨⟨(R u94 Z711 94),Z4895,(R Z7746 u118 118),(R u94 Z711 94)⟩,⟨(R Z1788 u36 36),(R (R Z5860 u107 107) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u38 Z2767 38),Z6598,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3739,Z7100,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4100 u76 76) u107 107),(R Z7263 u118 118),(R u65 Z63 65)⟩,⟨Z973,(R Z5096 u107 107),Z973,Z973⟩,⟨Z2038,Z6092,Z2038,Z2038⟩,⟨(R u63 Z3127 63),(R Z6752 u28 28),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4498 u112 112),(R Z7426 u28 28),(R u86 Z285 86)⟩,⟨Z1192,(R Z5262 u107 107),Z1192,Z1192⟩,⟨Z2351,Z6230,Z2351,Z2351⟩,⟨(R u127 Z3292 127),(R Z6881 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4767,Z7593,(R u106 Z492 106)⟩,⟨(R u94 Z1482 94),(R Z5657 u107 107),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2575 113),(R Z6455 u28 28),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3572,(R Z6999 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4919 u76 76) u124 124),(R Z7780 u118 118),(R u15 Z737 15)⟩,⟨(R u100 Z1856 100),Z5951,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u127 Z2850 127),Z6631,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3794,Z7136,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4140,Z7289,(R u65 Z116 65)⟩,⟨Z1011,Z5135,Z1011,Z1011⟩,⟨(R Z2105 u42 42),Z6130,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3198,(R Z6777 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z341 79),Z4552,(R Z7497 u88 88),(R u79 Z341 79)⟩,⟨Z1280,(R (R Z5308 u112 112) u124 124),Z1280,Z1280⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6291,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3359,(R Z6905 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4809 u112 112),(R Z7644 u28 28),(R (R Z588 u28 28) u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5727,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),Z6536,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,Z7035,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4964 u76 76) u124 124),Z7829,(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),Z5991,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2902,(R Z6668 u118 118),Z2902,Z2902⟩,⟨Z3861,(R Z7172 u118 118),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4210,(R Z7333 u28 28),(R Z165 u36 36)⟩,⟨(R u86 Z1053 86),(R (R Z5179 u107 107) u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6164 u118 118),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u63 Z3239 63),Z6811,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z379,(R Z4712 u112 112),(R Z7527 u88 88),Z379⟩,⟨(R Z1363 u28 28),(R Z5458 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2518 49),(R (R Z6354 u28 28) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3454,(R Z6934 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z659 79),Z4851,(R (R Z7671 u28 28) u118 118),(R u79 Z659 79)⟩,⟨Z1659,(R Z5749 u112 112),Z1659,Z1659⟩,⟨Z2686,(R Z6564 u118 118),Z2686,Z2686⟩,⟨Z3686,(R Z7066 u118 118),Z3686,Z3686⟩⟩,⟨⟨Z811,(R (R Z5010 u76 76) u124 124),Z811,Z811⟩,⟨(R u38 Z1936 38),(R Z6022 u118 118),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2947 113),(R Z6710 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3886,(R Z7209 u88 88),Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34927 ok34927)
