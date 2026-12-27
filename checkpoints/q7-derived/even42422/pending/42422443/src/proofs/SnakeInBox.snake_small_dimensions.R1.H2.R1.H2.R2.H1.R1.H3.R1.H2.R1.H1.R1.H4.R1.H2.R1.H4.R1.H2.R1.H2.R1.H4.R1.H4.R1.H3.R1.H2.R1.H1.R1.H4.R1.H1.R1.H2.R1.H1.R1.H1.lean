import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s31864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 134154512400466) (lf 57349)) (node (lf 1564815) (lf 100059853537304) (lf 1564815) (lf 1564815)) (node (lf 565315) (lf 131956025983066) (lf 565315) (lf 565315)) (node (lf 62129856913489) (lf 111059801817096) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 92918464454791) (lf 3383707) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 1080949679992602652) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 1098983321835044876) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872496543863466164280) (lf 1062926485121630220) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 44531361898509) (lf 12080930868) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929061901273753084066) (lf 1134999473396580392) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 942187) (lf 13154902084) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 882798990016725028) (lf 2023615) (lf 2023615))) (node (node (lf 10330428900450345598996) (lf 6641602564839673528336) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953542185) (lf 12080300084) (lf 35737953542185) (lf 35737953542185)) (node (lf 132506789388457) (lf 1044946171204460618) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260709) (lf 7748542329347709157414) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597575) (lf 3244381) (lf 1044936275599523896) (lf 1597575)) (node (lf 1400995) (lf 16107044888) (lf 1400995) (lf 1400995)) (node (lf 12027736550504854511682) (lf 1135026961187029078) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852679251) (lf 1098953083654209544) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 286744) (lf 9597722763) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 1080949680529866780) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045589) (lf 945837291984273428) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250171) (lf 1044916484390027284) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422724115) (lf 1597504) (lf 3422724115) (lf 3422724115)) (node (lf 64325524332597) (lf 837764096744439852) (lf 64325524332597) (lf 64325524332597)) (node (lf 8929278100447367282850) (lf 16376127604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 97860561813540) (lf 3285391) (lf 3285391))) (node (node (lf 14698373275) (lf 113259361976336) (lf 14698373275) (lf 14698373275)) (node (lf 12416614568) (lf 12214796342) (lf 12416614568) (lf 12416614568)) (node (lf 16846250187) (lf 1062977068226936936) (lf 16846250187) (lf 16846250187)) (node (lf 3162419) (lf 11946033202) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 1098986069003108412) (lf 4630683653)) (node (lf 100616656707719) (lf 774704902110019612) (lf 100616656707719) (lf 100616656707719)) (node (lf 127556637982856) (lf 891817738707189768) (lf 127556637982856) (lf 127556637982856)) (node (lf 68727597867109) (lf 9002677717688710758412) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9887652997285959254020) (lf 13087506460) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 129753983303820) (lf 98967321215016) (lf 129753983303820) (lf 129753983303820)) (node (lf 138003542139035) (lf 111063492804644) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672121417788) (lf 9002812830075578630164) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29139004497941) (lf 16107724912) (lf 29139004497941) (lf 29139004497941)) (node (lf 134152768102548) (lf 1080958476085805100) (lf 134152768102548) (lf 134152768102548)) (node (lf 15906676933) (lf 1062954527768805432) (lf 15906676933) (lf 15906676933)) (node (lf 3440913) (lf 1062957271447273508) (lf 3440913) (lf 3440913))) (node (node (lf 86322065875085) (lf 85767678558232) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311931) (lf 981886981401952314) (lf 68723839311931) (lf 68723839311931)) (node (lf 139104396091627) (lf 666607515668217864) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440961) (lf 13288128572) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 8707908145663846449220) (lf 13355786375)) (node (lf 31338833158153) (lf 8855247889082935050268) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717255) (lf 860280996711710732) (lf 131405532717255) (lf 131405532717255)) (node (lf 134706416615604) (lf 9395732492) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1140973579) (lf 1134999476013858856) (lf 1140973579) (lf 1140973579)) (node (lf 63225610018867) (lf 92367030321192) (lf 63225610018867) (lf 63225610018867)) (node (lf 14832853149) (lf 882810541734133802) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 990873288056635412) (lf 1056863) (lf 1056863))) (node (node (lf 810733704834072708) (lf 810727101253746704) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968320663) (lf 6863008549512073887796) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577781927) (lf 1062957277017636932) (lf 16577781927) (lf 16577781927)) (node (lf 3522841) (lf 111061815083046) (lf 3522841) (lf 3522841))) (node (node (lf 221207) (lf 94562295316504) (lf 221207) (lf 221207)) (node (lf 68723570745373) (lf 1135039055815114816) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584211023) (lf 1062924286098178056) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 13288210502) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 90119) (lf 3539285) (lf 134155988795496) (lf 90119)) (node (lf 4362346525) (lf 102258876825624) (lf 4362346525) (lf 4362346525)) (node (lf 1614019) (lf 138554572243056) (lf 1614019) (lf 1614019)) (node (lf 13577380161132323209296) (lf 127552476479496) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9731907717) (lf 3539327) (lf 9731907717) (lf 9731907717)) (node (lf 90068884532266470469812234) (lf 10469670940) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119860928987282) (lf 860280997248581652) (lf 119860928987282) (lf 119860928987282)) (node (lf 8389615731) (lf 8707754992490189996044) (lf 8389615731) (lf 8389615731))) (node (node (lf 10035389081661512728588) (lf 12215148598) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1482805) (lf 98967589650476) (lf 1482805) (lf 1482805)) (node (lf 1990885) (lf 13557555274) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 12348489764) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269787) (lf 810727102059282448) (lf 1269787) (lf 1269787)) (node (lf 66524279119913) (lf 98961818550324) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925227) (lf 127556167467088) (lf 1925227) (lf 1925227)) (node (lf 3309863) (lf 107763548586026) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3162467) (lf 8117450199120411656248) (lf 1335443)) (node (lf 88255274414894044227608610) (lf 131948912214040) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15503843527) (lf 666607518017028104) (lf 15503843527) (lf 15503843527)) (node (lf 16846332147) (lf 8117513223126915891208) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 10939727896) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 6715389554328785485864) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262509764628) (lf 1062954525352886292) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727732084845) (lf 97866467393556) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10134659219) (lf 13087211584) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 94563637657644) (lf 33538661720085) (lf 33538661720085)) (node (lf 7047258181) (lf 882810542271004722) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 101159096746020) (lf 3178761) (lf 3178761))) (node (node (lf 33537051025429) (lf 131951059927056) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 1080966172667019322) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1941613) (lf 630578717038575624) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 134152364916786) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 120952453726268) (lf 13221568645)) (node (lf 6715398561535624495238) (lf 8855211860285916020764) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328513094792527882) (lf 945830694914506760) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66528306044981) (lf 882782497342259212) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 95118293049483) (lf 981874339434151964) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049810471) (lf 6863008542915004121128) (lf 61026049810471) (lf 61026049810471)) (node (lf 1126020867820175514) (lf 115455096930340) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 141304224719085) (lf 9002839851673342902292) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 46732801187861) (lf 16913031292) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 1135001672419835948) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7449944167) (lf 111057050353724) (lf 7449944167) (lf 7449944167)) (node (lf 3424531) (lf 1098999263142838308) (lf 3424531) (lf 3424531))) (node (node (lf 121506840682645) (lf 774711497837576216) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064438813) (lf 13825065024) (lf 33539064438813) (lf 33539064438813)) (node (lf 132507057823917) (lf 8559955857719852957704) (lf 132507057823917) (lf 132507057823917)) (node (lf 3547567) (lf 14764703804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3506553) (lf 9002956974950468698186) (lf 13355901063)) (node (lf 10920940896786378440712) (lf 819740899725983772) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 130855776895118) (lf 860288693293219852) (lf 130855776895118) (lf 130855776895118)) (node (lf 8121147479) (lf 9395896332) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 94568939257900) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 11274993704) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778331) (lf 105014769614890) (lf 778331) (lf 778331)) (node (lf 974959) (lf 8560280123490093989908) (lf 974959) (lf 974959))) (node (node (lf 1677910023) (lf 79172890460176) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651826838) (lf 837768491032854580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66527500754985) (lf 108864469598278) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473693) (lf 129753513033766) (lf 3473693) (lf 3473693))) (node (node (lf 188431) (lf 94566053412888) (lf 188431) (lf 188431)) (node (lf 516155) (lf 119860592590926) (lf 516155) (lf 516155)) (node (lf 16175194347) (lf 7231871349203642138632) (lf 16175194347) (lf 16175194347)) (node (lf 3293515) (lf 13556645962) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 990889780730888242) (lf 1106053)) (node (lf 10805813393) (lf 524312) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 981897974504931406) (lf 1613893) (lf 1613893)) (node (lf 1153054011731837160) (lf 7231952413996934955016) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1138699) (lf 1134996725959720976) (lf 1138699) (lf 1138699)) (node (lf 102815948431499) (lf 10469965852) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995625029) (lf 801722103908155412) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255135803) (lf 8707854071681992327180) (lf 8255135803) (lf 8255135803))) (node (node (lf 720655664502898824) (lf 102265520652346) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325255864371) (lf 9297969755648862617644) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990887) (lf 778320) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 13556596772) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361555) (lf 819734301314039824) (lf 10537361555) (lf 10537361555)) (node (lf 66524816023577) (lf 1135006070466068532) (lf 66524816023577) (lf 66524816023577)) (node (lf 8255266891) (lf 1044950569250971730) (lf 8255266891) (lf 8255266891)) (node (lf 3244331) (lf 129753781469226) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3342691) (lf 8117513249515194957880) (lf 872488965)) (node (lf 1368103) (lf 6346436651858344083484) (lf 1368103) (lf 1368103)) (node (lf 15637995717) (lf 860280996443275272) (lf 15637995717) (lf 15637995717)) (node (lf 16577880243) (lf 8707908112678497615880) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 756694358065217564) (lf 13624500363) (lf 13624500363)) (node (lf 33538124849165) (lf 774711500521963560) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794139) (lf 1564708) (lf 1794139) (lf 1794139)) (node (lf 70926889558077) (lf 111060607123476) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12013723795) (lf 1335380) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 11543412780) (lf 101716973740181) (lf 101716973740181)) (node (lf 7315693605) (lf 945860937054306354) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 108856349261860) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569877) (lf 1134986279256752144) (lf 51131384569877) (lf 51131384569877)) (node (lf 855786745484361882) (lf 12482936890) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68727060930661) (lf 7231754255613330292744) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359035) (lf 111063023042616) (lf 3359035) (lf 3359035)))) (node (node (node (lf 882786900221427845) (lf 3482023) (lf 1044956066809086012) (lf 882786900221427845)) (node (lf 8486322024707295297670) (lf 95667980976156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 1044909887320743944) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 112434528969722038816768052) (lf 1098955282677268492) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 95118293049477) (lf 774711505823563816) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384971431) (lf 837761893963087912) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398294557) (lf 129749620613156) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131228) (lf 7748515297854340235284) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 83418980840616371454885892) (lf 119859854393430) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101717107957911) (lf 95663149285422) (lf 101717107957911) (lf 101717107957911)) (node (lf 6912794663) (lf 129749620613180) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 93469628776486) (lf 3277077) (lf 3277077))) (node (node (lf 8117288054694580748428) (lf 92363272028184) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738221977629) (lf 16107044928) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298240007368016167084) (lf 765686706262540296) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3260741) (lf 108864805060676) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13745036271623) (lf 3375485) (lf 9003056058540317540434) (lf 13745036271623)) (node (lf 128104447402121) (lf 837755298235498524) (lf 128104447402121) (lf 128104447402121)) (node (lf 184725470322766) (lf 891789698409218060) (lf 184725470322766) (lf 184725470322766)) (node (lf 16577781943) (lf 134149814779916) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892722831) (lf 981879287706239020) (lf 13892722831) (lf 13892722831)) (node (lf 102816485367955) (lf 927833887852838952) (lf 102816485367955) (lf 102816485367955)) (node (lf 1810593) (lf 1062954526829281322) (lf 1810593) (lf 1810593)) (node (lf 2105595) (lf 9003056024455457079316) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 6641584550441164013584) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813337) (lf 9297996781644673400884) (lf 31339772813337) (lf 31339772813337)) (node (lf 13282160193960349040680) (lf 1044943978019749958) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408159) (lf 828753594928267302) (lf 3408159) (lf 3408159))) (node (node (lf 1319067) (lf 95663149137944) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 14630469716) (lf 1564855) (lf 1564855)) (node (lf 16040943823) (lf 93467615510536) (lf 16040943823) (lf 16040943823)) (node (lf 3211601) (lf 134153975529546) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 9003001997752602951730) (lf 1597573)) (node (lf 319523) (lf 13825064984) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 131949449314388) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140753663525096) (lf 9002839845076273135624) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5033287691) (lf 107213926793240) (lf 5033287691) (lf 5033287691)) (node (lf 6862972516324592599178) (lf 1134992876326518812) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 46734814781461) (lf 891794096455729172) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598971) (lf 828743699055018004) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970662170760) (lf 1135009371618508858) (lf 87970662170760) (lf 87970662170760)) (node (lf 29140480991253) (lf 837764092986343468) (lf 29140480991253) (lf 29140480991253)) (node (lf 1925315) (lf 15570821224) (lf 1925315) (lf 1925315)) (node (lf 2105585) (lf 15570108452) (lf 2105585) (lf 2105585))) (node (node (lf 12550627475) (lf 102264245534736) (lf 12550627475) (lf 12550627475)) (node (lf 101717040857256) (lf 1135007169977516086) (lf 101717040857256) (lf 101717040857256)) (node (lf 15906726091) (lf 1098993770618060882) (lf 15906726091) (lf 15906726091)) (node (lf 3359023) (lf 882798990016872490) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 891820483057057852) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 92369446043676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1908933) (lf 860285394489851912) (lf 1908933) (lf 1908933)) (node (lf 9224480056519836713138) (lf 666609716033650700) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 80999653353768227677749252) (lf 819744752848519196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532865973856010252) (lf 9297933724652820332584) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 104576584825608357357895706) (lf 12818284580) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 127553281785876) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161436819) (lf 1597526) (lf 14161436819) (lf 14161436819)) (node (lf 101167217918100) (lf 11543707692) (lf 101167217918100) (lf 101167217918100)) (node (lf 15906709733) (lf 1098983324385181746) (lf 15906709733) (lf 15906709733)) (node (lf 3293453) (lf 134148203708452) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280084) (lf 819740897712504856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227823600260169882) (lf 12483231802) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13429734148749317144620) (lf 8707493781512778776584) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3277117) (lf 127555697705016) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 8560235113882099269700) (lf 4765048839)) (node (lf 57727112241189) (lf 810733699129049116) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523139655) (lf 860268902083624972) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104664461493) (lf 7231889365801174908940) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 774704907479523466) (lf 107213658521640) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1071961176664260774) (lf 9297996775047603634216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1567303803656110108) (lf 11409285162) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1139548161054703836) (lf 7748524305053594992660) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 810733704834072708) (lf 138549404860536) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669463) (lf 11677925422) (lf 135802102669463) (lf 135802102669463)) (node (lf 15638257831) (lf 990899682979577924) (lf 15638257831) (lf 15638257831)) (node (lf 3408153) (lf 101166210285606) (lf 3408153) (lf 3408153))) (node (node (lf 990879889489035404) (lf 1134999473395925016) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 68723839311901) (lf 131948912214080) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135039063399366828) (lf 882780298319003656) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3211591) (lf 120959433146436) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061023700435124228) (lf 3473789) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127554691580040) (lf 837755300651417628) (lf 127554691580040) (lf 127554691580040)) (node (lf 184725470322704) (lf 945832893937762316) (lf 184725470322704) (lf 184725470322704)) (node (lf 66528306077753) (lf 8560117989505461846028) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706439) (lf 13087653934) (lf 13892706439) (lf 13892706439)) (node (lf 133603213631667) (lf 1134999473396285480) (lf 133603213631667) (lf 133603213631667)) (node (lf 876645) (lf 12819300408) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 909818389160312868) (lf 2056439) (lf 2056439))) (node (node (lf 18143619751945) (lf 756683907872915472) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524816023607) (lf 1080962874132135988) (lf 66524816023607) (lf 66524816023607)) (node (lf 16175145191) (lf 1098987173548294214) (lf 16175145191) (lf 16175145191)) (node (lf 3522847) (lf 891803990382575654) (lf 3522847) (lf 3522847))) (node (node (lf 1269911) (lf 98961684070424) (lf 1269911) (lf 1269911)) (node (lf 11806492703664705601592) (lf 14630469718) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040714415) (lf 101164197019656) (lf 16040714415) (lf 16040714415)) (node (lf 3342673) (lf 15838576720) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 90117) (lf 3375445) (lf 129757136912476) (lf 90117)) (node (lf 855771900466610318) (lf 12214255640) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 581699) (lf 14630715482) (lf 581699) (lf 581699)) (node (lf 62129722695761) (lf 9127460872) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731907719) (lf 3408255) (lf 9731907719) (lf 9731907719)) (node (lf 32438747504683) (lf 85769960554524) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020455122562727954) (lf 105013292859412) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259417144) (lf 1098955282677465100) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 44531361882121) (lf 1135006073083625524) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929043885775664726162) (lf 783720897457799212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 106994141370981130044981282) (lf 13154115652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 945849385739436068) (lf 1958079) (lf 1958079))) (node (node (lf 10330428896601853558792) (lf 774698305040252944) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953542169) (lf 12080578612) (lf 35737953542169) (lf 35737953542169)) (node (lf 15638241449) (lf 1062960575552520266) (lf 15638241449) (lf 15638241449)) (node (lf 3309861) (lf 8707773021182350671910) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3277149) (lf 1098979471933276216) (lf 1204363)) (node (lf 1466531) (lf 983064) (lf 1466531) (lf 1466531)) (node (lf 12027664488512300269574) (lf 1564767) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852679219) (lf 7748515291257270468616) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403029131) (lf 1335320) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 9298239962830412316700) (lf 1417261) (lf 1417261)) (node (lf 64327135043605) (lf 990873288258060308) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846119099) (lf 1062930883167944724) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570207763) (lf 10939449408) (lf 5570207763) (lf 5570207763)) (node (lf 31339638464533) (lf 9297996777246626889772) (lf 31339638464533) (lf 31339638464533)) (node (lf 1876069) (lf 16375513183) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 882803388063301668) (lf 3293443) (lf 3293443))) (node (node (lf 8043618171440365453450) (lf 9664364560) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 100061330178102) (lf 1531963) (lf 1531963)) (node (lf 16846250155) (lf 1099005865245966440) (lf 16846250155) (lf 16846250155)) (node (lf 3227955) (lf 120958225186866) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630814725) (lf 3195245) (lf 1062958370958917692) (lf 4630814725)) (node (lf 127005875314855) (lf 94568469331996) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 891787499385962504) (lf 1663051) (lf 1663051)) (node (lf 68727597867093) (lf 9395535884) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887652997286160605188) (lf 927831143905607708) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 129753983303820) (lf 810740297540993064) (lf 129753983303820) (lf 129753983303820)) (node (lf 1126020867820241098) (lf 111057050353700) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139105067245805) (lf 7231952420594004721684) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 46731190542357) (lf 1335416) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 8855419034664868462636) (lf 1499191) (lf 1499191)) (node (lf 16443547845) (lf 1062950674377728056) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 1098986069003108388) (lf 3457297) (lf 3457297))) (node (node (lf 121506572230805) (lf 1080949679992307736) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064504365) (lf 1080966173204283450) (lf 33539064504365) (lf 33539064504365)) (node (lf 132507057873069) (lf 7231790284410349322248) (lf 132507057873069) (lf 132507057873069)) (node (lf 3473729) (lf 13556596796) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208351879) (lf 3408249) (lf 9003056050843736145988) (lf 11208351879)) (node (lf 57728185999397) (lf 9297969746852769595420) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532684431) (lf 12818939916) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135041812513980596) (lf 107761535320076) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1140973575) (lf 810742501865848876) (lf 1140973575) (lf 1140973575)) (node (lf 63225878454323) (lf 1134999473396121640) (lf 63225878454323) (lf 63225878454323)) (node (lf 139103053766813) (lf 891817740988891178) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 8117513229723985657876) (lf 1007735) (lf 1007735))) (node (node (lf 98966516703364) (lf 819734300642705424) (lf 98966516703364) (lf 98966516703364)) (node (lf 7010591510958326464662) (lf 819754092523339828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15503777959) (lf 1098986074036666436) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 11140726822) (lf 3375389) (lf 3375389))) (node (node (lf 221199) (lf 11543085080) (lf 221199) (lf 221199)) (node (lf 95509714830349899516968988) (lf 138546787582016) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7584210991) (lf 91268592222216) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 127556637229126) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155655) (lf 3359063) (lf 134156257230956) (lf 155655)) (node (lf 2214797329) (lf 12482723864) (lf 2214797329) (lf 2214797329)) (node (lf 1630403) (lf 16912449656) (lf 1630403) (lf 1630403)) (node (lf 132507192107241) (lf 129751499767816) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11342520453) (lf 89619861536784) (lf 11342520453) (lf 11342520453)) (node (lf 102816082665643) (lf 10469687324) (lf 102816082665643) (lf 102816082665643)) (node (lf 133055068520594) (lf 12819005460) (lf 133055068520594) (lf 133055068520594)) (node (lf 8389615723) (lf 990868890010124300) (lf 8389615723) (lf 8389615723))) (node (node (lf 10035389081661512728584) (lf 981884785264377910) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 33538930286643) (lf 7600869300864496861228) (lf 33538930286643) (lf 33538930286643)) (node (lf 1876163) (lf 13556768842) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 491556) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 98965710602256) (lf 3959660571) (lf 3959660571)) (node (lf 66524279119897) (lf 1080962874132299828) (lf 66524279119897) (lf 66524279119897)) (node (lf 7449976939) (lf 990907379560972370) (lf 7449976939) (lf 7449976939)) (node (lf 3424553) (lf 11409162282) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597587) (lf 3195235) (lf 9002893914660080746552) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 8053751832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165191) (lf 74771018842120) (lf 13893165191) (lf 13893165191)) (node (lf 16443662547) (lf 9002956938666584981512) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 13087211544) (lf 13624270987) (lf 13624270987)) (node (lf 33538124898317) (lf 6862963506918730334248) (lf 33538124898317) (lf 33538124898317)) (node (lf 12617996332616565440534) (lf 1062930883168428052) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727732084797) (lf 101165002326036) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10403094675) (lf 138549404860480) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299813) (lf 1080958476085624876) (lf 64325524299813) (lf 64325524299813)) (node (lf 7047258149) (lf 891817741525762098) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 1044936275599491108) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 9664659472) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550600218) (lf 102262634971194) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68727060930667) (lf 76974940848136) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473719) (lf 12348522552) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 990907372917112892) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 774704905868115996) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129207314800843) (lf 990866690986729480) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528305913909) (lf 945832893064970252) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86321394720901) (lf 1080953531236483100) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 819747495453573160) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1126020317460381850) (lf 120952655151140) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224719069) (lf 81369229656084) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83417800140907063963435012) (lf 1135020366734786638) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855638) (lf 102266258800686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986815079) (lf 115455096930364) (lf 7986815079) (lf 7986815079)) (node (lf 3490067) (lf 1062977062656868388) (lf 3490067) (lf 3490067))) (node (node (lf 121506840682637) (lf 810740295393411096) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860077) (lf 688192) (lf 68723570860077) (lf 68723570860077)) (node (lf 139104396091565) (lf 8707529810309797806088) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178821) (lf 15570108476) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 1098993765584617552) (lf 13356032135)) (node (lf 10920940896786378424328) (lf 819740902141902876) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 130855776862350) (lf 76972189777932) (lf 130855776862350) (lf 130855776862350)) (node (lf 8121147447) (lf 120955675049996) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956875) (lf 11544059948) (lf 9731956875) (lf 9731956875)) (node (lf 102816619602099) (lf 131952670539816) (lf 102816619602099) (lf 102816619602099)) (node (lf 778327) (lf 945860936517435434) (lf 778327) (lf 778327)) (node (lf 974943) (lf 8707854076080038838292) (lf 974943) (lf 974943))) (node (node (lf 3691192343) (lf 702640711002193936) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 102266661453876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66528037642281) (lf 945864786217418822) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 134151559610406) (lf 3490077) (lf 3490077))) (node (node (lf 778263) (lf 1135001672419213336) (lf 778263) (lf 778263)) (node (lf 516151) (lf 131955220676686) (lf 516151) (lf 516151)) (node (lf 16175194343) (lf 7305658325498614562824) (lf 16175194343) (lf 16175194343)) (node (lf 3457359) (lf 120959835799626) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1098976173398392882) (lf 1138821)) (node (lf 1319069) (lf 5637668888) (lf 1319069) (lf 1319069)) (node (lf 1459221260487139394) (lf 1135020364117229646) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132507124990184) (lf 828737103596027912) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1006739467) (lf 89620666875928) (lf 1006739467) (lf 1006739467)) (node (lf 129205167038635) (lf 138548935098396) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045651) (lf 828743701672427540) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599027) (lf 8707908114877520871436) (lf 16980599027) (lf 16980599027))) (node (node (lf 720655664502898824) (lf 12483584058) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538661834789) (lf 819749694476828716) (lf 33538661834789) (lf 33538661834789)) (node (lf 1892547) (lf 14094426194) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 655396) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361547) (lf 100065222246416) (lf 10537361547) (lf 10537361547)) (node (lf 66524279021593) (lf 102266795671606) (lf 66524279021593) (lf 66524279021593)) (node (lf 7181262891) (lf 1062964973599031378) (lf 7181262891) (lf 7181262891)) (node (lf 3260715) (lf 134151828045866) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409359877) (lf 3424615) (lf 9002956965054864048184) (lf 1409359877)) (node (lf 30239724216359) (lf 6641584557038233780252) (lf 30239724216359) (lf 30239724216359)) (node (lf 1908935) (lf 9127321608) (lf 1908935) (lf 1908935)) (node (lf 16846315731) (lf 666609713080860684) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 878294296783290396) (lf 1155085) (lf 1155085)) (node (lf 59927477723173) (lf 774711500656181288) (lf 59927477723173) (lf 59927477723173)) (node (lf 51133398278219) (lf 778276) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 9932767252) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161207443) (lf 1597524) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025331) (lf 11543429164) (lf 134702591025331) (lf 134702591025331)) (node (lf 7852564549) (lf 990896933328093234) (lf 7852564549) (lf 7852564549)) (node (lf 3358987) (lf 111055640952868) (lf 3358987) (lf 3358987))) (node (node (lf 51131384569869) (lf 774704900767711256) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126004372998078634) (lf 12482953274) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68727060930605) (lf 7305541231908302716936) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391803) (lf 12348686392) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3506545) (lf 1062970465587003452) (lf 1105927)) (node (lf 1384489) (lf 8855220867485170778140) (lf 1384489) (lf 1384489)) (node (lf 1053962173196812426) (lf 1062954524547579912) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 112434676543674628493180980) (lf 91268860657676) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 6346382602072256233604) (lf 837761900606865448) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 102265856147496) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718605853) (lf 134153237332004) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975724) (lf 8117450179329202356244) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 83418980840616371656237060) (lf 138549404860502) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 135802102669491) (lf 113261375242286) (lf 135802102669491) (lf 135802102669491)) (node (lf 108203214782563847118569510) (lf 891820484734795844) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3293461) (lf 765703200144965670) (lf 3293461) (lf 3293461))) (node (node (lf 990879889489084564) (lf 11274616856) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723839311925) (lf 983104) (lf 68723839311925) (lf 68723839311925)) (node (lf 1080994218402152620) (lf 9127100424) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3293509) (lf 111063828348996) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541129293831) (lf 3391869) (lf 9003056064037875679324) (lf 22541129293831)) (node (lf 128105521160329) (lf 837755298369716252) (lf 128105521160329) (lf 128105521160329)) (node (lf 184723389923344) (lf 909832137485139980) (lf 184723389923344) (lf 184723389923344)) (node (lf 135805928259766) (lf 828739301277106188) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 11745222795) (lf 94568939716652) (lf 11745222795) (lf 11745222795)) (node (lf 133603213615283) (lf 92364748783656) (lf 133603213615283) (lf 133603213615283)) (node (lf 2105505) (lf 1062942977796333610) (lf 2105505) (lf 2105505)) (node (lf 2105591) (lf 11140382756) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 6862945479326081286160) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136309) (lf 12080119860) (lf 66524279136309) (lf 66524279136309)) (node (lf 13282196222757368004648) (lf 1044943972181205062) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440927) (lf 828753596270444582) (lf 3440927) (lf 3440927))) (node (node (lf 1319063) (lf 819754091852234776) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 16107044948) (lf 1564847) (lf 1564847)) (node (lf 16040943791) (lf 7453250292487068925960) (lf 16040943791) (lf 16040943791)) (node (lf 3244369) (lf 14093533264) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 882806686598266936) (lf 1138823)) (node (lf 352291) (lf 688152) (lf 352291) (lf 352291)) (node (lf 15369543813) (lf 1135039055815114836) (lf 15369543813) (lf 15369543813)) (node (lf 1990771) (lf 990866690986704904) (lf 1990771) (lf 1990771))) (node (node (lf 5033385995) (lf 98966985670680) (lf 5033385995) (lf 5033385995)) (node (lf 8633913991695816810658) (lf 981870486714236956) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135158293) (lf 909832138022010900) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315739) (lf 882786895388770324) (lf 16846315739) (lf 16846315739))) (node (node (lf 87970662154376) (lf 524323) (lf 87970662154376) (lf 87970662154376)) (node (lf 64324987412517) (lf 102266124582956) (lf 64324987412517) (lf 64324987412517)) (node (lf 1925283) (lf 15570108511) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 15838576676) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 9664200720) (lf 14698111123) (lf 14698111123)) (node (lf 12416630964) (lf 12214501430) (lf 12416630964) (lf 12416630964)) (node (lf 15906726059) (lf 1044956066809110620) (lf 15906726059) (lf 15906726059)) (node (lf 3457327) (lf 101167015591986) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 909834881834975292) (lf 2483134469)) (node (lf 100617059377319) (lf 9297915703657241051164) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613961) (lf 860288693024784392) (lf 1613961) (lf 1613961)) (node (lf 2007157) (lf 7748299120674179547148) (lf 2007157) (lf 2007157))) (node (node (lf 9887580933094851559428) (lf 837759151358033948) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130303739125901) (lf 783718699776720936) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510733439179) (lf 107764957872164) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 129752305074196) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7748434236364146507923) (lf 14631067738) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152768102578) (lf 138550008840236) (lf 134152768102578) (lf 134152768102578)) (node (lf 16443580645) (lf 105015708975160) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 945863679390810148) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280076) (lf 837755296490422296) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026805) (lf 138550948364346) (lf 35738222026805) (lf 35738222026805)) (node (lf 13429788193594314407980) (lf 666607514057605128) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3350935) (lf 129754720993336) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 9002956971651933814852) (lf 9597689991)) (node (lf 31338833174537) (lf 98966515908636) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028197556239) (lf 666609717040283660) (lf 61028197556239) (lf 61028197556239)) (node (lf 138554908754148) (lf 7748398199865981878284) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 774704907278172292) (lf 11275624488) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664260750) (lf 11274813480) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1567320846287716380) (lf 860285396771553322) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153060609204256988) (lf 8707754996888236507156) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85771907383428) (lf 702640708586242064) (lf 85771907383428) (lf 85771907383428)) (node (lf 100617327796375) (lf 95663283666990) (lf 100617327796375) (lf 100617327796375)) (node (lf 16040911047) (lf 990899676537126980) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 11140562982) (lf 3424537) (lf 3424537))) (node (node (lf 270363) (lf 810742494416699416) (lf 270363) (lf 270363)) (node (lf 33538661785629) (lf 8053751872) (lf 33538661785629) (lf 33538661785629)) (node (lf 1957999) (lf 909801896485879816) (lf 1957999) (lf 1957999)) (node (lf 3227975) (lf 127556503011396) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740061028098481635332) (lf 3506557) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044936279962468488) (lf 9297996768450533867548) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1728595) (lf 1044940126306500620) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259515496) (lf 882782497342455820) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13892968591) (lf 1135014320159031342) (lf 13892968591) (lf 13892968591)) (node (lf 133602945163411) (lf 1080956277062549544) (lf 133602945163411) (lf 133602945163411)) (node (lf 942181) (lf 1564732) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 1044926379994693668) (lf 2056431) (lf 2056431))) (node (node (lf 31337759285257) (lf 756683908007133200) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772715033) (lf 98964100087860) (lf 31339772715033) (lf 31339772715033)) (node (lf 132506789404841) (lf 945866978798223434) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178789) (lf 1044926379994873894) (lf 3178789) (lf 3178789))) (node (node (lf 1269903) (lf 1080962874132037656) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 16107044950) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8855513644349823500462) (lf 9127297032) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162451) (lf 16375513168) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 134155183489116) (lf 155653)) (node (lf 2214830105) (lf 100063611633688) (lf 2214830105) (lf 2214830105)) (node (lf 614467) (lf 138553095848026) (lf 614467) (lf 614467)) (node (lf 13577380161132323242088) (lf 115457848393736) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11342520455) (lf 3441023) (lf 11342520455) (lf 11342520455)) (node (lf 58827026554891) (lf 1134992876326354972) (lf 58827026554891) (lf 58827026554891)) (node (lf 133605361344659) (lf 81370236092436) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710125199416) (lf 7748515293456293724172) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 44532435656717) (lf 837769597188259894) (lf 44532435656717) (lf 44532435656717)) (node (lf 8929061900174174208146) (lf 6862999537914772619308) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1892581) (lf 13289119814) (lf 1892581) (lf 1892581)) (node (lf 1153058960071049406) (lf 1098971775351734308) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 10330428900450345598984) (lf 94567664025616) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524816023605) (lf 138550545711156) (lf 66524816023605) (lf 66524816023605)) (node (lf 16175145129) (lf 1062960569982378058) (lf 16175145129) (lf 16175145129)) (node (lf 3326245) (lf 101166478721066) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335435) (lf 3318163) (lf 882806687403638840) (lf 1335435)) (node (lf 29140078370853) (lf 16912449560) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736546106338197510) (lf 860264503768612872) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7718199347) (lf 8117450172732132589576) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476770955) (lf 548888) (lf 11476770955) (lf 11476770955)) (node (lf 33538124898341) (lf 1134992876326813724) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544308438262509879364) (lf 1044940126843371540) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9298289549712696230074) (lf 1098959680723779604) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570453523) (lf 13086933056) (lf 5570453523) (lf 5570453523)) (node (lf 64325255864357) (lf 11543248940) (lf 64325255864357) (lf 64325255864357)) (node (lf 7315726437) (lf 860288695843356722) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 990889780730806308) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 9664380944) (lf 1286173) (lf 1286173)) (node (lf 33539064487979) (lf 12482773050) (lf 33539064487979) (lf 33539064487979)) (node (lf 15772246187) (lf 1099008064269221996) (lf 15772246187) (lf 15772246187)) (node (lf 3277107) (lf 127555295051826) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9463472261) (lf 3244397) (lf 945866977925742652) (lf 9463472261)) (node (lf 100617059360903) (lf 774704903452196892) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519692063694914) (lf 909832137216704520) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727597867061) (lf 828739301008506892) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86321394720907) (lf 89620667334684) (lf 86321394720907) (lf 86321394720907)) (node (lf 15839109260) (lf 810740297675210792) (lf 15839109260) (lf 15839109260)) (node (lf 990912328639266970) (lf 12818448420) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 139105067245789) (lf 7748461254658811691028) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 29138736029701) (lf 1597560) (lf 29138736029701) (lf 29138736029701)) (node (lf 31339772796967) (lf 1080958476622889004) (lf 31339772796967) (lf 31339772796967)) (node (lf 1099008067021611204) (lf 1098983324787834936) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490065) (lf 990907372917112868) (lf 3490065) (lf 3490065))) (node (node (lf 121506572230797) (lf 85769960259608) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504349) (lf 9298239979323086733370) (lf 33539064504349) (lf 33539064504349)) (node (lf 139104127639725) (lf 7748299118475156291592) (lf 139104127639725) (lf 139104127639725)) (node (lf 3506497) (lf 655420) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 9003074065242245660740) (lf 13355835527)) (node (lf 57727112224777) (lf 819740898383806492) (lf 57727112224777) (lf 57727112224777)) (node (lf 130855776895174) (lf 9396019212) (lf 130855776895174) (lf 130855776895174)) (node (lf 138554908639412) (lf 108861046964236) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 3154255887) (lf 819749701120606252) (lf 3154255887) (lf 3154255887)) (node (lf 92487031319406406334308386) (lf 113260972589096) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16980353181) (lf 909832139498405930) (lf 16980353181) (lf 16980353181)) (node (lf 1007727) (lf 8560235087493820203028) (lf 1007727) (lf 1007727))) (node (node (lf 1237015) (lf 79169132363792) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 819754093865517108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076870068535266164902) (lf 909835989198389318) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 120957419880486) (lf 3391773) (lf 3391773))) (node (node (lf 516123) (lf 94563637493784) (lf 516123) (lf 516123)) (node (lf 1564735) (lf 13825114190) (lf 1564735) (lf 1564735)) (node (lf 7449960527) (lf 6789149491433807593480) (lf 7449960527) (lf 7449960527)) (node (lf 3195211) (lf 129755660517446) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3408215) (lf 828760191998033970) (lf 155659)) (node (lf 4362346521) (lf 102260219002904) (lf 4362346521) (lf 4362346521)) (node (lf 1663171) (lf 113255469711438) (lf 1663171) (lf 1663171)) (node (lf 141303419347177) (lf 134149546344456) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11342585993) (lf 10939924496) (lf 11342585993) (lf 11342585993)) (node (lf 96218878664843) (lf 119857237147676) (lf 96218878664843) (lf 96218878664843)) (node (lf 1089990970752647314) (lf 9932890132) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615707) (lf 1098955282677628940) (lf 8389615707) (lf 8389615707))) (node (node (lf 79724190736521) (lf 100066497855542) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579237) (lf 810742496564248620) (lf 31339638579237) (lf 31339638579237)) (node (lf 1876131) (lf 655423) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 13153894436) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 810727103401459728) (lf 6107144219) (lf 6107144219)) (node (lf 35737953443865) (lf 1135006070466052148) (lf 35737953443865) (lf 35737953443865)) (node (lf 7315742795) (lf 990907373118521426) (lf 7315742795) (lf 7315742795)) (node (lf 3457321) (lf 120957688315946) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 1044936275599687736) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 138546787287064) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035941177349128326) (lf 105012487553032) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443662515) (lf 8560280116893024223240) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 138549404860440) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723179) (lf 774711499179786280) (lf 59927477723179) (lf 59927477723179)) (node (lf 12618104422856248672278) (lf 1098983322371915796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727732019261) (lf 9932603412) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12013707411) (lf 13825761358) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299797) (lf 94566053576748) (lf 64325524299797) (lf 64325524299797)) (node (lf 7852630117) (lf 909832140035276850) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 1098979471933243428) (lf 3227913) (lf 3227913))) (node (node (lf 33537050976269) (lf 138548129792016) (lf 33537050976269) (lf 33537050976269)) (node (lf 102816351084699) (lf 1135009369000771642) (lf 102816351084699) (lf 102816351084699)) (node (lf 62129722712109) (lf 6789032397843495747592) (lf 62129722712109) (lf 62129722712109)) (node (lf 3506487) (lf 107764488110136) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221601413) (lf 3441009) (lf 1044950569250865212) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 9297933718055750565916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398212802) (lf 990866691188293640) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727329169461) (lf 1044912086343516172) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95117487743109) (lf 89620667629596) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142328850567594819598) (lf 819747499211669544) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1810525) (lf 127556167467044) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 1062930883168141332) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83418980840616371656237074) (lf 1135020368882270286) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93696104730989123407757334) (lf 8043618181331607306286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047274567) (lf 127556167467068) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 1099005860212703268) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 819747494782369816) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860061) (lf 704576) (lf 68723570860061) (lf 68723570860061)) (node (lf 139104127590573) (lf 9002677715489687502856) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195205) (lf 15838576700) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 8560280157574954451026) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 837755296893321244) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071970524325265550) (lf 882810539720867852) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7986667575) (lf 127552744914956) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 94568939421740) (lf 9731956871) (lf 9731956871)) (node (lf 100617462112403) (lf 11275272232) (lf 100617462112403) (lf 100617462112403)) (node (lf 778319) (lf 990896932791222314) (lf 778319) (lf 778319)) (node (lf 909407) (lf 9003001981259928535060) (lf 909407) (lf 909407))) (node (node (lf 5838675991) (lf 85771570872336) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 837768492375031860) (lf 1515577) (lf 1515577)) (node (lf 13282196226605860044900) (lf 945864779774967878) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522845) (lf 801731997163995174) (lf 3522845) (lf 3522845))) (node (node (lf 778255) (lf 810743593928343576) (lf 778255) (lf 778255)) (node (lf 516143) (lf 13825409102) (lf 516143) (lf 516143)) (node (lf 16175194319) (lf 7453232278088559411208) (lf 16175194319) (lf 16175194319)) (node (lf 3490127) (lf 127556905664586) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 7748515314347014651954) (lf 1204357)) (node (lf 1319057) (lf 8053587992) (lf 1319057) (lf 1319057)) (node (lf 1459221259480481796) (lf 119852807929940) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 140753663541484) (lf 7748461248061741924360) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 2885787659) (lf 107213658325016) (lf 2885787659) (lf 2885787659)) (node (lf 129204227498123) (lf 927827290917290012) (lf 129204227498123) (lf 129204227498123)) (node (lf 51132995624981) (lf 81370236289044) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599019) (lf 9932406804) (lf 16980599019) (lf 16980599019))) (node (node (lf 79724123619464) (lf 13087752250) (lf 79724123619464) (lf 79724123619464)) (node (lf 33538661834773) (lf 100067101294636) (lf 33538661834773) (lf 33538661834773)) (node (lf 1892515) (lf 14093639762) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 14093533220) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550643867) (lf 819734302656217104) (lf 12550643867) (lf 12550643867)) (node (lf 101717107974313) (lf 12214337590) (lf 101717107974313) (lf 101717107974313)) (node (lf 16040960235) (lf 1062964968028889170) (lf 16040960235) (lf 16040960235)) (node (lf 3391789) (lf 801734197529428010) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483101701) (lf 3506535) (lf 9003002001051137835064) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 6862945485923151052828) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630345) (lf 12818907144) (lf 1630345) (lf 1630345)) (node (lf 16846315699) (lf 81373255860236) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559941) (lf 774708756574732316) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403915789) (lf 8043555127638289121320) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033349713947) (lf 105015306240036) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366077) (lf 115458653700116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013756563) (lf 704547) (lf 12013756563) (lf 12013756563)) (node (lf 134702322573461) (lf 119858310889516) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852564517) (lf 1044940128856637490) (lf 7852564517) (lf 7852564517)) (node (lf 3440907) (lf 5369200676) (lf 3440907) (lf 3440907))) (node (node (lf 85835946946058649289785356) (lf 783712100156669976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1126004372998078618) (lf 119859250413626) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13429788193594314408036) (lf 8117197971152999383048) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440955) (lf 115461069619256) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617319431) (lf 3539313) (lf 1098999263142838332) (lf 2617319431)) (node (lf 31338833174565) (lf 6715425576528734748700) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058124478159274122) (lf 1062924286098661384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 112434676557187076642734132) (lf 6789149493632830849036) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 702640716170477700) (lf 878304193193394216) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384938639) (lf 837761895305265192) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718556701) (lf 12819152934) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975708) (lf 8560172037099036901396) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 99516339626131) (lf 138551552344150) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 11677630510) (lf 101717107859607) (lf 101717107859607)) (node (lf 16040927463) (lf 945863686705791044) (lf 16040927463) (lf 16040927463)) (node (lf 3326229) (lf 7453250308979743342630) (lf 3326229) (lf 3326229))) (node (node (lf 990879889489084556) (lf 1080956277062172696) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738221912093) (lf 16912449600) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135039063399415980) (lf 828737101985251336) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3342661) (lf 13153992772) (lf 3342661) (lf 3342661)))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 22541666230281) (lf 22541666230281)) (node (lf 101166412513416) (lf 8043618171436002656284) (lf 101166412513416) (lf 101166412513416)) (node (lf 1513271052884099088) (lf 909804096918732812) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 66528440393833) (lf 7231952416195958210572) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706443) (lf 1135001675037114412) (lf 13892706443) (lf 13892706443)) (node (lf 133602810945683) (lf 1080956277062533160) (lf 133602810945683) (lf 133602810945683)) (node (lf 17181671584) (lf 1098983323848310826) (lf 17181671584) (lf 17181671584)) (node (lf 2105583) (lf 828753594659684388) (lf 2105583) (lf 2105583))) (node (node (lf 100065692762246) (lf 756683906530738192) (lf 100065692762246) (lf 100065692762246)) (node (lf 35737953558569) (lf 98961684168756) (lf 35737953558569) (lf 35737953558569)) (node (lf 13282196226605860044840) (lf 1062958376529264710) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3473695) (lf 8560118003799113007142) (lf 3473695) (lf 3473695))) (node (node (lf 1319055) (lf 98960341893144) (lf 1319055) (lf 1319055)) (node (lf 35738222010401) (lf 983124) (lf 35738222010401) (lf 35738222010401)) (node (lf 16040911055) (lf 8117333079141820743688) (lf 16040911055) (lf 16040911055)) (node (lf 3260753) (lf 14764703824) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 891813885987225656) (lf 1204359)) (node (lf 417827) (lf 704536) (lf 417827) (lf 417827)) (node (lf 125357547602052) (lf 1080983764853276758) (lf 125357547602052) (lf 125357547602052)) (node (lf 7986913395) (lf 1044909887320457224) (lf 7986913395) (lf 7986913395))) (node (node (lf 5033517067) (lf 102265520603160) (lf 5033517067) (lf 5033517067)) (node (lf 8633859947400709554314) (lf 1080949679992782876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327672045637) (lf 909808494965243924) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315707) (lf 945837291111481364) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 1335360) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 837764094328520748) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990851) (lf 15839256684) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 16375513124) (lf 3187075) (lf 3187075))) (node (node (lf 12550627467) (lf 1080943082922835984) (lf 12550627467) (lf 12550627467)) (node (lf 101717040857256) (lf 12214517814) (lf 101717040857256) (lf 101717040857256)) (node (lf 16040943819) (lf 1062970465587028060) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 11945869362) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 107757508788284) (lf 4630618117)) (node (lf 96218610196615) (lf 6641602571436743295004) (lf 96218610196615) (lf 96218610196615)) (node (lf 15637979273) (lf 882810539452432392) (lf 15637979273) (lf 15637979273)) (node (lf 66528306159701) (lf 8117234002149041668108) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9887652990688889487364) (lf 89620667170844) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11611226252) (lf 6862999535715749363752) (lf 11611226252) (lf 11611226252)) (node (lf 138003542139083) (lf 108864469516324) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419772) (lf 134150351650836) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1220629) (lf 14631329882) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 1080958476085788716) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15638241477) (lf 882810542673657912) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 990899676335603748) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663780156267462668) (lf 85766202163224) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026797) (lf 1135009369000935482) (lf 35738222026797) (lf 35738222026797)) (node (lf 13429788191944845590572) (lf 81372987424776) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3375425) (lf 134152767569976) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 8560280149878373056580) (lf 10134560903)) (node (lf 57728185999399) (lf 810733700471226396) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 105012755988492) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135041812513980596) (lf 9002776796880513089548) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 774704907479523460) (lf 981877088682983464) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1071961176664227982) (lf 92364614402088) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839492372788973043740) (lf 860288695306485802) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056891) (lf 7748542319452104507412) (lf 1056891) (lf 1056891))) (node (node (lf 98966516703378) (lf 756683904919994384) (lf 98966516703378) (lf 98966516703378)) (node (lf 135801968418983) (lf 1080959575597416494) (lf 135801968418983) (lf 135801968418983)) (node (lf 16040911015) (lf 1044942878508122180) (lf 16040911015) (lf 16040911015)) (node (lf 3473689) (lf 107763280150566) (lf 3473689) (lf 3473689))) (node (node (lf 270359) (lf 819749693805658136) (lf 270359) (lf 270359)) (node (lf 68723570810925) (lf 138546787287104) (lf 68723570810925) (lf 68723570810925)) (node (lf 7584211051) (lf 74772159692808) (lf 7584211051) (lf 7584211051)) (node (lf 3260743) (lf 129755526299716) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740061028098951421958) (lf 3539325) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1044936279962468488) (lf 10469507100) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 50033618231379) (lf 1062954524816015372) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950943288) (lf 76971183144972) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7600842263877932630150) (lf 837768497676632116) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133603213598867) (lf 1134999473396301864) (lf 133603213598867) (lf 133603213598867)) (node (lf 876647) (lf 778300) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 11408850980) (lf 2056383) (lf 2056383))) (node (node (lf 84626873552489231146975240) (lf 756683910288834576) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524279136297) (lf 1135006070465888308) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638257833) (lf 990902975072010314) (lf 15638257833) (lf 15638257833)) (node (lf 3195173) (lf 1098969576328626214) (lf 3195173) (lf 3195173))) (node (node (lf 1564827) (lf 98964099989528) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705601568) (lf 983126) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1974385) (lf 107761266884616) (lf 1974385) (lf 1974385)) (node (lf 3195219) (lf 120960372670546) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 129757942218856) (lf 286725)) (node (lf 2214830097) (lf 1135007169977434136) (lf 2214830097) (lf 2214830097)) (node (lf 680003) (lf 16107110512) (lf 680003) (lf 680003)) (node (lf 13577380161132323242064) (lf 120955406614536) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 92918464454789) (lf 3506559) (lf 92918464454789) (lf 92918464454789)) (node (lf 90068884478223274941366282) (lf 113260167282716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133055538421954) (lf 747678908379611156) (lf 133055538421954) (lf 133055538421954)) (node (lf 2056315) (lf 9002893890470824935436) (lf 2056315) (lf 2056315))) (node (node (lf 10035172900632860393480) (lf 100066497396790) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8929061901273685835922) (lf 810742495222071340) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925349) (lf 13288333382) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 11945787428) (lf 2105473) (lf 2105473))) (node (node (lf 10330428900450345582600) (lf 774698308798349328) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339638497305) (lf 927840484922605620) (lf 31339638497305) (lf 31339638497305)) (node (lf 1080992019110461608) (lf 115461539381328) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162407) (lf 11408998442) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3514795) (lf 7748515317645549535288) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 113255469662232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736550504384708614) (lf 630578720997998600) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577896691) (lf 9002893888271801679880) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 1597464) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 6641602578033813061672) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308438262509879316) (lf 1044916484390510612) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2072701) (lf 91269397528596) (lf 2072701) (lf 2072701))) (node (node (lf 82814444134824463330082835) (lf 119857706909760) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325255864341) (lf 927836086473326636) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852597349) (lf 105015306321970) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 1098976173398310948) (lf 3326211) (lf 3326211))) (node (node (lf 15944730714125) (lf 119856431841296) (lf 15944730714125) (lf 15944730714125)) (node (lf 67624059232307) (lf 102260219052090) (lf 67624059232307) (lf 67624059232307)) (node (lf 9224444023324234301610) (lf 5460866824533992112136) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359031) (lf 129754318340146) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3342701) (lf 115454224498748) (lf 10000343173)) (node (lf 127005875364007) (lf 774704903586414620) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175256455500754599946) (lf 909801897895477256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528306045013) (lf 76969840771084) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 95117487743115) (lf 89620667351068) (lf 95117487743115) (lf 95117487743115)) (node (lf 1433647) (lf 9297969753449839362088) (lf 1433647) (lf 1433647)) (node (lf 1126020867820241050) (lf 115461539381284) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139105067180253) (lf 8117396136133673811988) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 46732801155093) (lf 16912769148) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508519) (lf 9298239971626505338924) (lf 65424767508519) (lf 65424767508519)) (node (lf 1892455) (lf 107764957872188) (lf 1892455) (lf 1892455)) (node (lf 3358995) (lf 1098993765584617508) (lf 3358995) (lf 3358995))) (node (node (lf 88521223348365) (lf 1134992876326060056) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860085) (lf 1135009369001230394) (lf 68723570860085) (lf 68723570860085)) (node (lf 139104396091621) (lf 8117233999950018412552) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522881) (lf 14093533244) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 9002956972751445442630) (lf 11208417415)) (node (lf 57728185999369) (lf 100066027552796) (lf 57728185999369) (lf 57728185999369)) (node (lf 113813011087502) (lf 860285394758287372) (lf 113813011087502) (lf 113813011087502)) (node (lf 2023543) (lf 111060070252556) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 837764099630121004) (lf 5301739535) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 11274977320) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138553297944732) (lf 909820589593149482) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007711) (lf 9002956945263654748180) (lf 1007711) (lf 1007711))) (node (node (lf 1677910035) (lf 9663873040) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651925142) (lf 819754096281436212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1908841) (lf 909835982755938374) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 127554489745446) (lf 3440925) (lf 3440925))) (node (node (lf 778267) (lf 1080958476085461016) (lf 778267) (lf 778267)) (node (lf 532543) (lf 13825130574) (lf 532543) (lf 532543)) (node (lf 7449731119) (lf 747672308961034248) (lf 7449731119) (lf 7449731119)) (node (lf 3244363) (lf 134153707094086) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 9002839868166017318962) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 1135009369000722456) (lf 4362346513) (lf 4362346513)) (node (lf 1728707) (lf 113257751412814) (lf 1728707) (lf 1728707)) (node (lf 1153054011731837160) (lf 828737102253850632) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 756683911430455428) (lf 13087408144) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129204361732267) (lf 131951865233436) (lf 129204361732267) (lf 129204361732267)) (node (lf 1089990970752647314) (lf 860285395295158292) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615675) (lf 9002956940865608237068) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520417976457) (lf 1135007172595253302) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638579221) (lf 8855247897879028072492) (lf 31339638579221) (lf 31339638579221)) (node (lf 1925351) (lf 1564752) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 13288128548) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107389979) (lf 810727103535677456) (lf 6107389979) (lf 6107389979)) (node (lf 66524816023593) (lf 981883680853770292) (lf 66524816023593) (lf 66524816023593)) (node (lf 7315742763) (lf 1044950575089516626) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 127554758180906) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3309923) (lf 1098979471933440056) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 119852807929880) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630405) (lf 74773166325768) (lf 1630405) (lf 1630405)) (node (lf 16577880275) (lf 9003001974662858768392) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 138551552344088) (lf 13624369291) (lf 13624369291)) (node (lf 59926403964941) (lf 94569274638376) (lf 59926403964941) (lf 59926403964941)) (node (lf 12618104422856248573974) (lf 105014769303588) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926889558125) (lf 107762072190996) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161191059) (lf 13826023502) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 1135001672419377196) (lf 64324987297813) (lf 64324987297813)) (node (lf 7315693637) (lf 105015306485810) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 107756703416356) (lf 3293449) (lf 3293449))) (node (node (lf 51129237020685) (lf 79172890951696) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260109995) (lf 113262180548666) (lf 138001260109995) (lf 138001260109995)) (node (lf 68726792478765) (lf 630578718649188360) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522871) (lf 108863999754296) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 1062964968028782652) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 6641611578635998052380) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 981897982089117834) (lf 1044940126038065160) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 112434676557187077582389300) (lf 1062926485121433612) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 95118293082253) (lf 1134996726765027356) (lf 95118293082253) (lf 95118293082253)) (node (lf 96218744414351) (lf 9297978760649094119464) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718605909) (lf 129755190755364) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527069) (lf 1098959680723976212) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 83418980840614172431630340) (lf 138551552344148) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 11677466670) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047274535) (lf 127550328922172) (lf 7047274535) (lf 7047274535)) (node (lf 3227925) (lf 1099008059235991588) (lf 3227925) (lf 3227925))) (node (node (lf 720662262378037388) (lf 837761893560287256) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738221977645) (lf 14630469696) (lf 35738221977645) (lf 35738221977645)) (node (lf 1135039063399416036) (lf 747672307484622856) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227973) (lf 16375513148) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 3219847) (lf 9003002015344788996178) (lf 1122313)) (node (lf 128105521160359) (lf 102265050841116) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843434513) (lf 891817738975625228) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880247) (lf 129751768203276) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745239183) (lf 94568939438124) (lf 11745239183) (lf 11745239183)) (node (lf 133602945179827) (lf 138549740404776) (lf 133602945179827) (lf 133602945179827)) (node (lf 2105565) (lf 1044940128319766570) (lf 2105565) (lf 2105565)) (node (lf 115457138689183988937637950) (lf 8707908119275567382548) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838921751) (lf 6346436645261274316816) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558581) (lf 837768492509249588) (lf 35737953558581) (lf 35737953558581)) (node (lf 108807751488355205487820840) (lf 990900776048754758) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359007) (lf 7453286337776762372134) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614215221262) (lf 11677319192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 704596) (lf 1564859) (lf 1564859)) (node (lf 16175194287) (lf 8560036922513145774088) (lf 16175194287) (lf 16175194287)) (node (lf 3178833) (lf 129755928952906) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 9002893911361545863218) (lf 1335429)) (node (lf 303139) (lf 138546787123224) (lf 303139) (lf 303139)) (node (lf 11953940565910645915652) (lf 131948912230484) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140753663541480) (lf 8560117987306438590472) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5033271307) (lf 94568939094040) (lf 5033271307) (lf 5033271307)) (node (lf 102816082649227) (lf 1080949679992766492) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158341) (lf 882810540257738772) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599003) (lf 801722100888141844) (lf 16980599003) (lf 16980599003))) (node (node (lf 87970662170764) (lf 102265521111098) (lf 87970662170764) (lf 87970662170764)) (node (lf 64325524299827) (lf 819749698234925100) (lf 64325524299827) (lf 64325524299827)) (node (lf 1990891) (lf 14764728412) (lf 1990891) (lf 1990891)) (node (lf 2105597) (lf 14764703780) (lf 2105597) (lf 2105597))) (node (node (lf 14698127515) (lf 819734305072136208) (lf 14698127515) (lf 14698127515)) (node (lf 101717040857256) (lf 100063611715638) (lf 101717040857256) (lf 101717040857256)) (node (lf 16846266603) (lf 1098993765584617535) (lf 16846266603) (lf 16846266603)) (node (lf 3457325) (lf 828755793951522858) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3539303) (lf 8707908139066776682552) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 756690503600504860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15637995657) (lf 9127583752) (lf 15637995657) (lf 15637995657)) (node (lf 16309182643) (lf 7231790286609372577804) (lf 16309182643) (lf 16309182643))) (node (node (lf 24740957921293) (lf 810737553593761820) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723149) (lf 774711502937882664) (lf 59927477723149) (lf 59927477723149)) (node (lf 104576584825608357357961242) (lf 105015708942372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 120956211920916) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161240211) (lf 1335382) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025301) (lf 131952938975276) (lf 134702591025301) (lf 134702591025301)) (node (lf 6778560549) (lf 1062954527366152242) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 127550328635428) (lf 3244301) (lf 3244301))) (node (node (lf 85837127537679366701088780) (lf 810733698323546136) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1126004372998013082) (lf 131953878499386) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 110016824881924623630630956) (lf 8559919828922833928200) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3473723) (lf 120958627840056) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4764803079) (lf 3178869) (lf 8117513256112264724548) (lf 4764803079)) (node (lf 22542605918217) (lf 6862999529118679597084) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 1098983321566609416) (lf 1695823) (lf 1695823)) (node (lf 139104664576181) (lf 93467883945996) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 774698310208405636) (lf 92369916002344) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 855780147877691534) (lf 837761897721184296) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1567320846287716436) (lf 12819185706) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1153060609606910172) (lf 9002893894868871446548) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 99516339626117) (lf 1135039058432458864) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 131953073193006) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577798375) (lf 945863680263340100) (lf 16577798375) (lf 16577798375)) (node (lf 3375385) (lf 97867675353126) (lf 3375385) (lf 3375385))) (node (node (lf 990878240020267148) (lf 92367030124568) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723839311917) (lf 113255469662272) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135037413930598572) (lf 74770817515528) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3162439) (lf 115461874925636) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9739988966106397196292) (lf 3441021) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127555698237606) (lf 8855274910680699322396) (lf 127555698237606) (lf 127555698237606)) (node (lf 1513271052884099088) (lf 945860934504169484) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 70926621122665) (lf 828739302619283468) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11745222791) (lf 11678277678) (lf 11745222791) (lf 11745222791)) (node (lf 102816619585683) (lf 92367030485032) (lf 102816619585683) (lf 102816619585683)) (node (lf 843877) (lf 12819251250) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 91263491948580) (lf 2105535) (lf 2105535))) (node (node (lf 13745439023113) (lf 92368640737296) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558553) (lf 98961818386484) (lf 35737953558553) (lf 35737953558553)) (node (lf 13282196226605860028456) (lf 1062958370959122502) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3490079) (lf 882796790993616934) (lf 3490079) (lf 3490079))) (node (node (lf 1564833) (lf 12080021528) (lf 1564833) (lf 1564833)) (node (lf 11806208975238779568160) (lf 16912449620) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911023) (lf 97865662087176) (lf 16040911023) (lf 16040911023)) (node (lf 3293521) (lf 15570108496) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 945857082320977976) (lf 1335431)) (node (lf 1368227) (lf 14630469656) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 119854821228630) (lf 1630279) (lf 1630279)) (node (lf 8255348851) (lf 1062924286098374664) (lf 8255348851) (lf 8255348851))) (node (node (lf 80396297311661228071944203) (lf 13086752792) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8633913990596238000266) (lf 8855419025868775440412) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995510293) (lf 105013293219860) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250203) (lf 990873288056274964) (lf 16846250203) (lf 16846250203))) (node (node (lf 1812111379) (lf 548928) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286629) (lf 837764094462738476) (lf 33538930286629) (lf 33538930286629)) (node (lf 1990819) (lf 15838576735) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 828760191729549348) (lf 3219847) (lf 3219847))) (node (node (lf 14698111115) (lf 79172890787856) (lf 14698111115) (lf 14698111115)) (node (lf 12416630952) (lf 131953610063926) (lf 12416630952) (lf 12416630952)) (node (lf 16040943787) (lf 1098999268176199772) (lf 16040943787) (lf 16040943787)) (node (lf 3522863) (lf 107764085456946) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 1044942872669356092) (lf 2483200005)) (node (lf 127005338443943) (lf 6862963500321660567580) (lf 127005338443943) (lf 127005338443943)) (node (lf 1908873) (lf 882780300131205128) (lf 1908873) (lf 1908873)) (node (lf 68727329415221) (lf 8707529812508821061644) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9887652997286160605194) (lf 10940022812) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 15839109290) (lf 810740296198815784) (lf 15839109290) (lf 15839109290)) (node (lf 121510733373595) (lf 108858027065380) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 6789203541226405904404) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46730922074131) (lf 16107462768) (lf 46730922074131) (lf 46730922074131)) (node (lf 134152566751380) (lf 94566053740588) (lf 134152566751380) (lf 134152566751380)) (node (lf 16443613413) (lf 1044940129259290680) (lf 16443613413) (lf 16443613413)) (node (lf 3408145) (lf 1044942872669356068) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736230924) (lf 10469212184) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026781) (lf 981886979388653626) (lf 35738222026781) (lf 35738222026781)) (node (lf 13429788193594314358828) (lf 6567707497755597504520) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3408193) (lf 13153894460) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 9003002007648207601732) (lf 11208302727)) (node (lf 57727112241161) (lf 810733700605444124) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 76972189581324) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554908754100) (lf 101164465455116) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1171471) (lf 107213658980392) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 1080956277062369320) (lf 1466419) (lf 1466419)) (node (lf 16980353243) (lf 105014769451050) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 945837291111841812) (lf 1056887) (lf 1056887))) (node (node (lf 98966046916740) (lf 774698303697911824) (lf 98966046916740) (lf 98966046916740)) (node (lf 135801968418967) (lf 95665565368366) (lf 135801968418967) (lf 135801968418967)) (node (lf 16577781959) (lf 1044942872669577284) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 108862791794726) (lf 3490073) (lf 3490073))) (node (node (lf 778273) (lf 837764092583575576) (lf 778273) (lf 778273)) (node (lf 68723570810909) (lf 119852807929920) (lf 68723570810909) (lf 68723570810909)) (node (lf 7584211047) (lf 1044909887320260616) (lf 7584211047) (lf 7584211047)) (node (lf 3293511) (lf 134153572876356) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740061028098951421956) (lf 3359103) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 127555698237576) (lf 85767544635420) (lf 127555698237576) (lf 127555698237576)) (node (lf 102158438020456222141603906) (lf 1062926485121916940) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259515448) (lf 945832893065166860) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1187857) (lf 98966985769012) (lf 1187857) (lf 1187857)) (node (lf 6863008549520194945170) (lf 9298140890235679752232) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 942183) (lf 13153894463) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 93462515236900) (lf 2023663) (lf 2023663))) (node (node (lf 10330320810210796666888) (lf 9297915697060171284496) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524279136281) (lf 12080283700) (lf 66524279136281) (lf 66524279136281)) (node (lf 16175145189) (lf 1044946177043005514) (lf 16175145189) (lf 16175145189)) (node (lf 3227941) (lf 7305793449980110340134) (lf 3227941) (lf 3227941))) (node (node (lf 1237135) (lf 1135006070465789976) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705568800) (lf 16912449622) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 62129856946281) (lf 108860778528776) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277139) (lf 129756465823826) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p31864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x171c29042d58e0a0b54101516f80d6158c216516d84461a643498306a2d703dc079802c882f100420b51698a26008412651679d6e3f240d68e6a9e4f0674793448b881e122a8b2c3f301de42d28b1c209077e45860c581b8a0af126c82b4e1b8946126c82c4dc9833e371e07582029b6f062c2758db508fa205c40c888110ea1d8c40681b903ba12b23b6c7c90ed936d60c7869108fa12da500c6990765227e2f585e90a412196433886486fb0df444f89d106f2273244fc39106fe2b2a1bec39306fa0e3c5004895913e22541c888d8913f0e4c1c7889e9b5f38746db81ad1b91369e6d78db5036206cc6d34db59b8e06b46da4dc18ab2161a6d7cdc11b5e06bc70d515180be011c047505f82361f2a5cbceed20be12648374a05880201040a78e29082d122e31b848a93af28144eb4a15942a2a0c53c83bd14952b860c980c9039d2b3638a85cb0da524a67ef8ebd09324002245c1390915237e38a81d922aa1482455c8df12520e344554a15a2a22cb41df8b20876b0fbc1da4a05940a0e341bb8acc940b2b841bd8b9693af28144eb83751429457e097848ca2bb011c0ad915b803a023a8acc307005a0a5c0ce83b6a2af017c12751558ac21574382515385160eca173c21d05cd45461e483d51755453e15b8e42a29b103c097848aa2971a641da514997a62a441df8bb883b31c540ec5147881e122a8a2c54d00ae15cc03d9143907a1cbe412872ea2833f9c7f884591ff544fe10f8559049544f607282cc876f0fbc1db513b87de1a641db51398b4a02c414f51378e12191435f51358422033c08b42dd87e60b72899c5290ae544c616c90998bee17cc2904b7b843602541444b678a52105a5b1cdf90206397a4fed09913fa2dec5b1839116cd2dee1bb837f16f527f684c89fd13e60de44fa512f8436027414444198a5e10623e9c8250fa538be85e814e8ea720943a94e298faa1d563dd87549c4b38a471784971c4944b628785110d49427e2b1909ea25705240dc51298a721564882512781e211a2892c5e307da0394165512381de045a890c70d07f51b6e06780c90db6018c016511f880214bc20a50e98a5a00d4874511d812a436288dc52d0d6a16f288cc78f0ef51e8610a9102850f0274143411b90da1e8208ac11b03ea045288bc0f10225419688b85350a62419288bcf410a5a3d0a88acf0d04ae3d72247c139091d0d2e1f5834aa2271cac3e65111806e1052887c40b00ca03ec2164f95843608747ca510d869e427a885c02d214e0bec1b3479991021e62884c1f70402044a883ce9504ae3a9a3b2c8750ec9441634a86930a41440e077811881bb3c4c7b182571c05036606c801301b9093610f824ca203029c228509f843e427a87fc53b0b0d43f60f18108a0f703ec83d50fb814e114a87cc04b212600b287bc691031e0ea287ac3ef0d4207662f4870483af075c0f881d8a1e714ac11650f19e4243be03c90ed8efa1cae437872aa1d717bc30a50e9842e439e19582b3045d43960d284b121c71a9c27350e18d321c1286fc8450efd437640588810ead436e1328f20a1b300c408180bca1af1c743e550d58d66128432950d3842e00ec15a822ea1a3085c19582a5045d433e06981c1038e080a866c4150b7a432e3e7884590be2112390c72110b2194a3f1c7e310da1f2a115c03d04360a9c29b822aa19314cc02084a30831431e28e850908394316306860b0e09430e24d812302a1430629a832f045d42fe0a890bd8f021d464248750a17705b433481850d0642e63af882710d142de2f68614a16b17bc16e50b387d605ac335834d0d0642c63d3888110c1058e34b84c682bb058c00a815c8c33029406945bf881a42c22ddc55904de0d54033824e89f316fc27c85ba8c27184c37a8618a16316940588450a15f1a841d950ad8a4217ec3148704a15713f42b85093825604a41014787a1561e1a83dc5f908d10b6e1f982da8db707040e380c9040604a483d46d98db21bc436d507b843e035401681c1038e41ea3f4c223066a424a3c4c7890fbf20943ef47d790da1f8a38ec71d0fad001e0038005062e1fa2855c86d10711e8e20487a28f1f21b43c750a98fb21f923ffc7210ffd20ee2a684248e3f1c7c41d47e9874a188c17447a58e421e923ecc71f0fb11e8e2a1841c85af0fcc16b47258e4a1fa23c8c86d0f0d1d0e3d1885f0f21176642887428bab176428385d4a14f05cc0b8802ca14b1a5c851c197098d428630a85390c2d427e035824ea13b1ec4440887087fb0f9c1fe509b866204b418140818102021c0164665816e041a32fc6650a12197a84cd09921360e2c1b98a00a13742645cb8371142942661c2836f0706281284bc21f059e0a6284ac3c3174d424e096862d060542460f981f903a9423e0fa81fb03a9423624e84912065403e1a7839a9e43085c1154321864240347908f39061a404a793c6f70de20a441db4321a01e0c84185831f1e4d420e8418321063e3c72845c93d211311f449c50878dee1bc40ca83b49e430c441928f20a10b3c2c18d8f9ca01b4034807d00f062e0cac78f500f9e5a0c4c80750839e120cac7de500d9e52403418d9022a1033f343018fcaa0ff1bdc83ec06320f7019c1015079809a107283bc04b02c138ce83b9079006200d47195079a0ee36ec01d8da6a0ef00cc01c803f1b5141d615682b31df9) (ReplayFast.packedGroup 6 0x6440c9802ca42f066410151ef879a47ba90ac62b22991dbe2ec876e9097212c3035213832a44ea908c6f30df21b5a907c04b02bd48361eb8fcca4171a741da86318c621c12904c5e70595481e2b992058e3e1df2392c4490e4a1dca901c03d018148062d182a0a3ff1a841db51fd8d2e137c36b51fb8e361dec11751f9851647040fd913aa3ef062c1df81baa3eb0f6438683fca3e7039408451f1831647be34783aaa3db1c6427a51eb8b360a6a8f4c70d23cf0ff436091e5906e1efa8f1c2830755469e38b91a6a3c301bc1188278a3bf0b5c16e85f3053d47763c287d4810f021c0668114a3b70fec8ecd18b0309475e8538368a3ab1a8c26551d38bde47462c28616a39f050c0c051cd8b9214828e5c0cd018e00b28e4c66d02de12ba8e3c04b01a947161fe91950211470e0768118a3830a2c16d51bf811a1e8243ec6c10edb1db443e51bd811a04528ddc5850c2546e60c78691075546de0c784b8a36b03bc89a51b380be09328d8c0f108d6185c8d7c437023143f687e81baa35b156412651aba32a0ff28d4c16d0309469e10984e509e946960cb84c8a34707ec08951a1886a04628cfc531056a434c8ced0df0b79466e0a181b8a33308248cbc71307f946563a287c4a32703bc16d479787fa0ae43cb87c2a32303bc8c44609909218228c7c0a701b521563e388548ed31d943ac41e98ece1da43ad85d9020e07a40bf518d871a0fda8c5c75f0f8946262f782daa30f17e416d51798bce0b32160c0b30b520b028bbc7ff0fa1456634684b6a2a7097c78c514f8fa61dca89ec16d030144c62168440a253016c02e8202a2431c8c3b9511d8a72161a888c1ef1061442e2f6846aa1e7006c04750d58a6645da868c5391b81433e2f6860ea19b039c08550c18bda185a859cf0d0a663c726dbc4971d5d36d607982d696cf17bc16c48df843e237a4ebc22322b11b6e02586da85ab0fcc16a48ab89a236da44ac04b219d22261f8910a910f1004866488587e644c2441c52d21a922061bf90b28ccb081c332487f87de45e243ac4e91b691a5601b8b6683b31a540ec4873912a22aa437c2b3229d21b61f6913c90cf0fcc8a9485f86fa275a42cc21f225121461f391208833100420c484f88024442143c593050d20ee157911c904f100c41d4825807e430240ec53521a11f2610b90f2844f085c11343ff87ce0ffa165c3ed05950a2610d82888843100c21044278806109a1a6c3eb069908de10c8236846b086411a4239843208e2166c3ed05991126202844886930fac1a4422d842e08b2114c217045108be10b822e85d3087417442e5843a0b921fdc3e707f50fe61f383f887ef0f9c1fb441588021052209c4010825120620384808847100c21144258806109223fc40708fd12e627484b888bb13b422e474b8f921d2a3e3c7c90f8d1ebe3e487ae8f3f1f243cf47618f921d820f7c82703dd049e4138126900f209c403476b904e1daa3f6c8270fd91eee413881c8e8b209c3a2475f904e1d7a007c7bb001d1e163dd87848e771eec39d47318f761cc2391c8250e451fde41287f68e73209439c484990a2213a3f5c8510fd51e6e428879a8f2f21443cb478d90a21e32415c86710551cd64338734901f219c407483790ea21ca40cc8751031201643a88048f6721d43d9479590ea1e52416c88110591d1e44087468e672204399472791021c9a40bc881102d202e440880a8f6322043d847a791021e9a41ac84910b1208e42488228f7321243dc482190be20823f9c85f0fe51f9e42f87e68e6f217c39b47f190de1fc23bbc86d0eed1c6e436871a8ff721b43fd46ef91121bba419c8830ddd20c644386ee905f2214377482d90fe1bba2a9c8370aa520ae4198552905320d42a94503905a140a3bcc82b0a051dde41485028eeb20c42814773905e140a0f7c77703dd1dbe3ba81ee8e971de40f747498ee607ba3a3c76f03dd049e3a581268e6b1d2409347338e8e049a04fc735013d1c9e399809e801f1c9c00747238e46003a38dc71b001d439e10b852d21cd4616027841c87530fa41d443ab87d20eaa25bc4e9096d12b627584ac895713ac25544af89d612ba22fc4ed08bd111e2028446888b10142224483880e120a8b9c40922e528061f78a00a2af087c8ab5079881241e28a5c3ef2295457e207915ea21b158c886512f8b2644ba247c637091d43ee20690faa193100486450d38a62434a87bc3e921ed44062069100a18f013486350b587e642d2857c3ef215d429627190a485b30fcc16c429984420a6214ec22105390a6e110829a883b102420e4455881a1152227c40d089d1136206844ca137088c84d436587e20d921b4c3f106d10dae1f8836a890f103c24343b987de0ee21d9c3ef07650ec61f783b0849f087c127424b843e092a128c21f04a10a7e110829ea12f02a484b42ff84460bfa181c2230605122620784888493087c124436387e20d8a1b3c3f106cd0c1e11183068603088c180430584460c12150c221054110b6205842c88a310342284453881a114a246c40f091945be205916ea273088489c45bb843e16ea8c1c04f0f45460678e84a31e1945fe2f78616a2fb0464031824c8eb7219c3ad47718ee207ba8bdc1511c52105a3c5c8670f15204e41388128f53219c3d4517985160ec28bbc65122eb105c3e9885aa2e7150420e51718b82)) (q (ReplayFast.packedGroup 6 0x35c61178d698f0635963e9841485c70fbc1f882e305c22e4a697c3ef07e60a8c154829b19ad341698f8d0499df01bc98f844099cb1e0c3e9884e99c70c4c6a34cc5806a0fc43ea87850f920c24186839b19f131661f783f3189f169405882a08e47335498f83ef07e20fcc39185050a46141c284853d0a861504125825104a6014c00d801d00be0a841838c4f18b235e46d18d3919a6369467a84030a9a087401a858f05523c843bd87770c4a451c6cc4c5987de0fc418383f3054233146958cb51a6a336c69b84030a9a085c01a858f05523c843bd87770c423162662c3ef07e60a84381820119c633146668da119de00d418d858f08d6362411684510ef635fc3eb8459013a1122662c4030c4608741f783f305421534662871d0eee33a44138cf108ae16342288ce4998b1dec41c85711a5a333c3018cc49a5b00d418d87c899d315342018ce899c70fbc1f982a11ae235a465e8d7519c6180c01a831b0b1e0aa43e48d0f8efe21142dc4ce98e3a1ddc41385930b1e115c2288d82989f315c6298c41189e30b46188c390b1e100c2a682170552188c18d87770ef608a2391c723087630d2660c5930891327e008841c9937288c612ccc11741268600a841c8e47335498f870304020fc41f9846b0e461074008801304a2143c228472399aa4c7c100870308d610e464d806f0dfa0fbc0fe83f107e610740088013002a00bc027804d0492094488482530a1e14442a382a1060e451c61284cb0e46025c2028d0f00ae268464f8f951b12361c6628ce91a5e048c007852b0b2618943ba4d0f9ad235ac08189a308fa269a257c813095d326e0378cd5263e0fbc381820107e20fcc20e801100260054017804f009a10e4124825108d64424129850f0a221144150830719363092660c37706fe2f4a4d0c10308b2268264dc9a50206343a63dc511060d31ce3ff87dc98df14ac90387c898bb13b407481ee92c7258c1bc896498b3451c6984723993635946728c45198234b4201821b054e025402b831902421c8c1134c2598f631646378c6718e6309462e8c610806087418c812100ae02743e487238e461e0a98fc3f107e64c762b1806b04a14c6e287801b04a14c662cc90faa62f006c06a53158ef61e0c3bf87d70e72211422480bd08de16e2989d22903714c4604b87830e720302987d227045d4c362a68420a61712ec87d53098a8641e23d6c7ad0ebe0602983c781106a193a982c62b0cb54c0e3848880a6030fbc1f892ff827218dc18352fd8b32173a97dc53d20f14be642285b6a5ef4bac05e474380060014144874305d14bd61f783f325b52c5e5968377162d4bce1f783f323d54bc63168300a5df0efc5b848878a5e221a976c6a70cc54bae39b877ea5d30fc41cd52e78c564b9629d8660a0ef073483b52e38d9e197a970c62b0d9e198a96fc54125a14b7652c8a570782298a96dc0a505314b662a68057084d4b5e01f814f217a08b2899c54d22654b56097815ea5a7150c968c04908394b3e3118650a59b0fc41f992cb80be0922964c3e90d1e20b2963c7a70f794b1638991c5841e471231ac221043e0b62318c6350c614b0e34786c0a4a700b48b59252844f00fc11352c18e324afe10a84f4a57b0b6c16e828f047e148295dc59b0b9d4ae637986ff0c214ade334816d095d4ad601a82610a6a0c94959c07b21da08b2958c1a10d46131a957c0eb01da00b2956c665232b46541ff52ab8ce20daa954c66d02de0d328f8c3e1050647c2953c16d0cd212b2952c7b310654a8e16f863b067d4a861308f18a53f14dc20b487d879a21f294ecdf91f720994784529ba14e00b41768366a5330bc41da50f9814a088487c5297814a036a94ac37f02d619ac1a652939cda0ad478c52919cbe0ad4784528f8cd219fa946c1370266080a5cec16b02da2e72945c0110036036a944c20d07a61c341c183faa50f129c4018809102e1d8425b81e102fd4a161f7819504054a0e27084f4a45f03e42f6922ea50306541db527f8de21a7435090a10a4149f62fc80fb08d549ee1538cb0a4f33c2c73082a71f0d46e61de8283237149de0529274a49b493420a52758b360a728dbc691236d49ce3168660a4e3083c89287130f321ef41ff512b831a1344895484b905a212a87ec2070e8a1dac87e526f82de19b40f787ad069549b607b824505b91dbe3b78108a4d714fc32e526980aa08da92ec5f924b9499e16b81ff06d5499634686c0a4c704b417f46ef8f5e1bba930d16b05b9497e207840d0989497607d82dca4b70c6c1d452518de61bd492852598eda06ea43ec18b0d1e21f40dd46198096186292bc76d0d7d495602580d2a4a70a3416d524f84760b6416b86ff249d494611d82dd249f07fc1b4518781f6461a926c57324971c7c3e65247857643aa847c1d7211e07549238112a493084c8f65247808e020c0c95245887e185a8ecd1d907fd490e0269172a4831a8414983b6a4170fbc905523f808e44a4016523da252023a91dc1fb023148e63ad92378f820ffa91ac5cb0c291da62158466836f08140a181870ed206da919c19709c20752918c12d02bd486e148921aa45f10ac235522d828606da915c3fd037648a63b587c4a44f477420b52259ff20acc78952238e324742910c7150b9643aa90fc6fb23814876122921b85ee00b28f7c18b23dd486603781848327) (ReplayFast.packedGroup 6 0x2d8629b804319124bd49788d99054632a42c485070a2e08bc3bf8845223616f49768cac868b0c4c1d283ef07e22d8410d834525d233e2669c7c710d532ee388867f10d61f1c1ff4cb98e220ffa657c3d91645325e2d482be990745d43294c818a0e31de28b865a987b0fbc1f8885d94ce2e541df8b92844f13fc173409999624c0416f821b0132148c65d85370a6a14c46368d5519de358c6b0830906660cd431692f11a7a351c64b8ce104aa00fc42e82a5044e1e0c3a98c3d092a32bc6ac4c3d829e05ec21f8c3c98d3006c06b4c23802a008c06a472380aa095c95940998e46322c04c8d012602308c24c8d129847086c02182550646320a42ec11d1b11026668087231aca02621f2c27306030fc41cf40999916318c180832f01310c061f783f11a4233e4316833306010266021930107ca08bc6898c2301310f9615192f519ae0a9467d40998c42126c0918407043608641f2877b0f061e043fd8753106a120424190c3029e1944329866902da1a34269818d040a1c2434190bb10d201543dd81ef0e36026425c47239aca34041f883ef24c60cc4184821b00861c8c42e8785045a095467c472380860fc41f7926306620c243f4930104361c8c63b8c8118d2125c6cf472387e20fbc93183310612334c28b861b025a1fa498082df009635fc6c58d990e46194c6a68cdf0d6e32e46764d4da44e10fc6a652278086489c40e47238086086c3918d9f84aa320a6ccc3ef07e633726c5c04b1b1636642488cb91b3d362e0258497093a32e46c54d7f87e20fbc931833106121fa49808d7f1a42125c6894d7f8086320c10d825504ae30ea6b2c21b07de0fc412c8d01008635fc93183091ac935fe6458d012636010c10d82590f924c046bf8d12a6370fbc1f88309065e0c043168d20a5e30fbc1f9859b19b94b3615a8f20a40f1dec3c1877d0e3a1cbc38f914f8a9a015c2b8807908de10926c7c0571b1d42a62a68f958c0615c26d1c079228615c26d0c74b102a4a9a6c7c45908491d0e1d287429a8b15342b84d27a152112266ac62b228d1c8e1f88d450fd2349217fc3ef07e635a210dccd507e20fcc391821b227e09c46ae8d0105fe010c01b8c2c85ff32c46c78309063e0c3417f8d269b1f14dc1f883f3227e094c138822d0f061f4c4278c349b13048c1f783f126020c1c3168d989b0f0c941164d838086489c7904d79806e105c88980789aeb14cc1928d6b8086320a6b4c2c5057a166c1504d5d87e20fcc89f826f19f135061f8885e9a770dfc1c88b129a6b1f5420a4d2f93fa33e2695c50f0bad34a61f783f107e60a6c98d82989a0b1cbc618421b8e46086c65dcd050a5614a465d4d059aba14dc666421b84363462674c7a90e91339628785ce8fd71fac40842e38682334c19d421b99aa32c410d83f104a6098c13292cd073e30ea10dc21b05c5338e29f865b0a2e173a171c7231a01086e66a87231962086c1718c5699a70fbc1f88ccf825a0c1a663c16d251e331685c8180997b16648804cb9839a056a65ac53f195f1b3c32d4ca58976121a629c043194a08b2618c05700f515be01f817b04c24aca185c5170cb90b8e18482ff05c632ec6718d2885c70b8c18482ff196a0c2c9748cb686170c2c65c42e3861215bc1718313061a30c261cc011003a057a618d2e91a750b8e17f8d391a6a0b8c1298265259a30e2171cc3100860b8c7904c3185464bcc66d82a51a4d0b8e29f87830fa6105c330865f0c561b3c69884911a65086e171821b196215be18482ff063633da10dc21b1a01151e902856e84370b8c10d8d051a32151c66780431862314c966826d04a635041168679194b1df438f91329863010c1328cc50829151e68c8cb10c460fbc1f883f318ae094c132824904964b342a3801b0a1e163c1508c3084370b8c10d8ccd1a6a010c9808c7b1b1e094c652421ba63e086c65e8d2b1aea010c9808c7b1ad6094c24b822d0f061f4c20c421b99ee4c0463d82530436333c6c98043194b125c641d2270459086e63d82532602153420083ef07e20fcc62b8cc70c42125c65282510a1e14441838023025a0a846418caf0082086c2c7914f082d329620083ef07e20fcc029801b003a017c1838c2d0a2e1a5415087cb195e086c6744c7b87de0fc41f982490496007463d4c57808635a411642e387de0fc41f982e3194a34bc1848cf71af2007402f83070a2218b41258d6318ae334c129803719ca08b26bccd2f1af234026bfc499244d35e61f883f30492094c1848cb1008635966b487c89a5f33dc17fc3ef07e20fcc18082ff0a2200741284cef87de0fc46b192f11a5132961f783f11aba33346d18da11a6a010c980862d06020cd46c78309194a353424c82b3261d0b8e1718d1899bb02941504775857e035a221c09501790b8e6778cb11a0234741718d0900861dd41298443188b1c74620c7cb08291dd662c80430eea30c415487728eeb010c1f883f300be09442878d2f0ee735a4790454785c6010c2008547043a0fbc3bc87750fb21e1422182530f923c8418682a3055235fc89c8cdd04da30c2221d31f07e20fcc124824b259a014c00d850f188231142288457104d0b8e02184010a8e0874221858d1afe35e41718d650ee5151e98f83f107e6151c2a6825100be31026bfc6fd07de1c0c1f883f3054634bc28785a704a2006c14c4d798086))) (q (q (ReplayFast.packedGroup 6 0x32a242bc03110ad314e2948c528adf0c8c2b75349a526401a996c55526594bb629b92eca34714ac8d152cd80764b32913c03f244d1d3e1f7874e8357085c0d550a98a4a42a22dec52f0b7916be29285aea3e7083c8f9518d84164632994c17326514d1e1ea91989be700d46f94d5584be3552699c0431a654a0e1099282a3eb08248fa5233842648ca412c217104949de15d9276a21703c4885534583e207ec08b5343a6864d1448c83bf119d4d161e083d911754d0e488892b079a22f29a0c529109d4cfe026918ea67b14dc24f92eca67712ec2294071880a025c038871a82c3424c0b0508f8422423a99cc04702bd4cde2aa85570e094cd631683330cc10d2e335834aa66713849245331814a028416d532f8dfe1bec31c889ea65b165429c8520a6570194101532984820da2950c26725414c9e10880ed040508d62a78234a64b0cc40e94d3f8436096412a8d3ea647086c12b8c34a64303c4101531f841a060298dc21f0816158c882495b8412083c106895aa62b4c5498d8b750282284a98dc149028627d298ac9bd14b2051c53f530f87760efc52f53018be2148222fc0e708de178422f52f18c5a196a976c043261d4b86052829ea567085408b51f7841247da5f5c45917d526864d08488a4c7048418c8a04a49718b432e50bf807e42fc1164e299c520542915c80b10c1489e191822c850f085c4129119050d1f7e3ef8782a4130d3c1cc509b869e426a8f3c7cb082d468e132822ca1cb1f3c42285b49a5b099469650e38a2e14242eb50e1814a0a7286dc7310fc1140e2488502a1870e0c85dc18123160fea718d24b082909261a782489c5f0ac41958ddc82b304b40ac42e9824a0ba2716c4591ba1210622c88410fae15a26fac04722b6057a6f9c52b21b537862cd829e8d2b101c24b869498831f5c6204d358e7634d26eec52b18bb00ec11744b3896631726edc62d025a0cd41824d378a6e34da6e8c0590aa210926d8c3932175268628489a09b4b1c843e84d2b8a0a34aa6cfc533140936662a0918488ab02c42d284549b2721943414d8f809e057a6c5c36706d20bbc12185209b1303a49044d7f8e261784107846f1ae318241ff47c38e260fe2304c6090f8535968f286be9a8f04bc244448f881e123a625c32f045911362cc844c98571a8c0d083b691070f641e68a0890b71c3434691e69003087c13b474f8e2a43823a6d24b0ae11cde9469146896b07c48d1448180b208d220dc5591ab106ae15a8824820b025c2c69314817702ec024804f1b79040619582b1045d02ee024804f005e004c09181ab1aca188424d841b185e30ac4008ddb012e220c6eb832d10b61d343a787fb0e6e120424184b51bba2dfc06080bb06820cfc15182ab020204141b682df1ba249bc2cd829f05d62e6a441c049083606b46eb480189361884091859908a612c424188010eaa375c42dc32d035a430a357c6970985140e2598bf08837126c3108123083601240178217065e14d428186af21861d343a887530ff61e0442d8483104a194c15182a70d4e175c2cd85991bea12cc6f946af8a060134024804f1b4d140e10b8049005e140a354c59b0ba5140e2818825056237ea281c535065e126c31081230a0519462cc8450835710e4024802f1aca126c0d580491bc2377c32886031bb919463098bf28357126c3108123065e14d40d58e3121a61dec3c187810ff61d4c41a84832186220c32984b1034a438c71641ab8356382a281c77b0f061e043fd8753106a120c86190e50ca512e614e850f0499116e2d28452835714d4197849b0c42048c20390d31a8e140c3bd87830f02120424187d70ea620d4275816d0962430c44186530ca206940d581a70d4e1abc35486790cea061427387571896205c41687470972116c2b44d65809238326b1c52521524814790407180e202e242bc103018516be2c686030b7115a604b858d0891140e197821710021ffc3fd878510ae1f2441286530ca215a42d785029ac3153402b842496f715346c742af8b1e0abc5bd4d59869e093a6aac54f24d115ce2a685729a9b0d3c1814d479c5e434a69ec6f90de634e632c86d29a6f010c1174d33807600d46d84d31852206741d84d25824a0c4c1748c7d045d13ee01f83a502420a243c9878f0f4a1dec17484fb045d348619a92729a27012c0b08cf58046036a678d177082d33be19b92e899db12ec8af4ceb87f6334c33f4ce1905a337e430868299b7008c06b4ca98a6a188c11682e718fb046c3bd4c6d80460a82633c209245531860dd868310ca1d9a62ec1250c4a120a1a2c34519f5198e62e8830868b32c404c834518da319c02185370626198c6b845bd8b1a16f2331c2a3054a0acc63092f318f90d1665880991a02198c1a24c8f8b32175a331c0430a6e0c243318c898f061f4c5b0c53700861052331c22f05460a9497a8cd6868b0fbc1a28663191e0c4c5b683a516c1198e29b804307de0ca45b68b75077a4c3a1a2c3f1068a198c1cd8d248cc7323c2518d390932127c69983290a6e010c10d8255045a1dfc4228663054a197c35386cf1a6e163c2de46639a7234c43158cdb19524bd46cc8d370546162428386630d4e16f21a2c313068a2d8424c84a3093e32a429b804319120acc6b84cad87822c1a654d2f119ea33ac676853f25c132266d28d9319e218ac6cc85070cc1) (ReplayFast.packedGroup 6 0x5049bb4cdf88fa337a534c017004a0352215c42b00d929565348a54a62f004498b42e98c460ba2a47c155039d16062c085c90c2526e64de837913714db60ca936d0769523629f85cea917195c177833aa9131c0c9cbc131272d1b5e37d86f50dad371e38194652902371aa43c21501e2045aa42c71307f5520e1b3826d06d552060569464a8ff145428d85faa8fb1c441fd45138816144aa3dc3c114dd51e6097815aa8ef48eca0a81150e0608549b98119264241e40769475888251ce2ad842c8a271034289947181e2119a66fc66919be4a9a9bdc71126f551be37d83b528c943c601a90f0a7171c449c55329a6524a6aa32c59f05412f86076817300d92f0e28294649753007c00d80110482429c0364a8197c22a041e68ba887530ea45e1546d8cae2b32a35d329111151a61dd83d107a629eaa0ac1f3282942ee0b690baa8cf15542ae8278a8cb141c2fd4bc1831a062c5e045198a5e4daa289c5130a31518e38186fb0dea515a2cec59d08a15186381945f81460284101545d8022004c07e53e581464f92a2dc59f053951660568202a8af455412854558aaa157413e54538cd25002a28c1c101b522ae33488aaa1ef0b7c87b523b83e248eaa27c2eb229651360fc8366a8974a2c128544985de094413b54478096511606d94438046056aa1ac37f2869510627292c0a82707cca09543f8722508aa15d42b0ead50f623e9402a87703c40468118a7bf167c14d4b9f8722050c9ef8b9ea873204c3e2543782da19a41c593ea998b331434154358e1250d2534c141028e29a2a1ac2050286190ca1054339466050c56151cf840a473a9b4c2f326d14e2632b8638a4cf05ac3359388a257088410f822324cd42c61e8912a818742c406154318d9e175aa17c21f04e950b610483d910a2334c9fc542b831a1d1aa14c43f02291b5e27286d6a84f144428b85fa837308140dc83faa84b07cc27a53df841a1c4437d86f527be5082a11c143041a0f6426a885103731f043e2875b0ed606e2a10c16b0cd64f0aa0fc383170550760b88488960b1bec37a86d4947f28fc51e83bf160928fe1e883bb147d506e32e8320a8330d9c1b2817304994d3e1d9934f0769505e0ce829ca82b07fc08c541383fe045aa08cdf30fbe4b6228cc5190bf5503e0a193c2a81b16542e8540b832a502617583b4a80f023413e5405843e088c1b241b983720602a01d2a7094e20144065401a5921a3c1e688710d7d20ce40c8832a7ff15542c353fd8b2a174a980c5f526014fee17983b4a7f31c24321867ea7ef006401380daa7eb1c0c9f9d09302b54fc61c190baa7df0f7c52053eda1724c7a85dc20d217534ee1ca8d3aa7d7051c32593c29a7708ec69d50bb82820f4485d53e98096056a9f3c6fb0dea1b4a69dc2ef06c92c5e69d8b169133088c20786370a41225e44b88990a414f960e280daa7c70bbc1b34cdf9016337a9b2c221043e4d92342c62b0cc11a0634286df0d014f863348682a7bf18ec36953dd8c864a3a9edc6430d7d4f6607e8202a26f1b8c89b53d782d62e529eac0a905394f4e605864b1709293e0a38143149d476e0b691daa7a319345c147718f661dc29e7c0110036084406d53cda74209e29e5c06f083e11024edd3cb07220e144ed53cb93c20e2c58353c9824642fa9e3c57f0c2545f68d9917ca78b050c0de53c3998a19fa9e0c023003a03f29dfc75703014ef60468278a3bf05bc2564a97a6f2477a530d3bd152e29829dec14102862e2a54bc147152d295652a814316c9436e02b92d921b601e29ddc14103011bbe1f5866d0dde4aa29dcc2eb067d4ede23e84aca76b0de406153b384760e5413b53b185d6452a9d7c2eb275b452c9d5c1f906d54ea60b5834aa74f1324261819b228d4e961ea8a60a747137c26453a1a2de11029cfc7a906994e762a68c6ea737010c20b514380ae450c6a25399a12605d21d6c7030dfe0dac1d68202a72f04d41015395806a37cc02b90eea5f3061485c867ea4cb010c11652598df61bd436b477380861dca69cd2f90efd12062a8848083b708241ec8850837f063492c9264837b06f40ed81be830f1bec37a8d388307061c0ee8182837307840dc510fa2de443c16b53938e22476e10691daa7232fcc2d98bf6a71f16cc5ea538d80d609329c0c06727014de607993788f0f1e1c2b852c78e220834963538b841a4dea9c4c75b0f5221941a58181063a19fa9c3c7090c8a19fa9c2c66b02d644429c1c05f00ba0daa9c0c355049d4b1e94a92c707f54dfe1bc89dca6e7085428385050f424dca9bec0331bb14dee1fd8d939b261f029bcc0a505ad4dde0c081e103694dd62a78570a6e7046407885faa287450c03c53718046034a9b7c16b263d030e3358682817f030c00180bea6db0cc40e7536b806e01e4889d113109d4da60ca83b499c319ac670536790ca21329b2c0ef05ad4d8e6568b23a6c60f4c1dd8b22a6c72c641e38b2ea6c303bc1088118a6bf029406b535d96762c6c1e08b24a6b70edc940819d01b532b65888cad16094d6602280d6a6af08440e753558e9a10529a9cae307c228da9a8c8610cfd4d3e056829ca69b0b4414d534b803a0c1a36dc21f0db534963128d2489f70c5427d52ad841e4ab2929c63524a54af684c92bca4df13ac937527f8df649fa90ec2232439222628e88889f2b14947ca4ca98636)) (q (ReplayFast.packedGroup 6 0xea4a0a830901fe1bfc9b994f920ea0da442f4de384c2378aa7cd37328ea0ea4a0a93e78dfe4f9ca3bc33326fd4dce1d48f2b282a48ec2f7937329f951d6795923b282a4dcc921860b0bda51d29b9c70322d34c9c94550ad86d6088c17791709913322469b4f758aba0afc168916921593cae1d4937327fe51da77dc34129c60cea6f7c3411bbf0d3c19f4077806a01dc876822e9bab14d48054dcf9df637bc6ef8dcf04ba37526f7cf2b04c609546f74f2ba9f2385a77dcef504ce096c1308efa978f4d945e34ef59eea3bd412f8f2a9eeb099412b8f749e9714bc2948f4aa0c314ac298853720c153f62ae824ca9f7402c2518ebaa9f309646f250d584b231ba859c03721a940ce85985350a6e3f7a6e6c5cd030d37166e284a3093240ca6e2d02b0936409a6e1d4f91b86371424b8dcca9f353e425184991c5553e6713849b1c4553de24c8f46a263095c89854f58c06382aa79cf1b1e323c447878a491e2553c63118652a2a7012ca3c4e1da2a6382470e8dd2a2a753c48a98ef2a9e3099412b8f66a9db38241318dd2a9d353a44944eb19d623adc75785031d6953a624d84a31fad3dee0788215023133d600a8cf49c3b099412c8de29bcf18843294dd79ef638746eb82591bcd3dee7bd8f3704be3bda7bdc25704ca3deaa6ac7e30891534e79d8e9b09363d0aa64ce0b1ba60aa46f850759f763d646fc8f0904ae41d2a63cf591bf2095c784549b9ff20aa47c554558ad652f2a10cf8f1f960a9478c537f86d60e7a952c0290446056c19f51b98e064fd419f834129120e7c175835129a9466632c919891bf1c0c37d86ff22d2237a8cec6fb0dea1b4c0c391998cae227a546c3bf1519384e8168f7304be384a898c0551fd941d602a9074a1df0b44a2d50758a623fb601a90ef04593e96111949a97d7010425190d49783015c02a8f5e969b0ccc3694b1f856a467258bc03f1b852a86298822c94f314bc83243a9875244c48dd4a739e260ad47344a498c062faa455ca49115528567c790071e323ae47f68a731f4a3f2c2c78a1494eb19642a243a9a37e0ea2539cf191f1e0aa480343a9811a0ea2529cf8905523c32524d0751f220a9478d4a15813a13ea455cf871f9a0aa478543a9875244c436b4763962e27821d4d41524760454289876328aa1bd489887030df6085427a84df02324c8426680df01da2f0c2fd94770b3e159c1db90ad01661bfc13a823128c60d9c16f83a9142a53a4a768a7c8753176c1d48bd3115629f21d4c3a9149229cc3898a5314f11d8e08a80b3282a48ec289839506da1bd489887030df6085427a81192642133426f80df178651dc2b385550bf642b42cf83b727ce18eca108763142a2c7c53a476395421c4c1fc87c50ec6082495294c88c131c4c3049198951b062c6334771962e4dfc4f443a984120ea438883fd18ce1ef40c6818b0f322d323b1c3e7150e29bc54689bf15161d8c276818f041a05b43b84b1f84122854a6983d5077e1c441c88b1d163e2e7e0a18cc68ec71d8c5214aa197e62a3c5108b9f180d29265248aa08ec729bc54691b914a10ea61048bc1298e319c3b186dd0e261ec41d4542197a62f2c53e8a1117a22e5438789c5828608141bf9420937326e44e247b78f6e1e6c6c454ef841a0e44a7354bd8e2252f41ff48ab979628445d28bcf179a050c45554ed964a53ae1e48ba4a54b1c44a768a72953f1c0c54ed28d091129ce3888a7314a753ac10689be94931c441f38a9f14a6292454e8a7709d21a448dc8669254953b6633818d03162ed2a75c3fd0f8a1eec5448a8d10ea2a2aa74ca7519bf0f541df8b1a94eb29cc1de8a4294e71c444dd8a7314ea29c41c88cde93730e444dc4ee3802e009406d4ed39dc6125c76953898df61bfc9c454e78e260ffaa72c5370ee5537e1bc8391140544c68df9130869319ac1a44ca9824232a2a33c7130c0d44c6a33860b0bda17ac38194df011a48eca0a8115264e490c89854dfa8ce172c30594de9b6f36dc75a54e3825a056aa33c595011a519c2fd94e1842a50eaa6fc08d04f209fc08a83952516518a916c20524594d9e9b38604a9bb212430254db8e261812a6cc7130c0a21548cb54d7a8f218e26c5c395280a362aa6ac1a30405505e50094172295534e1ea83bf13bd2d361668b4ca9a3518406d54cfa7ea0d02535c28b05e628024e2ca6b06ee2712a66c20d04122712a65c307067d53263b58a91298f2f040dd54c585160afaa50c5f7178e195ca5054c3811a09d25e3c6fb0dea1b4c0c3865721312a9655283c107b229e2552caa5077e2f1aa60cbc3294d5206381859f054252040548202a97f0f1c5d252898c8a4a24a5eccd30d0152ee11082bca973016411b54b7869e09fa8cdc4d5233552d632b833ea9670f141e38a84a96313848d254af8f361eaaa56c04501a952ae05282bea95309fc1aa8278a70f334c9475137a26e4e1a4b5c20d040a25aaa53c5950b9d52960ad8338a947490c22054a18b2a527e2e68520a93b20dc35d549ba91200b2a4cc6fb28da172c0c3889ea92f10fc13a46d189be1b42a4acbcf08fa2f32a26c6fb0dfe265e175944d07692646335837926f5258e4cb896307220dfc4c84997933e25a41bb8996a92707c427a549183e2139c27a499d8e221c3c4ce50ad8e061bec37a86ff057e1b4c11086572602167c8565377840a) (q (ReplayFast.packedGroup 6 0x19fa8c5d18b29cd2d2e5d7925d16954e360128452a36317b438a821123614e2607891af221520860e8848581660d1203fc485099501f603f800100f9137625090c91042137236bc0ef256517c62f886d704c6097477953698abe1c12838c491093a41c285ec635005a45ac02f82dc878f0f1c1e98ba6a0ab083c1fe464d8c9a133c82a506f899e11f4837414b807e08b485e814aa69b083ca5e51ab841e46ac0834c778a7e31dc2e850958c56121a5b6cfd51fea127c7594b1da12a2db458683bb16392db61e783bd16d94256594909516e93bc677890629d6f54147ec900509463ada966c49f1fad4b1623792c48be33ee42f88f08a54b133c3218b969b27364c1ff529b9fb23ff424c8eb6a53307d40fd80cf26ae523c0ab92aea3bb165c2e851a3886611aa8bac6fb0de218428a9ccdd057d448e1198f5aa24342047e241538df61bc430a414d8a6e126409192d6800b054c002814c970f2e2c5ba898d1afe2e1a856c5390a1e161a80ac1230242405251ac3c114693e460d781b31d593dd60588c4f253200b27b3ca3715c60f345684aa387822a8a7b1c2d11ca13d2e25192ec9d3b39b41538f8e9cbb14dc7a54e5b839a454a53cc5a914f125ae105896a9c8b1a5c9d146938d2651b26e3c66f27c534ee3378d3a978f0dfc9d44b4d8b3e4d32524c0352345236629892cc91671a749b448738ac64e32038c03100e11576022855c8daf3d9c12a8f188be71b3c1a045f184b23d622aed1a701b50ea67dd8fad1cbe3c2429783a923ba434a289d4750a261b5c5e94513871e0e4c50843a9882a2d8401e8e44830f061c21a843f169a17c4044808307521bfc309855d178e196432b85f310be21cca02836925364c04a0980a50a26029ca7988ab26e6098c12a8f668be715740c3843f087617c418488d88a272d342ae8187087e184c21d85f10112020c15f82c5014a043408780cf1cb20ce47d2840f0a265314459455d830e2d3421f84350be2020c1d4821f0aba53f42f985f9178e196432b8521081a21cc5244bc78df61bd45a686d29493184c7dd8fb31f723ebc5248fb0969b2d3436786f5257d2d362f88b4d06820cec09682230b96061c044815b236a44d428992ae969b061c2f8808907520c2437f8b4d0bde182c2e38e51178e107446c885f10e650148cc4bc7969a061c2f8808906760d04096944102b52d362ca8e5d169923667dc8f091eb223647d64b4d830e02242f88b4d042a469c72d80ef299d2d362f88b0506820734a2346d7871a288a2f8c3a9030e17c42f78e510df61bfc36b85cb159a0afc1629477014a07e4a7c46d78dae17c40c38a15887e184a36bc5f10dae1b3c96046d7830e10ec1d485f10b8e17bc72885eb0bd21bfc1cf86d728260dac8568331113224a449946d7830e043c08683a90be20e7c37d86f50daa02242e3944109be4a949fb8a9f22ea227a2f8cb4d0dae17e42f891230752061c72892590dfe10d4a388a1509be43ea5a6c6fb0dea448c3694a15a82651da36bc1870106448c92c950107521bfc21d843f14ea28541cf8f7527ce4ebc0f981ff02e21b5c26f8a9f1166144ca3f91cb1b8d235646a8a3895a72f445db83bf151d236612c8c5691ab2b4c1df8ada91671bec37a86d30cae0a8c53a83a906122f1c46c8f632712235445948d9a7ea24544608921077e420246ac8d9077e235254bc3bf12412856891925909be2a5ca138487169a51fc28983a9030e020c04482150dae3a7421a843f08765404184839f27ce429c0ff8351022e024405394f3042e41847c88a151faa3d8c62b4a15915628543018b369f233aec8038fa71fba3e447f28f691fde3ffc02081210802153402c85930c4a448254bc3a9030e020c044821522461b5c74e86ff01de0e7c9d78a97022d337e5928cdf14854fd64a0893f21313a762ae938129a23a7254bc0ef152d4e2679a8ecb207a411c24c92ec94d729ac84c51b99e264bb47ea517585de4e22781c5390ba5397632c85d29cb716542e994871785396602393f49ca3017ca7e482190421f3a725ce591cb63c0c1558e4b092e394272dc2b1054a396c24b8e5c98af14dc62b4e8589363a12891c18728c2022421a82150dea469c27a84df0d9e0ea40418e9d0dfe0e7c9d791230e0645d4078846727ea46e4057833f06a24c828bacbc327fa371ea098dc705793c065e583d51511396672c8f009de341c424c8ef09cb30a941588e589d3b448ca7e4db79b6e53dc7524db7892e128c74e46558a66010425191750ca924a6a748db71251540ea818fcaaa0b541475e849d1d5d5416250849f1fbd3d8e7898ff704b23d8aa81cf0b04b23d6aa30c1870752043c08680450dea13d48d384df073e1b3c9fa91b9067e0d44a3055018df61bd419b86d2a9ff1cec42384f8830f061c08a54678aba092a7a6cf4d29cd505e1758a009deb3bd46fc53df8a56015c7f641b9828606e29b9caad13920e4455b4b4d8df61bd42cf93df169a505a8cbd00720eb382c1328f1a9e9b2154a6d4f2ba32e2154a334cc1813a3302780cf0105563922782c01725493c0e7828f01092e3c0a715c49d092238aa6efcddf073d237e2998f4c830f0ea437d8f2b0bde4dcc2e5946d159a061c91d941511be1bfc06394f906d20c2407f885f20e953e6199946f057d51d64e98aed07222b6a762cec31d92125c7625373a8ea) (ReplayFast.packedGroup 6 0x2fbc24e8c4c80e7348c2918073092e09a623f87ff0fa2104a039cd2300e61424664823989d6453464284a317dd07b68a68d7a835710d4624409fa192104c24b84d880e700142b38d230a8a01cc266950b29d203fc2fe809f024f148c02184150faa1e142d486e703be07b437084eb054617346f98d37020e0cac39f88370d822ffa04fc5d5234e036463240738a46010c8bb84150f961f543eb87851c5e003c68584e909d6352c029c4bb17f1003e27684e92a21001669185090a0e014c68d853904d21f2c3ea82390fae1e140028c55185e54540218419188e312425d930b22be309c0d58c28800b1f343f887cb0fae141c29184ed006e45dc68f951508e611c4081800518be33249858cc2800b03fc3e587d72a2a148c01b91770a12141c00280730ee6315c15182a9065e003c63c878b18b5003e0938c9d26163282002c0370faa1e1487384cd0eaa148c37581e703be1b84007832f104a15bc62b85b300ea19546308004801f13ac3e5871d09da108c07f87d72a2a148c01b91770faa1e143988509001e1ccc95a807b04a6095c04f84ff0c460b9439384d70546214c093c63f014e0294673409f8f6a13ac38e84ed08461e1487382170236100429186ed0dd61b9c0f381eb013e0c6c69b82a90b5a0eac3bb82890aa61ebc1a6409f89d61c7427684230f0a1f5ca8a852322ee100426b82170dda1bac0f381eb03da0aa42d6809f0eee1c6c09388288e67085c3eb9515006e45dc20081e703be07ac0f680750ee6315c15483250636027c38d8733277d003e07f81df03d61d6c007807518ae0c940c0400f89d61c742768423042e1f5ca8a8523006e45dc3c287310802142437686eb03ce07ac95a807b04a6095c41584d7054616b43bb86230e6a003c04887270c7e214e63c878b99da31d2393cc99192632448868c868c7f073492a44d998f2453462d44d78a4645dc2848d3710a60c2426b914d18f1135e0e6815c85cb085c3ea87850f9610042c782a90eee34dc31f8886800b128c19780048513188c18d82e484d3148c4278c55185e010c88f42398fa2208c11c8c55189a127413442398a12148c01b9177047212742518d8d229a328a11cc7d11046347c1348d1680a7348c0298d1a845713a42758c1480a708ac284852309da13ac144805300c2135c20987cb0fa21c743eb87fb1046108ca8a847f04d235b46b38d6f19da08e226bc28900c2014c11584ed09d61274251849709ae1f2c38e8423197e547c6b644d796c2447c6658c85199200f472d8c5e851308aca9084d70f96447c017828889af548411c80470513160c0474239847232ca134c4e92a3908e611587d72a2a01bc0f381df03da542c5b094e90faa1e1426c810710a61cf4154872700862d843ea878521ce1f4441188350eaa1e443c7806f0a461bb427481e703be07b426c81070e821cf439f878b0f521e643d8876505120b2c42985b319e6315c64684a30caa135c32981bb09fe188c0a88005178e002c1c9823904d133ce1978c8c90a72d843ea8785104a3232144c04321ce1b9c0f3858f05520a2492d8d3689b306ac646422baa4201bc29186ed03be07b43709523008645dca858b6129d21f2c3ea87d70f0a1c7426c85391b2a353c1158cab104a18144298745020e0ac46a8422b8a1a142c27684e9008e04bc0168091088e361405380b118fe33cc1158253011d353e27684eb00a601842118d7689b3548c5b087cb0e3a1f543c2806f09da13ac6a78ca709b2014c03084231ae51366291804322ee36440238b610fa2208c3e587d709d236046cd849d09b20694a3c4d4f8dda077c0f686e1104a18144298745020e0ac46a74d818a1a142c28484ed09d2011c097915f005a12ec04884471b0145de24b9176aa4303fc28495210946125ca858c85229a3322a90c0ff0a4654828bbc41722ee11fe27484eb0c4211faa91cd1b0a723342a90c4ed08e6527c2095519814e00b220cc4e909d6125c31095190831547e02185090a0e148ca8f8c71056a548469b92ed020a12742518d671ade33b464c552186120cbc64c812f2671547e274951b08321f2c3e887d7104654546b3930b1ade547635984d6aa3712742518d6f1cb63262a8cd17708fd545e05080a708d1545627684e90b1a1112a89c0790e621fe2986c4ed09d64c32913c263244d544604b8446aa1f04bc01653c387224f0aa86c7851be5542e2768b61293e11caa74c4ed29d1542631282e6a48f1ad429685b6a39b170c8e64db1841601d46d8455d8e32464436b924721d642843d093310aba166c2eb445b8162116aa83c7190bda13d40fa846a99b7005466d5505a0fa094288cd119045d03ce2f790b501e60b629e8c64327a15406319862f0e093cee2498f3aa9f312747a2c4971e8953de24e84a31d3d53ce5fb8b7f0c8a2fd2079c0f3053d53a65b0949f08e153462ac824ea99f08141038966a13b1c2434791ef213a1afa23cc479293f1fcc3e7547f8c52189c3825387841e1c449c383fea8ef1a3426786baa8eb083c1eb83fca8db05540ab916aa8c30ed409d86a30d3a121a8bcc0e922f1491e8c88719248e1b5aa20c5e7046621b286ec1430302437425653f78b96184a9fac5c5293d181e2f0846f0c0d4f9e11d82768217083c8ca810aa7c717b49d4c7190c2d4e8e0b686690e220ffc3e0875b101e219498f92a70936))))) (q (q (q (ReplayFast.packedGroup 6 0x7c4393925f098e18ac8a380292602150c29d855e8e4f1bac27481df03d61b84275869f281e28ba376c69b09d213ac26f8bf889b31a6c27f84d90dda137c34f46ed89b213fc34d800109ea07c40fa81f708d211aca3f840d085210bc219855f0d3e1a5c22584c70a4200a48a3469f89d213ac5ef8391145d157e000853f14ea07ac37084eb17022f349f88a1c89b31a6c00084d90a7e47f434d80010a76150c29f8a7509fe1bac27481df03d61b842758b8f27d628ba26cc69b000213a4275869f17be249449184df0832136422584f50c4e14840fa855f08d51a7e37584ff0dc2000431d867f10d61f1c0ef83fe8d3713a4275869b25062fe234dc5b709fe1956275863f979a2ffca1f8a1c8b6f13ac545456f8c5218ac851455383421a8c1da44ff89d62ff226cc69709be1c140fb84f488ff0f64211447387fe334c33e44458a1a147c32d442389aa495c8cd442182864f0a1fdc53b0cb5027e206853f013d08ae0cd802c835748a41fd4105a71a1482007c10521a5000e0d091d48003000c69184e909d6000460f822b145e190c61091a71536050c007839117bd00060008d2309d606ac20cc71709be524c72244138d361a7c29042898bda11a211cc53509261adc1958de6800300040018d2309d62f341a68bfd143a0e4400784a1047210e46cd42698d2e1b5211cc4a30942356a007c6eb03be07ac3708cc4800b03c423540019a46001400182390976003c21f8439051213b427580011aae31246b68533006e015c62284228003348c001823909760a24002800f087e10e413480010fba1ffc23f84971a0509a66a982691885000627684eb0842108c27b800100ae45dc61f400f851213b42758d731b22003c21d8d5f0a66125c8bb847f0002104a007cd91051235cc27684eb08823144007805708fe104e6398422851310bc21a843318a2357c6c88269806e14cc8bb423989d213ac5fc41eda1264fa20d5cbef17fe190c5fe4073815e114a029c0132885003e8c284391b22126c653400380a6348c001800f1a05014e2178d230006003c293800500e6354c02984d9197d01ce001860309da4c343ed87f308e1014e8c292d120f201ca017c04d014e0352007c6030a4e09a437687ef0fe21c743e6930d2192104c88f884f093a125c01e85b70ade104c24b884f001e06ac11c84e909d6014a007c4972a3635b2001c003005e003a04fc5990a4100be0028d2324863664968842f005e01ce62d8c2718e2317c03983aa805f10bc00292d109da00bc6178cbf02064c3423987f30fb500be6cc800525a21074017842f013e348c276832f03da4c3431f83ab02061e0c3fb847283db1f843c28a49186d027e2758c29190a3264132810321b5003e001800520f24b44668855318fe040c62a40039a46149c27484eb1a06000c0f6803d001e45dc6c28d95013e014c6ce41ed9a06000c691852703da125c8bb847f006e1ff462a87d9261a10d46bb41ed98fe365404f8d9d069a128c72d8caa813f149c26682888007000c04f80431965027e691852709da10543e587d50f9a1c743c287f1261a11cc04f8c651a0e040c21a8c36813f0aec67e8cb3103a3362007c03d1882003a001c0051a4613b4275841903da000c239847101fe17f42e985890a2e16648d380d9013e02dc545409f8a4e13b42748c75088a1f5c3e5809e8007149c27684e90fde1fc438e87d70f9a4c3420a884f2192104c0178003007a127424b844709fe174c2b785b7231e029c88091b101ad16de6388435184d15be63a8d7d1af6396c64e44ff8a2e16646bd914d193907b66918527000a13b427485d70baa162428b85990bfa11c43f787f10fae1f3422290c90826327424b81ec89b7449c21644d78a1e174a23bc1cd01b500160028d2309ae1954659852309fe15bc26d86030dda099423b8a491be643a419782a31a924cfc0e68c9488ef15bc30186ed09fe013429184ed0ef61e0c3bf877d0e3a1fec3fb88450e3e4c3423b85770ae203fc27e85b7085e359a2dbc5070a46029c98580d7054616dc923864308fe352a26dc4db1a2d1bb6276951508e21b063f887e489b7180c27684e90d6611c43f787f50fe21fdc3eb8823108620f4a8a84db0b6a13e40d284fd05463e5499f826519851956002843b186d18fe2178c428adf150468f456d803a056a2a9c4eb087610bc62a8d77006a099486d44ff8a8213fc3018d1e89ff150429184ed08e21fbc38e930d09fe10bc6bb44ff89da11c43f7871d261a13fc26c855289ff317c27f832b18d5154e2178cbe89ff10ec613803504ca2a843bd871d261a10bc63844d989da180c15a84710ff21fc43fb8785108620f486985b909f213f4322856c89af001429e8d1a883313ac59942e584c6361a093c2b3223500160028d0280e71f7c98640059a46148c0028073024e0b940208419051312741448412883314242918d9d194609a43f887cd0826125c8a68d8c85cb049c291841505131f343f882691b3a12741a6426989da180c23841278a4608e43e5871d261a049a11ccb610826127466541279a0e148c1728127047253e41348cc88473010c8bb8d14824f11ec291850909da0a2442787d50f9a1e143f8847301fe10641a69147047212740938cda8833317c26c83ab865e29221a6c4eb17dd0b9629184ed007a10543e687f108e6040c144c4eb086a) (ReplayFast.packedGroup 6 0x103c37884ef098513066bb8945081a103c260925f0996133437d84231a9e2a5c4a48933125e190c84e8281232623e42f38d8090fb02cc6a783e90aba18542d489210e2208248fb887d0ed625544a688fb09da179c4184423831635dc4a2802b0042009c00c89491266223c38483cd0c86081c21187f8898307f4a4984cd09821c142ed8d819aee25144a4893312721c2432184eb28a535f62b5937a9aef1abc6bb48338cd220cc43a4d7b841a539a6bbc93d234e35dc49041b98e2206e26bbc9450e2200ac0108027003224cc46087f909a20efc0dcc391037135ce3878d15106219a449c4d6f88fa477a6b6c40b081a103c76e8edf08b23b626a7c40b081a353a4aac66912a935ae7c28f0905523eea6b3cf851e120a9c72f4d5f85d60ce26adc23122f1254627584e912a1355e38c86149aa703943a346638bce198a54dc5e11535354678494e51f59353e078846c9a970ac49764d49a62641526a1c02b0042009c00c87f89a6b095c6fb4d238d1a1c3435f4cf1816e319a259c0430a6e33c425947e38a6e49922b4c45918d61f8c2b44d1f832a0ec2664c2170076025c8fd4cc599923312687c0350a62343c7904a7585d60d941b186f914e9346e10694bc9a2f14dc7904d158bc6178447c8ceb125d342e889807a9a0f1544a5c4d058df21b4a681c40b081a339a2aec5ef0ab91abe26f86ae99fb1bfc16c4cf38e1e15ac6d846af881a103c3574ceda09a4144248903e99cb13846724ceb8bf2102c20680fb08d933a60fc81f303a5339e2f6846499cb065c92f4cd98426074a668c19102aa074a319c633090d332e3348391254e48ac33f44ab82da1d6c407931f092a12aa664c3d9177d33165df946925dd330e36686c70e0932fe29f82da996713040d14caba93e11d2653d5010919328e0e781951ad1328617583a0993b1c546954acb87824b0a1b8c38306e22b2a64cc5950b2e1c1264ad45f27b1324e2828ce4992314dc6c14c518bde3142646c2cf242e37824fdc65719c50b6e84c85210b360b6a4e1ca61138605244fd4bc5866e0e82551c1930422080c08b80c5214d2a062ca859b232529de5408aa314ee0f645e24aa3877e2a8a642d25d0b3a3212643c155067d32162df82d898ff418472e8f410a4a3cfa63ed25d0b7d31e61ef8bac98eb0a7414c8c738b460ed2638c33702b931ae01e8414987f166c61f4c65a5e20ce2630c0410829317e07880eb08a1316e01e8c558a52153c9aa4c518e2a185a626d33101b531260aa80d4988f03240294c45a9560b12621c6f30dfe185a620c5cb057d30fe6f0829b01520b7261bc5371ad530be367948c985317b4a394c2781de0b72144c0f105111fae2cd82bb25c11176334816d08de1784073845d0fd612b2437c86f1e360ac47374c2185261a841dc44bd8b4212f42294c1f849e44fc03182da983b34143c14c1589761232609cc1306320ca48094c139d9e0c4c7604c118d465022606c0e709da1f043e2875b0e8a07bc0be81a7020d2fe60b58ce9178d06fe26981be8617141c1854bdf84ca4e525ebd309039d2efe96e9469296629b25c7c631060d2a8628485ce953711bc7954a6b9b9a29aa54ac53f0ba5040629a8100950f011ca874a7583f20ed2517c70d031a134c6334a2781ce4b12492c66f06d20dac17783a092471a749fd48df863a3c72453d467227e185a429c299108702a4a2c482b84aa095c6fc48299bc63d62411c6fb0dea4cdc87f400f8a62003a401cdc51d891ffea7993d127a51ff619883a08ff3229c451802c8fef1fdca0f8a228fef0e141c889f68feb060c3f9c20d24711fbe09295088fcb049463e95088fc31bfc72883688fbf166422947dd841a4e8a3ecd39904051ed601d8d248f5f146c28685d6888b111419d47718ee22cec1e08b1a8ee30f5c1de8bba8ec71dc43b1478b8a52237a05cc03b045e4bac05c47738a721d542e740bf9a6a02fa007c03b056a003a3aac50f0a0e161a31fc4590c7d1cfe28a850d0b0d1cd628d850d0b9d1cce1f987190bde1c12393c2ed06c51bb6388816d27da4f82375c193039d1b9e01c81ad01811b862988d0f11b11b7e1e68ba48d3f4fd4369469b86ea08cc7ac46559f2238d40d88e608c7f53545b046058d7a1b9430245b7832e084c27081d2896f133c43a447f902e200a210c6df0dba11f425684b7069b206440641eba85606020f3c89f0c2d00062768001069a13a42758c1083bf4a6489a400183ce0d3400081df234e4a0c0cb856f0de2132432d8507220248ca0efc34d000218ec37584ed03be07ac3708a8714322f945e4842117d9079e1a680010c761b9c27681e703be1b8427584e109be304c54a8c0d144e11fc5eb455f89be058a115c19f045513fe022951888e71c5432d434d88e60d3427784f30e2e1bc400084eb17fa2fbc32a85b7032e428c90a81d288e711cc34f863e88e718fc275834d0e3213a460e8bdf08e61c5c27f80010c76157c32f865b066614fc6a14473800218ec37581df0dc2180c239463f89d213ac60f44ff869a000431d862d09fe1c5c2afc6eb09d2077c37084eb18422f7c60f855f0d3e33aa2afc4e909d60f641e08a9b210e2efa27fc34d0de2000431584ff21461c5c2758bef17fa18fc54544ff89de0d321fed1e507f9136621990c0869b0d3434d91a70b6e13fc34d80010c76136437d86ed09ea)) (q (ReplayFast.packedGroup 6 0x143428a81050b0e540a082c0030a3e00a4286851b0a2a1c6494188ed091a0414478847d20890abe4a383c1122506fe47083c111a5007e00f8007034a4d0c0df88e911ce1c348fa868f0f7a1ec48f780df07da23cc67282c911de13ac334882c837f007c00381bf046708845c641bf834a4d0c10f823311a620a410a81bf2712540a119c91d034a08cc26692c1105108ce8fa87bf106e1c340c5822115960b04633401f800e06949a188f51232007c0df823301e2085415782c3a342442a157c18b1256143428d822112ae1c4c63380b30b9e0b0a119c89111c224246fd8075115906fe28d94bb22023f0a00fc4cd037e243c4958209055e252c470892b0446007c10f8017046607cc0fa821506d6023c37f91a31bad0abe111821f12a6082447080df07da08cc0f9821506c62244456836d231a01d40b68c0c8467088c4a988e101be0b1c28a84f50de61c64a0c895912ae0db43348d7c837f238406f821f2245001e4a3822304420ec40ca892d0746037c10f81bf055e0fe411987a9117a0f4c45b885b120e1a6c7798f511eae44bc2c9809d09f61e4c3c78ea70f4a1dec19b80071ed5241e00183d301be20ac119851f0a1a146c10f851511ba041441583a30a3e088c014821f04423e0c77c8f551ede14c42c78625091a3e0246ed3191ec1216e1118221076206543d482bd1169001e003881c8f53037c1118221076206540df82af125a0fe4119882b07b2249c269882b043e139c7b247438006147c286851b0a2a0412312c6250e8634921fcc90707b222e2157c8d707b222c20dfc0df07f20abc11981bf11a10fe61118221076206541d98687125a20ac48388e5121622e410484d30f510abe10f8ef704463db41108f53076206541d9868710560e8c15783f9037f088c11083b1032a20ac46b88dd11621c3410481be8f5328bc16091e887f3088c11083b1032a216c45e870d06ea0fe43e087a92552231a42dc22104460ecc343885b126e247410491e8926f20ac269893a90b7087c1d1882b044608841d98687076206547a98f6d1dee325c157c8e911a223c445a837509a60824517891510b600ec18d853522320aba496c223043e08841d983b10df24eaa484c01f002e023a47bc2571bf5034e0698d42917f3e841d28f8a90ab1c34a3a410b81ce042a3e1d4db10aa1f0a446c3c111cd207e40f88b5077e239a40fc3bd07aa22ea357c38f0ad61aba3fcc8ff12060f0447e43b9841e2a6a0c7c3c120a9037e47b82230052007c012821f0442005c9b2863524ba2d9c16b86ff0bb61bec06f81fb22560ee440f88bf296224b4489888d127e242449d87f9128613b41f48691031e082c3879384917f087c0128c84903f23dc10f8025190a23dc31a821f04420b5c0fa86f5103e13d21a6c34d10e9207e47b93650c6a087c92e822105ae037c37f912b03f61bec266822304420ee449688bf1226223448484ed0316081c49b822304420ee448983e91262147c014816f228e1d2c265881f10ea24ea6a1c22124f106fe11082bf057a16a405981be830701d40c147658eca1efc1fb4d15899a4922685c51f0a1a1972681c2230442347a675c0cf297531061108c4099cb087c7ad4b8d8e6a0afa0bec20b00ea05f254bcf7d1e72095c710482b834220aa535c223044228024aac00314d525460a1814714b5077e00181de929f48dc33fc66b02d61d6c3d4886503022f1c33f813d254525362fc859c929315641389156928b0ed41d885a321c125060788118927b073405391c6927313f48724933893e1264818492f8a6e14a478c492183ea07ec0e949158e1a35941fc48f987a62a4a460c65522cd223e1e68b7c90ff39f482481af1d9520ae11182210d460ee2414ca6929751de63bc83d307a22a623bccb8d07b22972357c7131ae11a2629c85ce8a17023413f440f841a462c98f440d8a66105a205d1c103f621fa0f5c66d1add00ae4158828803313a400c40278c960e149c34021806e342a00cc14303d5000e28591a7081e000c49788c1126600ac010802700321fe40ad81431ad9000e2858003234e23040c6840f12721abc4a8894500560084013801908161034675947108ce23e444780df07da081c3fc816d1b41103e4a0893283731a2c3448778800706e4206840f122a000c49e451d88fa12b40f091588a1724cc4a2894f1266248428e850b0cb6103c8358941929a422a490c933129a248428e850b0cb625144a4893d0c861a348448001128a102c20790671b2e11644978d03128224e46a18d7310264a9a490c1b9081a103c490851d0a16196c207840d12aa422c8344955928a253e3218948929b06e4206840f1243000c48a48fb8cd60de433f48af8d3221f638b86d289831be436a44b7871e5152211c1870c2906e64a284230e121a3c28e850b1aee196c1f4840f03723394499893d0c8613a426789390cd241bc25b881b102e1eec277886510e235cc418867b0d7625042ed85670b52183a0dcc1b91181108e6bb8948881313b433141b9834a14742858d770cb6251401584090032103c21184e7037224f4499815b2549108e211868f0373248454b8d77129e13044a281b9115d13064a484d51265108e6bb89450816103420788fb0982199c37c86ff0996130c0fd84cd084611b49a2887d1aee25144a48933125e2504384864309da3454a0048fb881a) (ReplayFast.packedGroup 6 0x3c607891af08d516061c592888af7160442d81e70c2a15ec46549118e2a48d2441c4df257d1f0e1c7856b0f85097669f825c90f7220c4dd83c11379147643d87bb10ee203c28e490f802643ca486c0452479242e8be93cf0499242629b8043092e320a483cc2b060d241629d924a92070b2c37291e2920317b48e848ff865e3afa47ec16d218523d67d08ffb06363c4a479cebd1d520c6c74a47b785061edc8f8482183fa07dc41048f180d24caa477c1a1182123b605b91c4853b02c42d2829c91d703e4016486381964d5a402c8e3052634f4290479f8a7618ac19b86608907048c24145778f3e21aa2bac0a328a113de2bb84f70ae9156e2ad9368894f1a04253880510c523a623e8cca869b0d340f5400380063dd216dc00305b5239e0018aa291cb000c65f48e380064fd2470c00324c1237e00194a091bb000c54344ff800613fa34fc0030d3d104e00184128457000c11546eb80061baa0f3c00303cd235e00190bc8327000c0c948d380064a62467c00328d9233600191d69197000c8e648c980063e92463c00323312316001919c9187000c6c548bd8006526245dc003243522e60018ba8916f000c99448b580064c02458c003265d22b6001908e9153000c996489f8006494a44ec003255d226e00192bc912f000c87c489380064262448c00324fd2236001921c9117000c91f48898006472a442c00322e1216e001889e90b3000c4eb48518006221236dc0030db520ae00188589053000c88248238006429a040c003010100b6001802c8a43000c290481f91be3c1a400c7f108e9097610d8ccd04ba32da3fcc6fb0c2d1f9e10783fe831f1c340c744b3892212ca3d4c70d159515a629785688f4b1c0c41142e58a560b9239ac7110e691a6e052946e8a3f147c34d442b8a3e10aa3c9c0431a2d1e3e9918cb0820300ec080478b8a6e1e2a393c52b244d066e0b8872680ff066c03f40018002344206fc003058e037c8b5474386e6499a39ac39121751bbe1c8938a8d3719bca3544eb89d61bba331c3912725146e31587368a1b0fac937442b8cde22221fcc26527bd0b261dd94b283230644a4742c181f210aa144c209216108ce1bb92c6832b1c449da4105a30e443a015c02b1de63c2412d8dd281a7526c7894025a73e1f0200fce57054a390a003c01f234e001a00fc2230442001c500801f004a041400f88bd004a088c11080071402007c45d8717103e0eec28d88b6804b00942b3801f01be08840698233117a52ec15f88cb0b52178c1fc94d8804b007c01282c11179034e00f819511690096144801f004a005c41480d311690a2600f88bd05120b0600f82c11162087c2f8801f06da224c10688c5119a4e8c46342c1843e4ef2144c2230442001c500801f020b0b2445e401f820a20a408280070e2e088c1108a01057e4afc367801f1e0a0a2200fc007020a088415f8717257e1b3c28682a30d4e00a400b801f1e163f3c29a82c10c4608a43c088350ca6056c7828ead0286226a286c105000e088c1108a010a1a0a2400387170442146e15f92bf0d9e3c1228ac515223914361198253043e145411082bf223a540a082c8eb000e3b8c111822114020414488881f1a85111638b91fc859320a440f42c389ea07cc1b54289851224441e888fc85130efc1e288fe8467310400341959dc6350a082c3c91a85001e00382a304421ebc45540078446088448e823311ea001c08283d90762065445a4007851208cc47a891d000e147c286851b0a2a0b0c44b839511ca23cc1b6870d041a0b2442842c38466147c286866311c50a261198223058611144714233923a001c144823310010b0e28f82230a1a0c24a0d42338b0a08ca157c4351f810a2628f850d05120abc48182c3119e0f44331c2c10cba3f3a161c9031a0624641dd82c2855f0a241578d030cc60f4c3fc466385122404161c2c11a163f3a160c22321090abe144836d05860abc4808221057e088c84281db0f7e20dc38685a905821af2157c289058622dc28f850d0cba0abc46642c387a60f6445b428986da088415f94bb01be0fb4111839505861a6c38683d907f21cd49a18893119a22e441583b3076205ac335931911921a1c0c484e90cc60a244614735a9761a6c1ec83f907821c34681889d120a253c48b469b921e22b44ac820d09f71c444a7428994d20a2439a42c38586243c4568959041a1c44a3e82c98cfe1f02161c221057e16a4a5d870d05860fe442887c10f7e13ec41b82c90d7913ee11182210d0e1a3c1d9889d120a19fc48b42c9a9760b0c16483f9841e083444580cf11250b261fc82c912190fe642887c10eb6088c31d833f027a0b249b788a88593190c49842c38e1a088415f85a9297602cc111820903b61f143df876b106e0b0435e863b067e04f40da818903160ec448942c184460884343868f0766244a157c6451f9d007e1118f9c800f247446d801f000e0abc110821f1eb63c2c7c3950304ae164c04e8dfb087a10dc7e28fbf0c7e3f020dfc7e71981041644688e8803f001c00f8105037e22f446b8ceb043e088416141bf843e08841609343037e33ac161d4bb057e08cc48493330e86237478882571c010b06012851b04420b0410a82bf1f86114439a8c5f05850b0611094bb057e3f0c98c8a6926661cd2082c01f000e23a447a88b511ce0f0410f88d111de))) (q (q (ReplayFast.packedGroup 6 0x164a25fd10b0b7e12fc78985fd01fe146421f8dd2897f069c2bc9061285212fc4acd19114f5200682f87ee897f069c25f9429014a10f4a14804d0b2715e415190610b26036a25fd10b0b7e0acc536843f0bfa03fc25f8fc11f8637347df4593a6c2242a25fce011bfe2a146fe41a78872164c0d38a6d0bfa03fc400444f814e12fc227480194a614bc23c884e8b27069c21f94c8834f069c536843f1ba610cc1519165053a17f407f85199e1a3c3c6e68f10834f29b42c9843322ca0a8c14e85fd01fe00d4400851904ae3f440d38fd290033d747af8dcd1ec1164e536843f08664594151829d0bfa03fc2c98dfd1c0237fc0218959223d164e6f48deb1bda010c400911e813b164c04e84591a4e38b2542c45919562d8253dc2a31215146602a82570a3129b67898fc505663fe21f0c3e114f629b41e58a849ef3015c02a8f78a113001c0164dcd88b23732837cfab1e120acc7dd4ac7958e27641c58b0094a7294c7ee504d9e163f2c6fd8265209941ae7858fcb04ca37ea834c5570ce529ee1de83d714f5271e43d89c68ee30a8c3b88ba507962f521f0c3d507c20f245d65067a9460452830d1bd2376490ca70808d0b0a4f32828cead065e3f3a826cf0b1f9637ec7e0852b006a450a68bcf0b1eb637ec7df80550a6e4daa646cc8d1a2d2a1e1f08a86a08b3c2c7d58fbf16ce315a81fccd7054a32c2809d47f0c620cfa7d2cf09054a3e127c8c3cf07b60f74542401fa4f2007c15882ab1df93dd615192f31ee93e0e7d58e5f05623c227c0c5c10b8e20a474c486f90de3c2c73082b51f9918fe2c9863e88471c542114f7d8e2a171c0f34f7599ae49ec6314dd58a5214947ee4c9b80823a52612c5311ba92a8e64d8aa329be2842551caa31849020608780809edf3b4c1b347ad82d61eb494a4f6d8a72175a7a7cf5504e9293e04191c293db1c3c3414081821a424c04049b5949e26d40a489ec94f314cc29b8a791e9d3d562ac95049ea732642e94575809615d20a6c17b02993d461f787051c8343d47204f4b8df2169c7694f41921e49d22e8c53f06161742796d45f01b53b4600d8ed09e3f23c42164f05aa02451a530c715030e185a3fcc6f10ff1270e53089c314513be68aa95049ddb34a40fa93d50a1e54120a5c52b02953a6676987049bbf006c6ef4acf9e5a3c7c18e8e9886ef0ddc5674ee78e0a4554769824e9dc7127c2518f489dbf127c4eb4edd93ae128c5cb4e8f8b2e390634e85209bbf00446ef4105820a110271dc49909463a3a71bce371c82125c71d4aa395460dfc5ca4455a4fa115276cced9093e12848154ed9a052128c81a4ed7893a3b1a769c6710cde1482264c22b09913b4601181748a1b06342864ecf9502175a765c18728193b160fb820102313b0605480fc9d7f055444e4e7d8aca20a272ec6731985391625a93569c5f02944a28298912322446f04e298462086c318835d1c4332642904de38462086c10188232a09377e00e88d69b9b14bc655884e9b4301342f793311b41368e0e581c504051fae00380ef0fd60b6a6d0c0d726c2036a3f5c5ef232248ec90587ea96f34e945bc4d9d84de370244ac0a5112a4952646c5ef2662011446b83f3000e1fac6468199104604c44a483b50de2185a6cdcddf0741365e9a983d507ae28ea6cac9ab1346190c4d64895814a22540e38067112d36460ba82029b1b14fca184d8b89460cbc61b48018f9a11644004d878a9a35ca17ec2fd0a413616364947e9b07013406b4d43800e350a6c0c04d26bd35f613c8aea9aef09b48d94d738a524d523a6c5290e9a31aa6b8c34f263935be36186c90e0935b602a854f1b453596a1388a89a9f1a741da4d17808a017c87080a50a1e345c14c4d4391220eda69fd45f01ad34f629f85d69a2f001c016825103320bdc4a24d11825a00b2638c6b30d723f3a40fcc71103d342e6858e4f0a4a3932685c52b0a623a4a681c323064e3c72675c3231e2533961f782f128be00b2539ca731ff1333611584c699973c4c73482b11f8932fe37986ff0c29325e09881749907143c1504c71865e304a625c535007e312a637d2911f75317e9588c4e988339a478982a71f15304620984c8981b0ca41958ebc97532d9c5c6cfab06523aaa5b3c31f061a3e72565c13b11392a8e1bb839117412a6e0b8813a950f0f545be4a699856123a516c54105b5259626a8964923b14dc9cd42e7894600fc20687d1106a1f2c08d81210c4628b448e930305cd28be1328c369287250c41e4a2d8a6e498a506c02302bd0586023816093af275c5068ee7093a3b42506c49109263b5a4ebced31dd927361978f4a916f0e5445b45a188a2113c2d084c6905714e441591dc937714c41144969a54253b24b2c70927b506ae10483bf0356458a3b2c20907a21d9414441a788b2015ca898474823f047c0d38150889313f42244959a1ae38b24abce29253d254e02f82712359253e97b8ddc817306b415880b89297073463849098c4224224a3ca13145a0f04506494380861f4c94f493f8efa1c7c6a2493b8a12161a49bc03518dd1c8e01a8722926325a41c78964925b0ad4a72441b84de106a495c023053d0dbe4e6836f13a1056602381588c4b0e9431249278662482248ec535063653c248cc03f21a923f610688fc8fef1fdc5e98a1107162dca48bc5170a12174a489c01118d1) (ReplayFast.packedGroup 6 0x2b1e12d85ed0bde17a437d86ff0f56094c728808301124b0410a843f0be22b1c08b83a0958f10fc3098089010604348808ac719ea139c87193e520bd045ea09811706d603ac11182ed00592b1e0038f968f5f0314065802c84b7355c078843d275215fc4ee81150f560fc491d82530ace18342eb90e3158e1ebc93b85991932165c21c92c1042a046484583b704b633d482f84e684b7199c94180cb039a121c44e8a9b1a2e0bb44018b1d04b52b1e29c8ece93bb10fc9d447eb9f9639847858f87012a1faa453d0831f56340c75647ab8f56094c42f839f04a615e410a855d087e45f4a6347ab914e094c07889e116260e7c59685f10462427c94a910b0f562c9c3cd91790aba2c0a453c25301e227741cf855d0e32229c2f8843f298d27761c6837513b92936a1c83fe947b08241ff49e5879a2c624acd47f25c9254e439844087030e041c78b82929f0efc657494187b228f247ec9eb0782277a446c15502ae00b2442c7110e1a2d22377c16d23b119261e983d1149902fe01e80be84b7279459f86ef165105163888383041a0fdc3e08865101e23f494792b727c2476c0a286492285095610d888504b609546164885843630ec12b8cb68fd700ec4a74475955a2adc4e48391086d10f621e8b2d071a27a221ec38f0726278221bcaad156e272455987dd15610a5e23e9286849708c412581a784364552078c0f1034e10f438a8297000e4184762843708ea182c2bc87eb1f0249dc5634475886e0a8c0789415052e069c21e8ec5247645a42e38715000e41848bf81e7193a49dc4928ac6886f03c476281a7087a1c5414b800720c20a8c07f8f0b1bf610dc30585790fd63234442890b28fe18c47ad8f791f9e095c29a90851fd910de078843d0e2a41842fe80ff22fe31ac7e540f192b210f438a8007034e4184078903f086e182c2bc8f81158d10de21d9061087a256404182972322327453085fd1bd503c64ac9191052e043c0d384750c16254c21b80f1197a23923f5c60d0a7245942ac87ea887b069c44689412476183429c82970af21fac93b8d430ee210f268bc3a106a6196c19f443d834e0a5c4468539128218342bc87eb24ee41842fe80ff1f0e3f14646910b1f8232f421e8fc2991b37ec785843110e6345c12b8f5a958f217c1cf8fa4928322344ac919112a60a5c0d3810d021e0114305860d0a72020c2bc843701e232f4472903f000e0a8c87185d70b2e32649ad83e111ce19ca472cf871f8a3d6c7e0809d1f8522364468297000e069c83082a30ff248ec4a0859b24ee4b84077916526c236841da8441213e158c88690e305d6239456389691b2d2b1e7858fbf1f562b1c7e74941911a3b14a0a923b0ff20a5c0d39061054617f407f919128420edc63583e10422032c9938d2b128210b48b9844098d73c2c6fd904d0a5600d443985931eb522364468959852e043c0d382a324ee32348b2488d81060a5c8c88c9d08ea020c14b8c430ff204340878045000e069c151888d1f2e34ac21d843512b12236151935b07c111d6a10919101060a5c64e8f0b0a560a5c7e281a70bfa3d6ca81854f0ae220e438e843522163f0465e8e2d1f850a5e08a82970e2a069c7ba800720c211d430585791f0231aa23ad345003e001c0d39061054631447be87f923d60ed417c847511190a5e0d3801f0b360a8c7b6829698d70e7c446c85f1f0511d617982af85f20e5a14bc7f9268a022415781a7003e166c15185d71a56150421a8771076a11d48b28297111a37a223ac1a70546007c2cd8474855f10fc0d382af0e2a007c2cd82a322fe11d69ea92b2855f069c00f859b0546175c29185411f7e39842fe80ff1f8a31ac3e687f108ea115c2df8fc308b20aba089c215022542ee11584c4a1630ebc8f54a639f2229641eb8a62a14f064c3ec509d8792296280ec3bd07aa29ba7cbc0c5019604d2741c2eb076139fe29f865a9ce740747078f2907f2408252bc3bd07aa295a153ce731e520a9c7cb46a38d46417a09ac3f1104600b4101813506d5391e73d8e831cfe2424723407f805a194403f4073845601ca5ccd35703ae07f436785f319860cfc1a9839e95c7008c328437b95c60dec5cc4f1f896a442488b8f1e9b2344a46c850998e222a324b4c96925392c0658089d915c62be457e908f87221f7264ec1a720c20a8ca7e890b193a185a845d47f0cb527d64fa8b82a0bf451c2654ac7864a2e0c4fa8ac727a235d24fac393071e27d2331c16d0cc53d862f78e5089673eb47d88fb71f363ed42598f089ebf2324016928d116137b672f8fb91f5a17c462d8f589bd70e843fb8f591f723c245298fac92b341842fe885f22ae0e7c7ac8faf1f723c247d6855112b137a683085fd10be455c1cf8fb91cbe3ebc7d685f11eb237362a8874c9adb3fb47864d27a22a37f2660c2ed153532ae7c28fb31eb23ec404e8fae9943398c78682a71f11069e0d386128f0f153c3c38d54950b00cc2c94a7b86d232841b549598086256223cc47918d5294e021854f12b309646b944bf8a5600d425f46c190460e7a2c9c25f1ad9146628285110cb512fe1329142834f10cc0d3443d88b211d43608cc0834f069c7f2910b0872069c78d8ff90bfa03fc7ee8b610f9a1fc423a84591fde10f42df9190887b0a8c14e88aa834f10cc0d3857920c250a44ac84bf087a50a402681a7014a)) (q (ReplayFast.packedGroup 6 0x28fa324cf910c91295e1e78a56971b0b3c7764b3f80fe3b2a4aac60b1ac9047e01c811e91f71c4447d48e194d6255231ac63511c1237e00388de8ddb0e44376489b800e226a428c00710a128c634e8a3091071c5c44149058666241225dc4bb0a0e114c011850909192ca6045808521112b5e2e385c1000e14820d3c231034d2b461038d488033081400c4ac9840a503a202c405199110261f68408956f0fac5fc4ab583325182559c16d21b927761ea8cf0817f14a405f46e1856a1b8245dc223117522b600388ac918b001c462488f9d563eb478489cd1f791d0e4cf807f121e4d6421d89dd087e1fe46218a15000e0e841cf87431566223c7be84190cae2494177941d0c71223e4cf843f00fe4ea462187f90e66243ca2d89dd073e0fc450a871919322acc2fe85d70a7e223c00f8b391676190c5984ab3887e3d849d449dd887610fc2fe89dd1ec2144c6f649198a9e2462486c1cb1219267e03f890f133e011406a843f275249241098703121b07144864ab18b92001c465885b0ac9267e03f843f0ff2310c4cf8a150b92243c00383a1073e1c6439993a903ce35a47b0892503f2248a4e4cbd317aa190c5e5499f887601fc21f82a30bfa144c6f68f091f5a45445c68c8891b70e4c4cf474380fe243c50a8651087e4f8a31fc7f918861cca2cecf091cbe3eb47d78fb31f0a3ec404a863e8abb3c347ee82b51cc515560228c69011d10f621e9372884703f409a42fd805a05160cc82fc8007169403980028277397c7d98fad1f5e3eec2b48fb0822f03f43a140f19e1e3c447798f13013a3bf2044cfdf1e1a0cbc757407f81e20854960855d00fe172c272842327ee244465f85550112046408a923b282a03b48dd93c702ba0e848be836910be531c46d888910b6045c316813a822f01fc07885cb02a62b32044c0f100fe10fc9fb407f842a293c0a293a90c2617b4a39906701e2051430985c9275217b43fc8215149e4b0438c8089022e033c06384e7000e01fc0f341178aba08540a293a90bd602348be861325be17f408b89c910be37b208bc1452752504c2ae82150bd602348be80891886293c08b83a10fc1051610a8a4f0aba4b0407885790afe4e2421f8119022a48ec07580cf09ce05146ab81530bd2167426588990d360afa0a2c0f1022a0334a0a8ec5042a001c465841302892ab69c1813495530cac18b8f24954f0d9ca02882293eb3dbc10f836287131c6c8f3438193ea0e241c2838115d90e2656d838917a527d64fa8ac0950b125476f905a85270a4c15f4a6197ba0f7c53f4a3ba29a132a466d405119928de1c58bda946b0e141c18a2a85fb001c17e83b694630bcc1d94991802635a2468c99111a10de65688ac906f22b5a4edc5bf05790dee1bd8a1686ef0ddc4ec49c9873e28c42c293bc93233d9c1ec83bf15b1234651d8a35146d223e8048f1d1ed6294c7ef47a98e2206aa17ec29305fa0ed23d3c88f16d11d0e3818f5e85930b2463c4641815a0a8221bce071eca095c78b425b972e3b7482b89d6828b372403f40f184b603c40a284370b0a4dca21bc1450b0a096c07886411552272455b87a9155a083446881450ace10dc55a8aa71e1252f4325843919223eb2320c0f104b6272455b87a9155a08340a2856702d606544c8886910c21d7c3d38181178e04f416f831506722a9a0a2c43701e2051453089db13d2507c59641458f52142c320843704b603c44e48ab701e21ea412d8aad11a21c542fe80ff18a2185c530861318863df42f58aa7283218b484181451565190621b86410e2a1ea462886170bd62ca413b4641886e096c07889c9156e2aa4078825b155a08343888a61154e0ffc3a187c0886f157421b8641087208542b387a904b603c42bf8585087e293c55689c9156e46b45598ab1282a0e441b186ed09164bc46e2443781e21d8c320825b0b0a10da320c7a90a161902485c85b275119063098641150a0454695890a950b184c3208d2b236519063d494070c81221687181e68c83096c0788aad13922ae455b888501e21ea412d8aad0722083462185fd01fe3d641ff8fb90f821d6c4328a8506d219045544a8582ca4864a0a4641872208340b588fb030a06043208a849653094402f827e964f08c410d805f247641f23d4c7a9146308542ae8719149e28c4136826f237650ec08a9243274128c6118821b22fa46b43fc91548f531ea42c28a3092832c444a08b06903f04f440f4a3187421ea45188585073e03c412d88d1156b0fc40c387150af23e042114a3184b603c4593839515722adc38489c9155a1c645588ab30c8650fc4748a3125062ad2593c7a90b0a0e7a589cb4907822c8247ec8fd13c12b1e13c83a08f531ea413c825b01e22aba555c2ed1139192632493ef165d1ea63d48a61011a0e823d4cac7011a01bc12d80f1156e2ae438489c90c2616a4621836d155a083496084cd07fe1f043df875b106e06143d4816514f62aaa563c08d073d15c62b892050f2523de78588f71eb504ee315813a8f5717bca33425b84b6094c3d58ac7022a2c9c2f785eb12161eac12d8ac7282a2c4c593c71507e2185c30a8579000e3e02563c55d04a6096c5638e51030e10fc1d085f0958f1c54922425b84b617bc5638115282a17ac3d5825312162c4a58cc62b067d2c4e2f585e90dfe094c1b5892504463874581c57f0a41) (q (ReplayFast.packedGroup 6 0x28c052835106b20ec450a866319be2f6c80382ad1f1d198e7e290810cc528562ea8cc9067d198e6038bd11442198c5fd4131827604340878045018a285439b8007005a064c1018131067128561cf83f1000e239a35cc6031fb5113e209870480b7016c09d8045011e1ae4227873787e2217c67c46b980b604ec022808f073e0fc4227d31700c301140e081c72479017661b8f0880b704ec022808f00b6084c98b405b82760114047805b00be017439b8a8510be04ec022808f00b6017c02e806100de3ecc7ac8cf91d563ee47d78fad0406010429484150f961c746e88e2d08ae3ec42278cbd1f6e13d450a8fbb093e1c1c38b860314521ae460d4a8587e20da410186f309ea071498b473782760114047805b073e0fc402e805f124a155439b9317133e0a8c09d8045011e016c1f8805f121e001c184890d09ea1bcc5568ab306662f1a2aac5550275275e849815e84b7096c4eb84a115090e1e38b865e86e30e1c1b84c159d5e124475a4bf9a676145c60a47e186521f82185cc2f0d9e0c2a3f0c3191f391d0e4d18bf317962f94389810a8daf3c2c6488fbe888714a4899803d1c6104ee36b838102761b5c1d08fb2827710ec21f874302762fe42219413086a49f400287e110bd110e3a1813b17f210d422b927d000a3944675413b82761b5c1c0413b8e8603fc5fc813b1f5a24bc5cc84150faa1cec2df84431cbd1d0e5fc84350e86115c36b83811f5a397c7dc8faf007a14a420a87cb0faa1c7439d88271ba200247ac91511d563e0c3738faa8e872fe436b890f02761d0c0378df50ca23682221cf851ace110a6d0c3811f723c241d48c6f1f763aac3018329058a3682675cfad1e123ebc7ac8dc516c1329e7848eab06323e6a5fcc6d707412bc6a13947e85f70bec1b540398072010401e8e34935f2b94575846f12ed25461968f1c827710fc36b83810275111e6758eb28277111c36b843b086a0e8409d44478876111a479c8f31e3116764df89511511111e36b83a107023eb47848e5f1f622e6404b8b610faa1cec76e844701fe3b7a223c6d707420e047848fad1f663ee45b087cd0fe21f2c3eb871d1cbe3ec404b8cf917f210d47d7859d08b238b42238f59096245447b184650e2e11c46538d6f135e2bc276ec6d707020e8476e80ff1f5a3c2472f8fb11732025c5b087d50e763b7e7c180bc9dbb1b5c1d087431bea197c2ea83811d9f0a8c4474ecba5760af2762d0511e153a66233846524fa07d40ff94809d173acc1978ffa91e73ae41979008903f207c4794ddf9bbe0a72540c50f150246ca6f6cf0912123ef26f5c3f11d31281e8248e8b035a3b821bac38d06ea281a642cc8513b131a62e28ed3030e330a25ec4bd0e090dde1bb837a851f0a3c6344b9980862e626f4c54d1e1d377e93e85be93b3116c2a98c4e8daf10ec36b82c513b137267e78ead09463efa6e2d0d71ba1276636b83090e8610fc4378b9713b136865958b4513ce198c5a049d9a6922aca49dc5111275273e4e783c113b1365e7de8eab09463eb256acad515ba0f0457c4d6f9f5a3aac24c8fb49acb166ca464b93830e529a54cc22102724bfc148802c94ff0af42cd868894e329c454c83c114fd299e5c983bf14cd35260fb81ce9a8742b47814d29916a11aa68bc89305b900e673180391d5d30fe7898c891fa9303e7368f1905623f2a5ccc03d1c851ff67858c571f7d1fae936889e8daf303c1cf86d70fd60a8c00387fd06121d0c21d843f156632bc9a2941303be2f6c456c2eb076a1be453d47eb8dae0e7c3fe80ff06121d0c21d8435087e4d14a0985d5030e4ec40028c3f003e2a3c4568bc506620dac37986f90daa1fac271844c915b061c61f80ff06122e643f546d7873e1ff43a1843b115a1b5c2e68dc10546001c1848ab3195e4d140ef93b117b51b5e45686d70ff9340e24b8f14995f3c2c6448fbe8daf0af42cd87430b9e141436b91b2915b0e7c1ab83f1195e1ff40c38cc308761d0c21f88ad073e4d149d880ff06121fac84b92b28fd7007c3f58cf197b62aca664c53f0d923d4a657c7430ba9327689681a68ffb1ff4607c43b0a26303a5e3c92918f12a3e0788c891fa23f4c7ae8fd5013a3e223feca8f073e10ec21f800706121d0c5e382a315660af42cd8c790ffa323429f8333291a1b3c3648ed30585323619f848b12511ff61cf890f008e1ff48ae808f0df21bfc109936d1bbe35a263ccbf515ce15ac5f94bc78e8617548d3915d178e14fc36786a9185b230460cc01f14852f1e3a185d5234e457421d8bf9122e451c5e38bd9925230b2559cfdb19123c62514ca2918322acc5ec4a8f873e0d5c8a883f10e862a3c15e8def0b363d8c6b7948c98d72f2c5fa8a1b0cc62fba547c3f10baa1c5c64c85d30a7e37ba528ca8f12da29f49388a5089af141426b4c0f981e3eb2634c2470a41305e7d68c891e11303e1848f091f063222559cab3182d26be2b589af08de303a616c01f16612a8628b8aa097f300548ad4bdba2922b4c2b588d4978f243c1cf8f411bc20bac19f80470ffa023c37f926c972f2cdc557856b16711ff68a887fc87670bac1d947fd921e011c04788cd0ffa4e0a44acd29112928b60038a2c81730ca405c493784ca24da476c3d511d92ace1c891da91d31c44474451d899e147216dc00705b51bae00386ea94af08145594a3f94ae) (ReplayFast.packedGroup 6 0x38ec7428e868d474074a758a7c834306842a982f10d452b767dd8fad1e1224b472f4a2b90521b4a462c715118a1852509ce611f8a040c6fd464b8c9652f24c3cd0118ae32c2488c631067515c627c90df137511e600a937084fb11e413e8570870b28ac509838513f115c628985708b03310c1b4457188f215c413e8ef5130d15c623c85fd1b9e160415185708b0311e46e7807f0bfa03648d38be304fa39da23cc5850a262b7438c807f0bfa15e42c08b6315e6244423c4af396c609544bb49118c1651fc56b89308b032b743058567298e10cc57982a312221602579c53900fe036499991a72632175c2cd8caa88f33eb47d98fbd1cbe14cc23c48db91b6307a56ec719000e09d456e838110be15fc65f8e0f0c292b76015890d921a2b9a4bccaf712f22b749c38af29c5b288c4f78a11137e1c4407288ec9c2f26ac4cd839112cd25fe42d861492e725fc4ba83c112e5384e51c80b712ed37967e78fcd0d663f226d6ce031e263fdc5178fd4925f315c72145719f5a3d647dc8f09125e153c2b8458195da274c56d8aef0b02305a642c0b1190935ce7168d44950707348e34a659db23b0c76b8ec8937302dc4dc8a65137a0dfc5414c5ba19610524c3c07f0bfa384c62d8976917b001c38a88bc92bf260c4c3839112bd316e70b8d730206384462d8de49ae736b473a80371ae6395270bce17020639e26b9c54f1cf235cc73a4e77955e2b6c1eb8aee9c27384c81690251ee6316c73b4e51a0961fbc8084e0f86ca0bbc42d47718ee24d725f1d0211c1e406c7b8803718a924e620a89391ae5285e0038f510df24a02430c8610cf528265f18a1707962822718d317049938b6a86883e93a3034406488cc939f273c4e84d3995122f2c1df8bb08f532dfc5448a1b17ea2f2c5d881410f51333ea808486926351fc1fd48db92620e3446d47eb8bde1faa14ac29501a9283e19d8ccf0681169e0aa86da852b029c14a85a68c6b17bc31a49c788fa411a43dcd391e410dee80d94e51e5103f607e909286ef21ec4e38a17077e283a05dcdab017638121bac37b06ea0dda6faca2112ce37162378a189b6f2a2405b89a29b433e947d54b3f839a0362559d08315662cfc7e74d6788d603e48d64cf19e26380c1308fb296c72d8c7d94ceba66e1482617ced306d1307e4ae897d072225d260dcc371ba52fee2ac8c1e80bb01747d64be387ae0ef45074bc79da60d925d5ce0b1ba60ad46d54ba98d961c125d3c5290a5e40da5d1d38f17a10dc69cb830686df0dc41b74b97a0fa46b25bcc0ef27a92cfe1928f0a95d34e5c1824ab3a1063eaa556c8b508c92a9672781ad1d450e764688a77154a15ac1ce4a93a97e2f52530c3bb07a62eea1cec39d17560f345f147798ef229845ba4a2997ea2f2c4d18ae714362fbc3888db093f727ec5144a7197762f541df8a9292af255c5388bdd079a2e9a552c8d114ee15ac5524a85976e2f44540c3c1181128a629f88930cb617140b0499f8aa612224abca7107b20efc5de490f9b6e534a486cadb13a62ba43ee8aec889f13bc22784e691f3266c2378bc8917b172c45e860e91af3264344474382d62e8a2aac669143905260a48c89207240ec7bb809d1f3105267988eff1dee027479941478292051c4df43df87be2dcc52d83d917090c5e7a183171e450f7e2aa8bd507be29f22aac3d111f1105e3a18be5134611bc5f9439d954a2a0a1acc2ef2969058636486c31bd504ee83d916e821f0d647dc405b887e016a06dc22b0995023e1948d36810711f452b405b8876016a030c6ff1e95016e02d838102760184047839d1f7233e4086810f010601fc0228f091f56036c0b088d71d55036e0038fad008633e40d281930f5e080c08e8129251a4e5c7558d6f1752255a030c05b0702023c1ce8fad0aaa267c7dc813b008a33e448780d500c224347558fb7093e31e2047c0db07e20d0c02d813b011e020c087810d019e05841d083811f723eb475585290082001c7d58889251a4e5c6b78fb51f36105c18a8800811f016c04780da92a33f141948f1291cf254474a408f8276011404782a307e20e841c08fad262e04ec022808f00be01844868eab1f6e127c2f88c911e11036e06d805b0aaa020c003813b07023c247dc810d021e01fc1f8804511ce05847558fab11af0ca45c18f091f5a315c60b856b16f1036e1d0805b91ae016c04180db1452217c003813b021e043467c9093008a1ebc0ad4a29873e235e06d80070276016c086810f010601141f888e727e5198e020917a86bf4e5c01642ad80fe175206dc13b00b6043408780830612036c15182ad0e6e001c444928d06be217c7d68d6f25da3c221afc00711120bb419c42ad80b604ec06d80c7019e0434087808300fe0c24022806f073e0fc400386c11112080c0cc82ad054633c433142ad873e04ec02d80db0106001c44482ed008a031c360833f0a7e0ab4955892511c6196a156c53f00b601fc54085cf185e04c636492be81b7016c041813b00fe04c4156835f10be036c7d58fad06720c2402283411e1214fc62b8b3f182e17c47d292cb014a378417888d686bf1cdc09d810f00fe01141af80db8276011406d80a50a263ee46b58b9686bf001c03f834106720bb4016945f06be285666485d486b3180c7dd42ad80b6020c098813b021e01fc1cf83f10276011403780db1e5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37ac76988e3057a262436a889f086613c474c8955051a0b4c45c8134869b02fc29c857d000e20a447187170ace0a8c1b683090cae0e5415e86d509be116c219834d11c2248c179818903f652d4233813d097a25ac3e38b9d03021d5c61f800110d60fb46a9486b96a611bc5ab47c7933626ac37689a4869b02fc219857d000e238c32b853910521c5c36a82bd09be116c266839504a6159c151836d1d3212f41a6833f0c6e24a47a0434d92d6001c47186570a72159c1b6813d0662351c73c8ed9069a39f43338a1315a627b4434886b0ebe1f1c0c094ef27ad31f605993e906892bbe3348e8485f30be469840f1951e03c4a7280889553313c74c4a39836206cc71c42fd800e313c05882fc88db497415e8d69113e11b24ffc65705ea321a4c7cfc51ff60cac78949899da60be49d6489f98fa313a25eca1912ce28446bf8a2088db02a423643c7a9ee3a921ced50504f10e5e06f82d686ab055c853430b998638da123cdbd063237da122c3f1072d041636b8fcf1f7e125c8a38fc6817f041405f8e1d047b0db4486410584f202fe05f830b19c502fe0828953017e0854a1d93a0817f0c2c11e8245017e0aec55080c904a60a8c8078d1f048e1b5c18bc3c716fd091e1238eb70ffe388c8a683171e49091e54184e1090e24a205fc245034a08f418582a3201e1ffc77090091c1a3f7c05f8e70848b08f418582a306da403c0ae881f1706110420f898f13124f44792423d9e6a0416122823d06160e7c1238d65020909161229187057a32f409d4245847a0e84184839f1bde09141a7834306aa0c2c15182bb051612f42cd8aa10b9e3d248a68523163634cc117877b02360e747288aa914710e76468839d15de386a1aac23d09de13c43d0839f07420d5c1aa8def113e3bdc15e489f8462086c145828d05a20b3c38289ff0406424c659423d847608f41cd44bd85760b4444f423d8616338c11f830b020a08fc11d823d05760a2c14682d11e8e0c241518aa10ce612f444f8f4992ae32ba25ec231043612f409d4f47857608fc11d82531e8e0cfc028848b06be13c412d4f4785a20a341518aa10ce64534118821b027612f47a2cb1b29ca3cf67eb8fdf09263f6225ec4ef097904ee09d84409d43255c36b4db58b7e36d2470c8e123f10c2e003830b0e2e0db41cf84411d423cce70e890c9d4317142e6916f1d424c6c2fc8dea8b3b3cf4758446382c20e7a230cf3d25350c2e2ce82790462086c15d800704a61c5c2e285cd05463ccc79a839b201e090c1ab8a0110521c142fd91a70882057423084630832395484a830b1d623ad479e8f419a721b5a79ec49525993cce8c393a08b3b3ccc2ce4f3ba66a0b0a3d4c9290f51167600387170b8a173413c823104363ce41cd900f04860d5c41488e30e0a17ec8d3844102ba118423184191caa4b8c31588c10b3a3ac272ac0070e2e173476c8e5509e22a7a79cc2791e6b3b5c2204f33800e1c5c13c82bd047608fc1cd8a4d1caa137c220845b02753cc601b80411b75227e44f81d69e5f3c347ed82651bf93c9678e8f2399123f7a110c5cd0442267c76c4eff93fe15b244fc15502ae227a1afc23104360884167823d051a0d7a77bc04b0b4e311c06a4ef1819203440164a69867e29a44944a4d8d861b2432b8a4c8b4f08c410d85a69daf3b5c4394315862a1f847834af18d922bc43304c6998d20e7a776c46708ca03e4a7e4c11a29a351c2888c109dcb4c742204ee191ea30fa76fd4e51fa13b7678e94e51fbd3b6647188290c713b5e1ca931c9a6334c471d4ed59e2653947ea4ec9847609e267ec1fb03ea073a17dccfd05f53b0e7898ff704ca380a75acf1729ca3f62662c0ab0ca12efe506815f104604b41b542fb90a20b5c0ff82fb01bd1e9e6158d3108a50b263d38bbf198a0b223d3ccc50f4e2efa2fdc5fb0e0923ae07a88ea9d472dcc53e83c517493a866e0895289831bcc2604b91835a3a825c4c66b19752b8e243914715c64e9a526c1a711c527fe0e481c30405263e5c189f917162e245ba896b0e1e293495b498996fa2e443ee89fe92c325844c487dd131d28360098a0c8bf7069c2fd4e87889a1944919805297432ee454883cd18150d365dc8bfd18060d345d04e858e1e4d9c4f64e7d932626644d3834d134914365448b5513462fc45cd8bef299e03942864e7995122fcc5e58bf517621c3c0d54c6987e217346344e778782245205fc103017d39d699b911c9cab001c2e688290da938de00385cd1c6d38ee411836a9c471ffc7114e378daa1bec73e4e2b8f1614d429590629c473ce4a72904099db2fa4600846f134d327664e824c9637388c58d8e2a955333b455482651c1d386e7128e2304ca386a6acc01d1ab1389ea1c92b695df41c47134a39947213545774e2b9e763d0a713d0590926418a711cf491e8a3cf270dd07320ba125c8364e0f9c56388c2498e2698b70ee45f243c7878e2f741dd8bbc983f2fdc5e583c117612f8e0cb84c48adb00442b64aa996363cba18bcaa9062e0c4c19594e5202d0c5e18b8b1b893a12447a347898f12341a58cc1491e692aa65548f4906264062534ca6925fd1a862478b1909190ece35083b2957b071c69f45b998b616e2519cabd14660efc55f492b9de2386c77284971da90ebe2d183af12562e3a58ac41309952bde58a8b3316360d3459a4af39c6e) (ReplayFast.packedGroup 6 0x10ec13c44ff9be2395c0818f8a86b328e443f42218442000c2a0924300a23b2c1d0839f2772150420e80132486001c2e283591da637bc6b488e3112610bc2b2437796de4c3c5bb42218006150420e804904f2490c1bb839b0476090c765839b06ae403c110800289c7297c4db87dd14b1105e70381031cd508862a0841d002a004c92182bd044235a21bbc0030a82490c1bb8eca872f13446024377800601449218541083a01241ca8007002209e415e8015067e45b438b82310436515c0d3869f05a2404a16cc33124610b5e6a381971821068621c800283232f4c60383b917d904d67018f131fc250447fb40519b32000e028800301eb09cc02d40f1aa061b5a039ce2b0f163d0c2938f3e8007014403988d705b203c407a8c931aee016c045808529821bd44aa800709ea07d410984671462000c15e40f580a201cc16c80f100b6094c13685f90b2a523455086fb0dea0a8c27a8ae303ea084c16b828b1e8a3a82078c2d90dea01444aa800700b609b4042808b01e2000c15e8a3125064c62001c0f50df6000c64280b128ca22ec1cd40f5a4ba1672078c05100b609b4129807305b21654a46895511ae0a8c07a82bb026a530423380a101e104d602d826d04a62554151937901e32a0c07840f580a2016c045826d04a601cc16c8595291a2a8400388d7054604d4a60846703ea23ac07a8edd0ffe0c240c88a8f09ce0684a32413580a2016c045808504da01cc16c8595291a001c1cb84f100461c0c37f82bd05a6522409a90930bed0b76023933925aa04b431c41059846041216cc07315420b64935805100b6094c15187ff1db90b660398ce300a2016c1ca826d00e62a841bb833f05b2066453482a300a2016c12986d700e62a841ca8199057a0c24042826d000e235c60f82f109fe2a3a0ccc59b033231b418342d9867e022c042825305460b6416e82bb03322a6467e840b92523a821bbc05100b60c24136825300e62a844aa800711ae01bc1b6833106ee138c129895500de0a8c15e88df0502119461f8caf1dba105c6ca89c9229a1ed4435927115010dde09e830905460b74467840b195e3b745428ba113920ddc38787f491bf0af446f80b1025a2ca246fcc850579237624c8f14919312647ea47b5a0663b7465787a51e1a3e7c7eb87b51cc508ae1158b148cff1bec37f833129ad17de19f839a872f022c594828d072d16766da894c89c7311c236c08b18922ca20ccc29105e22ca205fcfdb29ca3c62055c62306364c1c114407380e6235c2e680510546255400391a700b6094c136808b010a02ac15d8a3101aa308c05f8c4705f6509c07889ed0cc102ae028805b010a022c8d3895508da014402d8253000e1c0c37d86f50b9a01bc151836d057a02aca138ec10b7e1064243841703321b5475a8661066e1672055c6fb015511b62fb805b04da49742e680071126021404586ff057a0b4c2df828d083211b446f862d0736208ca41446d8dfe395458284f111910bee47584ff08cd02fe003889326f20e5c17d80d513fe0e6a055c5f5057a0bf42338e99028a23aa039c71711ae0144151836d12aa469c003805b04a609b4045808500e602fc1cd830901560aec5188a8e81570c248d389550e2e01bc15182bd050216fc20c8c3f130e105c6578ced199e02ac76081991d6a134452841998d9e13c49f989288157469c4aa871723f20b74569914903ea1c3c47c84f512b6299c1ff84cd0f8239f433f8dc480e702140458955000e17142e6846508d6066403981f5015623ac6119319214a138c46e81d2833309b415e846d0d320a445948145033215941da867116a70bc41cd4a31800e308c27f4961a90e449c441931892ab023402d48d7886a01423bcc717257d0c2e74a92ed1d5d02fe2e285cd07e23b4c0b0830a80a30a8c05f853900a21de434492fd0ee6166c1378433022a48ec06791ff11ae0b24472490792c226323d2cc891a051de605f80510ef2084c344877304de166c2cb8aa1000e0a8c94082bd0192034446b839b07e2208c3d284f50de62efc1b581d303f62ba23d2c68907362a842cb853925fa52c4243800708662ab4671856706da07343d28353103e24a45c348d78d12166c29c92fd08661dcc13789ec8f4b02cc27781cd068a235a3bcc68919c61dcc29c94a70b362a84649825305460af46118c7d27d2451c3d28105820a24a43bc47a5a28e09bc16c800706da0e5419f906905be241c227825b0a1901468d380508a2b2efc1cd4051817e014428a87170f4a085427a8c6907411e9605f85c500a21e9438b85390ace447486893ff07420e7c2ab83f1198613d40f992ab06623adc51447a58a2a14e4231c7a508c520a638b83f31a2e330c1a6c1f509e9014605f826f0e2e171429c82a30afa014415d800710520d3410a80c7237e50ec328843312aa37ac1cd89ed86122a3a25ecffb1faa24247f9434d817e15f4028800711c60aec137871705460d3425e86cf0c5a227e31387a985860e6a25ec051017e14e42be800710521c5c36a82a30b8a0aec471834d184641dc26f84cd04de0db41cd898909121ea21a6cc230a7215f4003882904de1c5c1848657072a28c436a84df27d24c642198a691a7205247e24051822a02fc2be800711c609bc38b85c50a720d341cd8ed300a21b3c31682c280a3001c0ae80510e2e171429c857d1052)) (q (ReplayFast.packedGroup 6 0xa942cb4769a62e28c2375c21f14991b6e03f8b928daf001c68b430386062c8a07cc0f90ed1167e0fd8b8c851b167c146469f872a016a34cc2231a210b9e18e82e68827104c51d46898e2a3e02337c22319c9190610f8de28c4b088c71445f794d620122cbc3130c49158e7be861289c717742ef8776897b14e4234c57d0a410d661ac8f0c85af0b5c284914c87bb15f4220856304f10f0e772827883070e4c0c143af9e26315c7ea43599f7e0ac473142a7886a0a9a181c3cf07860f745d642e386b2281a153c43304fd0676846902a8323084c37540f182762392054c19d1b3202a40788d4309ae175402d844104d2469c2b68053085a1f7c289878b1e65052625e8f1282771a8c66f40f181521754134819d234e014c3ef856d01b2245c38b8d9904a603c418484d7032204ec58284f50daa07d42cb869908d23c0c5078de1085a1104136801f029104ee054891709ae064433985d504d206748d380530fbe03646cc80f1000e1334278813b06620b8c6f0801f054d0b8e02983ef2296280466181fb21de22a472c8278854f2bdc598427b803e2a3a09dc2e31df6330c02388a90275064605485d504d206748d380530fbe036448b915f0e2e366412980f10612135c35385a9000e0e5419d8efb05d6011c6f0827f0a7222a42198e29155a09ec0a483031c960a9c72388cf1c2e064405b8391137d09ee06c8c410293337c0a4413b91f204ec13d423f91aa2b6c5728aeb077225da0cec0a9047e0674078805b073e350c1b68def1e650c1666d80d924260c1a11fc19d01e20e5405484d7122e175438b8673047e150420e85d310fe0fbc64c423f8152245c0ce80f1072a135c33985d504d2121c38b91a7067e0c14042826d011610d427192f30d52166c22d823f0bee0ebc37d8b0505a621642789396875f0ebc38245f7a5e642c43b944e381b22f62182c0d9122e121c1828bd90d5214e49e64305867e0b7c48b8487072a0db418286a908b614e483d8f38860b461c494850c86073c0434f423fa4ba4f54233419d868203c6078823f02b903c6054823f01e20c0c5c180d907420e045bf819d1cbd0c0e07883a1114d0a462fb8f6a81e303c41488b7f11a20db43ee42918a82107400a80a90ba6245c2ea881f114e0c0c38b87b481e3094c11f80a9122e17542d480f105220c121d6ca3f16d242745834291852209a638b84df04d10a465c1829106da121c06c819d15e50c1606c8a5d161a26345c58b751b6e081c38983d50f2e30dc73d4291890e1fdc401419d89c6241c0ccc0b7161103c605485d50e2e03c427a80a9047e207c453900f073603c42ea87170f6a3c0c1a9835107e2094c06c89171986137c148848f033a24a400f8198833b207c453839b201e44ec17b819d075903c605488a70736207c2ea87170f6a3c0c807823f01b2245c27886d50d2e1a64247830504b6008c58e8de1003e03c21d6cb2904f10a461f8828d075a2ba2146c2d327a90a1e0258cdb02bd08fe0548221a34e17520cccb1d0dad02a611080a8820b3cf46448b1a81530a1c054834106120a8c2898992815304141098287000e0d040aa823f0152469c15e8aa110520a4450740a9857a166c19d834107e20bac177828d1ad2066432080a90d12080c1ad827688db14443379418847f169c064846d04e9066619d815511c60b8c2be827f04ee090c11f86db03320af2143c221050d22fe45f8fc493db2d8c4c549b79ade2dfa4cec23104361b6a143c2870fee2acc15189939b32305a414cb2910512426118888fa92e09da143c9091542324c08282a30fee084c2db8ae10fbe264c163888f05763c247de8eab1f620a1c7c2488f99fa28b4447499384260a8c4c39243111d261e5708ca292db2e145b983c116d525361c0828d13f924268d3810491bf016c4b448db92d2370401542c1810a09040b982c091af3a3c1db428d851a493c9f392510df21bfc2cd85831bd5234621c843b04fd230e7078e249127386470884971c291dce5e18704851f3b4c4614105851e04143b988930a82490c765489384420a8c1c0815d111d1dce14781050ee608841a08d9906823bec025915d06760c241518969182e217c46d82eb11a2284a1efc3df1c450416449815d04420a3c1518105105210ec3fb888e820b224c0ae8253051e2a841518c232486451c082489384420a3c1a08efb0096011c414414996320524a72903c905329fc13f432da046406c7948909203d0a36927823b051a09d41b4808b10450a3e46b8221065a0d042e685c5000e3b4ca278053238e522c6b482bd051e224c414432d844205743fb832d0fee08841518b8302ba2dfc2718fab1d56223c0d692431cbd235e46b82210e2e0d0477d833b025a4fa4023916d0daa137c5518b631346264c4d3896d12ce26ac46f89a4865b3eac7de832d1d5523e6220931d04f5235e46b89fd02ba088476748d7844210ec21c924304fe27f45b1896912ba25f44ce897b15ce235c4b847dd8fba2e0a46fc47d0cd6295a3eec7dd1701235e4b5943686ef2dfc5c183770fbb27dc3ee8b72869b119423386f50699233e47c8bd090ff005402794ca90d711bc5f645f5885217d423247b587e20d4c64c4221800610e4110478ba0f621cc776469f93462fcc62d8bca8bf33c9c01645f79d4e0cbc779409d9f263dac7f3809d1fe116760198ca88acb) (ReplayFast.packedGroup 6 0x8fc330862d10ce0a5c8c1924312d2075c7d58ca714650a5e03280db0d9e1b0c36485cb01f20fcc73a81910546016c4b483de847f172c367853f0b521bac32b88e124ba1b5c77a885103f607d415d81d5047d064606d80650b96000c07c85c50d921b3c29f800703220c041cd8ed304763cea0c8c5cb0fb903e6003806501b60bfc0c880f90a7e171417c86c90d9e1984316829681f3019400380db0b8a064436186c905fe0f8c25e862d0c4e15f417c89fd0b9610fc13a8d5d04a217ec008801d01f2057c4ec87a71f56329c8d3837687c709fc13b8085034e094217cc5c50dd6195c25e82768323036c17f80650d921b0c2e285cb0d9e1a9c29f863b0546001c02d88db0e6e39d40c8918307c63b4c17c83811e123eac755832915810f8e02d885f04963c247d58fb71f7237e47558f590a5637cc19481b112321dec3c087230f221ee40bc8d5517120f8a0c8c5cb00b614fc46d86cf05460f7c0c883811e123edc7d68c9109221a147da41918a7e1714769816100b6172c46d86cf0dd6195ca27819b178e30bc45a8ddb03f233540c8855f1d62118457343df90be3c247db8fad1922124424f8fb5242a3aaa17fc0db00ca172c001853f000e0bfc180839b07e2490c20e817f266a2bc400989d91ad2452c0fd842f08cd0d567898fc506523aca180c5c50a7e1bac32b841d097a022c13c42ff81b6172c00180650b8a14fc003839f1da60e8417cc53f0dd64ebc921899108390a5ea1289f4828b008c0a282a081b7036c671806482ff490c15e40db80ca14fc06d817f0b0a1834305865f25e224c40f383f307e244fc0cfc43f04f905fe032865f033e036c2e180650a7e16a413f808b083a09dc118808500de0c24129863b0546001c62187f90a324c149788339027a1c649d487331202176c1288191208a0a3c4cb822b02ca07cc27a84cd183e305c70b829702fe0b0c602869117750b0e347868d17690a5e1fa820b142105fe0bf82c317fa300c14b8a2285870b0c6028a2517fe23a45ea42c38e121aea0bfc87710e21d6c3cc817f10da27ba0cfc065033e197a0f3cd990671067e06d8065033e14fc6cc8c64833f036c02d885881b701940f38065033e197c29f865b0c52189c1ca93050b0a094c2e182a301b61c649d48733249213d448082c303e2064413c8923098e10ec75884611d41036e0038065033e197c29f865b0c52189c1ca8309260a16142e182a30e324ea439984f1120206441618279010a022c21a92df01b6139c4c382bb151d0b0e1369463193e0f0a0cfc065033e079e19b865e833f067c32f8064833f0194003819f0af2183430588cb060251fa0cfc05b00ca0ccc2e1853f000e1c649d48c4303ce17b42f7862b03220e7c0cf8213266622cc570898705f2034471d419f8ff21c640cf855329220ed20cfc39f275217ac2f78719000e079c621819f09ce0b0c17cc873193a327c220419f800e2c540fc819f124a38c46b44191a202276a032c0650b9602a20abd2ff0486226208bc20f232a041a032c117015217240038065087e310c3fc871927521ccc0f3805b0bd602140ab94490675055e03280a900b6022c042811704a610fc9d485ed0e06001c2e4871903ce310c3fc873308760a8c34f815705763b040c8867f04260d520c8c33f0322122c179840a82af0194054805b04da045c21f93a90bda10d421d830905460af465e8a8e820b0e7c13e4069898e333426180af245e1142032c11700ca0cfc1a080a9000e01a42c2857911960bbc1cf4069822e019419f834101521724003871927521fe40f387030bde0bbc1cf82790786327ca2b4065800e02a403285791196182c30685850ace366408b83090b861724151806900a6471c17f86312a020cec1cf8ed3089e04145144069800e02a403285791196182c30685850ace366409e81170612170c2e482a30b52055c0aa88b32492084c99984cd039a070c6a3806906da0cc41cf83f11da61fac6f58b970d0e0dac0b28a2905f23c943d28d2685f30be450989cf041606043ab881715da1d6457f8afd10ea2b6217cc97b12ba25d4376897c80d30cec13e8c7b0c4a2e3a032c0a91b324ea42208703185215b403280691dfe492216ec4171fe9045e08b83a1015216141298117000e310c3fc878b010a10ec045826d086a2ac416e871907361ccc48082f907be0aec65e88e505920324109842287bf0a8c0c883de8f1702a42c28007022e1fe462185c904f20e6c9d48733201e090461488b10882490c20e82bd002600544cf9464822f02a408b838100b6001c414827d0462086c38c88590af2182c46595010c620c8443f8011003a057c3c5487f84fa170c2e4800729a246b4769836703fe462415d89ec90b3310c3fc873300f520a69218d9908722d8c453896912e1190661493a8822f02a412985c90546234432083df0b0a1fe4621827f0116021400380c90e324ea439982131202045a320c8d104a60a8c1ef82bd015216143fc8c4304fe022c0428277000e064c38c8733032224040d38ec10426283432048059ffa125c80247df859e3b023eec3a113f60e7a161c2c3073d1d6638489cf12e62b5410581810c8652743ac479798ca0d02214c4291a511e2e4018b7e80f71104439827c80171cbc005807a8bf30bdc2fc4773879a2eca07ec05301fa056a344c3f10d11165e8b48912854b))) (q (q (ReplayFast.packedGroup 6 0x131c1d88cac8787130c1e1827b04f248ec807839b2296207c1d6859c89870f0c13d82792476021c1cd900f0476090c8a5807f0e2e19cc00184c2878709ec13c900f078519ce20e92430c83141c8a943c380fe0f0c2ea807f2486000a1e1c27b078619041b1859d8686094c7ce8dfb1d5a3f3c2ce8f0a8c83001c04382bf04f252a4764923b0d3627641209127111245bc220841d0a0e2ad466e43c3873609ee13d91a7022a0cfc13d83c3072a19021e1c3950785190603f92430006135c1cec2150f420e721e1c2150c824e5c67a80ef0cfe0afa13dc33f0f4209ec13c8395022a505491d859704a214442878215078616dc992886309de19bc3528ef88787505408a8f2d009a0f0a13dc39500fe09e408a923b0d0a0aec5508c930ce6094413d934a8d0b0afc10a867fa82a045413c8087073a2c9c337850f19b919ce2a080028cc33fdc7898e0307f23f82324c02305e23782320c71722da1b4a314cc0b0b66301a2fdca431662134459a45eb96622cd42678b3a8b931adc638900a8b87400c35a90048b2b279459742378a9e08da2b0c93b25c90e7691d839c8a1b245c26b8e5c8a071b8c33e44c7a7aa31cc42944c58a622c7c46c44c3800e15145154495800e154c6418b1489233ab47e384991f7d11d646e8f0c88e33d3c13f42f7800e22ac44e8e2f05ee4b6a231cfc71f923efc2818fc2878f0f1c58d88c322623fb402b8f7e88a329e4832444f86c6207c50083ac889b001c46b4423a05224cc76340af815e11421b1c64906c50f7e7858fbf11ee30da1b1c3df12810d661b183670ac245f217fc5331b490b7e29a90f0854b309478d85251e310a462c782a484f7001c491913b2482324c29042738eb6203c8d493cb256d072e5308a92813f3a7478c406981e610d403440898d9e02a2034c09f01e609b40248069011214fc63b86c90d9e4cd427a81f70396227c33041cb98ee0e5432b82fe811302a4034c09f01e609cc136800718864ea438c80690b8e02243679335118e1ea2044c04900d2027c0798273234e171c0038563275217b42f487f918861ccc38c85fd01160214136808904d20e6c2268989027647ac47240898e06094c1ca80890da901a604f80f304e64ea42f480491a7a01a2039ce651cda361c73140698092438c04f80f304e6310c2fe808b04da094c003806907360d0c5df80fd125201cc5bf40fd8916451c0b8948280d3027c079804921c609cc9d485ed0bd21c0c3fc8c430e661c642fe808b010a09b4129836d000e0c241ca8089249213d457180d903e201a422687fd04f61dc493a83b500a60b7c646850c81130c242788089191a0b6407e81cd269e3a1c8f5827a81130c240e580fd039a02220e5c309067e325c0e5808986b22cc2039c07301120a442118839107a1e443e98d07123a3c3a211c29126ea23ca1acc359181e30dc7878ef31b9a390a0e5c0d9039634fa20bd03f19f5102e1898ea8832314fc0c843f5847649721e3cc571dc62c6c8a683c687bf2a1c53142ff89ae19cc66440f387be14fc07982ff009206421cccbc11af103ce1cc83df066e027c1ca86570d9e1b0c364853f000e0fd4287859b0b2a14fc024800701e6036461643f5897a14840d3827881e7208407943df85fe02a21d9c92f1cc50e6617f823e86ef115c23843579d5a1f8478542ff8e320bfa180cc1b1bf90bfe04f858512024f320e4c0d900962af20e1c5a1098903c624e84912001027e02d81c3039214fc0788007013e1d54231409f83922f1404f4191922e198204fc1c301e201240c88cdb013e03620e4c0f10151070e11f80f1874203c40e180490b2a14fc00388c70bad070e0788049000e07240e1853f21c619720e4c0f103921c5432b86170af22b5a17ccdfd0206398a131c7710ff90726078804902e7438c73f40f180b6012407885ed0bde182c2208c2922de006c4898e1d24ea007c55740f182e603c400381c38e2a185c2bc8689073105ce02d80f1000e05cc2bc860b0d120e7a0b9c0f10e2a001c2208c510ac6185c76b839f124a05cc61440f180b603c2079d0130ce63882078c3a101e610cc0e180f301e2182c30685790a7201247b6859b0b32285c3b888e481e3070c07980491eda166c2cc839f076603c20e1c0f30c1a182c0e180491ed9070e118821b0b3632641ab8bfa81e70e8407992490882098c079839f1bde1c6427a81f103e622b419f848b04b6255c6eb8ae681e70e7c220804905f2070c19f8def05d61c643da80f31c3a19048f584751226007a0e1c39f07e207240e188f10c810be61cf844105f20cc41a7848b1c3a24a457342f9867e098e2b68640847f01242ea409f8092245c26b836d000e0e7c1d083f1015218ec3678bc50d86027c66491a506ae1a8470e8eb108c225e20c8c049015214fc36786a902c323040eb8c1881f3256c4de40db892a409a032cff71e26098c7d94049800e019429f80db01f20fcc0c8816105f219846c2823f02fe1074168804904e908fe003819100ca036c0b082f9047e0a5e8d3815c847f001c0c880650a7e036c07c816105f22534330862b0c5a329c4db416180b6036c0c880f907e6019436486c30b8a172c29f863b000e39d411f89fb02c20e04330862b0c5a2f1c4fa82d102e205fc4b482bd241e35bc4bc423f80b6019406d86c30d92172c07c83f31cea0644367853f10be) (ReplayFast.packedGroup 6 0x13a40b38ad3033608ec5a785e3174a06dc69c91490af61b4c5388bcd0bba177a0cdc16715a62e9409d8169080a06dc8a4863b0da629c469c857b138a21742748c3d0cae19640cd8cd506d2133431e4369a4b248441b4463da2922f340db8d3902861b4c538940308fa177e2228bce86d32f341b481f903fe226c5a785e30bba2f3c34b8ba902c517761f484d104d515ee387871102ce2b4a274c513036e34e40a191490c76081427483bf0e2213b66638bb289d3144c0db8d39028618ec8a4820502ce2b4c204c70f198e2f321ddc1b7077e0eea202c169080a04ea1ddc16902760eec202c34106760b1409693e8878b4f845d943bb877604ec024895504fe25a446a43bba2922e941c8813b0092159c3698a7102d2061c2e58ad30b522e940db8205086600145d785e11e9909ae34884e9106506de53e91491a7226fc8478a8a82d33a8c0b48a6f0776296a0b4c3bf07a22daa0b3d14914fa2e941e28b7303160fa43698a7102761a8c003807f0b961c54349899b1a72050c2228bcf09a222f42bd92210812159c46a8513169e191c03a8183036e03943ab875d0032205c3c6816902ce46dc202826a8813452469c8a7d028601fc4cd813b0da629c45d283c516e61a4c38a8007117a15ec2b388d50a261a0485c8182812721740b591490cd62a8c53e8ba507d2246c48f86d314e21c3c1788445179e34e44e286470c7a473c00c875b09a21a44274818b07d21d9c40d882f245a46dc2f085dd0bbe024c39242f18276023602491490da629c409d85cb15a61c3c53e8ba5078a2dcc0c581871422081404682f1072a21745088961179210248df8b4e881313b40b5866b081203a41d38ab685e304ec3698a71011a29f45d283c516e6061c2e285cd000e0e7c1f88ed305e10236046805b011a1b4c538813b0b9623542e688da811b1b4c5388a7d174a0f145b981870276001c38b808d04fe09d411885590dd6086c48888e28da71b4ca3d8a7c8da70f6436f46cb8d9e438c65a46bb86820cec02581cd29c505361308323029901f6132872702f601f2116c535006a0c94130822c80fb43b403e445d8ae635146b092d908ba30c235bc04728f11a9629582651ae51a8639c90d88d3f01fc024468d8386000a2dcc52f0b711a167628c0d11cd19fe83e94d08ce701fc21c80688c9b033c08a462d93a242441b44385870a18b451a8a368c5b2e0c1c88b748bf31c5430745a5859e0afa120c02d04820c1a2d1c6f31a0916760fe8d488b2f1b2c36293370b0d15d6068841c820f083c083424b87e233bc125827c8a2b14c443d450d873622e41d040f19e7a03c440244e580764c4412d44cb84a6237a263c535064a4c1c11644c38a1214146ac8d4c89831c5429d86c30b82182c6c28cea88a33c1c69a8f56889f012416243ff839a07b21efc5c10b8e0a3a1e3c38d07fd0f0e1068669072232ea0f2c6690d1a11f4953880d101e206441781e522b10e765228a4b136629048478a468733166454a4365a37a0c0602d811485ef016c08c415f80061752014c0030589005e00b802902bd0bd6a0283650c5a1482178ccc30ef109ee029833e84c709b402d425b80763c82115c2cf1129070e03f80688343172c00140cb9c8636ac1328e6c80c353ec7ee4051822a032c03f804b000e01440e1826f00c2068468985d5039a130428a40618386505491d826f01960144003804b0456344c2cb8211018a07349b086990f5e4c84717812f0b42160c1cd806106d5070e02880cb00fe070c1158d130baa07343bc41c380a2001c065804b0456344c2ba8211018a0734a0a93610232165c990889d0d3204bc263894503861b6403f88ab26c61b648908b0f167a2d0c3268b468457014406580cf02b9014600380cb00960144137822b04b609ec108944484b714e436d8c2724ee01fc0bf80028457032c00382f100a209bc065825306620afc64280cf0612001c02580ff042a0464076889d025e096c28785070a2e08ac17a841d08a210cc18084e7078d096e3d080cf2476096a028c0cb000e098c02882f7042209ea17bc0cb00960e54131805100fe17540c3807f09ae09e4626944a80a301fc02842638196098c00382f184f60844a23427b8096505408c8ebf1e59098e06582bf2476033c1988395073a1e84287825b873233742a9914b09cd032e0658114834301fc0d040cb84f6160c03f825b01963c0c2ea86a927fa1de438b84e5087214341ca87b5103e113c6e48b7e819709ec10a825b023248ec52791bf0afa160c003825305ea0f0c06587af083a098c1cd87ff05ee3b72131c309067e0bc413143c384f6160c2be82f5042a505412d826f1e5a01341e183631b923ab47858fcf065e0f7a1e1c45104de094c07f83090866323418042f5800e1c5c515425ba37e15f42c1826f04a601fc12d839b0342033406782a32476085452780ff057e0bd466e85a310fa0b247ad8dfb1e163f3c02a82de85eb0afc00382931176353c290425b800e08545278889019e15f42c1826f00fe0c2419f82f105ea04e4290825b034248ec15f85a50b46132c43e84e684b7033c3bc843904b6255c1ef4399a476033400382150f424afc08c8cdd0de203b444e83b50bf22d4a180c30117820e646b6427b822a0f0c8d3827b07360f0c108811926c2505491d827900fe033c2ea80cb04f60d3c17b881f0b3a)) (q (ReplayFast.packedGroup 6 0x94c7b085f083ef19e475e40f98fe64c7a005c32f00150266a67896b01f102560fb809919f2025410d823107e215941cf4099813234640fbc439012903061e2844e8133086c2b3836d046209dc6a04095812a34041f783f319f6335c6278d09013247ac97a829b1a3a318c2c4852f056e0fbc12a8cb109ca13141ec89e481330fcc1f78c4f1a12340415181f70132318c01e80970bba069406087390f06340412a869683ef33ec1f78019090a167204ac095050207dc0fe8345082e02cc0e782bd0b9502561408d010132095420b8cb118c61e4c04a87830e72480c0d285dc8b970e742e58c8a8d2f1e4c65845298a524932349c21f10b617bc23687aa8d231c4c51e466b86224b3a329c6372135099e33c82670ae50f960bd83e48c9323ac23341af835e3b3471f81b31dd5191e73781031ff118f60908fa687d70fac67043898802015c1c4463989621232312c60329fe215a12fc25f18a906be0d781b1035a3a420d7ce81035e414a2efc16d0e8517761f7801919f50bfe17f840c8b9706b467d40038b0e000c26b4455a2720a742a984548b930a0461545c38bc60b32281c0cf1c8912ee36e8502802b12ec20e8013002a2fe22bdc42f24f90a462988290801700fc62592d700161e0a285c0d5188a0362040c099010113b6147917c878f08341e341c981320722274c099112d0f2e38b83ca897b1c6485b44958bde488a234c0630fbd11262928938880b094c46d42fb808a0bea00bc017177d02ae29a80aa87cb0c9c6cf41cb839625b21eec7891ba10f2e34b86d0878b0b140f382bc877f384c55743bd8b0611a2182c0230c92452c6f042bba51610b20f3c21503ce0a3c8df81e7a4ee0d920c8d433139505861de82bb011a161478185390d52094c054819102c242bc0f383090ffa469c00c4161857616141de80a90d9202340c886cf0a724ff435484d7122e0cd40b083050c4a223c15d43bd92aa0aec04685850a7203fc3548253022a490c0989033077a374c786936b00ae10cc78743bda4860ef43fb830918ae0efc6fe41318d9e04c21dfcc5720663fb402b84331fa10ef6921832d9b42354215dc08d0576350c35387150af2182c21c800715ae1a2421f827d0462086c26095010c62217c7da900d1bda3eb215dc08d02af19cc6a1408d8b9602340018093a4860d94024408d8092469c4aa85cd0b8a1a9c049942f077e12f4046830904ea522c32b833b077a2a8c1a0815700323664196408d8092255415d804901261fdc12991a70b9a0a8c04680cd083a3542046c955096a44ec04643bf8092255413f80938092469c4aa85131f56024c1df913b05770aec08a43bf8092255491d43bd8dd6156419d82f311c50eee00385cd0b8a012428586db019e033425e8d851df50e9645a9126871f38240818ff686fb1504647437986f21c4c3868c0886f32f443858bd480430e2c010437192aa01221b7c52b0c0642ac37043698462086c98b806300ce368a14aca83188e2cfa13dc43904f909763eb871d00ae1164224842484972ae4122cde50b92170a0cec245033a40d2122c2452062125c8144245a11a124c8134201941223f2082cdc10eaa2f1a079c7190c210266125825d000e02cc04c8245043608c437e870304021bdc0fb83f10e02012c1cf810504f209ec31c83dd0b0613d408c8521039a0364079829484f71bdc0fb827a820b1bdc0fb810504f7396c27a41058dee07dc27a8245049609741f28369016602640e6827b039a0974059824b0132041412286fd03fa0fcca2380030a8a0afc43e8c59092a139a1b4d2e904bb02cc1258099048a0fc419d8d2e84ab094c02d878e8497092c37b81f707e210ec27a81cd230a014c0ae8523238e0c241cf885f06e232da125c439043608c42b241058e061bdc30b8585043608c41f8843f08720412122c24b06d2091412e821b07e233e402d8cb11a3230d41be836f0a9e24da122c3370489092e1b483f10fd21bf41f786f707e610fc21c8cef049609543aa8cdd19f2335c67b8cfb074a0de21b8c21b07e203fc898885f18750da6677890904350c0e921806885e33c5c73582b520050bbe0d8849f0cc50a3e07782f684d70c0c1358b7d16220ef45b8426b8d4e4d8c1e583d716d10906232828d08cd06de02883a08337014413f4183a72e0dc4120835b28bd05ae299865282d30fa4135416785de11b209dd21f10cd02367d58019836e02341df80191421024e0db808d077e0bc2046c0191415020e388838f1b2500660db8083077e04ec0498049133202340b48167072a21740b583eb22920db40db82050da629c42228bb51a72050c00c87ad01ca039c1188b4a812702340b48167072a21740b5836d036e01fc56980931a72050c207416791aa45242bd80830306059c3e04183836e08141e3416791aa452404181b7077e1d6c432819b1332059c0c1419b811a452404181b7077e15ec1b6807f17b60f120b3c1431a71020e8a4808d05e20db40db86d314e2111469c8bcf179a19a4041408d8276059c04681b7077e2ec48a486d314e204ec0b385cb15a606dc102819b11aa12dc31d83ba833706dc0a1914907221b4c538813b02ce172c569840f02761b4c53885c50b9a05a4003816502d60a3c42e4167a29215ec0db8205080a18ec69c814302ce0efc1c884ec82cf10140db91490c7634e42bd89c510ba) (q (ReplayFast.packedGroup 6 0x1e643e289d300920f9c38c860f2572433c2ed8a1910da51041188a030eea05940f78a1d031a062c50d8027143e282c47789f68eeb29ec00c805b1bad1cb65f68be5211e2f9a1c5c20507164eea0cfc673033d19f603f83448c0b29f44df8a911516423c544410d8e161814432810d0cfa21e437494dc8c0b1c2c42688770c0916be42085ae8a4f079c8c9400b8a4e0994005414d9f66380c7598fd5029a3fca231c3ad0e590c5e02882748397072c2314233862e08cc5ba4721814e32143ba45018f021404390478b806a2c5a185c75d061511e623c93e88f133fcc7599225119246e2396cf0b1f7e3ab43968fc68edf0ccc99a853b12aa403c563435d86a60d7413a476784fe254a0d3c1a704991b5ea728f1a8d93001c42d44c18d861b2426086d68ebb3a5475d82b31d591d6613e859685233c5c7fe90031f1a3f241488fa287d73e9c78d83191d75000600083ea83cb00040f24757800244423aac00110951d3600092c88e9700043b7474980021d220f7c00103dd1d1e00087468e8700043a54737800220c2398c00110591cb624c8c368817102c64d8f0c8817010c01f8eae86af0d5c18a840b1d291a6634c8aa68e531c548e946db838e1b6a392c81f069e229a230c461182a4a6a352cf131fee3f843528e0288db17bc236946704f91c8e2fe82531e1a37a43a6470580fe057a381c04b025e471c4ce80d6811f0acc047470180921b2a2c3cf031eda15e438a8ad70c16161a37cc5d50def469c06c46d3890e451c2708c228ac3016c10887008a8f31bc5b18fbb1bf23c2456e8531086243c402b8fae871b158432f43499342121a172ca9f27821222061c3490e12030a12ac6790a8e0b920cfc433087209540cf436f86de2d7c1b786f700fe1b4c4f8838d16ba35ec3e088650e2615ac9f08b5a86df1be41b746d38df21b4c55d4701822a01fc2ea86fd80f20462119c9f9170608cc5b246f9a37e2d5237bcb510da725543d045618ac21c5436946ed9f5e3eec7d98df91f723c2430186a48dd71d8c4dc89628dc32b3c609831b11fd1b7e524803518391b7613c8ed704fd0eee7268b911e6d025604a83ba8db702544eb4183812a060a0cdc095033506de04a81b687ff02541ff44c1812a13022cbc0950b2d19fe04a867e80a3025402841ed812a07b2238c09508e11b5e04a8e748dab025466746d3812a2562368c0951b451a8e04a8b968d3b02547824697812a4e5a32ec0951429196604a908a8c8b02546c84635812a3cb2318c0951ea917c604a907c8bbb0254478455b812a156a2e5c095192916d604a8c988b5b0254661459f812a1f622cec09510a5165604a8a9c8b270254a2f4587812a54022b2c09528fd154604a95048a53025499b451b812a146a262c0950c6112fe04a888a8977025489441d9812a076225cc0952189121604a9092890302543824203812a080a227c95522a1109e04a8ee6882f02540e0888d038e23c2167c27f012a0fec32f853b25e2320428c8417014a109c13a87970096169ca528129025605141678203042a471a213c09525c2248c45981f103f607b43cb4417814a113c20b92fb084d113e29d9079089e029432f8c8107f6109c4598cdc889f14ec22780d10cbe14643cb858702aa169c31a444f814a109e29d865f0a321e5c1fd8587009615b421594d104f9105e1fd865f0a2e22cc97043f3812a509ca8043e1812a210c150439d87c20e744a7859487e33c64159900687df1be472040818102016a0abc26f02ad0f6e05b83db26ed0f1626691368627050418943b1841228421c3c6570cb214821b9c049057d0dbe10a828e869701248754147834a05740a087ff0cbe3af20a0c1a50282286c0a389f6828305040a18b7e868b01248dd431382ba3ab2170c25300b63872154ce63035a3efa14cc0951a7d0a2e129805a84b30c4c62e4241a4fa0a7412042558bda49f46b3421986de481446c405984b2154402c8043043214bc2008b6114a614a4a728c570f9616b4154871d0f221ddc41384270902341c6c4837305c205bca57834a828b001c29082a10d3a0512103c9551ef507a610381e9037904ee1c384f4821b12ec35e40ef85160ec40fd813a81d73fdc2a68fe080f30254151810d00fe22ac5bc850700f21d5412a827500a24cd415188ab01de03ac1a2829884ab03bc15188ab01d6095414c82a301de0d160fd894484ab01fc07782a311562de407580790eaa09bc2cf829905d61fdc8374079854622ac5bc850f01de03b408680eb03ea07ec12a80791e263c6c78c860318ea0d1427694b70b3d0d16086807f1af901e610d810d00f2382c1598dfa843714c4295900680f30a8c4558b790a1e043407780eb03ea07ec1a283c500f201547b484ed0b3e09fc63a8395201d01e64558345078a3fe401a80eb01de043407682a304aa03fc03c821b0e510f1608682b31f8a0acc01a82a316f2143c07780eb03ea07ec07f86030b2612fc63a8fc11eb613b46b8827e868b401c1598fca84ab094c25c8e1c84371c7401a82a311562de428b85070b1203bc14e80ff04ca01e47f6872d0e6221143ea883f043609547f78b7b057b10bc7f2425584ca00d41518b790a2e141c2c480ef01da043407580ff0c06164c27b85b5012a0c2415186a70c8a19740cd84b91ed5086e1848b611fba180c2da84f70d4e191432e8fde83fb) (ReplayFast.packedGroup 6 0x159c0ca424f80ce04a4082817502e216ec05881110462087c1278ef11d56159c1a0819581322e0c4e193150e1e32e412e87c110ca06544f9425d91022952127c067025253444a481050b760d7a0bac06700fe16148d68719069505c621c85bb01620444033817129a205d4129813304e105c60b8824f19aa14ec1ad80b1022216ec12e86931b81093e0ff81f30a360d6c05881110b760ce412e838c820b156403381050b0a093c094c35b068602c408885bb03fe07cc11885671e123e6c21c8fad0252146c5b088011f6904a67cd8f091d560cf47de82e71705041608281290cba245c1b090688253019c094835b192d09761298270825316ec058833d020a14e421f8433016204442dd81ff03e6087ca0a89171a5204a2082c43f086604442b381050482505412e830706422c3c58589811afe2c1a190c0b10b760d02183c1050ab250542dd853b21fe10142a386f7059d09762dd906e82533aac2b384391f5a2e1c6b784a30a363ef2082c5bb087204141298d6b1aa104162ac80b10222019c2dd824f21fe0d6c19e8d6b161102c60338307235a16ec082843303fe07cc8c484e90872113c08880b102520a8c60b41298ab2019c8d685bb03fe462412783610222087c1d48891097102c604880b11f6237e47848fad1f5e00d429b841518ae1f2c12e8cf0820b04a402585bb0872044408285390751041618385bb00ce1564127835b043e0412094c5bb00ce04a418384390ab2093c1ad844f043e00b421981050122148c284853b229a37e47848f9b1f5e3eb47de8fb5006a085c092849707110c1e08885bb1e12094c21c8c571f5909c67848fad1ade30da088c06703e607fc088869706b605d2088c30704e2161412983090b7607fc0f981f906b20444190843906be151c5b185d110563e0c1da91a7130628fc1bd435f84a601242a343598b760d640948ca686b316ec6538309241d0c1e2ac830700ce093c1ad85bb194d0c862dd8320860f15641848067049e0d6c2dd815d234e197c80642998e221a0c66987e6849728445108967144e286211ec0431e6100fe020803f26f9088e3438730838b04b41988d8e833701241be4183809a10ec08a40f783ae013621d80df0306469c0cd823f0306469c07b806d087225a413f804d0f460914580419b830603dc924418381be10c207bc06d087225a413f80df009a1e8c21881cd0682229c5618abf17062b1484789ca81bf490c21c804d0f46066c0368215085e1e84a0a82f701be0e0442f835904462aaa06fc21505ee01e437640c98f4201343d19243234e0854a0a863520f222bc320406d80da085402687a300a210e406482e109da141420e40c980da01343d18051047901b60368007009a1e8c21c8279019241e492190c709e20da428286d3086207340e280df01ae00b415f80f704a20e6c1af833e81ef0d3c54d40df8b2652a476840c9886201b4003804d0f4610e4217821309ea41e492186f10a0e142413c80c90382453483f90a321f60d3406f81ff2952167a06fc299040616942e540c999d224840e992850326060c19f850c80db490c83c85070862032402687a3085e0e7c1d080df1b360cfc17682eb0426001c2c98299005a0afc03680f719b9037e0e081c70392169c0aa8203115a0afc06f8cdc819310c40ff81f3009a1e8c21c907924861414284938101920ffc00383a103fe07cc183833f05d63b4436040c985c2001c36080a5019222ac12545df928e2f742ef80f886a3423c5c0430786820cfc34b8351060d192640987368b3b0ad41004581a34e08fa0c8cead1bae0642272c089047d10c602680d901aa012462241ef857e03620a2c1ef144500be2be8007086249f4026853d0092311415f84e505260ef40a288b3005e1922272d27d1551092e36c824a844f1e4408d822724d1116638c90ea887b14c415a84e48433099410c41bf96f611640df87da863b00f401b80431b51096e311831d17d50806081853104b643c43c180090d4101ee04f867d00f5027e04f807f12be0804107820b13c1080604f8b25234e16043d4859d0b52027c1c889df13d6080421e459d8f5216a403f809f12be469c2c089e916922cb45908b13041610f63478d1523d109ae003890a81e7402c33c9006813f01ec3c9843d234e0db4079858104d609fc04582772766001c62188b706760d6c153830904a6084c2c9859d11a2027c65083b318ae1c8a308c719000e2214309426b86da09ac7e78fcb0cf22acc5c14581887a1e4c3fc940b0fed10f63c987f906da01ec3d286f50bde0f8a0b3d1a702e503ce3c993a9249217a43c98d8d0c2501ee1b6879310be01ec2c0836d10be0e0403d805b04fa1ea42a08793000e07fc85a8167121501ee1c0885f0f2601ec8ba940b01e610f43d38611169a22aa3d3c6f5275103ce1c0885f0f2601ec8ba940b0f4e311415f946501e501ee1b687a70f260e0442f816700b6001c03d854112151ea63c986128f4f17bc3d2d3a90f271614289478f943e07ac50e478d82da4eda141c18b0506240a3bac64314450d1626a8a1a83df1c4403f8967041e278c1a2851319721f0443281ef0c0a469c5128a1b27ba28720f7c71913c601fc02490eb13de07bc4f1807f12ce083c1a2851319721f04432871113c601fc2b383450a264f8450e41ef80fe259c07281a5041e0d142898cb90f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x34347fb8f130156046c3a88fe101d6048c0928a490cc224dc3bd871d25b2358495380e7102220542ec8743023e0422092c13d05763a2a091c1f70881046e08d8fa103ee3c4c18c842f1b59046e2458054822301540fb8e03006602ac3a88f13027a0444745814f0242034a088c1f7027a04442a1853b06aa36b2088c05501561d440fb8e0300660a5c0a7811d19a9034e2458fa08187203c3a440ab8fa21e040fb8e031e2602ac7fd80c30a860a5c5248268818724747ea40ab9e261f443c081f71c0600cc6258ec3087210347ea4091a5ca196c65a88c50b2d01c60e190d080ab3fcc0fb8e0300e23fec3108f13006a14d402a8eb31d16048c24d80910ef61e0c3c087fb0ea620d424181511bce12c40d284d30d4e139c7fa409180aa3acc78980711ff607dc62580c31d8501560fb8e031e2601c40698ff700aa263c524405581a63fdc0388ffb1fe607dc701877b0f061f4c02a86951fa9015608d80911fe601c406980551ff6188420381c51f4223d43f782e9038a3e841b681f71d863fdc7898535042e36647fc8fc5244a1ad41d380ab0cee10bc09a86a509c613aa048c07101a63fdc7fd8f130a6a07dc7018fb300ca08b47ea877d0e3e099c088405583ee3b0c7fb8ffb1e2614d47018035042e18842038d0d0a9e01540a4804f01220b647d9822d0cf209543bd84c709c61c2c3c88777046e1a2c2d583470ea9024602a854f1ff63c4c29a8035042e18842038fa111ea34b4092877b0e361e4408d8777012208d41748589050a0b1c1d182a11f1505260fb8ff71ff63c4c7018fd5092e263c51740d383ee3c4c0388ffb1fe610e47ea8497029623d406980dd186d034e0fb8ff300e23fec21c814b02b216ec1378fd5092e23d40a6804b1e26052497686a70546055c0698561039105667ea849702b23c4a0a6c43903ee04547ea8f13186e4bb4678806914d9052e7f980711ff610e47ea849703ee05340a58253124e33c20accfb319e235d20a6cffb08723f5424b81f701ba10e40a5cfd51e26263c61b40c38872030a038c0711f663fcc0fb8cf102963acc0a68439032a3f520a6c1f71c063c4c01a8cf11f663fdc0328fd50a8610bc7f08d211f420c343e4939d060e1b7a0a5c1f71c063c4c01a807119e23ecc09e817b029a10e47fb87270f061cbc618811080e305647f981f71c0607e475980330932048c7ea8543087241e499a8ff71f8a39a40af8ccb1f420c547898ec31be608740a5852b0ef61e0c6928739074622fc0388fe90b7e15ec627415983ee097417f81f91d663b0c21c815885ff09740fb8cf084bb097417f8eb2860f0dfc3f242ffa30605d67ea824f061205d212ec95104b90aee2a18297827a3c4c22383191f664cd47d0425d9fe6093c7ea825d04d310e47fb425d849e3f54789852b27924c240af424f986e3c4a119c0651fa907de4aa81f683f30cdc0ba41f7887e10ec7ea805b04a601940348a6d1da901967d98065032b3c4c62b831f1f8905fe0348ff882eb0a5c32f415f9cd206b47e24159887e030c29d8fd51fe6126409e8f1312a230dc12980dd1b8219cc0ac40c3827a3fec789832f018614e40acc7891f89030e7fd8ff3087e380c7ea853302b23c4c197836d0c4212640918567186e05248598a0504a6095c03a80dd05ce37047d080c300fe0d3c4ca41599faa3fcc24c81231c060f947d94129986e3f52088c42f1fc102560eb8da70c0901b603f895506ca01b40af4089812a01f40444095812a001c36686c70b8e17046f5885b29161fda03ec955012a469c07f86cf04d2085408885050a1214e42a085cd090e110478f94470d76229c1c28b831b8624ac487807d03ed04463668955012a469c00386c70d9e044428785170b8a16641d2812902b211046cc83410fed056610a82bb1e3d04a636686cf0d8e04441348517090e1714287895500fe469c21c911d04a6079c1b2923b288e47fc45386bb08c5044610a895500fe001c2e9817502221104294911d0a42440c04383652476031c28f84708223079c0bf40958d9a1b1c04a81110252079c4aa815902eb08544aa855b1ef605c6527842c82b305fc2204129809204468d381290222245c67a91470d9e036467a93e9114e255494592430222135c04a880304d24c645bf8441030e136a094c1110d9e02a408891a709ae025436780ff03ce255427884b51e3e44ec2208d99114e17cc1d68e72822301fc36786c7159a469c06c809502224b7c5b188d11f0625a44b74111812a001c2b1807f0d9e1b1c56691a701b2170404a81110bde3eac72f8605003206b49a78eab05e605643b38dcf1f063542088c0950d9a185a04ac6cd0d8e1b3c3538529012a10e4566860b0b822b5c21f85870c3613146fc8fad1f7a3ed48068037092e0bfa04ac6cf0152469c36686c70a52447409485270ace16a40888171012a0d920b8c5a90ace04a429385f3022305740b88eab138604442f189b506dd025604a944682e3057498a8eaa8253159c36785a90bb6469c054818702ba3aac98a89c302233d3410694cd04122bbc4e040d394e64a5c06941059e360c6c7d340ef86524cf206dc73126a10176453805c8163108c49980da80cf04a44a4941500ce04a4a6881f903e618c44a4810502ea05c405881110b7607fc118824f02661a5c19e8195234e03bc11988030a7a15d41af41959d56) (ReplayFast.packedGroup 6 0x192041c58513a6159c03f89671422083c51185550105009651189e31422042c30293470f7a1e643e287450c0217f42b3856b004a274c072886d23c21992085c0ff0bfa180c50889e3234e08fc9068a24804b28842b589d301fe37d450e89ef07ea19a4508820f1546280c0858cb902de08c4012410b93de159c551863f01fe2844388925d1bea2864085806f04f104d621c81338876060c265827f12ee01342898b628253050475540bba34e23043024071918202ea011c07101fe008c38091830876013416e86550177075c302402382661504005841d002610bc026843b08721fe4621807101fe01249d493e30e661844094945b083213fc01180bb0206399c73681bf1cc904ce03880ff0151027659c8b331662027459241298b320df4328845309be541a04ed08f13c5024e0eb809c80e301c42a080930baa1aa48d38183130a036400f40df81be0452038c1330cfa17f403881330a8204d4394812920f2007a09ac5410266161430841338266150434f90e3087209aa099c07f12ee1c542a084390ff20b846288c9f034d027e8d3809f0ba904a62a0927500261072092c43f04f5048e2a19334823f25543b4411b80fe0882088c3910cf628943218a1a81d713542698bf081bb15e458140d3a14615b46664031863a34cc6ec80311c9102ae8d694fd0c1d02761718604813705b4207409787e61232011c0230092025a011c489090e144400e842d0a2e008c229862f026618cc1a4848f013601a448b83670e66094493a8aa31955026e2448cdb090e18bc09b8633212a351c247809b09021c5c055409b8dea026a04bc09b012e121c2888489003a10b428b802308a642546a3848f013902ae19f81470c0a13bc27981d0813b1c646fa833f0ffe233c8a0872c8137025c84a8d47091e0cfc2448023090e145c22986d50a220074216862f026604dc3199095028e1ffc30282130b2a0b9416a82d30139025e319909510f902462f785ed278101c659b807f1309019638683fd1a4501561f88fca809f1e5c32f400b809e094c03884391faa002c0ca8fb2801707dc03280710872013c00580550f3e014472d898f00d20442038c07100ca015402781f704fe09e40fc86531ff6263c04d8fa080e30154032804f04a64854245842f11ea0eba032ceb300aa002c02782531e26019400a8fe900e23fec3158cb526123fe4734815f087901c678981f71c0600cc027825300aa11ec686832f0a6a312c3bd877d0e3a1c7c21c8ff7085e3f84055811b0dbd01967598f13009e094c7ea806512a21f8c3c187d300e243247fd40719faa013c12987e30efe211402a800b0c5632d41fd8ff91f8a1a9c15985bd194a3fa2032ceb303ee0d546d680d300c9002e048804f03ee002c7d9827f088e10e4038400b8122013c129800b1faa2db41aa824e8017002c7fd80911d663fd42a19335052e3e847e28121036210e47898eb3009e094c7fb852b085e025c85f400b81ba013c12980911d663c4c625877d0e3e1dec38e8535065e3fd425081f71c0600cc02a847b1a1a03ac7f084391fee02ac005811ba73a4b646b08d450c3e187433b92a70bc21922075c42f01bb02447598f13065e3fd4250804f04a604a2048cff5009e01540fb809104fe09e40fc86531ff63e8447a8623015610bc7ea849d01b9026e31180aa812310e402a807106124b9c4c74071809e094c1d7404f80aa01c402784391faa024404d8ff5093a48547fd409b8122015472d804f012203ac78981f700aa10e404d8ffb022a01a47d98cf1064a0eba075c1f700aa013c21c8091013604bc0758637023641dc47a811082370c24048804f0872015472d81119e263f545398c8881d701548a68090813718ac29d81f907f6046c3ac4091809e10e47ea807100aa3acc5b684a31ff618ac29d8090809f013c04d80d383ee3c4c759805509163e8418c8ec3085e0eba04dc04f00e2025e759835500cb3fdc789852b042e07dc7618e031fc2015c201803300aa11ec6868a490cc21b7c3bd87830efa082c09f81770e3a1cbc38f871b08ba038404d80970e95013e7fb805503ee380c0978f131d8600d40278fb300ca3f542178fe1023e0c9433c939c809f3c4c0fb8ec301a6012c0278e69022a3f54496817e81a707e47fd8ff71e2614ac0fb8ec300aa04bc0388e031a1a4b5416c815b06123f147d091a71492188c3c0883501a6193c35a86b10d5629243be871f126e13dc2a4854b0ea9034e3218b00815707dc7018ff71e2629243be871f0f061cbc3bd871d0a5600d410b8ec300aa11ec6868fe101d6198420185731ac235143bb845d0cea19dc2f2858d0b221d52038c0711d6602ac7fb8055025e07dc7898ec302223ecc069811f99aa3fea069c52b00aa07dc701822d0cf21e0441a866b01a504460388eb3015603740278055025e07e47fd815b1f8a469c57c86b522e63fe206ec1f71b5a08cc0fc898e815702ac0388eb308723ecc7ea81f71e2633c40ba8d751ff502ae0fb8e0300e23acc21c8fd5006e01543cf8ffb1e2624743ea878501563f144c78d4b103a30dc9768e691f160374151927703ce08aa055c1f71c063f5401b8ff921ce3f12038c1f71c0604440bd8fb301563c4c21c8fd512a230dc06e80711e2629b4976411b8ab2087c31583fb21fe14ec2398ad712fd02ae0fb8e03022205e40bb805508f6)) (q (ReplayFast.packedGroup 6 0x46e08d830282af0d5c482868482a30b5c5f14043806e010c6e940ef9ba637f46fd8e0701de36f20a7c24516750536158825882971bc41f74149806e097a02fc50500bd046e067811a828b010c3c541418b0a067a09bc205076104ae38983c682270bf414e40ad85ce096a048c4cf03c9017e288842880a707fc28d402d86e2014c016804700be469c0ad812b0609017e02f805306e2044c056843f275202a202fc37102e5014e029805f0d6e00b408992df008e016c129837308f2007c0ad8efb025608fc36781630bf63ad2029c05f005a044c00392df008e016c1298373065a014c23c801e80a71614621876300a622da02fc11325be016c129858100f60cb2016c15d087e283402d8047022609dc02f8137000e00b48d3823f01224ea209bc007005a1214109815c81c7038c1d94113a5be01a2056c0ad21de223c02d40ad80b610ec03480ad05a2223a056c01b015a0a3437d859b0536014c50682132816167a088c311064e3a5a086cebd1f520c3c37040eb80a20e7a071c199131503863148b3881a3038c070871a816b1814075839717ed020e06885a70db5009e0838513026e28940138605142247d43df88370f8a1fb43a283d90222533c4b3810d020e020c510870b114222941298113143237d412585e10772433422f8609016a16c4618854d228a1cac33c81b90d7d044e50e8137144a009c3028a1123ea1ef43cc811112ce041c1b6808314421c2c51187f7154619a41fa89ef0bc621b43a6823114ea282a088c95502223dec50c4111804e181409b8955020e0db45128a110a2647d48df87bd13de09d43cc8d5a821b04dc5128027068a1812083c0270c0a04dc50d8a251446190c26a8a1107b22454371942c804f286c01285130222041c0138a11004a274c09b8a25010628844518a230ad61f0c7a6810d07a6083c4f189f703be259a088c027142200944e98083144204dc512870b0dd217842f18a1913de49f450e841f1446144c25b928f03ba12bc4344107804e284409b8a25010628842d989e30222050408385e30bfe27bc8da81128283009c09b8a25010628842d989e30222284401286030226033c180411394464d344b34111804a144a083c137144a020c51085b313c6009c508802513a6228c088811312ce083c083411392aa033c32f88d302250446508802511460444107896712aa033c817811311a60e82088ca11004a274c0418a21020f1abc5114027826e1dd451240259422020c5108137144a1c2c01389e30b660f5c0838967041e21543e087bf10ca20dc50e8a23143619a49fc864302221af401286e51e55041e09b802713c6020c2ea821312aa00be37e8114804f009c4b389550c99009e09b808301fe08fc5128a211146009c16282bf01660a0401783c114165314459829313de0ef4072912524e21e741b6874504fe01bc083402f81660c2409b8083047e0a8c5108caf049600bc890402793ee009c511410d944604dc5128083144216cc508851307ae043209bc13713c6020c5108a110e26469c38b860507aa4d1c3e087c5101e1dac3dd8141042a255444184f5143a287c50d84cd051206340f5887513ee319c5018a0b016612d49d84141826e278c50880831442469c30293470f8a1dac3e08865101e0f541d88a2302821c4c4b380d9016e287450d8669028a009433d814913ba06f40f0849b095905262508493036a07842564145816e1dac1ea88ed21fa3a340f184a10369050650d813713c628448d3860507aa051450e81411106287c84a89c6828305048d38605028a288c0418a2114221c4c31d813713c64d1c3e08865143a19a433d8567076212dc4e988fb1406259c9d98e2c828b469c302813713c628440418a21268e1f0443283d51436288c31d8713143a19a433d80250c06259c44187790d96287c84a847d209d0506508813713c627dc1e791a7021504de0a0863b0106288409b89d3144628448d38605076212da0a0c141011a1b6426681370a26020c5108a110e26469c1e588af0c0a287c50580190d2206ac3de813d0f6243dc19f4141826e144c1d091a7025318140ae8128826f050409b91a70c0a0ec45088a23011a052400c8145115e280c551863b171105260468a1b234e18142228a1f09a206340418a2114221c4c63380b305890516a45944f282e19c42fb41418fee04dc8d3860513ee023451183b11422020c5108fbb0016180c3258a1a826f04dc0a28a23028228440418a2106da469c30286910f8a1d144b381490736111450f8a1b09a2052c05991f3213227bc4708a0a82970514162414992ce288c508839513ee009e50d80271439051601181a0828328440418a2106da469c30286910f8221943de871307ce288c09b8967011a2874334938727c218ec300822310f904de508808314420db48d386050d221f044078883143e286c3b289f7072a1e3c501410b86261812041c0830216008c309410b94220514511810b0c0a01fc4b381370a26274c388808327c6286407392ad00de11048b782e0826f020c09b93e3143104de09b80230106184a09bc07f12ce039c22b82531422288c38880830bfa051424a89ef0216181405b83d520aa46ac3e087bd00de203c3cc844122f2107c8b78a1d04fa19a48e4836d00d20a6463f8786821701fc4b3820f2666469c9248a1b143e289426683d70c86) (ReplayFast.packedGroup 6 0x196c02f8c0717fa302c4d58bd308de35eca11872d0f821ef4302927d0f3222cc5ac8bb901ca178c08d82cd0e9a12ac33683dc80bf18ec340886910261d7c68d8bcd02da19a43c691cf179e1814270856e801b00042be8585001610cc29d8567001a0de41b6863b004e1fdc551865b1902189c6e38d3b05ea07fc118805f07222f344cd8bd1169e19a4072867b0aee170a02fc027180e302c4d58bd316b211bc072872d0b8611ac3cc87bd031e51345dc400d800e00042be8585001610cc29d8567004e469c3fb8aa30c0a195c1c3810b02861f1c0068c0717a611bc389872d1a522ab422581fb18064ec40c684d100322b42006c00707222f344678bd124fa34a4556844b0e1e2d3c0fd8bcf0bc64ec4268816917490006038800d000210fc2b38779234e017c0854071801a000421f856702ea042c03f91a700bf009c28980c10c0a37e40a180750f8d0036000843f087214ec0af865b25e21c642368564800310e42b3805f001a01fc0fc80df087e0374000807106d21c6422c80aa80e314ec21c8163260a1184085405f83f2037c005843f086610e429d8dc121fe4ffc0ba873f0aae01c41d083090666017c077941526fd03be4d78d2701de10dc085849f0eb9017e93e805f0bea00144ec892103dd067e0c185a2833324a40854185818a04520bcd06b0ff904a6162812082172f2c0c0820f02520db4095810b072a009c5fa84fb1735042e08591a717962fd43ff8179004d042e5e58b7f0c0a0f4408541818256268c094895500a22f2c013863b17ea05e61e18bee8253009c5e5820d17ea0e4465c87c117de1d6c0b683c3030218ec09e83410252469c3ff40ff97ea009c07f819f13462fcc5f7816d041619a43878199179653bc1c887c102f21d6c432841f030a1a0c0378567018a2d8a0cfcbcb17de2fd40cf8391004d067e07f89a3041e066409a812b0b0a32e43e08273004d0666095819916fe03fc4d1836d072a009c5e58bf51736082c27d419997ea06645f98bcb004e0e0c59883cf01fe268c10583f70f7e20dc3e08865033e18148d39249078a2fda0cfc383079e082c1fb87c50ed61f043ad83da83332fbc0cc8bcb17ea181439a8026833317f418491a70226175432f87ff201503fe03f8bf316620664302800b06ca2f2c9a387bf0f2a1f04432802717ea0e4478080b30e1e03fc5f78c6b0e6a4f840bc860307f20ae20ccc00312aa2cc4108802e832b11bc866412b825601fc4d18bf515ce016c013839300ea37e40ca80df0c250656095807f13462b9c5fa80270ace2fbc6d88711179504ae63c8ae717ea009c1c98bf30e1e2f2c09587c110ca4f845f741919f1a39ac1558fc880d31614024c069000601240b085d480d310e4034418380060122095c12b004d05fe4ea8af515be2bb48478afa82f308347138cb882ef53d470441758a76165c0af4171800613920abc2bf0241052e00c8cae824319cc04e80dd8b0a01fc151886f1156052c87092e10bde32fc0ab874f120a03741158d9a81bb22ac43782a30296001c09080dc82af22ac43782a302964b8487085ef00fe185484380d8829717a46ab4121800e161428885170a12438497090b5029607ec1da8923055d00060b18157120a16142fe853b01be0db4982840b195e04847868eaf1f3e40547ee8dfd1a4e3d742b889bb1a1e2bb438486ad0ef6162c00082268243322478d85b90b1a163c7888c851df903be22888f71a4e10dc077910702420bbc99e852f1e35058e2c283a101be2312006c0df001a23140fc82c510de14ec99a8357161104c62c283a0801b197c06f853b066e4c144378309001632bc07a813119123c6c78a8e951c8614bc24c800c826321bc7868eaf1cc60aa47ee8dfd21a64bac42b40df804601a60018068801b31843ea873b035a1b9c00686628183144c486406d873a3a0c1b14003818201b44aa807f0262037c2a094a70a4e000c13f8c9303ce366420e92431c8a229c1a08011096a093422682c9032104c60018955040e01fc06f8c93088208540b8407d80fe01f42ea40df80fa01b6036877900da058c06080df026205bc0c385ad06a60cfca23836482df25540db416392aa03040754131a34e01b206fc95501be1a32060c13100fe338a001c0c10a72255403f816300a210e40014163887203040988704818301f415681630a7225540f3807f00fa030491d85cf019e47fc164810a82c7058c03ec07d0ef1058e03f85d500fe0d9406680cf19c63bea0afc51921fd056600e81a30bb904460888b4482371a3c73b41119682279c595908f16790436370810d064a0442089d3911661034e8a3848b1569031602684408103317c22d4017823607340e3804b018a020402683a125aa0b641cd80d30b06005a069c39b234e197c96a82d90a8a005e61c91a7000e13d437986f1210e005c069823b04860afc08981ca81030314506804b0102035a062c337234e046c00381cd018a029c02682d701e209145fb40c580960b640e381cd09ea1bcc0aa80070382223425f85f11c760e7c06292fb04f103160e681c709ea1bcc02582d9000e070444685f11c760e7c12983370102046c1b681c7039a13d4379804b000e070444685f11c76421c3838309234e04f412287fd0bbe03c439082d68103001c0e681c1038e03140408159066e223420b80eb0be22f820acc13b036d))) (q (q (ReplayFast.packedGroup 6 0x464076809300da014404a85190aa10256027895500a208541ca813a80db255408c80ed009e037c017923b282a002c03f839f09da0924351850f076a0f8415f806d21020442049c95524765054003804f01560e841cf8309115a0dac1768889009a0e746574087812601fc04a80b114ee02f40bf8955022a02cc2668215018a00040438a9713920de43028a8d176d03164aa906a817b25540278115237e038436e80c48163013c04a8955017a014419980b0817b013c04a839f05d602c205ad23b0769024e05a84cd009e0db4049860503b60f643e2876b12aa04540598027278a042a05ac04f012a255408a80bd019a0a8c18480df016a00640a58439224102f630280930e16013c1b68bd3026e009c4e480ff173e2f3205ac955022a0854a0a8a4f0cde02c62a984e6812718145ea80950126009a04ac04f0cbe05ba049c04f12aa024c27380190aa60ccc05e4093809e255408a80b3041213341b694850f8a1ef43b5879923ee4f140dd81e309ce0dbc5de85e30b920b2a043c55909d901f67d68f0d04c237f203cc14303da3aaa027c365009e255403e8215023201e404e404f842a024c4aa80b106ca01340278b27018e021c215821f04fe000491d80cf04a602541ae83bd1842067c19d815d059204343fe4095842a024c4aa80b106ca013408c804f043e021c44e827f00022c9ca0a80c70d320d9c09c81988127013c10a895524760a3c43986a312aa0612027c04f29860302027c9550055004e01385432306013c2a1865b0126197c04a88b31902042c26687a300260134968842f2306104431d836d1c8a33f4919821309de114c5eb865908ce06242ed80b501c62ffc5d9811b1799038e105816d01c62ed45dc8bbb08420242071c3e901c62fa460180e70cd2301416187090ead038e23e887508fe129205ac9ad135626944cc89a70e1205a204ac54325e2042c26680012306104431d860509ce009c0a18205095220243b0813306da44f42a98ead0ee62ffa049c0f70c0a150c982810b01c6013400092d1230602540d780930286009a049c0931d5a03f405a92b1003103f67748e3d04323a7a07bd18301ed038e00e8ce280ab037c02a900b123a1f4441a83090a6e13341228fcd02d6379c0d882ef0c363ffc26e811d0c7101561848c3704a614dc97680df066600041858055145e038c159863d05dd038e02d8dfa81bb10ec06e82191bf50376011843b1c3e040c06e8bdf085e410a06ec023016621ba05dc01708f1027e4348680811b07540e98cd1133a18b2045c0dd1b710226025847680f73c647798f1b1e1a180c62a40738db222ac0a7406b803a46ea02fca6519aa017a02ec01d0c2500b600e85d4803f1a3c4b24003a34e181436186cf0002023400e93fd0732119401180070006110403d86f9010a022c264800b00060074354810b19da13440c8809c803b008c00e818300d601fc06f801f00e615fc220807b005a094c04f8d9700b901ce00f8183003a469c87180df00fe1b249d48585087e027c013890d1bf23ef403a8d94803f060c0b3801d830601fc06c806b01be007437f86f50df6182c2f485ef0046110403d802d04a6007c03990e304ee0f8c392834101fa09c4494838480e701ac03d825301be060c085807301123ada00fc1830a7e363405d85d6803b488c9d4818301c634ac871801f01be14e430684391eda049416d85b5049a007400080eb0ada0662071c0df0e2a058430b401f830601fc06c800701be07ec0fa80e30e2a007c30b91d10af20494344867e803f007c0ff806b00fe182c2f7945d020e008c03d41078b8e060c035807f000e17f406f8253083a11040168073007a0f7c3fb40e3830601fc06c806b01be438c08386f50df6182c2f786c90a8214fc220807b005a07f413b83e30c0a1c941a080e2820f060c69590e3003e33140fa81fb000e037c911871923da4284011817309ce04ac28984131b2d007e0c1806b00fe17b4673846b0482050430b81fb03ea1fe438a819b088201ec01683b70252094c0e7839d003e3efca728f0a807b397c7d6803d020d01ae0c180df02ae34ac0af8435085e09f4035842c82bf1c6426c4157800e037c2e387150b8210bc0ab85ed086a09f4035931b1202109a0abc42f01be45bc21a827c8253545c9ac407b80b61102039c07f0bfa00e4083807b0dd601ca083cfaf1f72361c7d640ef80020b82075c6f30d3902ae055827881d321cc8d680c481c3000402840dd9c9e099474940c38a4a42ac28a40bd85d603aa058d23b220611c2055c95500020c5a04dd21509160cea04cc0df025101c600480bc80bf02c4755403f807e3a6a006c0df02ad001617b941524762b2a000c05f06da0034000843f086614ec8df87f71546001432d94151b8d00163fb810b004e18ec3bc91a70e2e220c0c384cd0d8a18140028481026e050c333807107ce0e443968bfd16b2300c074816d031a030c3c6407197a62f34a1e8bce80bf003401380010b0a10fc29d863b0ace46fc085805f0ef2469c44184cd0c0a04dc0a1809b297a5254253405f8216009c32d805f180e2f4c605809b16b20834a11813d0bc618147a6850301c1003600085850c76159c0068071234e041c08586050132050c04d94bd08122f4204dcc0717fa026c5e94071801a00042c28253001610cc29d863b0ace0de4083810b0cbe) (ReplayFast.packedGroup 6 0x453c15e409f9e36006c75d832f07d6048c805401b9d7600747058fbb02f63c6c191809f200e1c9c07b8fe5085e007400d8e0a813f00747058ebb02f6000480592b500ae10cc7f2401d887e3aec21d8fdd0082007478d900700b6094c75d87d50f0a00643e4409988763f7202ec43f200d00767ee8ebb008243248058001200e375420a401b8f061f4c9a08fdc80330ca47e64013a00e00048058fdd1e36315c1958fcc801b0034009812100b90036006801d0589004e09a801b00ba00040098d97021500466af8018801b017421f801100ba0074006406b9e363c2c35a8f1c80230134008401b80d6144a008c27d00d604c40a287190e66069c008801b015604549244091802e012c09c407584a602fa02acfad087637e2012c86b0125007e359832f09420372003c027004a469c3028055000e2b6c5e68bd319e62f4400e801e804b00945e6816d00aa001c56d807504162f545e986690e12272497c401f80aa007c5e480e7179a05b40038adb00ea082c02d8c33004a02443a0873d0eb61d1c0be81a91bf5024602a800715b601d402d80251bf2007c5e4820b032a2f44006805c804b001c289401f80aa001c56d8bcd01322f446798bd2800f001c8d38605179a2f4c013816d004a20543b0838b16e604dc02a801f0216473c55183f5169e027c0c4818b27622e9200fc007234e18145e98025102221242ec801f17a21c3c09b8055179203bc0738607021216a405980b7058a2c92012cbd3179a009c0038669254e11ec012855f179e1e340854025821607c45e6802717a6001c38b86690f1a2f3c26f84f4803f009c0038bcd17a619a42c293e31886042c0ec801f254e1e3423d8bcf083202bc2af401f80aa2f34013858527c62f2433e8b25000e1c5c8e98b4f0bce03940b691a70c0a04dc4068811102a1ecc3cd809f02560b2c0c48ba5050244ea003c01f0c0a001c2c293e317921c648e98b4f17a62f543848bcd0cd219f462187f9004e2c940b687b7174a042c4e48147286a2b245ca836d132d007e003871923a62d3c2c293e31792179c5ea8bd3179a0094999810b01222f3a003c9c900aa007c30280250416084c5e88bd317aa1c245e6810b286e2dcc0a58bcf09c2065c2db923319a204f40038133198e029c04d8aa302320b042d0414b8e1219a43c680910a3a51dc40585ff10c1007e0d28bd517a62f3408589c909aa051c0a680270286500c23e8bcf11de2e940a5876d003d05365e9810b17aa2e54a1a80268297181409b8ba500324582069d14d01a5007e1e6801e8267005c9f44013803a004a075c6ff01d504a600e813280d301a4094405383e6014a0a2c01d197d050600e8916826300740a9412b87920a0a048c709012103de13286de81bb14c48698501233d0316532914d033902a600e80a8800714fc00181728187390c78c8f0d08863c3a060c183005902e600e8170813f0fb407287428133007425e40878126021c02a8273246d0036098857f0026000404c833f1aae17a4364800d05e617bc66e40138026026403fc017017a4fa2009c0130f26161421f8439027a00042b387192506009c09580c11a8e03dc03a88928027161421f843904fa15e438c856d21d60932004c04d0872002473691830046013421c842f0a864b44004807f1c66004c04f8bab1b6636a40658d62813f390c30186a710de022e1328df3240a030a03fcd0b1c66393c71f8e891d2636e4740808b0652481c52440098a864b44011918300fe00246fd809f1b950026062807f085e008c8c181030296099406e852b056243c45ef800901723b6a062c07f0872008c8c18fcb1dde027e0d6814480ff150c9688439009a008c8c184110c76042c03f8fcb2692050430283bb035a06cc6d782010952040c1308807013e024a03fc0130d4e10e40118603029a040c10c806d1e1617e415b8055018a18941e8807e829b180c29280130d4e150c968804d0046460c5d58dfb028213e43028847035a1e146dd8ddd029a0c249398dbe82974c2401191831e162a940a2c6050283469c009403f847a051401f413ba34e025a05dc6d71fb9001600280ba8273001428540a9800a02a2099c0050df1001e00381508253001c2604125800a1c0a08ec005050d046e00283be8233001c4464115800a0da2086c0050529041e00281c881ff001c85d40fd800a11a207bc0050f8d03be00288ce81db001c17d40e9800a52b2071c00711d50386002891281b3001430c40d7800a26ba06ac0051b05033e0028d80819b00149af40c9800a24f2063c0070325031600388c6817b001461140b5800e208a058c00501ad02ae00280d4812f001406c4095800a26c2049c0051355021e00289a480ff00144c5406d800a26a202ac0051335013e0028984805f26b4002c0050422013c06f8955022a033c017809c80a3037c78d8fdd00aa400a002c955022a01b444187790e2e085402789550192001402880e10d8a01fc2ad8087040e10b400d8158810f01b43bc8955009e001402886c50ede02d203fc9550881001603689550192220c38b8215009e037c03f8f7b0f4200bc08c80ed000a33d4a238aaf012e042c07480ef1251001602780df12aa0854a0a85930f42220c3bc80cd000e021c3b7894b212a0012043c8af10fa480415f406d92aa045404392bf0de21bcc10a804f01be255491d87a1005e)) (q (ReplayFast.packedGroup 6 0xa8c04b88ab10de0a8c066804b10de0a8c45580a501aa004c01a8005005e0f5c7df80270b6600ac105800d0c761d742db802300ca127c08540138026007c01b401382160034437804d115600d4151801300a618ac05293050a0e034c14f40138eba001424882b308e9003643788ab014a0a8c00680370112091400f400d801a00ec0cc400d915621bc1518013019e0032009c86f0096004c04d92d4801b001401a82a3001a1d740028dc90566460201dc04d10dd00de151886f01b222aa01ac037006a21ba01bc0a900d20a8c00c8435000500d6151813a806702cc49680c2803f469c6058007004e2ffc847810a8033006400ec1830251006606f827f12d200642898e5e8033060c06091a7023500560048fad1bf200dc7dc800b000a043c88f81490f9a110400e8f588013005400c800b01be00140048f0d1ba63c6430181491de6010c88f87cd003b1fc41bb916e8033002406f8005003600fc00c801d003e0acc0bc401f81be0014005860318fe0db411787830efa1f4c38f911f1bfa33fc797808b09ee3e54384854b0a923efc35686b501b5007600c801b002a002400e801f29ca094c1708265221a091a00fc01b1d5e0ca47df401d81be001400580190012006c01f82b3044a3efc18480df000a180c22486a70cbe1a1200cc009003600fc06f80051fb63ae488f87d50f0a023c7e54015888200260058009001610bc06f8005009a00747048dab1ba62eac6ff8e0d021600642d7801f1b7a380424d80151c09007606f804d001610bc00e801b1c863c640818034803b0a94026800b0066390c7368e65019639c471a801d127e0eaa019c00b020600cc78c8035803a00aa019c00b02060a9400282b504323f8c80488f31d72015c41280770f061ce442b81430301007e6de8e071ba6007c6d5400d801a044a018c00d06f100be0068ba2805700340364029801a301a011c00d1801008676f8f0e803b008c3018004801f008421c80010052003ca2381cd003a3c5c78e8f0d093a042a007c2a30052002c219802108720004015801b1566003a015c0051ba63c747868f0f00d600dc88f8057110e1f2c3e784fd0b1a1c7442284251e2213e423780c90db23c5c24e809480530084002800b086610e400c80311ba63c34721911f0faa1cec41d8efd058a002c7218f0d000a3c3c2b48ddf1e2100860068048801f0a8c79180050a620a8c007805b04a608a43be871f086a002c6448fd1215210fc7ed401d80960074a23811d019a02c408380e1234e22ac03980a7066a014c07f85eb0521007600d804b188a04e415f91a703820074005802101c603ec097812d02aa1a6c04084b3021611941c080f1086a0b3a010c00d01fa223c02d802b01ad0076006804b234e0de400381c1038e009c09e84e90406020c25d8165016a09d442f80f88037006c21d807f04c603d421a80df000a007415a855d2526399402c8e52803b006c145843b00fe03d421a80df000a53947318fdb1fa200ec6b1800a8037037c048801990de007400c832b1cc200744378019065637ec005886f0206006a00ec86f000a14c400e80211c1a00a47ef800b109e1f54644873b0612215c0d2815c8053383421c90090432002a010c1f9001a00044b4827f02fe0014005859d02ed007600680051ce200040fc80cb1cda09fc0bf860300150066007800b0872001400c86031cda0e3c00dc2c5009d006600682c50221003e0028019001e3f643598dfd0c76002c00d8fbf0db243a43c0883504723f5c048809b1709006e17c86d9005d003e00280191bfa006c73190d30f061ce40078fd30aba002c41d88571f1206940068e631bfa002c10c8fdb0b3a01f40ae843300520cc422a401b806a001429681cd0192511c7e982a30b1a08bc3bf8845024e3efa00cc01900360734a2382a31911003e007800a803721bc64440198216006424e82f11911006602180050a5a18ec025810b093a03c409780eb003208bc3bf8845048a1b642de8feb014e02440928fb7119a09d41ba4019800a0acc7e440059e3600640028e0b008e006c80581f91f760074184830d24623e9a00ec0051c164b4c02d8fdd04a6315c78d401b800a382c02e8f1b0c760014705801900b6094c0238567003603cc7dd82d9020a10ec62b8fdc80370014705805b04a610d47f28f1b00363ffc21d8fdd2266125c4a1401b800a382c00c805b04a610d47f28f1b008e4b541848c5301310016028801b000a01bc8cb801d1fca10bc43780ba803b00747dd800501e63c6c10d806f232e015c0198fdd0042315a028c06f000a007413f919715d900ce8c18018803b006c437801903f2402c00d8e6f1e3600d4002806f232e401c6f987830e72191c03882de803700140379197009a005e00c804b1e363f7405d8c5700260c247dd923116cd004e00b804b05464a5c455400588723f7401b8001201614cc20a87d50f0a159c0098f1b04c23eec0028e6f02023f32002cf1b0032012c00282d90546041469b40198032401c78d80330002402c7ee8ebb139a21bc006801d1c1600cc00d8019200e00048058fdd1d760db478d8d8b04ae3da403389cd0546094c03080ad1f4e367420d84c300c64a2c368805080333aec78d801900663f7478d801d20ea315a019c01d1e3610e48cb821b200e3aec7058033013e1f243bd87830efa002c38e872f0e3e) (q (ReplayFast.packedGroup 4 0xc2208019054e144c00a4001821601340018001001e24a4245833f103e2dcc5c1802706a2042a001c435087610fc008800b00b6094c00180df04da003401080bb00ea42a441f8785000a00e45cc801b1e19001663f800d1e4201ea001c0030306001a001c003000a1fda003c00d0139001602d8003004e0c24129800b002210d421d843f000a0ecc0038391005200cc35c400380b6094c0058011086a10ec21f8003021e00f2001c10b0172060c001814101890046005843f087610d400e80130216009c059806f000e005c266810d09e2007c0748605017a028c050814300f219141c887f7002207a4049401f802e04340138007041a10fc21d8435003a004c08580b300de469c018801f00aa3aac377808708022e9c6308041027e24d408b80d10f95007e00b84e1087610fc21a801d0026016c0428045018e0434013800715460e443fb8029012611bc5f680ed198242541a04017800e10ec21f8435003a004c02d8085004e01140378017027a007c06391a7042600c427a87f50de61bc455183910fee265c014808d0ee2448200fc0bd02b5005e003843f087610d400e80130216009c00b811f017a0d3402f8391004a00a200bc05b010a01140638cd88027016c1458263001a024400b8021081601ec6b18074801b0a8c01a802d10de) (ReplayFast.packedGroup 0 0x38183058a000402680030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31864 : (runProg 6 (evenMask 217) (s31864,get4 s31864 0) p31864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h38 h82 h88 h94 h96 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2279 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2286 100) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,(R (R Z7556 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R (R Z4980 u76 76) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5808 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2865,(R (R Z6798 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨Z173,Z3881,Z173,Z173⟩,⟨Z1023,(R Z5145 u96 96),Z1023,Z1023⟩,⟨Z2107,Z6098,Z2107,Z2107⟩,⟨(R Z3095 u44 44),(R Z6990 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z357,(R (R Z4386 u38 38) u102 102),Z357,Z357⟩,⟨Z1283,(R Z5312 u124 124),Z1283,Z1283⟩,⟨(R u49 Z2518 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),(R Z7192 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4785,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1405,(R (R (R Z5553 u38 38) u102 102) u107 107),Z1405,Z1405⟩,⟨Z2686,Z6619,Z2686,Z2686⟩,⟨Z3493,Z7371,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3745,(R Z7640 u94 94),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1786 u36 36),(R Z5856 u107 107),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2920 49),(R Z6838 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4085 u38 38) u76 76) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1075,(R Z5190 u124 124),Z1075,Z1075⟩,⟨Z2155,Z6147,Z2155,Z2155⟩,⟨(R u127 Z3165 127),(R Z7050 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1301,(R Z5361 u124 124),Z1301,Z1301⟩,⟨(R u113 Z2540 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R (R Z7216 u82 82) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4868 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z5623 u38 38) u102 102) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2743 113),Z6702,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3553,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R Z7696 u94 94),(R u1 Z44 1)⟩,⟨Z951,(R Z5077 u96 96),Z951,Z951⟩,⟨(R (R u100 Z1867 100) u104 104),Z5994,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2976,Z6900,Z2976,Z2976⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4156 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5226 u38 38) u102 102),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2331,(R Z6202 u82 82),Z2331,Z2331⟩,⟨Z3201,Z7106,Z3201,Z3201⟩⟩,⟨⟨Z471,(R (R Z4612 u38 38) u102 102),Z471,Z471⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5405 u107 107),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u113 Z2573 113),Z6486,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3394,(R Z7255 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z702,(R (R Z4915 u76 76) u107 107),Z702,Z702⟩,⟨Z1504,(R Z5700 u124 124),Z1504,Z1504⟩,⟨Z2781,(R Z6737 u94 94),Z2781,Z2781⟩,⟨Z3616,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,Z7766,(R u65 Z118 65)⟩,⟨Z984,Z5112,Z984,Z984⟩,⟨Z2015,Z6042,Z2015,Z2015⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R (R Z6948 u24 24) u88 88) u94 94),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z302 15),Z4250,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1239,(R (R Z5266 u96 96) u124 124),Z1239,Z1239⟩,⟨(R u112 Z2378 112),Z6310,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3235 63),(R Z7154 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4737 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1387,Z5509,Z1387,Z1387⟩,⟨(R u113 Z2635 113),Z6562,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3439,(R (R Z7312 u24 24) u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4941 u76 76) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1520,(R Z5751 u96 96),Z1520,Z1520⟩,⟨(R u63 Z2814 63),(R Z6762 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3715,(R (R Z7565 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z761 15),(R (R Z4991 u76 76) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5815 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2884 u24 24),(R (R Z6803 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u100 Z180 100),Z3886,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1048,(R (R (R Z5158 u38 38) u102 102) u106 106),Z1048,Z1048⟩,⟨(R (R Z2131 u106 106) u107 107),Z6110,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u63 Z3125 63),Z7007,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4434 u38 38) u102 102),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1288,(R (R Z5331 u38 38) u102 102),Z1288,Z1288⟩,⟨(R u113 Z2527 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z618,(R Z4815 u96 96),Z618,Z618⟩,⟨Z1409,(R (R Z5566 u106 106) u107 107),Z1409,Z1409⟩,⟨Z2700,(R Z6642 u104 104),Z2700,Z2700⟩,⟨Z3505,(R (R Z7401 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,Z7648,(R u65 Z31 65)⟩,⟨Z886,(R (R Z5039 u76 76) u106 106),Z886,Z886⟩,⟨(R u100 Z1797 100),Z5959,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2943 113),Z6870,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4114 u76 76) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1083,Z5195,Z1083,Z1083⟩,⟨(R Z2162 u44 44),Z6162,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3182,(R (R Z7082 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4548 u96 96) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1305,(R (R Z5366 u96 96) u106 106),Z1305,Z1305⟩,⟨(R u49 Z2544 49),Z6410,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,(R (R Z7227 u82 82) u94 94),Z3351,Z3351⟩⟩,⟨⟨Z677,(R (R Z4873 u38 38) u102 102),Z677,Z677⟩,⟨Z1470,(R Z5660 u96 96),Z1470,Z1470⟩,⟨Z2753,(R Z6714 u82 82),Z2753,Z2753⟩,⟨Z3575,(R (R Z7500 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R (R Z7714 u94 94) u104 104),(R u65 Z65 65)⟩,⟨Z964,Z5085,Z964,Z964⟩,⟨(R Z1894 u38 38),Z6007,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2980,(R Z6907 u82 82),Z2980,Z2980⟩⟩,⟨⟨Z281,Z4170,Z281,Z281⟩,⟨Z1142,Z5235,Z1142,Z1142⟩,⟨(R Z2345 u111 111),(R Z6211 u82 82),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3214,Z7117,Z3214,Z3214⟩⟩,⟨⟨Z478,(R (R Z4620 u38 38) u102 102),Z478,Z478⟩,⟨Z1363,(R Z5417 u124 124),Z1363,Z1363⟩,⟨(R u49 Z2595 49),(R Z6503 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3405,(R Z7289 u82 82),Z3405,Z3405⟩⟩,⟨⟨Z710,(R Z4921 u76 76),Z710,Z710⟩,⟨Z1508,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1508,Z1508⟩,⟨Z2792,Z6745,Z2792,Z2792⟩,⟨Z3620,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,Z7807,(R u65 Z129 65)⟩,⟨(R Z995 u24 24),(R Z5120 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6054,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u63 Z3024 63),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4270 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1260,(R (R (R Z5279 u38 38) u102 102) u107 107),Z1260,Z1260⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6322 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),Z7167,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4749 u76 76) u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1392,(R Z5521 u96 96),Z1392,Z1392⟩,⟨Z2656,(R Z6574 u104 104),Z2656,Z2656⟩,⟨Z3455,(R (R Z7318 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4950 u76 76) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5791 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2834 127),Z6769,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3668,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R Z7584 u94 94),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1712,(R Z5823 u107 107),Z1712,Z1712⟩,⟨(R Z2907 u88 88),Z6819,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z194,Z4046,Z194,Z194⟩,⟨Z1057,(R (R (R Z5163 u38 38) u102 102) u124 124),Z1057,Z1057⟩,⟨Z2141,Z6119,Z2141,Z2141⟩,⟨(R u63 Z3140 63),Z7032,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4470 u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1292,Z5339,Z1292,Z1292⟩,⟨(R u113 Z2531 113),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4827 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1413,(R Z5576 u107 107),Z1413,Z1413⟩,⟨(R u49 Z2717 49),Z6663,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3521,(R (R Z7409 u24 24) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,Z7674,(R u1 Z36 1)⟩,⟨Z917,Z5057,Z917,Z917⟩,⟨(R u100 Z1847 100),Z5970,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2953 113),Z6881,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4122,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1093,(R Z5201 u106 106),Z1093,Z1093⟩,⟨Z2295,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2295,Z2295⟩,⟨Z3190,(R (R Z7087 u24 24) u88 88),Z3190,Z3190⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4594 u38 38) u102 102) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1317,(R (R (R Z5383 u38 38) u102 102) u106 106),Z1317,Z1317⟩,⟨(R u49 Z2548 49),Z6426,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,(R (R Z7239 u82 82) u94 94),Z3359,Z3359⟩⟩,⟨⟨Z690,(R Z4888 u106 106),Z690,Z690⟩,⟨(R Z1494 u94 94),(R (R (R Z5673 u38 38) u102 102) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2764,Z6721,Z2764,Z2764⟩,⟨Z3589,(R (R Z7504 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3830,(R Z7727 u94 94),(R Z87 u82 82)⟩,⟨Z969,(R (R Z5093 u38 38) u102 102),Z969,Z969⟩,⟨(R Z1920 u102 102),Z6019,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2989,(R Z6916 u82 82),Z2989,Z2989⟩⟩,⟨⟨Z290,Z4190,Z290,Z290⟩,⟨Z1168,(R Z5247 u96 96),Z1168,Z1168⟩,⟨Z2355,(R Z6227 u82 82),Z2355,Z2355⟩,⟨Z3224,Z7131,Z3224,Z3224⟩⟩,⟨⟨Z484,(R Z4676 u107 107),Z484,Z484⟩,⟨Z1370,(R (R Z5457 u96 96) u106 106),Z1370,Z1370⟩,⟨(R u49 Z2610 49),(R Z6527 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R (R Z7293 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z719,(R (R Z4926 u76 76) u96 96),Z719,Z719⟩,⟨Z1512,(R (R (R Z5722 u38 38) u96 96) u102 102),Z1512,Z1512⟩,⟨Z2801,(R Z6749 u82 82),Z2801,Z2801⟩,⟨Z3637,(R (R Z7522 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z146,Z3873,Z7841,Z146⟩,⟨Z1006,(R Z5131 u106 106),Z1006,Z1006⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),Z6067,(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z3062 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4294,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1267,(R Z5285 u106 106),Z1267,Z1267⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6342,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨(R u127 Z3248 127),Z7171,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4770,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1397,Z5531,Z1397,Z1397⟩,⟨(R Z2670 u36 36),Z6590,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3462,(R Z7332 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4959 u76 76) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2846 127),(R (R Z6779 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3690,(R (R Z7545 u24 24) u88 88),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,Z7629,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1737 u38 38),(R (R Z5850 u106 106) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6828,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4060 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1070,(R Z5177 u106 106),Z1070,Z1070⟩,⟨Z2145,Z6135,Z2145,Z2145⟩,⟨(R u127 Z3154 127),(R Z7041 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4510,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1296,(R Z5352 u96 96),Z1296,Z1296⟩,⟨(R u113 Z2535 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4840 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5607 u96 96),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u113 Z2732 113),Z6670,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3536,(R Z7434 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R Z7688 u94 94),(R u1 Z40 1)⟩,⟨Z943,(R (R Z5064 u38 38) u102 102),Z943,Z943⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5978,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2961,(R Z6894 u104 104),Z2961,Z2961⟩⟩,⟨⟨Z268,Z4138,Z268,Z268⟩,⟨(R Z1102 u24 24),Z5207,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2319,(R (R Z6190 u82 82) u94 94),Z2319,Z2319⟩,⟨Z3197,(R (R Z7092 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4600 u38 38) u102 102) u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R (R Z5388 u38 38) u102 102) u124 124),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u113 Z2568 113),Z6446,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3378,(R (R Z7247 u82 82) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z694,(R Z4908 u76 76),Z694,Z694⟩,⟨Z1499,(R (R (R Z5678 u38 38) u102 102) u124 124),Z1499,Z1499⟩,⟨(R Z2776 u38 38),Z6729,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3602,(R (R Z7509 u24 24) u88 88),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,Z7756,(R u1 Z104 1)⟩,⟨Z974,(R Z5104 u96 96),Z974,Z974⟩,⟨Z1978,Z6030,Z1978,Z1978⟩,⟨Z3009,Z6936,Z3009,Z3009⟩⟩,⟨⟨(R Z297 u102 102),(R Z4212 u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1177 u88 88),Z5257,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z6295 u24 24) u88 88),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R Z3228 u94 94),Z7139,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4730 u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1377,(R (R (R Z5479 u38 38) u102 102) u124 124),Z1377,Z1377⟩,⟨(R u113 Z2624 113),Z6554,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3433,(R (R Z7308 u24 24) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R Z723 u94 94),(R Z4936 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1516,(R (R Z5735 u96 96) u106 106),Z1516,Z1516⟩,⟨(R Z2805 u102 102),(R Z6754 u82 82),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3644,(R (R Z7527 u24 24) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3877,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5136 u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z6079,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨Z3086,Z6979,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4336 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1274,(R Z5297 u106 106),Z1274,Z1274⟩,⟨(R u49 Z2510 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),(R Z7180 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z576,(R Z4777 u106 106),Z576,Z576⟩,⟨Z1401,(R Z5539 u96 96),Z1401,Z1401⟩,⟨(R u100 Z2679 100),Z6598,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3467,(R Z7344 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4972 u76 76) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z5802 u38 38) u102 102) u107 107),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 Z2852 127),(R (R Z6794 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3696,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,(R (R Z7562 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R (R u79 Z757 79) u111 111),(R (R (R Z4982 u38 38) u76 76) u102 102),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5809 u38 38) u102 102) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2871,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u100 Z174 100),Z3882,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1025,(R (R Z5146 u96 96) u124 124),Z1025,Z1025⟩,⟨Z2108,(R Z6102 u82 82),Z2108,Z2108⟩,⟨(R Z3096 u44 44),(R Z6991 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z366,Z4418,Z366,Z366⟩,⟨Z1285,(R Z5316 u96 96),Z1285,Z1285⟩,⟨(R u49 Z2524 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),(R Z7196 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4788 u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1406,(R (R (R Z5557 u38 38) u102 102) u124 124),Z1406,Z1406⟩,⟨(R u100 Z2689 100),Z6622,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3495,Z7375,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3746,(R Z7642 u94 94),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1787 u36 36),(R (R Z5899 u24 24) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2921 49),Z6842,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1076,Z5191,Z1076,Z1076⟩,⟨Z2156,Z6155,Z2156,Z2156⟩,⟨(R u127 Z3166 127),(R Z7051 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4530 u96 96) u107 107),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1302,Z5362,Z1302,Z1302⟩,⟨Z2541,(R (R Z6399 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3325,(R Z7217 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z669,(R (R (R Z4869 u38 38) u102 102) u106 106),Z669,Z669⟩,⟨Z1447,(R (R Z5632 u106 106) u107 107),Z1447,Z1447⟩,⟨(R u113 Z2744 113),Z6706,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3557,(R (R Z7497 u24 24) u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R Z7703 u94 94),(R u1 Z45 1)⟩,⟨Z952,(R (R Z5079 u38 38) u102 102),Z952,Z952⟩,⟨Z1871,Z5995,Z1871,Z1871⟩,⟨Z2977,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R Z273 u38 38),Z4158,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5228 u106 106),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R Z2342 u111 111),(R Z6203 u82 82),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3208,Z7108,Z3208,Z3208⟩⟩,⟨⟨Z472,(R (R (R Z4614 u38 38) u102 102) u124 124),Z472,Z472⟩,⟨Z1341,Z5409,Z1341,Z1341⟩,⟨(R u113 Z2575 113),Z6487,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R Z7256 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z704,(R Z4918 u76 76),Z704,Z704⟩,⟨Z1505,(R Z5705 u124 124),Z1505,Z1505⟩,⟨Z2783,Z6738,Z2783,Z2783⟩,⟨Z3617,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,Z7767,(R u65 Z126 65)⟩,⟨Z985,Z5114,Z985,Z985⟩,⟨Z2022,(R (R Z6046 u24 24) u88 88),Z2022,Z2022⟩,⟨(R Z3016 u106 106),(R (R Z6949 u24 24) u88 88),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z305 15),Z4258,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1242,(R Z5267 u96 96),Z1242,Z1242⟩,⟨Z2384,Z6314,Z2384,Z2384⟩,⟨(R u63 Z3237 63),Z7159,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4738 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1388,(R Z5510 u96 96),Z1388,Z1388⟩,⟨(R u113 Z2636 113),Z6566,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4943 u38 38) u76 76) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1526,(R (R Z5752 u96 96) u124 124),Z1526,Z1526⟩,⟨(R u63 Z2815 63),(R (R Z6765 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,(R (R Z7536 u24 24) u88 88),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R (R Z7566 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5816 u38 38) u102 102) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2886,(R (R Z6804 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u100 Z183 100),(R Z3974 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1051,(R (R (R Z5159 u38 38) u102 102) u107 107),Z1051,Z1051⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R Z6114 u24 24) u88 88),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u63 Z3126 63),(R Z7018 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4450,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1289,Z5332,Z1289,Z1289⟩,⟨(R u113 Z2528 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4817 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1410,(R Z5569 u106 106),Z1410,Z1410⟩,⟨(R u49 Z2701 49),Z6658,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3510,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,Z7651,(R u65 Z32 65)⟩,⟨Z887,(R (R (R Z5040 u76 76) u106 106) u124 124),Z887,Z887⟩,⟨(R u100 Z1798 100),(R Z5961 u82 82),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2946 113),Z6873,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4116 u76 76) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1084,Z5196,Z1084,Z1084⟩,⟨(R Z2211 u44 44),Z6163,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3184,(R (R Z7083 u24 24) u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z437 65),(R Z4550 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1306,(R Z5370 u96 96),Z1306,Z1306⟩,⟨(R u49 Z2545 49),Z6414,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,(R Z7235 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z682,(R (R (R Z4874 u38 38) u102 102) u124 124),Z682,Z682⟩,⟨Z1471,(R (R Z5661 u96 96) u124 124),Z1471,Z1471⟩,⟨Z2755,(R (R Z6717 u24 24) u88 88),Z2755,Z2755⟩,⟨Z3577,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R Z7719 u94 94),(R u65 Z66 65)⟩,⟨Z965,(R Z5086 u124 124),Z965,Z965⟩,⟨Z1911,Z6013,Z1911,Z1911⟩,⟨Z2981,(R Z6911 u82 82),Z2981,Z2981⟩⟩,⟨⟨Z284,Z4178,Z284,Z284⟩,⟨(R Z1153 u24 24),(R Z5236 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2347 u111 111),(R Z6219 u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3215,(R (R Z7121 u94 94) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z480,Z4646,Z480,Z480⟩,⟨Z1364,(R (R Z5445 u38 38) u102 102),Z1364,Z1364⟩,⟨(R u49 Z2596 49),(R Z6511 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3408,(R Z7290 u82 82),Z3408,Z3408⟩⟩,⟨⟨Z712,(R Z4923 u76 76),Z712,Z712⟩,⟨Z1509,(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),Z1509,Z1509⟩,⟨Z2794,Z6746,Z2794,Z2794⟩,⟨Z3632,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R Z7822 u104 104),(R u65 Z130 65)⟩,⟨(R Z996 u24 24),(R Z5125 u124 124),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6059 u94 94),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u63 Z3025 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4278 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1262,(R (R Z5282 u38 38) u102 102),Z1262,Z1262⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6326,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),Z7168,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4757 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1393,(R (R Z5523 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2665,Z6578,Z2665,Z2665⟩,⟨Z3456,(R (R Z7319 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z737 15),(R Z4951 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5793 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2837 127),Z6770,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3684,(R (R Z7542 u24 24) u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R Z7587 u94 94),(R u65 Z20 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5827 u107 107),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6822 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4050 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1058,(R (R Z5164 u38 38) u102 102),Z1058,Z1058⟩,⟨Z2142,Z6123,Z2142,Z2142⟩,⟨(R u127 Z3151 127),Z7034,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4478 u38 38) u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1293,(R Z5341 u96 96),Z1293,Z1293⟩,⟨(R u113 Z2532 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4829 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1414,(R (R Z5589 u38 38) u102 102),Z1414,Z1414⟩,⟨(R u49 Z2719 49),Z6666,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3522,(R (R Z7410 u24 24) u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3787,Z7677,(R u1 Z37 1)⟩,⟨Z922,Z5059,Z922,Z922⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5973 u24 24) u88 88),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2955 113),(R Z6884 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,Z4124,Z247,Z247⟩,⟨Z1094,(R Z5202 u107 107),Z1094,Z1094⟩,⟨Z2300,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2300,Z2300⟩,⟨Z3194,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1318,(R (R (R Z5384 u38 38) u102 102) u107 107),Z1318,Z1318⟩,⟨(R u49 Z2549 49),Z6434,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3361,(R (R Z7240 u82 82) u94 94),Z3361,Z3361⟩⟩,⟨⟨Z691,(R Z4905 u76 76),Z691,Z691⟩,⟨(R Z1495 u94 94),(R (R (R Z5674 u38 38) u102 102) u107 107),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2768,Z6722,Z2768,Z2768⟩,⟨Z3591,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3831,(R Z7728 u94 94),Z88⟩,⟨Z970,Z5099,Z970,Z970⟩,⟨(R Z1922 u102 102),Z6022,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2990,(R (R Z6918 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z294,Z4206,Z294,Z294⟩,⟨Z1171,(R (R Z5249 u38 38) u102 102),Z1171,Z1171⟩,⟨Z2358,(R Z6230 u82 82),Z2358,Z2358⟩,⟨(R Z3225 u94 94),Z7133,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z485,(R Z4690 u107 107),Z485,Z485⟩,⟨Z1371,(R (R Z5473 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2619,Z6535,Z2619,Z2619⟩,⟨Z3418,(R Z7296 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z4928 u38 38) u76 76) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1513,(R (R (R (R Z5723 u38 38) u96 96) u102 102) u124 124),Z1513,Z1513⟩,⟨(R Z2802 u102 102),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3639,(R (R Z7523 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z147,Z3874,Z7850,Z147⟩,⟨Z1016,(R Z5132 u107 107),Z1016,Z1016⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z6070,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6971 u94 94),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4306 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1268,(R (R Z5292 u106 106) u107 107),Z1268,Z1268⟩,⟨(R u112 (R u108 Z2499 108) 112),Z6343,(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨(R u127 Z3249 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4772,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1398,(R (R (R Z5533 u38 38) u96 96) u102 102),Z1398,Z1398⟩,⟨(R Z2671 u36 36),Z6591,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3463,(R Z7336 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z743 79),(R Z4966 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2847 127),Z6785,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3691,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R Z7633 u94 94),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1754 100),(R Z5851 u106 106),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2912,(R Z6835 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z212 1),(R Z4066 u76 76),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1071,(R Z5178 u107 107),Z1071,Z1071⟩,⟨Z2146,Z6138,Z2146,Z2146⟩,⟨(R u127 Z3162 127),(R Z7043 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (R Z4517 u38 38) u96 96) u102 102),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1297,(R (R Z5354 u38 38) u102 102),Z1297,Z1297⟩,⟨(R u113 Z2536 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z5618 u38 38) u102 102) u106 106),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2733 113),Z6691,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3540,(R (R Z7489 u24 24) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R Z7689 u94 94),(R u1 Z41 1)⟩,⟨Z948,Z5072,Z948,Z948⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5982,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2965,Z6895,Z2965,Z2965⟩⟩,⟨⟨(R Z269 u38 38),Z4142,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1112,(R Z5215 u106 106),Z1112,Z1112⟩,⟨Z2326,(R Z6194 u82 82),Z2326,Z2326⟩,⟨Z3198,(R (R Z7093 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z455,(R (R Z4602 u38 38) u102 102),Z455,Z455⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5389 u38 38) u102 102),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u113 Z2569 113),(R Z6450 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3380,(R Z7251 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z695,(R Z4909 u76 76),Z695,Z695⟩,⟨Z1501,(R (R Z5679 u38 38) u102 102),Z1501,Z1501⟩,⟨(R Z2777 u38 38),(R Z6731 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3613,(R (R Z7510 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,Z7758,(R u65 Z115 65)⟩,⟨Z978,(R (R Z5106 u38 38) u102 102),Z978,Z978⟩,⟨Z1993,Z6031,Z1993,Z1993⟩,⟨(R (R Z3012 u106 106) u124 124),Z6940,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4218 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1179 u88 88),(R (R (R Z5259 u38 38) u96 96) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2372 u38 38) u48 48),Z6298,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R Z3229 u94 94),Z7143,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4733 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1381,(R (R Z5488 u106 106) u107 107),Z1381,Z1381⟩,⟨(R u113 Z2632 113),Z6555,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z726 15),(R Z4938 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1517,(R (R (R Z5736 u96 96) u106 106) u124 124),Z1517,Z1517⟩,⟨Z2806,(R Z6756 u82 82),Z2806,Z2806⟩,⟨Z3645,(R (R Z7528 u24 24) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3878,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1020 u82 82),Z5137,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2083,Z6090,Z2083,Z2083⟩,⟨(R Z3092 u44 44),(R Z6982 u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z346 79),Z4368,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1277,(R Z5300 u107 107),Z1277,Z1277⟩,⟨(R u49 Z2511 49),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R Z7185 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z579,(R Z4778 u107 107),Z579,Z579⟩,⟨Z1402,(R (R Z5540 u96 96) u124 124),Z1402,Z1402⟩,⟨Z2680,Z6607,Z2680,Z2680⟩,⟨Z3488,(R Z7350 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z748 79),(R Z4976 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1629,(R (R (R Z5804 u38 38) u102 102) u107 107),Z1629,Z1629⟩,⟨Z2855,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2855,Z2855⟩,⟨Z3697,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R (R Z7563 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R (R Z4989 u76 76) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5810 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2881 u24 24),(R (R Z6800 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u100 Z177 100),Z3883,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1039,(R Z5147 u96 96),Z1039,Z1039⟩,⟨Z2128,(R Z6103 u82 82),Z2128,Z2128⟩,⟨(R Z3097 u44 44),Z6995,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z368,Z4422,Z368,Z368⟩,⟨Z1286,Z5328,Z1286,Z1286⟩,⟨(R u113 Z2525 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7201 u82 82),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4790 u38 38) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1407,(R (R Z5558 u38 38) u102 102),Z1407,Z1407⟩,⟨(R u100 Z2692 100),Z6623,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3496,(R (R Z7399 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7645 u104 104),(R u65 Z29 65)⟩,⟨Z875,(R (R (R Z5028 u38 38) u76 76) u102 102),Z875,Z875⟩,⟨(R Z1788 u36 36),Z5954,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2932 49),Z6844,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1081,(R Z5192 u124 124),Z1081,Z1081⟩,⟨(R Z2157 u44 44),Z6158,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3175,(R Z7052 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4532 u96 96) u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1303,(R (R (R Z5364 u38 38) u96 96) u102 102),Z1303,Z1303⟩,⟨(R u49 Z2542 49),Z6402,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,(R Z7223 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z671,(R (R (R Z4870 u38 38) u102 102) u107 107),Z671,Z671⟩,⟨Z1452,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1452,Z1452⟩,⟨(R u113 Z2745 113),Z6710,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3559,(R (R Z7498 u24 24) u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R Z7706 u94 94),(R u65 Z62 65)⟩,⟨Z960,(R Z5081 u106 106),Z960,Z960⟩,⟨(R Z1892 u38 38),Z5998,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2978,(R Z6905 u82 82),Z2978,Z2978⟩⟩,⟨⟨Z275,(R Z4162 u106 106),Z275,Z275⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z5229 u107 107),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R Z2343 u111 111),(R (R Z6206 u82 82) u104 104),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3209,Z7112,Z3209,Z3209⟩⟩,⟨⟨Z473,(R (R (R Z4616 u38 38) u102 102) u124 124),Z473,Z473⟩,⟨Z1343,(R Z5415 u124 124),Z1343,Z1343⟩,⟨(R Z2593 u82 82),Z6490,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3397,(R Z7279 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z706,(R (R Z4919 u76 76) u124 124),Z706,Z706⟩,⟨Z1506,Z5706,Z1506,Z1506⟩,⟨Z2788,Z6742,Z2788,Z2788⟩,⟨Z3618,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,Z7768,(R u65 Z127 65)⟩,⟨Z986,(R Z5116 u96 96),Z986,Z986⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z6047 u24 24) u88 88),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R Z6950 u24 24) u88 88),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4262,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1257,(R (R Z5277 u38 38) u102 102),Z1257,Z1257⟩,⟨(R u112 Z2390 112),Z6318,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3238 63),Z7160,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z512,(R (R Z4740 u76 76) u96 96),Z512,Z512⟩,⟨Z1389,(R Z5514 u106 106),Z1389,Z1389⟩,⟨Z2645,Z6570,Z2645,Z2645⟩,⟨Z3452,(R (R Z7316 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4945 u76 76) u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1553,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1553,Z1553⟩,⟨(R u63 Z2820 63),Z6767,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3663,(R (R Z7537 u24 24) u88 88),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3718,(R Z7567 u94 94),(R u1 Z12 1)⟩,⟨(R u15 Z764 15),(R (R Z4995 u76 76) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5817 u106 106) u107 107),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2896,(R (R Z6805 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4014 u38 38) u102 102),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1052,(R (R Z5160 u38 38) u102 102),Z1052,Z1052⟩,⟨(R Z2134 u106 106),(R (R Z6115 u24 24) u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3127 63),(R Z7021 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z380,(R Z4462 u124 124),Z380,Z380⟩,⟨Z1290,(R Z5333 u106 106),Z1290,Z1290⟩,⟨(R u113 Z2529 113),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4819 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1411,(R Z5571 u106 106),Z1411,Z1411⟩,⟨(R u49 Z2706 49),Z6659,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3512,(R (R Z7407 u24 24) u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3771,(R Z7670 u104 104),(R u65 Z34 65)⟩,⟨Z888,(R (R Z5041 u76 76) u106 106),Z888,Z888⟩,⟨(R Z1817 u107 107),(R Z5962 u82 82),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u113 Z2947 113),Z6878,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4118 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1085,(R Z5197 u96 96),Z1085,Z1085⟩,⟨(R Z2212 u44 44),Z6166,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3186,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4590 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1307,(R (R Z5371 u96 96) u124 124),Z1307,Z1307⟩,⟨(R u49 Z2546 49),Z6418,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3353,(R Z7237 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z688,(R (R Z4875 u38 38) u102 102),Z688,Z688⟩,⟨Z1490,(R Z5662 u96 96),Z1490,Z1490⟩,⟨Z2757,Z6719,Z2757,Z2757⟩,⟨Z3578,(R (R Z7502 u24 24) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R Z7720 u94 94),(R u65 Z68 65)⟩,⟨Z966,Z5087,Z966,Z966⟩,⟨(R Z1918 u102 102),Z6015,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2984,(R Z6914 u82 82),Z2984,Z2984⟩⟩,⟨⟨Z285,(R Z4182 u124 124),Z285,Z285⟩,⟨(R Z1154 u24 24),(R Z5245 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2348,(R Z6222 u82 82),Z2348,Z2348⟩,⟨Z3217,(R Z7126 u94 94),Z3217,Z3217⟩⟩,⟨⟨Z482,Z4648,Z482,Z482⟩,⟨Z1366,Z5449,Z1366,Z1366⟩,⟨(R u49 Z2597 49),(R Z6522 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R Z7291 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z715,(R Z4924 u76 76),Z715,Z715⟩,⟨Z1510,(R (R (R (R Z5719 u38 38) u96 96) u102 102) u107 107),Z1510,Z1510⟩,⟨Z2797,Z6747,Z2797,Z2797⟩,⟨Z3633,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z139,Z3866,Z7837,Z139⟩,⟨Z1004,(R Z5127 u96 96),Z1004,Z1004⟩,⟨(R Z2029 u111 111),Z6062,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3037 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4286 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1264,(R (R (R Z5283 u38 38) u102 102) u124 124),Z1264,Z1264⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6334,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),Z7169,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4759 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1394,(R Z5525 u106 106),Z1394,Z1394⟩,⟨(R Z2668 u36 36),Z6579,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3458,(R Z7321 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z739 15),(R Z4952 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2840 127),Z6771,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3686,(R (R Z7543 u24 24) u88 88),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,Z7591,(R u65 Z21 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5838 u106 106) u107 107),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6823,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4056 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1059,(R Z5166 u107 107),Z1059,Z1059⟩,⟨Z2143,(R Z6127 u94 94),Z2143,Z2143⟩,⟨(R u127 Z3152 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4480 u38 38) u102 102),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1294,(R (R Z5343 u38 38) u102 102),Z1294,Z1294⟩,⟨(R u113 Z2533 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4831 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1422,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1422,Z1422⟩,⟨(R u113 Z2727 113),Z6667,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3528,(R Z7416 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3791,Z7684,(R u1 Z38 1)⟩,⟨Z940,Z5061,Z940,Z940⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5974 u24 24) u88 88),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2956 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z258,Z4126,Z258,Z258⟩,⟨Z1095,Z5203,Z1095,Z1095⟩,⟨Z2313,(R Z6182 u82 82),Z2313,Z2313⟩,⟨Z3195,(R (R Z7089 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4597 u38 38) u102 102) u107 107),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1324,(R (R Z5385 u38 38) u102 102),Z1324,Z1324⟩,⟨(R u49 Z2550 49),Z6438,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3365,(R (R (R Z7241 u82 82) u94 94) u104 104),Z3365,Z3365⟩⟩,⟨⟨Z692,(R Z4906 u76 76),Z692,Z692⟩,⟨(R Z1496 u94 94),(R (R Z5675 u38 38) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2774 u38 38),Z6727,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3593,(R (R Z7506 u24 24) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3832,(R Z7729 u94 94),(R u1 Z91 1)⟩,⟨Z972,Z5102,Z972,Z972⟩,⟨Z1923,Z6023,Z1923,Z1923⟩,⟨Z2991,Z6920,Z2991,Z2991⟩⟩,⟨⟨(R Z295 u102 102),Z4208,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1174,(R Z5251 u106 106),Z1174,Z1174⟩,⟨Z2367,(R (R Z6238 u24 24) u88 88),Z2367,Z2367⟩,⟨(R Z3226 u94 94),Z7134,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z491,(R Z4692 u107 107),Z491,Z491⟩,⟨Z1375,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1375,Z1375⟩,⟨(R u113 Z2621 113),Z6546,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3420,Z7299,Z3420,Z3420⟩⟩,⟨⟨(R Z721 u94 94),(R Z4934 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1514,(R (R (R Z5724 u38 38) u96 96) u102 102),Z1514,Z1514⟩,⟨(R Z2803 u102 102),(R Z6752 u82 82),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3641,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z158,Z3875,Z158,Z158⟩,⟨(R (R Z1017 u82 82) u88 88),Z5133,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6071,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3073,Z6972,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z341 79),Z4310,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1271,(R Z5295 u106 106),Z1271,Z1271⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6346,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u127 Z3250 127),(R Z7176 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4773 u96 96),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1399,(R (R Z5535 u96 96) u106 106),Z1399,Z1399⟩,⟨(R Z2672 u36 36),Z6594,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3464,Z7340,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4968 u76 76) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1618,(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),Z1618,Z1618⟩,⟨(R u127 Z2849 127),Z6789,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3692,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R Z7634 u94 94),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R (R Z5023 u38 38) u76 76) u102 102) u107 107),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5854 u107 107),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2914 49),(R Z6836 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4074 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1072,(R Z5180 u107 107),Z1072,Z1072⟩,⟨Z2153,Z6139,Z2153,Z2153⟩,⟨(R u127 Z3163 127),(R Z7047 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,(R (R (R Z4518 u38 38) u96 96) u102 102),Z406,Z406⟩,⟨Z1298,(R Z5356 u106 106),Z1298,Z1298⟩,⟨(R u113 Z2537 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z658 79),(R Z4856 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1444 u76 76) u124 124),(R (R (R Z5619 u38 38) u102 102) u107 107),(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R u113 Z2738 113),Z6695,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R (R Z7690 u94 94) u104 104),(R u1 Z42 1)⟩,⟨Z949,Z5074,Z949,Z949⟩,⟨(R u100 Z1860 100),Z5990,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2968,Z6897,Z2968,Z2968⟩⟩,⟨⟨(R Z270 u38 38),(R Z4146 u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z5223,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2329,(R Z6198 u82 82),Z2329,Z2329⟩,⟨Z3199,(R (R Z7094 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z459,(R (R Z4604 u38 38) u102 102),Z459,Z459⟩,⟨(R Z1338 u82 82),(R Z5400 u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u113 Z2570 113),Z6454,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3392,(R Z7253 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z696,(R (R Z4910 u76 76) u96 96),Z696,Z696⟩,⟨Z1502,(R Z5692 u106 106),Z1502,Z1502⟩,⟨(R Z2778 u38 38),(R (R Z6734 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3614,(R (R Z7511 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,Z7763,(R u65 Z116 65)⟩,⟨Z979,(R Z5108 u106 106),Z979,Z979⟩,⟨Z2001,(R Z6034 u82 82),Z2001,Z2001⟩,⟨(R Z3013 u124 124),Z6945,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z299 u102 102),Z4234,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1180 u88 88),(R (R Z5261 u96 96) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2373 u38 38),Z6302,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3232 63),Z7146,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4734 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1382,(R Z5491 u106 106),Z1382,Z1382⟩,⟨(R u113 Z2633 113),Z6558,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3436,(R (R Z7310 u24 24) u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z727 15),(R Z4939 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1518,(R (R Z5737 u96 96) u106 106),Z1518,Z1518⟩,⟨(R u63 Z2808 63),(R (R Z6757 u82 82) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3647,(R (R Z7529 u24 24) u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3879,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1021 u88 88),(R (R (R Z5139 u38 38) u96 96) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2084,Z6094,Z2084,Z2084⟩,⟨Z3093,(R (R Z6985 u94 94) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z349,Z4374,Z349,Z349⟩,⟨Z1280,(R Z5302 u107 107),Z1280,Z1280⟩,⟨(R u49 Z2514 49),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z586,(R Z4782 u124 124),Z586,Z586⟩,⟨Z1403,(R Z5541 u96 96),Z1403,Z1403⟩,⟨(R u100 Z2683 100),Z6615,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3489,(R Z7352 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4977 u76 76) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1630 u24 24),(R (R (R (R Z5805 u38 38) u102 102) u107 107) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2859,(R (R Z6796 u24 24) u88 88),Z2859,Z2859⟩,⟨Z3699,(R (R Z7553 u24 24) u88 88),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R (R Z7564 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R Z4990 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2883 u24 24),(R (R Z6802 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z179,Z3885,Z179,Z179⟩,⟨Z1046,(R (R Z5157 u38 38) u102 102),Z1046,Z1046⟩,⟨(R (R Z2130 u106 106) u107 107),Z6107,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨Z3124,Z7000,Z3124,Z3124⟩⟩,⟨⟨(R Z374 u24 24),(R Z4426 u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1287,(R Z5329 u96 96),Z1287,Z1287⟩,⟨(R u113 Z2526 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R Z591 u44 44),(R Z4797 u124 124),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1408,(R Z5559 u106 106),Z1408,Z1408⟩,⟨(R Z2695 u124 124),(R Z6630 u104 104),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3498,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,Z7646,(R u65 Z30 65)⟩,⟨Z885,(R (R Z5030 u76 76) u107 107),Z885,Z885⟩,⟨(R Z1789 u36 36),Z5955,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2940 113),Z6847,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1082,Z5194,Z1082,Z1082⟩,⟨(R Z2159 u44 44),Z6159,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3177,(R (R Z7054 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z429,(R Z4534 u96 96),Z429,Z429⟩,⟨Z1304,(R Z5365 u96 96),Z1304,Z1304⟩,⟨(R u49 Z2543 49),(R Z6406 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,(R Z7226 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z676,(R (R Z4871 u38 38) u102 102),Z676,Z676⟩,⟨Z1454,(R (R Z5656 u96 96) u106 106),Z1454,Z1454⟩,⟨Z2750,Z6713,Z2750,Z2750⟩,⟨Z3572,(R (R Z7499 u24 24) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R (R Z7712 u94 94) u104 104),(R u65 Z63 65)⟩,⟨Z961,(R Z5082 u107 107),Z961,Z961⟩,⟨(R Z1893 u38 38),Z5999,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2979,(R (R Z6906 u82 82) u94 94),Z2979,Z2979⟩⟩,⟨⟨Z276,(R Z4166 u107 107),Z276,Z276⟩,⟨Z1129,Z5234,Z1129,Z1129⟩,⟨(R Z2344 u111 111),(R Z6210 u82 82),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3211,Z7114,Z3211,Z3211⟩⟩,⟨⟨Z475,(R (R Z4618 u38 38) u102 102),Z475,Z475⟩,⟨Z1350,Z5416,Z1350,Z1350⟩,⟨Z2594,(R Z6494 u94 94),Z2594,Z2594⟩,⟨Z3401,(R Z7282 u82 82),Z3401,Z3401⟩⟩,⟨⟨Z708,(R Z4920 u76 76),Z708,Z708⟩,⟨Z1507,(R Z5707 u124 124),Z1507,Z1507⟩,⟨Z2790,Z6744,Z2790,Z2790⟩,⟨Z3619,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,Z7786,(R u65 Z128 65)⟩,⟨Z990,(R (R Z5118 u38 38) u102 102),Z990,Z990⟩,⟨(R (R Z2025 u104 104) u111 111),Z6050,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3018,(R (R Z6951 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),Z4266,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1259,(R (R (R Z5278 u38 38) u102 102) u106 106),Z1259,Z1259⟩,⟨(R (R Z2399 u102 102) u106 106),Z6319,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3239 63),Z7162,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1390,(R Z5519 u124 124),Z1390,Z1390⟩,⟨Z2647,Z6571,Z2647,Z2647⟩,⟨Z3454,(R (R Z7317 u24 24) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z734 15),(R Z4949 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5790 u38 38) u102 102) u107 107),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2826 63),(R Z6768 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3665,(R (R Z7538 u24 24) u88 88),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,Z7577,(R u1 Z18 1)⟩,⟨(R u15 Z766 15),(R Z5001 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5821 u106 106) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2906 u104 104),(R Z6818 u94 94),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4016 u38 38) u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1053,(R (R Z5162 u38 38) u102 102),Z1053,Z1053⟩,⟨(R Z2135 u107 107),Z6118,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u63 Z3128 63),Z7026,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z390,Z4466,Z390,Z390⟩,⟨Z1291,Z5337,Z1291,Z1291⟩,⟨(R u113 Z2530 113),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4820 u107 107),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1412,(R Z5572 u107 107),Z1412,Z1412⟩,⟨(R u49 Z2707 49),Z6662,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,(R (R Z7408 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3773,(R Z7672 u104 104),Z35⟩,⟨Z889,(R (R Z5042 u76 76) u107 107),Z889,Z889⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5963 u82 82),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2952 113),Z6880,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4120 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1086,(R (R Z5199 u38 38) u102 102),Z1086,Z1086⟩,⟨(R Z2214 u44 44),(R Z6174 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3188,(R (R Z7085 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4592 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1308,(R Z5372 u96 96),Z1308,Z1308⟩,⟨(R u49 Z2547 49),(R Z6422 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,(R (R Z7238 u82 82) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z689,(R (R Z4887 u106 106) u124 124),Z689,Z689⟩,⟨Z1491,(R (R Z5672 u38 38) u102 102),Z1491,Z1491⟩,⟨Z2762,(R Z6720 u94 94),Z2762,Z2762⟩,⟨Z3579,(R (R Z7503 u24 24) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R Z7721 u94 94),(R u65 Z70 65)⟩,⟨Z967,Z5088,Z967,Z967⟩,⟨(R Z1919 u102 102),Z6018,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2987,(R Z6915 u82 82),Z2987,Z2987⟩⟩,⟨⟨Z287,Z4186,Z287,Z287⟩,⟨Z1167,Z5246,Z1167,Z1167⟩,⟨Z2354,(R Z6226 u82 82),Z2354,Z2354⟩,⟨Z3220,(R Z7127 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z483,(R Z4672 u106 106),Z483,Z483⟩,⟨Z1369,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1369,Z1369⟩,⟨(R u49 Z2598 49),(R Z6523 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3415,(R Z7292 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R Z718 u94 94),(R Z4925 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1511,(R (R (R Z5720 u38 38) u96 96) u102 102),Z1511,Z1511⟩,⟨(R Z2800 u102 102),(R Z6748 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3635,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z7839,Z141⟩,⟨Z1005,(R (R Z5129 u38 38) u102 102),Z1005,Z1005⟩,⟨Z2040,Z6066,Z2040,Z2040⟩,⟨(R u127 Z3057 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4290 u107 107),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1265,(R (R Z5284 u38 38) u102 102),Z1265,Z1265⟩,⟨(R u112 (R u108 Z2492 108) 112),Z6338,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨(R u63 Z3247 63),Z7170,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4768,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1395,(R Z5526 u107 107),Z1395,Z1395⟩,⟨Z2669,Z6587,Z2669,Z2669⟩,⟨Z3460,Z7324,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R (R Z5796 u38 38) u102 102) u106 106) u107 107),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2841 127),Z6776,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3689,(R (R Z7544 u24 24) u88 88),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7596,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5011 u76 76) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1736 u36 36),(R (R Z5840 u106 106) u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6826,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4058 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1063,(R Z5175 u106 106),Z1063,Z1063⟩,⟨Z2144,Z6130,Z2144,Z2144⟩,⟨(R u127 Z3153 127),(R Z7040 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4506 u124 124),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1295,(R Z5350 u124 124),Z1295,Z1295⟩,⟨(R u113 Z2534 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4836 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1441 u76 76) u96 96),(R (R Z5606 u96 96) u124 124),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u113 Z2731 113),Z6669,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3531,(R Z7423 u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3792,Z7685,(R u1 Z39 1)⟩,⟨Z941,(R Z5062 u96 96),Z941,Z941⟩,⟨(R u100 Z1854 100),(R (R Z5975 u24 24) u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2958 113),Z6891,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z261,Z4134,Z261,Z261⟩,⟨Z1096,(R Z5206 u124 124),Z1096,Z1096⟩,⟨Z2318,(R Z6186 u82 82),Z2318,Z2318⟩,⟨Z3196,(R (R Z7091 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4598 u38 38) u102 102) u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1330,(R (R Z5387 u38 38) u102 102),Z1330,Z1330⟩,⟨(R u49 Z2551 49),Z6442,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3375,(R (R Z7245 u82 82) u94 94),Z3375,Z3375⟩⟩,⟨⟨Z693,(R Z4907 u76 76),Z693,Z693⟩,⟨(R Z1497 u94 94),(R (R Z5677 u38 38) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2775,Z6728,Z2775,Z2775⟩,⟨Z3594,(R (R Z7508 u24 24) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,Z7755,(R u1 Z92 1)⟩,⟨Z973,Z5103,Z973,Z973⟩,⟨Z1977,Z6026,Z1977,Z1977⟩,⟨Z2998,(R (R Z6932 u24 24) u88 88),Z2998,Z2998⟩⟩,⟨⟨(R Z296 u102 102),(R Z4210 u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1176 u88 88),(R Z5256 u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z6294 u24 24) u88 88),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R Z3227 u94 94),Z7136,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z502,Z4726,Z502,Z502⟩,⟨Z1376,(R (R Z5478 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u113 Z2622 113),Z6547,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3432,(R (R Z7307 u24 24) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4935 u76 76) u124 124),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1515,(R (R Z5726 u96 96) u107 107),Z1515,Z1515⟩,⟨(R Z2804 u102 102),(R (R Z6753 u82 82) u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3642,(R (R Z7525 u24 24) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3876,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5135,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R Z2055 u36 36) u48 48),Z6078,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z3082,(R Z6975 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4334 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1273,(R (R Z5296 u106 106) u124 124),Z1273,Z1273⟩,⟨(R u49 Z2509 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z567,(R (R Z4775 u38 38) u102 102),Z567,Z567⟩,⟨Z1400,(R (R Z5536 u96 96) u107 107),Z1400,Z1400⟩,⟨(R Z2673 u36 36),Z6595,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3465,(R Z7343 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4970 u38 38) u76 76) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1627 u24 24),(R (R (R Z5801 u38 38) u102 102) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 Z2850 127),(R (R Z6793 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3694,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R Z7637 u94 94),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1765,(R (R Z5855 u107 107) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2917 49),(R Z6837 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z218,(R (R Z4080 u76 76) u96 96),Z218,Z218⟩,⟨Z1074,Z5184,Z1074,Z1074⟩,⟨Z2154,(R Z6142 u104 104),Z2154,Z2154⟩,⟨(R u127 Z3164 127),(R Z7049 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1299,(R Z5357 u107 107),Z1299,Z1299⟩,⟨(R u113 Z2538 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,(R Z7215 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4857 u96 96) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z5622 u38 38) u102 102),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2739 113),Z6698,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3543,(R (R Z7491 u24 24) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R Z7694 u94 94),(R u1 Z43 1)⟩,⟨Z950,Z5076,Z950,Z950⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5991,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2972,Z6899,Z2972,Z2972⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4154 u38 38) u102 102),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z5224 u96 96),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2330,(R Z6199 u82 82),Z2330,Z2330⟩,⟨Z3200,Z7095,Z3200,Z3200⟩⟩,⟨⟨Z463,(R (R Z4610 u38 38) u102 102),Z463,Z463⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5401 u106 106) u124 124),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u113 Z2572 113),Z6482,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3393,(R Z7254 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z697,(R (R (R Z4912 u38 38) u76 76) u102 102),Z697,Z697⟩,⟨Z1503,(R Z5693 u107 107),Z1503,Z1503⟩,⟨(R Z2779 u38 38),Z6735,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3615,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,Z7765,(R u65 Z117 65)⟩,⟨Z980,(R Z5109 u107 107),Z980,Z980⟩,⟨Z2002,(R Z6035 u82 82),Z2002,Z2002⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z6947 u24 24) u88 88),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨Z300,(R Z4248 u124 124),Z300,Z300⟩,⟨Z1235,(R Z5265 u96 96),Z1235,Z1235⟩,⟨(R u112 Z2377 112),(R Z6306 u94 94),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3233 63),(R Z7152 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4735 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1383,(R (R Z5492 u106 106) u124 124),Z1383,Z1383⟩,⟨(R u113 Z2634 113),Z6559,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,(R (R Z7311 u24 24) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z730 15),(R Z4940 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1519,(R (R Z5738 u96 96) u107 107),Z1519,Z1519⟩,⟨(R u63 Z2811 63),(R Z6761 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3649,(R (R Z7530 u24 24) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3880,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5141 u96 96) u106 106),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2104,Z6095,Z2104,Z2104⟩,⟨(R Z3094 u44 44),(R Z6986 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z353,(R Z4378 u96 96),Z353,Z353⟩,⟨Z1282,Z5306,Z1282,Z1282⟩,⟨(R u49 Z2515 49),(R (R Z6361 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),(R (R Z7191 u82 82) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4783,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1404,(R (R (R Z5552 u38 38) u102 102) u106 106),Z1404,Z1404⟩,⟨(R u100 Z2685 100),Z6618,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3491,Z7353,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z751 79),(R Z4978 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z5806 u38 38) u102 102) u107 107),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2860,(R (R Z6797 u24 24) u88 88),Z2860,Z2860⟩,⟨Z3703,(R (R Z7555 u24 24) u88 88),Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31864 ok31864)
