import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s28851 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359007) (lf 828755795293700138) (lf 90117)) (node (lf 270359) (lf 123158390014004) (lf 270359) (lf 270359)) (node (lf 136902151184565) (lf 1080976068271767596) (lf 136902151184565) (lf 136902151184565)) (node (lf 140752589668572) (lf 630578720528236552) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 5033287691) (lf 3162443) (lf 101162049634360) (lf 5033287691)) (node (lf 1026919682161262724) (lf 119859854671962) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1581247) (lf 1008919579919499340) (lf 1581247) (lf 1581247)) (node (lf 16040943787) (lf 738667311682322444) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940489) (lf 878285499884830736) (lf 120952453791824) (lf 9731940489)) (node (lf 11745452175) (lf 1008908581313396760) (lf 11745452175) (lf 11745452175)) (node (lf 99740291233316286277107722) (lf 860290893927120932) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443662517) (lf 6936723450620822208532) (lf 16443662517) (lf 16443662517))) (node (node (lf 48932092846089) (lf 4496654376) (lf 48932092846089) (lf 48932092846089)) (node (lf 134702322573461) (lf 819750793317302312) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106587207) (lf 122608163520572) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007679) (lf 828752498369429540) (lf 1007679) (lf 1007679)))) (node (node (node (lf 1597587) (lf 3457321) (lf 93465468338218) (lf 1597587)) (node (lf 1564823) (lf 100066497888310) (lf 1564823) (lf 1564823)) (node (lf 103916399648923) (lf 1008908582789791790) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876131) (lf 738665111585325064) (lf 1876131) (lf 1876131))) (node (node (lf 42333143965709) (lf 3473755) (lf 891816085010546748) (lf 42333143965709)) (node (lf 819750800901554310) (lf 123154966347792) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1597507) (lf 1117024664016584816) (lf 1597507) (lf 1597507)) (node (lf 7449960495) (lf 6789203536828359393292) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161207443) (lf 123158389719056) (lf 14161207443) (lf 14161207443)) (node (lf 32439150206995) (lf 837755296490520604) (lf 32439150206995) (lf 32439150206995)) (node (lf 12249052440094493458500) (lf 1004400584578973734) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16577781975) (lf 7748479269057321205780) (lf 16577781975) (lf 16577781975))) (node (node (lf 828750302635262088) (lf 131954482479144) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1499191) (lf 123157785034792) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 6375997508) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445859000902036996286) (lf 891802891542118436) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 738671712145571973) (lf 3195187) (lf 8117414167024857743410) (lf 738671712145571973)) (node (lf 10805780625) (lf 963877535526600768) (lf 10805780625) (lf 10805780625)) (node (lf 35738222026781) (lf 1008923976355463220) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 828737103596027912) (lf 7852564517) (lf 7852564517))) (node (node (lf 7526974222789667537028) (lf 3506545) (lf 1098981670956695612) (lf 7526974222789667537028)) (node (lf 10920940896786378440712) (lf 123154967003152) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1035941177349128326) (lf 105012487913480) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1657386792662138960) (lf 846753702739410956) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12147925139) (lf 927848735823216664) (lf 12147925139) (lf 12147925139)) (node (lf 8929061901273685835922) (lf 1116978477548273692) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071978770998050958) (lf 105014769516586) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140754200477940) (lf 6789149506826970382372) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 8043618171440365453450) (lf 113260637044780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653869361651826838) (lf 136347764326440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 122608834707526) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195139) (lf 9003001990056021557284) (lf 3195139) (lf 3195139)))) (node (node (node (lf 22541666230281) (lf 3473723) (lf 945853785262669874) (lf 22541666230281)) (node (lf 1351717) (lf 123158994116684) (lf 1351717) (lf 1351717)) (node (lf 68723570745373) (lf 1117015865104990262) (lf 68723570745373) (lf 68723570745373)) (node (lf 8121032807) (lf 74772696924168) (lf 8121032807) (lf 8121032807))) (node (node (lf 13892722831) (lf 3375485) (lf 120952453726276) (lf 13892722831)) (node (lf 1053944579064422562) (lf 864774695634173976) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7047159877) (lf 105012756348940) (lf 7047159877) (lf 7047159877)) (node (lf 16577880243) (lf 990868890010189836) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 878301993364799516) (lf 5838921751) (lf 5838921751)) (node (lf 64325255864357) (lf 1008919576698273820) (lf 64325255864357) (lf 64325255864357)) (node (lf 14698602707) (lf 1099000916571226162) (lf 14698602707) (lf 14698602707)) (node (lf 16846250203) (lf 6936777502612443775012) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719730843) (lf 918841538044854318) (lf 121508719730843) (lf 121508719730843)) (node (lf 31339638497305) (lf 864791188308672556) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832853197) (lf 12818645072) (lf 14832853197) (lf 14832853197)) (node (lf 3522833) (lf 846767994779959334) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 846770192997908522) (lf 1138821)) (node (lf 188431) (lf 837769597188259894) (lf 188431) (lf 188431)) (node (lf 1116998273120780468) (lf 123159664312364) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 140752589668512) (lf 666607516205088776) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 11476770955) (lf 3342667) (lf 891813888269008952) (lf 11476770955)) (node (lf 25841275035655) (lf 136354475827320) (lf 25841275035655) (lf 25841275035655)) (node (lf 1581121) (lf 1117015866581385292) (lf 1581121) (lf 1581121)) (node (lf 16175161549) (lf 6936723446222775697420) (lf 16175161549) (lf 16175161549))) (node (node (lf 1204243) (lf 89619861700624) (lf 115455700959314) (lf 1204243)) (node (lf 8781505959233624260750) (lf 8855301930079440338968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8634058124478226456770) (lf 909832139095752740) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16443547829) (lf 801722102096216084) (lf 16443547829) (lf 16443547829))) (node (node (lf 84628054252200188107210760) (lf 100066497314856) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101716973625493) (lf 1116988373152940072) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 1004418178241675324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105591) (lf 846766895268331556) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 828760192534904882) (lf 1409392645)) (node (lf 8191210140627507527822) (lf 927843788759089210) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 138001394393243) (lf 7084369478396991160372) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892515) (lf 6789149491433807593480) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 103361072889916) (lf 81000834017446539126980612)) (node (lf 8486322024707295297670) (lf 1008906381753237520) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 12818571332) (lf 1630403) (lf 1630403)) (node (lf 16175194343) (lf 7305739392490930634764) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 89620398538776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 92484965266054652776169490) (lf 1116978477548240924) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 13758980237) (lf 122606687125542) (lf 13758980237) (lf 13758980237)) (node (lf 2039929) (lf 81369229721620) (lf 2039929) (lf 2039929))) (node (node (lf 3959644179) (lf 13087244328) (lf 3959644179) (lf 3959644179)) (node (lf 93696104730989123407757334) (lf 1116998268757737512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 50033349713947) (lf 12818513988) (lf 50033349713947) (lf 50033349713947)) (node (lf 8658067521) (lf 7748542328248197529636) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9597689991) (lf 3424565) (lf 97861904138290) (lf 9597689991)) (node (lf 15100813457) (lf 123158188548160) (lf 15100813457) (lf 15100813457)) (node (lf 33539064438813) (lf 1080987067951743028) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443547813) (lf 846751501300236296) (lf 16443547813) (lf 16443547813))) (node (node (lf 918820095555379332) (lf 3309941) (lf 103361073053756) (lf 918820095555379332)) (node (lf 58827026571307) (lf 83565836828696) (lf 58827026571307) (lf 58827026571307)) (node (lf 5973270597) (lf 105012488110088) (lf 5973270597) (lf 5973270597)) (node (lf 1974511) (lf 76972793823244) (lf 1974511) (lf 1974511))) (node (node (lf 99516071190661) (lf 123156242300952) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638579221) (lf 1008905283046899740) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843434573) (lf 105014769614890) (lf 62127843434573) (lf 62127843434573)) (node (lf 140754200477880) (lf 747687704002871332) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 51131384569877) (lf 119859854393388) (lf 51131384569877) (lf 51131384569877)) (node (lf 31339772813353) (lf 864786790262095916) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675162) (lf 122608834904134) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 6936741474914936373286) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79790579942186610048679940) (lf 3408193) (lf 846777889579302968) (lf 79790579942186610048679940)) (node (lf 29139809902597) (lf 963883583041880142) (lf 29139809902597) (lf 29139809902597)) (node (lf 106115557138589) (lf 1008919578711539770) (lf 106115557138589) (lf 106115557138589)) (node (lf 8121032745) (lf 1098953083654569992) (lf 8121032745) (lf 8121032745))) (node (node (lf 13892706439) (lf 3473789) (lf 1098993765584617540) (lf 13892706439)) (node (lf 33538124898341) (lf 123155503218712) (lf 33538124898341) (lf 33538124898341)) (node (lf 5973352457) (lf 105012756545548) (lf 5973352457) (lf 5973352457)) (node (lf 2007157) (lf 6567779561946705330196) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 918841536836894748) (lf 14429659287) (lf 14429659287)) (node (lf 64325524299797) (lf 9150666010240467468316) (lf 64325524299797) (lf 64325524299797)) (node (lf 8929206034056095482002) (lf 122607895085112) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329235005) (lf 801730898994544676) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914654638221) (lf 123156980588590) (lf 103914654638221) (lf 103914654638221)) (node (lf 66524816023593) (lf 1116992771199516716) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101304989) (lf 1098993770618060882) (lf 15101304989) (lf 15101304989)) (node (lf 3326229) (lf 91265371242534) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 891806189405896746) (lf 1138823)) (node (lf 1319055) (lf 918841538581725238) (lf 1319055) (lf 1319055)) (node (lf 1531963) (lf 131956428636204) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 6125057697579801018376) (lf 876647) (lf 876647))) (node (node (lf 11476885643) (lf 3490127) (lf 1098979471933440056) (lf 11476885643)) (node (lf 30239724199943) (lf 684626311150501904) (lf 30239724199943) (lf 30239724199943)) (node (lf 11806492703664705601568) (lf 1080987069696573518) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 131957100675276) (lf 9002758782482003574796) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 5570224147) (lf 878301992559493136) (lf 134148204068952) (lf 5570224147)) (node (lf 16174817425) (lf 1008923974476415000) (lf 16174817425) (lf 16174817425)) (node (lf 8634058124478159274122) (lf 1004418176631062564) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147447) (lf 801722103438393364) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520954912905) (lf 107215269134376) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702859460773) (lf 1080962874132037672) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116066455) (lf 105015977771068) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056439) (lf 9002857874867945439268) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 7748461271151486107698) (lf 4630683653)) (node (lf 4362346525) (lf 123158390063162) (lf 4362346525) (lf 4362346525)) (node (lf 7010609527555859234970) (lf 837768495059386420) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 747672311913824264) (lf 1990851) (lf 1990851))) (node (node (lf 86321394720907) (lf 3309923) (lf 891816086218522684) (lf 86321394720907)) (node (lf 31338833174537) (lf 1008911879311458320) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 860288693024784392) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 9002839847275296391180) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182836929063844724740) (lf 810737553325326360) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 102816619602099) (lf 819740897712635932) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523139655) (lf 1004418176765280294) (lf 44535523139655) (lf 44535523139655)) (node (lf 66527500640313) (lf 81369766690836) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361547) (lf 98960543219756) (lf 10537361547) (lf 10537361547)) (node (lf 101717107859607) (lf 123159127375912) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825607806998102042) (lf 122610311200836) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249018097) (lf 990882084149657636) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208351879) (lf 3473719) (lf 1098976173398458418) (lf 11208351879)) (node (lf 303139) (lf 1080971125838446656) (lf 303139) (lf 303139)) (node (lf 35738221977629) (lf 1116991671956865076) (lf 35738221977629) (lf 35738221977629)) (node (lf 6912794663) (lf 846751503716155400) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154255887) (lf 3408249) (lf 108857020432452) (lf 3154255887)) (node (lf 90067113590792198824411146) (lf 123155503185944) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047094343) (lf 860268902083624972) (lf 7047094343) (lf 7047094343)) (node (lf 7852679251) (lf 9002902897670079692812) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537312389) (lf 107212585271320) (lf 10537312389) (lf 10537312389)) (node (lf 64325524299827) (lf 7084387479601361141788) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843434513) (lf 1004403883919212594) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389615723) (lf 6936741473815424745508) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736280076) (lf 136350381572140) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35737953558553) (lf 819754091852234796) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605901) (lf 122609103208522) (lf 68725718605901) (lf 68725718605901)) (node (lf 3244301) (lf 6936804525309719674918) (lf 3244301) (lf 3244301)))) (node (node (node (lf 684626317392527492) (lf 3522881) (lf 846777890921480248) (lf 684626317392527492)) (node (lf 88253503491431971867082756) (lf 123159664943190) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105565801365660) (lf 1008918479602548800) (lf 105565801365660) (lf 105565801365660)) (node (lf 7449960491) (lf 6272631652368769122316) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035172900632860393480) (lf 3383707) (lf 134148204068932) (lf 10035172900632860393480)) (node (lf 1351112876580225060) (lf 1008901984243531800) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 12101532535098593280008) (lf 105013293121556) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 13724936103172250681444) (lf 7453223277486374420500) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429642887) (lf 981891931620196380) (lf 14429642887) (lf 14429642887)) (node (lf 101716973740197) (lf 102258474057768) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443482261) (lf 1004418177973239864) (lf 16443482261) (lf 16443482261)) (node (lf 14020102025499227422780) (lf 801730900605157412) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 121508719730829) (lf 819754099167117364) (lf 121508719730829) (lf 121508719730829)) (node (lf 94300641405253634983526424) (lf 102262903357484) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1826911) (lf 6980100184) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 91266445082662) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 891806191687614506) (lf 1204363)) (node (lf 1269903) (lf 123157517459510) (lf 1269903) (lf 1269903)) (node (lf 94905178124558541550665754) (lf 131949717749804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 6936714436824497684488) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3342675) (lf 1098979471933505592) (lf 1155085)) (node (lf 88859811120682653817520134) (lf 1008892088101863440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17248559293) (lf 1117015867252473942) (lf 17248559293) (lf 17248559293)) (node (lf 1957999) (lf 765688907030675468) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 918841536031588368) (lf 10403094675) (lf 10403094675)) (node (lf 131954281660560) (lf 9150666008041444212760) (lf 131954281660560) (lf 131954281660560)) (node (lf 42336231399437) (lf 1004423674189283364) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130775) (lf 828743702276407316) (lf 16712130775) (lf 16712130775))) (node (node (lf 720660063086346376) (lf 119859854393384) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9002857885867424759972) (lf 864791188308672552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553853078) (lf 111063492804676) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023663) (lf 90165859614756) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11074084997) (lf 3408175) (lf 9002839868166017318962) (lf 11074084997)) (node (lf 10805813401) (lf 107214866972730) (lf 10805813401) (lf 10805813401)) (node (lf 9224227823600260169882) (lf 864790092823658548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 7305712368694143107080) (lf 7852597349) (lf 7852597349))) (node (node (lf 112709673787525) (lf 3375473) (lf 8117477222917199183932) (lf 112709673787525)) (node (lf 57728185999397) (lf 1008923973939544080) (lf 57728185999397) (lf 57728185999397)) (node (lf 127008023109831) (lf 122604673859592) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855513644349823500462) (lf 846753701128798220) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516071190675) (lf 837759151089598488) (lf 99516071190675) (lf 99516071190675)) (node (lf 6863008549520194945170) (lf 963856087935975452) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131405532717255) (lf 1099000915765919782) (lf 131405532717255) (lf 131405532717255)) (node (lf 113643749955258445145505848) (lf 1098959680724205588) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111123) (lf 102265520603180) (lf 14698111123) (lf 14698111123)) (node (lf 135801968418967) (lf 131956428636200) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003542139083) (lf 134153237332036) (lf 138003542139083) (lf 138003542139083)) (node (lf 17248952513) (lf 9002956954059747770404) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13356032135) (lf 3277113) (lf 9002902918560800620594) (lf 13356032135)) (node (lf 1351843) (lf 927853686511222860) (lf 1351843) (lf 1351843)) (node (lf 68723839311901) (lf 9150449851752004452406) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781927) (lf 74773770567688) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301985295) (lf 3506553) (lf 111056043720772) (lf 5301985295)) (node (lf 90068884532267569981440010) (lf 783709901133545496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7047012361) (lf 860288693293219852) (lf 7047012361) (lf 7047012361)) (node (lf 16846332147) (lf 990868890010124300) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 783715955829489692) (lf 1237015) (lf 1237015)) (node (lf 33538930286629) (lf 1008911880116764700) (lf 33538930286629) (lf 33538930286629)) (node (lf 7583965201) (lf 1004411580500721714) (lf 7583965201) (lf 7583965201)) (node (lf 8255266875) (lf 7748398213060121411620) (lf 8255266875) (lf 8255266875))) (node (node (lf 103914386186389) (lf 878301994572759086) (lf 103914386186389) (lf 103914386186389)) (node (lf 66524279136281) (lf 1080962874132037676) (lf 66524279136281) (lf 66524279136281)) (node (lf 1567303803656044572) (lf 115461539381328) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3375377) (lf 8117396146029278461990) (lf 3375377) (lf 3375377)))) (node (node (node (lf 83572548509828) (lf 3293509) (lf 891813885987291192) (lf 83572548509828)) (node (lf 88255274414894044026257412) (lf 117660831416406) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 532543) (lf 1080987068757049408) (lf 532543) (lf 532543)) (node (lf 2056427) (lf 7305649320498383061004) (lf 2056427) (lf 2056427))) (node (node (lf 10035389081661512712200) (lf 3539327) (lf 108858631127110) (lf 10035389081661512712200)) (node (lf 11142112669538808283150) (lf 7084369463003828371480) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 58829979639883) (lf 1004393987374891044) (lf 58829979639883) (lf 58829979639883)) (node (lf 13724936101522781798452) (lf 738671709728833556) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 31338296188949) (lf 1116999920441557020) (lf 31338296188949) (lf 31338296188949)) (node (lf 103915996995733) (lf 131948911886376) (lf 103915996995733) (lf 103915996995733)) (node (lf 16376283284) (lf 105015709335608) (lf 16376283284) (lf 16376283284)) (node (lf 1056887) (lf 828752496758816804) (lf 1056887) (lf 1056887))) (node (node (lf 8117414157133615939724) (lf 918841538447507508) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115288719513) (lf 1116998268757737516) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843423) (lf 134153237332072) (lf 1843423) (lf 1843423)) (node (lf 3440925) (lf 1098969576328986662) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 828755795830571050) (lf 155653)) (node (lf 270351) (lf 1116991671687872547) (lf 270351) (lf 270351)) (node (lf 136901614280857) (lf 1117004865827602476) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709958095008) (lf 630578721601978376) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 5033517067) (lf 3244363) (lf 7453376419664914595896) (lf 5033517067)) (node (lf 1026919682161262724) (lf 131956429054064) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1564859) (lf 1008923977966075980) (lf 1564859) (lf 1564859)) (node (lf 16846250187) (lf 6272640659568023879692) (lf 16846250187) (lf 16846250187))) (node (node (lf 10805715085) (lf 734172510832263184) (lf 6980042832) (lf 10805715085)) (node (lf 16040452267) (lf 9150422813661565763608) (lf 16040452267) (lf 16040452267)) (node (lf 120410416455883) (lf 105014366863396) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712114405) (lf 747678906567671828) (lf 16712114405) (lf 16712114405))) (node (node (lf 84626873552489231146975240) (lf 95668450738216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916265447589) (lf 837765192095219752) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254355) (lf 1004411581171810364) (lf 65426915254355) (lf 65426915254355)) (node (lf 974959) (lf 9002839860469435924516) (lf 974959) (lf 974959)))) (node (node (node (lf 7158066364012550996100) (lf 3506473) (lf 9002956957358282653738) (lf 7158066364012550996100)) (node (lf 1826967) (lf 107214598537270) (lf 1826967) (lf 1826967)) (node (lf 138001394393267) (lf 1008911881324724270) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925351) (lf 738665112659066888) (lf 1925351) (lf 1925351))) (node (node (lf 42334217707533) (lf 3490139) (lf 103359462277180) (lf 42334217707533)) (node (lf 1035927981531652258) (lf 1080943082922672144) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 565315) (lf 131956428734576) (lf 565315) (lf 565315)) (node (lf 7449927727) (lf 801717704049704972) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013756563) (lf 1080971122617221136) (lf 12013756563) (lf 12013756563)) (node (lf 63225878454323) (lf 864776894657396764) (lf 63225878454323) (lf 63225878454323)) (node (lf 12249052440094493458444) (lf 1004403883113906214) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16577781943) (lf 846758099712180244) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 136350381572136) (lf 1269787) (lf 1269787)) (node (lf 31339772796967) (lf 102262903357480) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 14965932100) (lf 8120901657) (lf 8120901657)) (node (lf 2105473) (lf 891802892078989348) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1105927) (lf 3227955) (lf 846774593460338738) (lf 1105927)) (node (lf 12953329817) (lf 981890282822516800) (lf 12953329817) (lf 12953329817)) (node (lf 68723839311931) (lf 1008926175378751540) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 828737104132898824) (lf 6778560549) (lf 6778560549))) (node (node (lf 918813498284261508) (lf 3539313) (lf 945859281747066940) (lf 918813498284261508)) (node (lf 10920940896786378424328) (lf 702645107706527768) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1035945575395639430) (lf 945860934235734024) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1657395039200723024) (lf 891789696731480076) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 86321931657349) (lf 963859940656201752) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482805) (lf 85770228826140) (lf 1482805) (lf 1482805)) (node (lf 1071978770998018190) (lf 122606955561002) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153058410315284664) (lf 6936723459416915230756) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1286173) (lf 117658683621420) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 810743593928343596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407790235) (lf 1004418178912763974) (lf 138003407790235) (lf 138003407790235)) (node (lf 3219847) (lf 1098968476817358884) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1677860873) (lf 3506491) (lf 9002956961756329164850) (lf 1677860873)) (node (lf 29140078370853) (lf 1080976073842098252) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557187765) (lf 1008911882130030650) (lf 106115557187765) (lf 106115557187765)) (node (lf 8121098345) (lf 74773770665992) (lf 8121098345) (lf 8121098345))) (node (node (lf 11745222795) (lf 3391869) (lf 6979977284) (lf 11745222795)) (node (lf 1053937981793255562) (lf 918817891967926296) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5973254153) (lf 76972189941772) (lf 5973254153) (lf 5973254153)) (node (lf 16846315731) (lf 76972793987084) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268893331) (lf 837759151358033948) (lf 10268893331) (lf 10268893331)) (node (lf 64325255864341) (lf 1080987066341130268) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 860290895269298232) (lf 16309215443) (lf 16309215443)) (node (lf 16846250171) (lf 801730898189238308) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521223348365) (lf 927837191689322542) (lf 88521223348365) (lf 88521223348365)) (node (lf 66524279119913) (lf 918834384642424876) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853149) (lf 6980100176) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 846767995316830246) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 846770193803214890) (lf 1204357)) (node (lf 86441664369572614215221262) (lf 878304194132918326) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1116994424628740248) (lf 1080981565829988396) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 843877) (lf 666607517547266056) (lf 843877) (lf 843877))) (node (node (lf 13624254603) (lf 3457357) (lf 909828285704781880) (lf 13624254603)) (node (lf 56628003282983) (lf 15033720956) (lf 56628003282983) (lf 56628003282983)) (node (lf 11806208975238779568160) (lf 123158993535052) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175112397) (lf 747674508521160716) (lf 16175112397) (lf 16175112397))) (node (node (lf 3422724115) (lf 783715955024183312) (lf 1098993765584666706) (lf 3422724115)) (node (lf 12953444497) (lf 9150449835259330035736) (lf 12953444497) (lf 12953444497)) (node (lf 8043708269824413548682) (lf 1004413778584485924) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117027414004498612) (lf 7305712375291212873748) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 84628054252200188107194376) (lf 107214597963816) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 134702591025317) (lf 819754091852234792) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215052822) (lf 105015977639996) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105583) (lf 846766895805202468) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 7305739413381651562546) (lf 2483134469)) (node (lf 1318945) (lf 963877535123947578) (lf 1318945) (lf 1318945)) (node (lf 102816351084699) (lf 7896026217641687826484) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 6936723444023752441864) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136398098442) (lf 3514795) (lf 7453376421863937851452) (lf 81000834017453136398098442)) (node (lf 31338833174565) (lf 7084387473004291375120) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 860268901815189512) (lf 1663171) (lf 1663171)) (node (lf 16175194319) (lf 828739302619283468) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 107212584583192) (lf 1220629) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 85770228793372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832738445) (lf 1004411579695415334) (lf 14832738445) (lf 14832738445)) (node (lf 66528306077785) (lf 81369766592532) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959644171) (lf 95668450738220) (lf 3959644171) (lf 3959644171)) (node (lf 101717107957927) (lf 105561438289960) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626072694811) (lf 6376063044) (lf 67626072694811) (lf 67626072694811)) (node (lf 8658034801) (lf 909817290588504100) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 945853783786160178) (lf 10134560903)) (node (lf 15101075617) (lf 123158187761728) (lf 15101075617) (lf 15101075617)) (node (lf 68723570860077) (lf 1117015864970772532) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 7305757404690416893960) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3342709) (lf 1098981670956761148) (lf 1171471)) (node (lf 32438613270539) (lf 810731499300388888) (lf 32438613270539) (lf 32438613270539)) (node (lf 7047012421) (lf 122604674154504) (lf 7047012421) (lf 7047012421)) (node (lf 2105585) (lf 7453376395475658784780) (lf 2105585) (lf 2105585))) (node (node (lf 10268876933) (lf 123158389784600) (lf 10268876933) (lf 10268876933)) (node (lf 64325255864371) (lf 9150395794262824747036) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523155985) (lf 105014769680426) (lf 44535523155985) (lf 44535523155985)) (node (lf 140754200461496) (lf 747687705076613156) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 51131384569869) (lf 15033720876) (lf 51131384569869) (lf 51131384569869)) (node (lf 31339772813337) (lf 918829986595848236) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029609626) (lf 1099000917913403462) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326211) (lf 765703203097755686) (lf 3326211) (lf 3326211)))) (node (node (node (lf 84122371432583) (lf 3440961) (lf 7453331383668640809016) (lf 84122371432583)) (node (lf 55528894308389) (lf 123159128072270) (lf 55528894308389) (lf 55528894308389)) (node (lf 864795044787683484) (lf 1008923976758116410) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 108807751488355205487820840) (lf 6124985642184786214924) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13892968591) (lf 3506557) (lf 120952453791812) (lf 13892968591)) (node (lf 24741897609229) (lf 1080947480969183256) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047094281) (lf 1098983321835044876) (lf 7047094281) (lf 7047094281)) (node (lf 68727597867123) (lf 6789140490831622602772) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282159251) (lf 927831143905607708) (lf 12282159251) (lf 12282159251)) (node (lf 64324987297813) (lf 95660598984744) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443482323) (lf 1004411580903374904) (lf 16443482323) (lf 16443482323)) (node (lf 14020102025499227619420) (lf 7748434241857140441124) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 103914386137229) (lf 123158389964846) (lf 103914386137229) (lf 103914386137229)) (node (lf 66524816023577) (lf 864793387331960876) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709890863261) (lf 1099000918718709842) (lf 123709890863261) (lf 123709890863261)) (node (lf 3375385) (lf 91266444984358) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 93463857627178) (lf 1204359)) (node (lf 1564833) (lf 963877534855512118) (lf 1564833) (lf 1564833)) (node (lf 33539064487979) (lf 136354475212844) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 6272631650169745866760) (lf 942183) (lf 942183))) (node (node (lf 13624369291) (lf 3162451) (lf 945857082723811384) (lf 13624369291)) (node (lf 56628540203047) (lf 1008889889078575120) (lf 56628540203047) (lf 56628540203047)) (node (lf 11806492703664705568800) (lf 1117015866715603022) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16108044492) (lf 6567806579146423091212) (lf 16108044492) (lf 16108044492))) (node (node (lf 5570256915) (lf 837759150552727568) (lf 1098999263142936668) (lf 5570256915)) (node (lf 12886327440) (lf 1080987066072694808) (lf 12886327440) (lf 12886327440)) (node (lf 1679437) (lf 105014367027236) (lf 1679437) (lf 1679437)) (node (lf 7986667575) (lf 801722104512135188) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094446217) (lf 117658683621416) (lf 101715094446217) (lf 101715094446217)) (node (lf 134702859460757) (lf 1116991671687872552) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553951430) (lf 1098983325056270396) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056431) (lf 891802890871013412) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 828760193877082162) (lf 4630814725)) (node (lf 2214797329) (lf 1116994973108994106) (lf 2214797329) (lf 2214797329)) (node (lf 9224227824150620029098) (lf 7896071253637961613364) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 765686708007419912) (lf 1990819) (lf 1990819))) (node (node (lf 112709673787531) (lf 3342691) (lf 891816087292264508) (lf 112709673787531)) (node (lf 57728185999399) (lf 864770301614358544) (lf 57728185999399) (lf 57728185999399)) (node (lf 5839118407) (lf 1004403881100640264) (lf 5839118407) (lf 5839118407)) (node (lf 16040911055) (lf 846753700323491852) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836931262867980292) (lf 878300893584719896) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 133602945179827) (lf 864776894657429532) (lf 133602945179827) (lf 133602945179827)) (node (lf 43435743043599) (lf 105014501244966) (lf 43435743043599) (lf 43435743043599)) (node (lf 113643749955258445950943288) (lf 1098959680724140052) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550643867) (lf 107214463729708) (lf 12550643867) (lf 12550643867)) (node (lf 135802102669479) (lf 1117005965339246632) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 12818645060) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018081) (lf 90166933454884) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 7453376416366379712562) (lf 13355835527)) (node (lf 319523) (lf 1116999922857476160) (lf 319523) (lf 319523)) (node (lf 68723839311925) (lf 7084387493895012302902) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911047) (lf 891787497708224520) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301739535) (lf 3424633) (lf 108857557303364) (lf 5301739535)) (node (lf 90068884532267570048622626) (lf 1080947480969150488) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 5436399625) (lf 1004384090159480844) (lf 5436399625) (lf 5436399625)) (node (lf 7852679219) (lf 909804095912099852) (lf 7852679219) (lf 7852679219))) (node (node (lf 12147990677) (lf 89620666974236) (lf 12147990677) (lf 12147990677)) (node (lf 29140480991253) (lf 1008908581581832220) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965261) (lf 1004406082942500914) (lf 7583965261) (lf 7583965261)) (node (lf 8389615707) (lf 765702101170208804) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663780156267462668) (lf 136352529055788) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 66524816023607) (lf 837768490630152236) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398229021) (lf 1004423676739420234) (lf 51133398229021) (lf 51133398229021)) (node (lf 3260685) (lf 828753595465138214) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79174032212100) (lf 3547567) (lf 8117414170323392626744) (lf 79174032212100)) (node (lf 88255274414894044227608610) (lf 123159665205334) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 103916332548252) (lf 1008919579114192960) (lf 103916332548252) (lf 103916332548252)) (node (lf 8255266859) (lf 6789140486433576091660) (lf 8255266859) (lf 8255266859))) (node (node (lf 10035389073414974177288) (lf 3408255) (lf 909835982286176326) (lf 10035389073414974177288)) (node (lf 1351112876580225036) (lf 7084360455804573614104) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1663051) (lf 122605479165972) (lf 1663051) (lf 1663051)) (node (lf 112434676557187077582389300) (lf 738671708118220820) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429905047) (lf 123156242333724) (lf 14429905047) (lf 14429905047)) (node (lf 101716973740181) (lf 105557411594280) (lf 101716973740181) (lf 101716973740181)) (node (lf 16376365266) (lf 105015709204536) (lf 16376365266) (lf 16376365266)) (node (lf 14020088513050675216444) (lf 9002812838871671652388) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6936696433977169445004) (lf 837768497676632116) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115288719541) (lf 918839882200645676) (lf 106115288719541) (lf 106115288719541)) (node (lf 778331) (lf 14966128728) (lf 778331) (lf 778331)) (node (lf 3522841) (lf 945847187119161382) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335435) (lf 3326247) (lf 9002902914162754109482) (lf 1335435)) (node (lf 1564827) (lf 123158390030390) (lf 1564827) (lf 1564827)) (node (lf 94905178124558541550600218) (lf 136347764326444) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 738665110243147784) (lf 1925349) (lf 1925349))) (node (node (lf 24740152582155) (lf 3359063) (lf 990893080071340088) (lf 24740152582155)) (node (lf 100617059360903) (lf 79167790317584) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953526433) (lf 1080987070501879898) (lf 12953526433) (lf 12953526433)) (node (lf 7584211023) (lf 765688907835981836) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 963877532305375248) (lf 12013707411) (lf 12013707411)) (node (lf 16107700368) (lf 1116976278794076184) (lf 16107700368) (lf 16107700368)) (node (lf 51132458688525) (lf 105014367158308) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712130743) (lf 9002839851673342902292) (lf 16712130743) (lf 16712130743))) (node (node (lf 828750302635278484) (lf 15033720872) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9002839869819446395028) (lf 123157516566568) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 122609103093828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023647) (lf 90166933356580) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10000375941) (lf 3440943) (lf 7453331380370105925682) (lf 10000375941)) (node (lf 10805813393) (lf 918841539252813888) (lf 10805813393) (lf 10805813393)) (node (lf 1548349) (lf 9150503893848021368884) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 9002812823478508863496) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479126669) (lf 3441009) (lf 9002920938456868274236) (lf 112710479126669)) (node (lf 57727112224777) (lf 1008926172962832400) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023044231) (lf 891817738707189768) (lf 127008023044231) (lf 127008023044231)) (node (lf 1974385) (lf 7748479264659274694668) (lf 1974385) (lf 1974385))) (node (node (lf 10268876947) (lf 878307490654584856) (lf 10268876947) (lf 10268876947)) (node (lf 8929061901273753084066) (lf 981870486713892892) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 113813078204559) (lf 860288695306485802) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643749955257345633878072) (lf 1098959680724336660) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12550627467) (lf 102259078152236) (lf 12550627467) (lf 12550627467)) (node (lf 7010591510958326464662) (lf 136354475212840) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139035) (lf 134155384815684) (lf 138003542139035) (lf 138003542139035)) (node (lf 17248821441) (lf 990882084149723172) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7305658333200028598407) (lf 3359035) (lf 9002920932959310135346) (lf 7305658333200028598407)) (node (lf 1368227) (lf 963882483530252364) (lf 1368227) (lf 1368227)) (node (lf 33538661785629) (lf 1008919578443104310) (lf 33538661785629) (lf 33538661785629)) (node (lf 15503777959) (lf 891787498379329544) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956875) (lf 3539321) (lf 111056580591684) (lf 9731956875)) (node (lf 102816082649227) (lf 810731499300421656) (lf 102816082649227) (lf 102816082649227)) (node (lf 5973352517) (lf 860290892316508172) (lf 5973352517) (lf 5973352517)) (node (lf 16443662547) (lf 76972793921548) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691192343) (lf 810737553593761820) (lf 3691192343) (lf 3691192343)) (node (lf 33538930286613) (lf 9150449837458353291292) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 1004413779524010034) (lf 1728595) (lf 1728595)) (node (lf 8255135803) (lf 765702102512386084) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230805) (lf 864786796906020910) (lf 121506572230805) (lf 121506572230805)) (node (lf 35737953542185) (lf 1116991671687872556) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305051) (lf 12818514000) (lf 15101305051) (lf 15101305051)) (node (lf 3440913) (lf 828753597881057318) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1138699) (lf 3342661) (lf 101160439021624) (lf 1138699)) (node (lf 98967120789636) (lf 123159933378650) (lf 98967120789636) (lf 98967120789636)) (node (lf 516155) (lf 1117015865776078912) (lf 516155) (lf 516155)) (node (lf 1925323) (lf 738667310071709708) (lf 1925323) (lf 1925323))) (node (node (lf 9731956877) (lf 10939293740) (lf 990900775847395398) (lf 9731956877)) (node (lf 11142328850567594852366) (lf 1008906382290108440) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 58829979607051) (lf 860280998322323492) (lf 58829979607051) (lf 58829979607051)) (node (lf 13724936103172250566708) (lf 9002749779680795328532) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 31337759285257) (lf 89620667662364) (lf 31337759285257) (lf 31337759285257)) (node (lf 134702859460787) (lf 136347495268392) (lf 134702859460787) (lf 134702859460787)) (node (lf 134155184259220) (lf 1098983324787834936) (lf 134155184259220) (lf 134155184259220)) (node (lf 1056879) (lf 7748461263454904713252) (lf 1056879) (lf 1056879))) (node (node (lf 8117414155484147122316) (lf 963877534721294388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 136902151184567) (lf 105561438289964) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827035) (lf 6051162634893771505672) (lf 1827035) (lf 1827035)) (node (lf 3473693) (lf 6789203553321033809962) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 828755796904312874) (lf 77978150488493595035746308)) (node (lf 221207) (lf 1116991671687995444) (lf 221207) (lf 221207)) (node (lf 136902151184537) (lf 123159127375916) (lf 136902151184537) (lf 136902151184537)) (node (lf 1153045214564941984) (lf 6051198663690790535176) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9597722763) (lf 3260747) (lf 891813886658396216) (lf 9597722763)) (node (lf 1368103) (lf 131956429316208) (lf 1368103) (lf 1368103)) (node (lf 1564855) (lf 9150566957436944203852) (lf 1564855) (lf 1564855)) (node (lf 16846250155) (lf 6567788564747913576460) (lf 16846250155) (lf 16846250155))) (node (node (lf 10805715081) (lf 878287698908119056) (lf 134148203937872) (lf 10805715081)) (node (lf 11745419407) (lf 837753101896597528) (lf 11745419407) (lf 11745419407)) (node (lf 129206509478091) (lf 122606552907812) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905641205941) (lf 6789203541226405904404) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 84628054252200188107210772) (lf 98966985670696) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916265447573) (lf 864786790262095912) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587159) (lf 1004413780195098684) (lf 48934106587159) (lf 48934106587159)) (node (lf 115457138689183988937637950) (lf 846766894463025188) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1089541) (lf 3522857) (lf 1098971775352242218) (lf 1089541)) (node (lf 1564815) (lf 864793393975787578) (lf 1564815) (lf 1564815)) (node (lf 103916399583387) (lf 1117015864568119342) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990887) (lf 9002749773083725561864) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 3539291) (lf 945859281344299068) (lf 42334217805837)) (node (lf 1035923583015338118) (lf 1008905282241593360) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 614467) (lf 136354475245688) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 7305712370893166362636) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 89619862355984) (lf 14161240211) (lf 14161240211)) (node (lf 32439284424723) (lf 123155771621404) (lf 32439284424723) (lf 32439284424723)) (node (lf 14832738507) (lf 1004406082137194534) (lf 14832738507) (lf 14832738507)) (node (lf 16577650871) (lf 846758100785922068) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959660571) (lf 136352529055784) (lf 3959660571) (lf 3959660571)) (node (lf 65424767508519) (lf 123158187737128) (lf 65424767508519) (lf 65424767508519)) (node (lf 1794139) (lf 115461539381316) (lf 1794139) (lf 1794139)) (node (lf 8658067577) (lf 891802893152731172) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617319431) (lf 3326259) (lf 9002857882564526833714) (lf 2617319431)) (node (lf 15100813465) (lf 981891934036115520) (lf 15100813465) (lf 15100813465)) (node (lf 33539064504349) (lf 9150566944242804670516) (lf 33539064504349) (lf 33539064504349)) (node (lf 2007269) (lf 828737105206640648) (lf 2007269) (lf 2007269))) (node (node (lf 918820095555379338) (lf 3178869) (lf 9002956967253887303740) (lf 918820095555379338)) (node (lf 1400875) (lf 1008892088638734360) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 122604674023432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323209296) (lf 76971183210508) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 99516339658901) (lf 963877532842246168) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538930286643) (lf 6862999529118679597084) (lf 33538930286643) (lf 33538930286643)) (node (lf 8781650092016033906830) (lf 891817740988891178) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153058410315284664) (lf 747687702660694052) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537050976269) (lf 117660831105068) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515577) (lf 819750793317302316) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 122608834773062) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 6567806593440074252326) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2751602697) (lf 3350935) (lf 97863514914866) (lf 2751602697)) (node (lf 24741763391493) (lf 1117004870861127756) (lf 24741763391493) (lf 24741763391493)) (node (lf 106115557187741) (lf 9150449853951027707962) (lf 106115557187741) (lf 106115557187741)) (node (lf 66528037642281) (lf 74773770731528) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892706443) (lf 3416479) (lf 134148203872324) (lf 13892706443)) (node (lf 1053944578863022218) (lf 927825091356885016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7046995977) (lf 945860934504169484) (lf 7046995977) (lf 7046995977)) (node (lf 16846315699) (lf 1098955282677825548) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893319) (lf 864780749122306076) (lf 10268893319) (lf 10268893319)) (node (lf 33538661720085) (lf 1117015863360159772) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 1004406083345154104) (lf 14430134419) (lf 14430134419)) (node (lf 16846119099) (lf 7305712384087305895972) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638229) (lf 963877534318641198) (lf 103914654638229) (lf 103914654638229)) (node (lf 66524279119897) (lf 123157516566572) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733389981) (lf 134153237332048) (lf 121510733389981) (lf 121510733389981)) (node (lf 3277077) (lf 846767996390572070) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 846770194340085802) (lf 1335429)) (node (lf 1319067) (lf 864791194952532022) (lf 1319067) (lf 1319067)) (node (lf 1116998273120780440) (lf 1117010363385823276) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 876645) (lf 666607518621007880) (lf 876645) (lf 876645))) (node (node (lf 11476787339) (lf 3490125) (lf 101160975990840) (lf 11476787339)) (node (lf 30239321546759) (lf 15033983100) (lf 30239321546759) (lf 30239321546759)) (node (lf 11806492703664705601592) (lf 9150666036628746534988) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131957100675276) (lf 747674509326467084) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 5570207763) (lf 810737552788455440) (lf 120953259130968) (lf 5570207763)) (node (lf 16174817455) (lf 864774699660869656) (lf 16174817455) (lf 16174817455)) (node (lf 8634004080183119200394) (lf 105014366961700) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023543) (lf 801722102901522452) (lf 2023543) (lf 2023543))) (node (node (lf 84122774184073) (lf 102265520603176) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702591025301) (lf 864790088797028392) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 122608163684412) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105567) (lf 8117414159328276348964) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 7453313365971596410930) (lf 4630618117)) (node (lf 2214830105) (lf 981886984287633466) (lf 2214830105) (lf 2214830105)) (node (lf 138001260109979) (lf 7084387492795500675124) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925315) (lf 747672310303211528) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017453136196747268) (lf 3162467) (lf 891816085681651772) (lf 81000834017453136196747268)) (node (lf 22542605918217) (lf 1008908580776525840) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 860277697908342792) (lf 1728707) (lf 1728707)) (node (lf 16175194287) (lf 828739303156154380) (lf 16175194287) (lf 16175194287))) (node (node (lf 29139004497941) (lf 89620398571544) (lf 29139004497941) (lf 29139004497941)) (node (lf 92487031319405306755432466) (lf 783712100156801052) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120960038027404) (lf 1004413778718703654) (lf 120960038027404) (lf 120960038027404)) (node (lf 66528306077753) (lf 81370840334356) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107389979) (lf 95662008287276) (lf 6107389979) (lf 6107389979)) (node (lf 101717107957911) (lf 1080976068271767592) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 14965997636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034753) (lf 945846087204864036) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 97862441009202) (lf 11208302727)) (node (lf 8265006124671490523280) (lf 123158390112320) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723570860061) (lf 123157382922292) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 846751502105542664) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140973579) (lf 3252619) (lf 9003002003250161090620) (lf 1140973579)) (node (lf 58827831877675) (lf 819738698689347608) (lf 58827831877675) (lf 58827831877675)) (node (lf 4765294601) (lf 1098983321566609416) (lf 4765294601) (lf 4765294601)) (node (lf 1990771) (lf 891789697939456012) (lf 1990771) (lf 1990771))) (node (node (lf 12147957909) (lf 1116982327987077144) (lf 12147957909) (lf 12147957909)) (node (lf 33538661834789) (lf 810733703155580956) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965263) (lf 122606955724842) (lf 7583965263) (lf 7583965263)) (node (lf 2056315) (lf 9002758795676143108132) (lf 2056315) (lf 2056315))) (node (node (lf 85835946946058649289785356) (lf 15033983020) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 66524279136309) (lf 123156979630124) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 122609103142986) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 9002776811174164250662) (lf 3350935) (lf 3350935)))) (node (node (node (lf 84122371432581) (lf 3473729) (lf 846777890384609336) (lf 84122371432581)) (node (lf 29140078338053) (lf 123159128334414) (lf 29140078338053) (lf 29140078338053)) (node (lf 105565801365684) (lf 1117015865373425722) (lf 105565801365684) (lf 105565801365684)) (node (lf 1925227) (lf 666609716570521612) (lf 1925227) (lf 1925227))) (node (node (lf 7600842263877932630150) (lf 3539325) (lf 6980042820) (lf 7600842263877932630150)) (node (lf 33538124898317) (lf 1116976278525018136) (lf 33538124898317) (lf 33538124898317)) (node (lf 7047159817) (lf 860277698713649172) (lf 7047159817) (lf 7047159817)) (node (lf 68727597867109) (lf 6936714443421567451156) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429642899) (lf 963877533110681628) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337364) (lf 98959536521256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832787605) (lf 1004413779926663224) (lf 14832787605) (lf 14832787605)) (node (lf 14020102025499227619388) (lf 801730899531415588) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 121506572181645) (lf 95668451377198) (lf 121506572181645) (lf 121506572181645)) (node (lf 66524279021593) (lf 123157785034796) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832738461) (lf 122610311200856) (lf 14832738461) (lf 14832738461)) (node (lf 3424537) (lf 891803991590617126) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 93464394498090) (lf 1335431)) (node (lf 1826977) (lf 981884785264377910) (lf 1826977) (lf 1826977)) (node (lf 32439015923739) (lf 15033401388) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 6567779555349635563528) (lf 942187) (lf 942187))) (node (node (lf 13624500363) (lf 3227987) (lf 990893079266000952) (lf 13624500363)) (node (lf 88859811120685952419553314) (lf 9150269686876188377104) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953559225) (lf 123159127752782) (lf 12953559225) (lf 12953559225)) (node (lf 15705342156) (lf 6789167508031340363788) (lf 15705342156) (lf 15705342156))) (node (node (lf 5570453523) (lf 864780748316999696) (lf 5570453523) (lf 5570453523)) (node (lf 16107700398) (lf 1117015863091724312) (lf 16107700398) (lf 16107700398)) (node (lf 44535388921925) (lf 122606553071652) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130803) (lf 9002812830075578630164) (lf 16712130803) (lf 16712130803))) (node (node (lf 101715631349897) (lf 117660831105064) (lf 101715631349897) (lf 101715631349897)) (node (lf 134702322458773) (lf 98964368425000) (lf 134702322458773) (lf 134702322458773)) (node (lf 999917328870719638) (lf 108864469516356) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056415) (lf 90165322743844) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9463472261) (lf 3506477) (lf 8117396152626348228658) (lf 9463472261)) (node (lf 4362346521) (lf 1116999922454822970) (lf 4362346521) (lf 4362346521)) (node (lf 9224227824150620029082) (lf 1008911881727377460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1597603) (lf 765686708812726280) (lf 1597603) (lf 1597603))) (node (node (lf 112710479093899) (lf 3211625) (lf 7748542341442337062972) (lf 112710479093899)) (node (lf 57727112241161) (lf 1008918476381323280) (lf 57727112241161) (lf 57727112241161)) (node (lf 6912925767) (lf 860290892048072712) (lf 6912925767) (lf 6912925767)) (node (lf 16040911023) (lf 7305757406889440149516) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182836931263069331460) (lf 819744752580083736) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 102816485367955) (lf 918820090991181852) (lf 102816485367955) (lf 102816485367955)) (node (lf 100949364644900102929465358) (lf 122606687289382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 113643749955258445950812216) (lf 990873288056700948) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698127515) (lf 100066497314860) (lf 14698127515) (lf 14698127515)) (node (lf 100617327796375) (lf 123159664312360) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139091) (lf 6980100164) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018049) (lf 1098968476817162276) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208417415) (lf 3522871) (lf 7748524321546269409330) (lf 11208417415)) (node (lf 352291) (lf 105564056027200) (lf 352291) (lf 352291)) (node (lf 35738221912093) (lf 1008908583326662710) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911015) (lf 74772159954952) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301723147) (lf 3449251) (lf 108858631045188) (lf 5301723147)) (node (lf 90068884478223274941366282) (lf 1116976278524985368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047159879) (lf 860277698176778252) (lf 7047159879) (lf 7047159879)) (node (lf 7718199347) (lf 909804096448970764) (lf 7718199347) (lf 7718199347))) (node (node (lf 12147925125) (lf 89620667007004) (lf 12147925125) (lf 12147925125)) (node (lf 64324987412517) (lf 9150422815860589019164) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448785) (lf 105015306387506) (lf 5436448785) (lf 5436448785)) (node (lf 8389615675) (lf 7305676355290286866468) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736230924) (lf 10939760684) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 31339772715033) (lf 864790088797028396) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605853) (lf 1098989372571549770) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293453) (lf 828753596270444582) (lf 3293453) (lf 3293453)))) (node (node (node (lf 83572078723204) (lf 3178821) (lf 846777891995222072) (lf 83572078723204)) (node (lf 88255274378863047984037892) (lf 1080981571400237142) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105565801316508) (lf 1008923977160769600) (lf 105565801316508) (lf 105565801316508)) (node (lf 7181262891) (lf 6936714439023520940044) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389081661512728588) (lf 3441023) (lf 9002920943954426413126) (lf 10035389081661512728588)) (node (lf 1433647) (lf 7896017195049270280216) (lf 1433647) (lf 1433647)) (node (lf 50033081294923) (lf 105013293219860) (lf 50033081294923) (lf 50033081294923)) (node (lf 13724936103172250681396) (lf 7748371182666264117268) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7896026202252887867526) (lf 123158389817372) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702591025331) (lf 113254932512808) (lf 134702591025331) (lf 134702591025331)) (node (lf 14765670548) (lf 122607895248952) (lf 14765670548) (lf 14765670548)) (node (lf 14020102025498824769596) (lf 6936804524210208047140) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8117288054694580748428) (lf 878304193998700596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 101717107974297) (lf 123158187737132) (lf 101717107974297) (lf 101717107974297)) (node (lf 778327) (lf 134153237332056) (lf 778327) (lf 778327)) (node (lf 3375389) (lf 91266445148198) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597579) (lf 3375401) (lf 93464394596394) (lf 1597579)) (node (lf 1826971) (lf 1080971125167358006) (lf 1826971) (lf 1826971)) (node (lf 94905178124557991190806554) (lf 9150395804158429397038) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990885) (lf 7305649318299359805448) (lf 1990885) (lf 1990885))) (node (node (lf 24740152582149) (lf 3424599) (lf 9003002001051137835064) (lf 24740152582149)) (node (lf 127005875364007) (lf 123154966315024) (lf 127005875364007) (lf 127005875364007)) (node (lf 17248559289) (lf 1117015867520909402) (lf 17248559289) (lf 17248559289)) (node (lf 7584210991) (lf 765688908372852748) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 123156242235408) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 85764860084252) (lf 1466419) (lf 1466419)) (node (lf 44535388872717) (lf 1098983323445657636) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880279) (lf 7305757411287486660628) (lf 16577880279) (lf 16577880279))) (node (node (lf 828746454143238280) (lf 15032934440) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9002857884217955877012) (lf 1116992771199516712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901719) (lf 5369266239) (lf 8120901719) (lf 8120901719)) (node (lf 2023615) (lf 1098968476817063972) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 846774591849726002) (lf 11074117765)) (node (lf 12953329821) (lf 927847087293972544) (lf 12953329821) (lf 12953329821)) (node (lf 35738222026805) (lf 1008919578308886580) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258149) (lf 6936804508817045258248) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093893) (lf 3457393) (lf 103359999246396) (lf 112710479093893)) (node (lf 57728185999369) (lf 1080987065535823888) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035945575865442498) (lf 1004411577682149384) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13577380161132323209296) (lf 846753701665669132) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 99516339626131) (lf 918823944382414872) (lf 99516339626131) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 123155771654172) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978770998051014) (lf 1004403883382341674) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905775554745) (lf 6272640672762163413028) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111115) (lf 105564055535660) (lf 14698111115) (lf 14698111115)) (node (lf 9076653869361651925158) (lf 15033401384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 1004413780866187334) (lf 138003407855819) (lf 138003407855819)) (node (lf 1157561459784024256) (lf 90166933520420) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1122313) (lf 3391803) (lf 97862441107506) (lf 1122313)) (node (lf 1400995) (lf 981896882039767116) (lf 1400995) (lf 1400995)) (node (lf 68723570810925) (lf 1008923976489680950) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108016365720617126) (lf 891787498916200456) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9731956871) (lf 3187075) (lf 115454224498756) (lf 9731956871)) (node (lf 129205167055019) (lf 819738698689380376) (lf 129205167055019) (lf 129205167055019)) (node (lf 7047094341) (lf 105012756250636) (lf 7047094341) (lf 7047094341)) (node (lf 16443662515) (lf 945832893468000268) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838675991) (lf 878300893853155356) (lf 5838675991) (lf 5838675991)) (node (lf 64325524332597) (lf 864776898684125212) (lf 64325524332597) (lf 64325524332597)) (node (lf 12470512451469747699730) (lf 122607492595762) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315739) (lf 765702103586127908) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386186381) (lf 878307492130979886) (lf 103914386186381) (lf 103914386186381)) (node (lf 35737953542169) (lf 98964368425004) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709890977997) (lf 6376063056) (lf 123709890977997) (lf 123709890977997)) (node (lf 3457297) (lf 9002839861568947552294) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2885787659) (lf 3375433) (lf 945857082321043512) (lf 2885787659)) (node (lf 125356406513826) (lf 123159933640794) (lf 125356406513826) (lf 125356406513826)) (node (lf 516151) (lf 123158188228672) (lf 516151) (lf 516151)) (node (lf 1925291) (lf 7748371178268217606156) (lf 1925291) (lf 1925291))) (node (node (lf 9731956873) (lf 100066497421366) (lf 108858631192646) (lf 9731956873)) (node (lf 11142328850567594819598) (lf 9150404799263056248856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 99739700883462732043010058) (lf 860285396368900132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712114419) (lf 6272640663966070390804) (lf 16712114419) (lf 16712114419))) (node (node (lf 48929945329673) (lf 107212853706780) (lf 48929945329673) (lf 48929945329673)) (node (lf 99517816152213) (lf 8321859624) (lf 99517816152213) (lf 99517816152213)) (node (lf 16376365204) (lf 1099000916973879352) (lf 16376365204) (lf 16376365204)) (node (lf 1007735) (lf 828752497295687716) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615890572) (lf 981891933230809140) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 136901614297241) (lf 963882476215304236) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827031) (lf 6124949611188743929864) (lf 1827031) (lf 1827031)) (node (lf 3490077) (lf 828755794488393770) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 1106053) (lf 3490079) (lf 9002839863767970807850) (lf 1106053)) (node (lf 221199) (lf 107214464319540) (lf 221199) (lf 221199)) (node (lf 864792845495992472) (lf 1080977167783411756) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1153045214564941984) (lf 6567707497755597504520) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 10403029131) (lf 3293515) (lf 891813887195267128) (lf 10403029131)) (node (lf 30239724216359) (lf 136354475565176) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564847) (lf 1080987069562355788) (lf 1564847) (lf 1564847)) (node (lf 15772246187) (lf 6789149493632830849036) (lf 15772246187) (lf 15772246187))) (node (node (lf 720655664502898824) (lf 89619861667856) (lf 134148204068944) (lf 720655664502898824)) (node (lf 16040452263) (lf 1008911879848329240) (lf 16040452263) (lf 16040452263)) (node (lf 113813212455051) (lf 1004411579561197604) (lf 113813212455051) (lf 113813212455051)) (node (lf 16712114357) (lf 6936777493816350752788) (lf 16712114357) (lf 16712114357))) (node (node (lf 84628054252196339615170568) (lf 107214463729704) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 134702859493557) (lf 123156979630120) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106488855) (lf 122608163618876) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105595) (lf 7305757420083579682852) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 6936804531906789441586) (lf 2483101701)) (node (lf 1826959) (lf 878307492936286266) (lf 1826959) (lf 1826959)) (node (lf 138001394393259) (lf 6863008549512073887796) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892547) (lf 6272640657369000624136) (lf 1892547) (lf 1892547))) (node (node (lf 80999653353768227677749252) (lf 3342685) (lf 103359999148092) (lf 80999653353768227677749252)) (node (lf 1035927981061849222) (lf 9150395787665754980368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 680003) (lf 122608163479612) (lf 680003) (lf 680003)) (node (lf 16175194347) (lf 828739301813977100) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161436819) (lf 878287699444989976) (lf 14161436819) (lf 14161436819)) (node (lf 63225878470707) (lf 1080949679992406044) (lf 63225878470707) (lf 63225878470707)) (node (lf 121509793849485) (lf 105014501081126) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150697582724241866934) (lf 9002857866071852417044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107144219) (lf 10939760680) (lf 6107144219) (lf 6107144219)) (node (lf 93696104730989123407855638) (lf 1080969471201902632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 122609640030276) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067569) (lf 9002902910864219226148) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4765048839) (lf 3391797) (lf 891810587452407858) (lf 4765048839)) (node (lf 12953329809) (lf 123158187737123) (lf 12953329809) (lf 12953329809)) (node (lf 68723570860085) (lf 981883683135504436) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876133) (lf 9002839845076273135624) (lf 1876133) (lf 1876133))) (node (node (lf 918820095354028164) (lf 3277173) (lf 990895278289256508) (lf 918820095354028164)) (node (lf 32438747504683) (lf 9150287705672744402968) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436399685) (lf 1004423672310235144) (lf 5436399685) (lf 5436399685)) (node (lf 1657395039200673872) (lf 76971720081420) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 10537345173) (lf 981891931351760920) (lf 10537345173) (lf 10537345173)) (node (lf 31339638579237) (lf 7084360458003596869660) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465229) (lf 1004411579963850794) (lf 5436465229) (lf 5436465229)) (node (lf 136905708437688) (lf 747687703466000420) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 51129237020685) (lf 119857706909740) (lf 51129237020685) (lf 51129237020685)) (node (lf 35737953558581) (lf 837765192095219756) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191345281055680184474) (lf 1004423676470984774) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293443) (lf 6789167522324991524902) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2751668233) (lf 3375425) (lf 1098976173398753330) (lf 2751668233)) (node (lf 55528357437477) (lf 112163273277516) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399665309) (lf 864793391358541882) (lf 103916399665309) (lf 103916399665309)) (node (lf 7584161833) (lf 1098953083654438920) (lf 7584161833) (lf 7584161833))) (node (node (lf 11745222791) (lf 3441021) (lf 115454627168324) (lf 11745222791)) (node (lf 8633913991695749628042) (lf 963853888912719896) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7047159889) (lf 105012756414476) (lf 7047159889) (lf 7047159889)) (node (lf 16309182643) (lf 6125057704176870785044) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282175639) (lf 878307490923020316) (lf 12282175639) (lf 12282175639)) (node (lf 64325524299813) (lf 123155772309532) (lf 64325524299813) (lf 64325524299813)) (node (lf 14698569875) (lf 105015709040696) (lf 14698569875) (lf 14698569875)) (node (lf 1130536563082215610) (lf 7453286336677250744356) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 121506840682645) (lf 981880387217866798) (lf 121506840682645) (lf 121506840682645)) (node (lf 35737953443865) (lf 1080963973643681836) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305037) (lf 1004423677276291154) (lf 15101305037) (lf 15101305037)) (node (lf 3293461) (lf 91264834371622) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 846770195413827626) (lf 1597573)) (node (lf 1319063) (lf 878307492667850806) (lf 1319063) (lf 1319063)) (node (lf 1116998273120764056) (lf 1080983764853276716) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 942181) (lf 9002677715489687502856) (lf 942181) (lf 942181))) (node (node (lf 13624270987) (lf 3457359) (lf 101162049732664) (lf 13624270987)) (node (lf 56628540153895) (lf 136352529088632) (lf 56628540153895) (lf 56628540153895)) (node (lf 96718788228421268288241696) (lf 1008926177123582030) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16108044516) (lf 747674510937079820) (lf 16108044516) (lf 16108044516))) (node (node (lf 3422740499) (lf 819744752043212816) (lf 1098999263142838360) (lf 3422740499)) (node (lf 16174669969) (lf 1008919576429838360) (lf 16174669969) (lf 16174669969)) (node (lf 8634058123378647646346) (lf 945860936114782244) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147479) (lf 7748434233061047418900) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715094462601) (lf 105564055535656) (lf 101715094462601) (lf 101715094462601)) (node (lf 103915996881045) (lf 123157382332456) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 1004423675799896124) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105535) (lf 846766896878944292) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483200005) (lf 3375405) (lf 828760193340211250) (lf 2483200005)) (node (lf 2214830097) (lf 123157785894970) (lf 2214830097) (lf 2214830097)) (node (lf 138001260044443) (lf 9150422829054728552500) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925283) (lf 747672310840082440) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017453136398098436) (lf 3260771) (lf 7748524327043827548220) (lf 81000834017453136398098436)) (node (lf 57727112241189) (lf 837748703850086416) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940561512599404548) (lf 1004393985495842824) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943823) (lf 828739304229896204) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182836931263069331474) (lf 107212584615960) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 92487031319406406267060242) (lf 810733698323677212) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1695823) (lf 105014501179430) (lf 1695823) (lf 1695823)) (node (lf 66528305946681) (lf 891794095985967124) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537361555) (lf 98966985670700) (lf 10537361555) (lf 10537361555)) (node (lf 135802102669491) (lf 1117004865827602472) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 120959097602116) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657969217) (lf 90165859713060) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 97863514751026) (lf 13355786375)) (node (lf 1335331) (lf 1080969474624847936) (lf 1335331) (lf 1335331)) (node (lf 35738221977645) (lf 9150666023434607001652) (lf 35738221977645) (lf 35738221977645)) (node (lf 7047274535) (lf 846751502642413576) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140973575) (lf 3375481) (lf 1098981670956892220) (lf 1140973575)) (node (lf 58827831894059) (lf 864774695634141208) (lf 58827831894059) (lf 58827831894059)) (node (lf 5973352519) (lf 1099000913752653832) (lf 5973352519) (lf 5973352519)) (node (lf 8255348851) (lf 891789699013197836) (lf 8255348851) (lf 8255348851))) (node (node (lf 99516339626117) (lf 1116999920173121560) (lf 99516339626117) (lf 99516339626117)) (node (lf 33538661834773) (lf 6863008536317934354460) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436465169) (lf 105014769811498) (lf 5436465169) (lf 5436465169)) (node (lf 8389615731) (lf 6789167521225479897124) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280084) (lf 131952334995500) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953558569) (lf 1080959575597105196) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 1004418179181199434) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 6789203551122010554406) (lf 3293449) (lf 3293449)))) (node (node (node (lf 684626317392527492) (lf 3506497) (lf 7748479288848530505784) (lf 684626317392527492)) (node (lf 55528894341157) (lf 981902379597906006) (lf 55528894341157) (lf 55528894341157)) (node (lf 864795044787683484) (lf 123157785575482) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7449960523) (lf 6125057699778824273932) (lf 7449960523) (lf 7449960523))) (node (node (lf 1187857) (lf 3359103) (lf 134148203937860) (lf 1187857)) (node (lf 33538124849165) (lf 83571205570584) (lf 33538124849165) (lf 33538124849165)) (node (lf 12101532535098593296392) (lf 1004392886789505044) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 68727597867061) (lf 738671707312914452) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282159239) (lf 981874339434151964) (lf 12282159239) (lf 12282159239)) (node (lf 103916265447603) (lf 100059182366760) (lf 103916265447603) (lf 103916265447603)) (node (lf 16443400341) (lf 105015709139000) (lf 16443400341) (lf 16443400341)) (node (lf 114852675792889672658288700) (lf 8117369123332002562084) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730837) (lf 107214061666350) (lf 121508719730837) (lf 121508719730837)) (node (lf 94300641436780481776877608) (lf 1116994970222805036) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1008927827197264028) (lf 12818645080) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3473689) (lf 91265371340838) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 93465468239914) (lf 1597575)) (node (lf 1269911) (lf 981891933365026870) (lf 1269911) (lf 1269911)) (node (lf 94905178124558541550665770) (lf 1117024657037197356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106994141370981130044981282) (lf 6789140484234552836104) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3277139) (lf 101162049798200) (lf 7453250302387237781643)) (node (lf 88859811084653856798556166) (lf 702640709660016656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559201) (lf 1008926177660452950) (lf 12953559201) (lf 12953559201)) (node (lf 16107995340) (lf 6936741460621285212172) (lf 16107995340) (lf 16107995340))) (node (node (lf 10134659219) (lf 878307490117713936) (lf 10134659219) (lf 10134659219)) (node (lf 16107552912) (lf 123155503874072) (lf 16107552912) (lf 16107552912)) (node (lf 51132458688581) (lf 990896932388569124) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712130791) (lf 6936804515414115024916) (lf 16712130791) (lf 16712130791))) (node (node (lf 6789122479188201341064) (lf 119857706909736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 6936804533563976614036) (lf 837769590141796392) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951382) (lf 122608834625604) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056383) (lf 945846087204765732) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 828760194950823986) (lf 10000343173)) (node (lf 4362346513) (lf 102265521143866) (lf 4362346513) (lf 4362346513)) (node (lf 9224227824150619963546) (lf 9150449850652492824628) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8929278100447367282850) (lf 765686710423339016) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321394720901) (lf 3285391) (lf 909830484728037436) (lf 86321394720901)) (node (lf 31338833158153) (lf 1008919575892967440) (lf 31338833158153) (lf 31338833158153)) (node (lf 5839052807) (lf 105012487815176) (lf 5839052807) (lf 5839052807)) (node (lf 16040714415) (lf 7453331359479384997900) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321931657363) (lf 878301993096364056) (lf 86321931657363) (lf 86321931657363)) (node (lf 102816619585683) (lf 927827290380140572) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929432590) (lf 1004423674323501094) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 113643491687329514818043960) (lf 81370840498196) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550627475) (lf 100060054863916) (lf 12550627475) (lf 12550627475)) (node (lf 135801968418983) (lf 1117012562409111592) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439131) (lf 14966128708) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248952545) (lf 945846087607533604) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355901063) (lf 3211577) (lf 891810589734125618) (lf 13355901063)) (node (lf 417827) (lf 107215269625920) (lf 417827) (lf 417827)) (node (lf 68723839311917) (lf 1008911881861595190) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577781959) (lf 74772696825864) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301723143) (lf 3473785) (lf 1098987168514752580) (lf 5301723143)) (node (lf 90068884532266470469812234) (lf 83571205537816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5973270537) (lf 1004393985764278284) (lf 5973270537) (lf 5973270537)) (node (lf 16577896691) (lf 76971720179724) (lf 16577896691) (lf 16577896691))) (node (node (lf 6641530511650192507012) (lf 107212853051420) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64324987412501) (lf 837755300919853084) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843418129) (lf 122607492431922) (lf 62127843418129) (lf 62127843418129)) (node (lf 8255332411) (lf 765702101975515172) (lf 8255332411) (lf 8255332411))) (node (node (lf 86322065875085) (lf 13087244332) (lf 86322065875085) (lf 86322065875085)) (node (lf 66524279136297) (lf 123157382332460) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718491165) (lf 1099000918181838922) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326221) (lf 828753596807315494) (lf 3326221) (lf 3326221)))) (node (node (node (lf 83572548509830) (lf 3260741) (lf 9002857885863061717048) (lf 83572548509830)) (node (lf 88255274414891845003001860) (lf 1117010368419266646) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 1008926176184057920) (lf 1564735) (lf 1564735)) (node (lf 1958123) (lf 738667309266403340) (lf 1958123) (lf 1958123))) (node (node (lf 10035389081661512728584) (lf 3506559) (lf 108857557385286) (lf 10035389081661512728584)) (node (lf 25841409253391) (lf 1008905282778464280) (lf 25841409253391) (lf 25841409253391)) (node (lf 58829979623499) (lf 122605479329812) (lf 58829979623499) (lf 58829979623499)) (node (lf 13724918087124272316468) (lf 738671708655091732) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1253401) (lf 1080953531236483100) (lf 1253401) (lf 1253401)) (node (lf 103915996995749) (lf 15032746024) (lf 103915996995749) (lf 103915996995749)) (node (lf 134155184259220) (lf 1004423675531460664) (lf 134155184259220) (lf 134155184259220)) (node (lf 1056891) (lf 828752495953510436) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615939732) (lf 878307492533633076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614297269) (lf 1080969471201902636) (lf 136901614297269) (lf 136901614297269)) (node (lf 778319) (lf 134155384815704) (lf 778319) (lf 778319)) (node (lf 3391773) (lf 1098969576328855590) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335443) (lf 3424553) (lf 990885382684540970) (lf 1335443)) (node (lf 1237135) (lf 1116999922186387510) (lf 1237135) (lf 1237135)) (node (lf 103916399648939) (lf 1008906383766503470) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876163) (lf 738665111048454152) (lf 1876163) (lf 1876163))) (node (node (lf 24740957921293) (lf 3359067) (lf 1098979471933636664) (lf 24740957921293)) (node (lf 127005875298439) (lf 1116971880478474256) (lf 127005875298439) (lf 127005875298439)) (node (lf 9445602264933595545760) (lf 123159933059162) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449960527) (lf 765688909446594572) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013723795) (lf 123154966536208) (lf 12013723795) (lf 12013723795)) (node (lf 32439284441139) (lf 810733698323644444) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132458639373) (lf 1099000915631702052) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880247) (lf 846758099175309332) (lf 16577880247) (lf 16577880247))) (node (node (lf 828750302635278472) (lf 15033983016) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9002857885867424645268) (lf 864793387331960872) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401625) (lf 12818448452) (lf 5973401625) (lf 5973401625)) (node (lf 1958079) (lf 7453376408669798318116) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074183301) (lf 3162419) (lf 846774592386596914) (lf 11074183301)) (node (lf 15100813469) (lf 927848738507571264) (lf 15100813469) (lf 15100813469)) (node (lf 35738222026797) (lf 9150512901047276126260) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564549) (lf 828737102790721544) (lf 7852564549) (lf 7852564549))) (node (node (lf 702640716170477700) (lf 3482023) (lf 103361072988220) (lf 702640716170477700)) (node (lf 10920724715757726105608) (lf 1117015862554853392) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 963883583311200390) (lf 1004413776705437704) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1657395039200723048) (lf 8117414146134136815628) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10537312403) (lf 918841536568459288) (lf 10537312403) (lf 10537312403)) (node (lf 8929061900174174208146) (lf 1080949679992438812) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 999912930287337614) (lf 860290894329774122) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 141303956283577) (lf 6567788577942053109796) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698373275) (lf 107215269134380) (lf 14698373275) (lf 14698373275)) (node (lf 9076653869361651925142) (lf 1117024657037197352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 108864469598278) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 1098968476817227812) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1140924423) (lf 3440955) (lf 1098976173398556722) (lf 1140924423)) (node (lf 1466531) (lf 123158993854540) (lf 1466531) (lf 1466531)) (node (lf 68723570810909) (lf 1080987068085960758) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129454243881) (lf 891787499989942280) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11745239183) (lf 3219847) (lf 5906235460) (lf 11745239183)) (node (lf 837765199679471754) (lf 837753097467297816) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436383241) (lf 1004411577950584844) (lf 5436383241) (lf 5436383241)) (node (lf 16577880275) (lf 9002956940865608237068) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691175955) (lf 819744752848519196) (lf 3691175955) (lf 3691175955)) (node (lf 31339638464533) (lf 1008918477186629660) (lf 31339638464533) (lf 31339638464533)) (node (lf 12470512453668770955282) (lf 1004423675128807474) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315707) (lf 6789203550022498926628) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572230797) (lf 918829992434565166) (lf 121506572230797) (lf 121506572230797)) (node (lf 66524816023605) (lf 837769590141796396) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709890977949) (lf 14965997648) (lf 123709890977949) (lf 123709890977949)) (node (lf 3490065) (lf 846767993974652966) (lf 3490065) (lf 3490065)))) (node (node (node (lf 5033271307) (lf 3490121) (lf 101160975892536) (lf 5033271307)) (node (lf 125355399856260) (lf 1117012567442522202) (lf 125355399856260) (lf 125355399856260)) (node (lf 516143) (lf 9150666030031676768320) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 738667310608580620) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520417976457) (lf 15033983011) (lf 9002956974950468698186) (lf 88520417976457)) (node (lf 11745452199) (lf 7084387477402337886232) (lf 11745452199) (lf 11745452199)) (node (lf 99740291179273090748661770) (lf 860288694903832612) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905641320629) (lf 6789149498030877360148) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 48932092846101) (lf 10939105320) (lf 48932092846101) (lf 48932092846101)) (node (lf 134702322573477) (lf 810743593928343592) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 105015977476156) (lf 1761367) (lf 1761367)) (node (lf 1007727) (lf 8117396144929766834212) (lf 1007727) (lf 1007727))) (node (node (lf 270363) (lf 123157383241780) (lf 270363) (lf 270363)) (node (lf 106115288703129) (lf 123158993141804) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827023) (lf 6789032397843495747592) (lf 1827023) (lf 1827023)) (node (lf 3522845) (lf 7305739408983605051434) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p28851 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46228adc4a322b547fe11f917ca2b3097c8ac51fd807e44f2184c487061109f612c827c8a8b17fc2a242df84ba0b7a171c25d05c50b8612e82e08b8b17ec2e2451189561442284c4ab0a1144a612f91288a7f17fc29f453d8bfe14f22a1c5ff0a850ef624283bc878312141e043c3890a0f0a21cc483087110ce24184328863120c21842a784b60a9a151c25b05450aa612d82a885cb0974172433984be0ce219ec25f067915a625685688543096c15044c38952130a2cdc5fd0b3516662fe85988b2f17f42cb43bb890a0eea1dfc485077d0d0612f83408677097c19d433f84be0cfa173c25d05cd131625484c4898312a426044bd895212f225fc4a9097d1436255850c8a1f12ac28745938bfa164a2cac5fd0b29127e240849ea3f71aac89645cd8bf617322e4c5fb0b91171e2fd85c68b9717ec2e546038bf2180a300c5f90c01181e2fc8606a3d712a48f551e587fa47928ecc6472309471e12e91c68c6b18d48ec42818c920a028a9c5fd22a507f612f81fca2c312148b047ed91aa1fb28fcc1470331200e401820a907f20fc46e88c50ded207e46a881ea3ef05a48ed8198909f235442751f580a208a28f9c765188947c637b8879119147be2f38c4aa3db0c0404682e2a3d7016432d84c481cf039c0718022a3d3003c30f827ea3cf189c00b82a4a3cb121438d8167077d478e1188441034a073a8f0c1bd01b608a23ffc8730ffd477e1208196973312140b383ba91a723544694acda3be2e6456783d315992e661f583d91731477e1f683d707d22be2495d1df12560fac4c851df87da0fa449d51dd809a475601b806e98b30bfc1704bef98b247525adc4ad0af12d565f78b5b16aa10fc5a051db8bfa44bc8e987210b312c0e5858b03087e2bb2632c9a514a60f9c4a74bef98ca2fe42208beea3b3189c00b82a6886b120c21a51d7841a085c0cb4605848a1812416c8651059316662c83e707a22e7262ccba907aa31628eacafd15aa0f3c58551d3809a0a9a8e8c6590caa1e82195c2570655473e11c819698cb112422a8c64a39b191c13f47cf91521f3a88fc79d0f36447a8a0c241033d20de8a08836a397034417e4437890610da8e4c1b303f1471e343809505c90a0e12c864906fe0a0a168c25500fa0b428e2c6b50d6218da8e1c25500fa0b5a304c7b70c1147068e090ed09b2434a8e0c4e5099a43f2563cac7152a027c57651bf8f221e1c3a451bd8f4e1dba8ddc1690b2d1f2625286750f9246da8dcc20d042e06628dbc25501060b5a43cc8a910f11f9e1068217033d09ee45487e6807b00f413d51b58c8a1c2a8d9c87b0fd321943f451b18c4618943b351af8c3618743b3512f8cb644ba8d6c4810f76092c24f51ab8f76181a8d4c69d08fe034417d51a78f52123a140c259072a0a028d2d19f0fc5468e25485ff0bfa13128d0c7bb2339467e46e883e850300fc140519d8bf2092c304519b848206860708106833b067410781a0a333049c2b443a788fa0e9a8cbc4a900a603ac262450b8116142a8cac5fd02da008c0d78228a32723c441b51918426089408347f791ca1fda8c7c243230705a40cf40c98e22460a062c0c500120322152c25b054944be12d912ea31b081c07a518b834e16ba2a0c5ff01d615028c4c08b0a1d461e33d8690a30b00f413f518388fa0a1c34e82fd04120ea28c0c16704860fe40cf517f89061d8c35387a0a2fb17e42f48604a2f717ec24187650f4145e601f857c83fb1b9c093833c83f707ec10681fca2ef18f413b474b848611d23a3c74b0f121d1a8bac2bb223545ce2088470a2e3457483f516f806a0404061516d84a20d9c1748278895f128c257516b82ee04c28b4c2390335459e17a80ef03d31aec18b40ff83d203fc05f5165899641fa8b1c239048611aa8b0c72502e60efa8aed15d212d457e26e9096a2bb13748464275805a0954175864304e906460c8818d0451456e31f8031095d45663728765067d455e0868132a2ab19041b58278a2a71c940b98596a2a304cc8a7c8110fcb22dc3f2514d82ba1c3c0c4914b8e721fc445588d880f3022405f407780f2001c03b51498bf218228a3c08905fe0b8a08cc1570032045c08180be822f046408b82288a831adc2a051458bfe1adc2a2512384be0e04891514382ce0fd40cb481b8bfe15023e6c7cd1035450647888b891032374440513f8c9244e2445c8bf1115209e46e8826916b1254207489782d208a23e2c7c5112d1f0e3e188b4a27b09641c4827a9057220c46688949033206446f88408f9313fc3e4882aa277237c40c488784b209ea3e4c7c9110d09fe12c827e902f237440b4829919a20a289cc25905051f7645f87dc8d2f08ec05b81f482db05b40b880228d271a5c30d8692a26f05bc0b58022a26b05940b18022a267034407b51318146148a897c059054d44b62fd85030a8144ae42d88f111c1124623c8490a2530dcc08d833ca24f027c0785125a24a0f7c1e383db173944968928c5907922ea2892c3cd07c62e62891c11b0dba0cf2890c23902ce067a88fc1db03ce08a272ec4cb09ca138472e511d89ce42a288dc25104e90d161a2911b223e3e441a39044868b44741ae834506b23dca88fc34b06c23d8288dd11b223b44741a883671ebd44767c1834d2071446e7ba902706aa41da88cc54d1901445e2aa8547156d44561ee83df129d) (q (ReplayFast.packedGroup 6 0x2a9c628917d186e08dc3d48457255a026492f925d183a034c61f8541189608fc2f586070f6e14a434945eb98a245f461b8aa7046e2f6c22b87a9255a026492e80d3187e497c60e8541189613cc248886f111a48ec2e785eb226230ea956cbdb18a245f461b8457154e48ec30b8eb91896028c9238c3aa2fb48ec11e8c4b0f7645f2955ce631c3e0abc71652a9a342312a91dcc5117b62a9c5a5809f0c2e118475c80c50c2e2f6c553809f08c23ae491d8c3718961eec125852b0c0d4a9e11f92a58f6e45f2951c23f0bd64a0a950c49103a24a263fe886ea4772a9c117923310de1ff43ef8459251203d48c68c1d01a6175c2ea8c3f187648ec622529f89e615028cac0b723294a760d781b1004549d60d181a724e94a6e0ad8188876b08a41da8308a417199c032920aa37308e40a391b903e54a6645c86c2a52f1c743d0529589ea1a9429a46e18dc21e82949c6a505f5472611e91c8a52300fc89c528f8ec610da946c5610b921e442cb517781a21a748bb528b834a11040e8523388b248ca944c0d101e94a1e01f8196a50b06943aa841aa5071edc30352818cfa0b8244bc5fd112d49fe3d4927d89221dc493dc8c710d149e60a18137004549de163841aa4eb172c6225273828e0672938c0bd02a207d292dc7af24b549be103925ca4db205443d475b8eb613d42d7526b891e49a63f88188a4cf44dc1e052658eca1732931c71302c2162a930c167077d14de069853709b21b1292fc0d124bb124491280f4a4b748b490e86c28d7f1e9c2eb81a70ea613d43b886bf0b5d49663ff88eca4af06b43ad841a8ff71fec07a46178c2e312a92ac4f30a06451c62252538422087c0cc525182ce0f02927c04d054946368c681d0a49b489424852338f52124230bc6170f6e47fc23a8617233b1edc8ce46178c2e48cc3de84992465492e03280f6940b196c26146178c2e491c5025249836611b2923c5eb248b08fc30152438432041a502d2330f7611d2501c1a70baa1e8e3a985ae8c2f48cc30b84990f791d462e786028c2f2e4c62792330f4630ec3dd86170e9f08fc2f486028d7f21fc4754617986e314421d8a0514062d2c2eb922d10d221b446388bd0eea1dc43bf87510e9e185c35f52338d2648cc91c8c4aa48308e40a381f4a47f081c91ec2eb083548ee2818540a47308fc2f58606a46f092491ac5e70c0d48ce23a919d189548c6281922f837e1d942e547f38fe62292363c86d117a1b06363877b0d8148b6118922b8f5e1242914c2492291489e16382faa44b1f7c43752238f7e1f8c098522181c247ea90fc8bd0d89487643888c2a43709243035219847e181a3f8c7f110dd485e25984eea42b469c03952138eaa1dc2908c69b0d891f863f080f6a41f139c27482c2a41b1a9417e4825904a230a905c0f70fc21b123fdc7dd0ff548263e28876a40f1d4c2d65205807200fc0ce52038a560312900c21f033d47de24a8474a3c309148a451db8ea61dc28e5c64704f946ae04680951035469e024804b0451201e3e38806a317082c459517781ea1b0c3f0c7e1118545b635585428cbf004403746178c721bdc32f88b70c2d455611c91f8a29b02d401151478ea62332893c0d301ed319601c888698b30b1420d4bef824e1b9c19f4acd918e1dd208cc03b023124ae12d91f681930f5c06448f98b42453247bc25b23b523d6117912691e717ec8f047c981061f22478c92b18c9239612d8c5891c711fc8e548df959a2fba46ec5f92355235623c91a6919b17cc8c548bf805e4552455c64122d922a6128917681ff00d407f48a384ba451a194c257065109c61288270892711e424942fb88fe0bea169c25505a50b5e12a82d685b3095416c42d584aa0b52439c23722650ea623e83a88533094c14c429584a60a5214bc253052d0bf623f82fc85f311fc17c44ff894a13fa20bc47b082d09de128827684e70944139427984a209e2197c257065d0cb612b832c891f11e4247448d88f21232245c47909151576253855c8b5f17cc2d745358bee14d2402c873100921c6439887090ab21cc42a482590e620923f9c8730fe51f8643987e0841722ac10547fd91561ff2446c8ab11192246455889090ff22ac45147df91561f7a432c8ab10fd1fc645587f0800b2194002481590ca20523ebc8650fad211643288448f8f22a43e347d591521f5245ec8bf1179223e45f888e907b22fc41e4833917e20ca410c8bf1041212646a8848913b235444e48c791ca238a42ec8e510b9211e47288469063239441848af91e222ba3e5c8f10f95227e478889e913723c444d485b91e2216a425c8f1109522de45b88c690b322dc42c4883919a220a3e8c8cd0fa1215e46f8856915b237445647bf91ba1efa449c8dd11251e1647c878491df23cc3c248b391ee1e12458c8f50f0922be47787848c2f22bc30b48ad915a185a404c8b30c2d201e45886168417201c10548059012082a400c80504151f2e400820a800b1f2c00247c78f8e00123e0c7c100091efe3df8004883b11ec20e441988f6106220dc47b083516c62f985b08b5b17cc2d645898bea16222c5c5f50b1514de2fb8536a233154c88c44fd894a13f2280c4a50a01157e253855ea3db09748f646098bf21822302c5f90c09474e12d91d2a37717f48dd403d84b200f28dbc675236d142e255850aa3331b9c8cc51898956) (ReplayFast.packedGroup 6 0x22ac465881504ee0aac3f9930919b122ae242848323e60dcc1a193270d9a448c4558ceb19b21bdc3978ce69157121424191f306f20dcc993862b224623341738df9115634ec3978d4a915722ac6b1872f1b1522ae01988ab102621e4660c4af0a2632c630e862b0d290b9e241848705cd23362429123090647cc1a193270d9a1bdc6fa84db1bc91fce65d82ab055a32c227bccbb090612141578d9f006613dc891932723e61b341a183731152204445b84dd1bca35bc2e9c72d0ded13de6cf84f709ba33d227bcd9f0066128c65d864f055e4c341298d931152202c409881104f621e445b8cc122b6139426e84e11bb2224c08686d122ae04c4456855d0abe1bdc37c822d02ba13dc3a985d3119a1cb43f981889983330426e8ce09983330498084dd1a9133060198cbb055e22a4409887904f634bc6f48109026612bc27281c30a2613746604d2f902621e413d8cbb0c9e120c242810d026612bc27281c30a26137469783411983002c00c80c102023302697c6cd0dba34ba6c9c483090a12041a1836b06ca0cec36e846d1b2534be2518cbb04a6202c4098893115a21e42af8675095e16946ea85131a5d36fe2948d2e9b3f33746cf8dbf196d4c7e080916b00e136fe24384812611367e2758d9e9b2b213c3ed4d7b8b4e1402693ccdd05d6350265dd3351a4e35ec65d805d1b7e365265dd3351a4e35ec65d931f1a4d4cd669392f3199236fc6d94d95996e13646ca4dbf9a4e35ec26684df1b7d4c760868de98906121498683410dba37a267ec10b021a33f49868d0e9b3301f403f8d41263a3662999c82705ad4cc61ec83eb17c14cbe997863d0c76340a997cdb30c86346a996c48709020c4a995c6190c461a42994c6190c461a52993c483090a046c1a0532589c64702991c48509024bda982c483090a36e49828d549977132c2728cba85cf0224173532180fa02a298fd2f3196d32ee9798cbaa63b120c2438687012a0b9a27fc67509fd4c6e2fb80d904151f1e3e388129af71214243865b00b20aa2699cd331af637d43968dee9af71cc43978df89a6735cc6bc872b1af534be33d91889a4f349c69784db1a654c6694481cea62f013c2615315810619d4280531383e2120c2408470a6231cac37b530f838611c25f5c44d17d54c3624184852617049c3738340a613040418953018906121c98052818906121c940530783d611aa982c6dd067530c62208c30901f01f405647d18fa2203a5a2cb47168a110c5a6530389061204236530181120b7a8a7c02f0262453c13b52ff82fe04c297dd2fb04ed4bf613c92fb8dee22dc40852f98906121419d83390c3a002c89c52f788121e3c3ce8740a27f00e489f52f5829a066a979c485090e4bc602682a0a5df11ec3aa88aea5db212c43352eba4da446a370c6e50dc14ba60178270a5cf028411781d0a5cb1edc90d52e382d20662970c7b30e894b7e06d80dd00454b762f492198f66486296dc1b1035e4b66036806b004548969128492a5af06943aa8418a5ab092c46e52d38e460f0a968c7b322914b3e389816107514a1623082c725094b36427885ea5971ba41ce46bd91a622f439c87830d794b261ec815b0e220ea2963c66317712c469638b150b3a2c42963c59f0b463262962cc130b462ba2736c1c9039639b2908c665242104960b9859a824304940908228a587054c0f952c18366119c0f952bf846a114c3d483dd091d4af63d487530ba249f295dc483036608a295cc1b3086d4a6e031929aa3f308e475f91f8a56f17b493892450045307617186af18394ad635b80eb0a8531460b08c50a56710fc1639256a5630d0c8f98344a55f106c248885d10d14ab604492a98cfa0b8a8bbc22f0f4e02848bb5299915e4a628c6c22f0fbe1ff48c652a58276052c011528b806a02fa941c5610b2d49d60318188a4d31a14172525f840a106a92ac12d045a073a922c1af027e07d28f9c11b067146a60b98598a2fb05a42cc485590aa1e128a6c4ad0956171a85cc1b303ed3afe2f6821702ca058c92092712299314638983a6989f06e41144c4ba4b20742400c7ed1001311601d80be987715848a9423f847e4a0a2f5cc3b0bd649146254c3fa4d2124a61dcc4b0bd217aa30bc037234e008a2f5c5eb0c2e45f261bc7ed10d6124a60ec68710352d2e32b84c2954f0924304461796964aa461b823118a21ea422c85cf189649f43a9925e8bd72a9c9548c371696185c6288459254a17ac61d80a10bae031475f45eb954e4a9462585eb189e1f263db86008bd74a946258b4b255230dc118923310de1ff443f85eb0aa230fc3e48099183a17546228c2f8a06180c300820d0f0e172a60ec459046249540e8928b034e49d48f98c2e8f9317ac2a88c3f254a2d2c3e485d5188a140c29647c98bd6154461f8513254a2d2c9548c37046248cc433919310de21fc3d484590c2e495475f85412172027c60e91a924fa1d543e452a598962d2c9548c37046248cc43787fd08b2173c2f38c3b014207440d3925f8bb6311292ec87f034e1d4c10585850b592e4e12587bb246917ae2f58b930476312c92e92a5189d49766258b930d76491c349523b81761a4a8f7c16703352f6e324827c97272d2c8f78c3b18a217ac30b8bdb014a118475c81011c9a42fc5c9803d05763e228f7d1ef0bd645f662591318492180a2f5d23b17b6))) (q (q (ReplayFast.packedGroup 6 0x356c1d59122822332ac28c807f09fa02b428080a90c2a03bc11780d30abe044408985f1194f072c6638d771a6e211e0c991dc8be317c4653836d108e200a6f9c0990c8a14b45f84def8c861b3a6f4c67b0a2122c646988b09bcb14946844dc9892a07bc23a4db7809e468a06bcdb71be6035c2648dc89bc336a42b94ddb8a3212ba6ecc0ef06253756257926d0d9d36be2fd85ff012a1a1c2884ccb802202fa06bc5fd0bfe138c25f804f1995035606a80d70f7d36a62fe85fb1a2d367e97584ae9b27147c2574d8b81b24a4a141c039050535ee2498d73a43e21b26b7d27b0edd352e2fc85fd1a96358e2ce8bb49a9737cc66284eb1bbd34ee02680371a5f064c03a4d1d823a15a268bc4ad2331337e01c91cc99af337c8f58cd69a27191c9484d0f8c8e0e3c9484d098bf617fc67ec67b0a1133ee02784be99eb175c2ab80a1045e1e9c22c926f254133ae3b281bf086d33a63d4875324f9281602c8a0499cf1ec43a44ce582161b4c1ab8131234a0cb2670c20d2485336612492d099ab10441724cd180fe146c6bd4ccd90ba1062664ccc906aa0d5c7024cc99c0e0dac70a482985de20a2661c62b05c933061b382ef04f12fc633e869490870bfc954482986ca07148a882788a1b19ec28648198d0e143a40bc3ab054d1f0689d87c0824b1c9409246cf806609e2306c29504f1182e65d848509020abc15684070326332227bd209095d04ce099817982f20ca66f784dd1bb505e627084db1bc104ce17380691976355466e8cf102660e8c6b3817902160d4c65d82cd1b721b3c169c2af1b650b362418481070e11b20bccd55197633c409983a31ace042c1a9802f1afe05e427b860d0c1e4c046a082e908264ba41968287108620a416941799aaa33c40858353005e204c13d813102ee12142408407081a1c1c1ce41339976121c2408133055a4c2465b413382160d4c01782cd1b7236a40bc8d7f02662fc413841338216202c409919f04f60cac09986d5039236942b58dae82f300bc1a9810b059a36e465d8179090a4c046a0932f04ee202c409919f04f60ca409882c702fe2f441c38d66859b1904369827706560a568cf880a82f305e440582770c1e182c1958819052905e640b919f02f10b2e16682cb051d1b3e01786410d9e09da147c253051a0a3c4034cad84624a82367c48309021b3c4094cab822a1b542af4bf185d24c046a04b558c8a14a433d869489ef32ec243848104ee0abc27b831291b321c446d482b865a211440447e98f5a124a37cc45917e10b9e1738d028d9f09ec987813285cf343426d8d1282f30a54309832a80d3120c242806902f21b3c6818cd511b20d0c1738d1d07021b741bd8ced0682330c00580190df2343405f810109be32b237cc64519da00c4109821b038607dc099852b0fca21dc25786951a1a19ec28a8d0885cf01a43678cd505ce4c0467d42e780d21b3c681817919aa23641738483090a0d04084930d1a1e1b444158069261a1b3c68786d102f2335446c83431a060b9c9938ced090612141a0800b021200640188b551b7e16942af88990fd21be25aacd0916aa21dc8ad85151a192d5601887e50df304cc0e180c685cf1be49868d0f0da218ac1738cfb196220ae289852b0a52345c68480830cea169c2af882b0a011be69868d0f0da20d0c0018cfd19da0de46808cc110ee22dc37c87691a2e14ac65848d9a61a120c24291f306761b7446c8483090211ac0f8857a91b334746768213043634041b48cb10a56345c0fb876903922d32367c8cd0d9e476467548cd8906121436e837f06751b3e3e791d90d9e33643f9c37125f11f3e241848506fa47ca367c48309021b3c1bb846c8d9f084c10d8cdb03e60f1437484830f1e1e742408ce90e861cb45aa417982f218e431f8db282f301a40bc863b1bf218ec24184850dba0cec1bf8d1a82f30c74681930506fe36e2034c31d197601a4321864119ba4c146dc834306ea0dec1c093011ace35fc6788d41055600bc66182e925d2204c13d813102fe36a2034c0692659020600880c280d302043f9806911b23342034ccbb119a0aac077808100661fcc1af82771026204413d87cf116e01a46558179197600cc07782ab06be09dc40987cf00d221e413d86cf095d330e084931c8d9f144c1af803302024c3424184851986333408686dd02660d040e1800b0032031a0bcd30d09061214240810119860434368915702621bdc37c817907b20fac367844d18a51b3e374930d063a120c242848107b20fac62981a50af6173c0e887f510b6106496b86cf0df132ae65d803305560d7c13b881304f64c34672810d026205fc67348cd81021fcc4668d6f09b635ca466d30d119a15e246cc1011956137c67a48cd8906121436e8375067513de65d82ad02023322040c7f309ee4c3418e8cbb195233746d28cf1005e23349968d3b1a5e020413b82ad19c10206368810d094e32ec12984771016204c408889304f622dc2ae855f22ae04c437b86f90b421c3c0ae87530baa069c11687a50e7223e446c804510fe082c3df80810b5d34be077802f19ba34bc65d4d3b81de0c74466802f19764c146dc83751ace34be155827710261f3c0348ce1820232da034c04502f601a2466c34311570dac98247f389ee1fcc6d9429385260b3c45647f3890a120c8f98373068632ec24384810066) (ReplayFast.packedGroup 6 0x1ca16ac02f05d601f413c880b104e467c16a8615102d329e69580250222329c65f427584ea146a326cdb70c9933462b48578999f17f42ff8cce902f0e841d58d5902160caa326cd2b009a205a28fc64f0c9a2224270851e999f35648f58d20997b17f42ff8d3123d6370a657c5fd0bfe32f48f58cae998f17f42ff8d6b23d6348a65fc5fd0bfe335a3c6c08905c509d636e878d0f3609d2659c1eb16bd32ae2fe85ff19f5329e0c9810123b9322e1a191b4915317ec2ff808b0a21221626a84cb1b5921de19e8438908f0f740c285018fe2123a252c025094a476466944fd807e09fa012c5fb0bfe0094021867b0a22002442384fc83970bb40e580ac89fb4734677404381ae00946d7804305d613f213ac7492369010e06b82750086368a054c19302ad010e2fd80250bfe19ec288807b1a1200ac06b863d19e602a43ea88132236010c15c82af197235a469d8d288153144c01580a906fb17e42ff82278a9e301209fc11b02ad010e31e9174804b04440218227027e00ac012413f894a0df409f850101ad1f160c9806e86fb15c417782eb027e035c645837d0f8a21dc45b887b102a035c44288a903de2d7e24a838508e922a62708d8c910b035c645856d0f1a1e6c3a188a9110a36245af8d64910b07bc23988850bd60d841aa8d3d083e3542454c2230f360d0c45482b9055e0aec69e8d651a4632cc1bc804d05fe0efc150413f81ae322c2b6878d0f36369c2528d0505de36040f785711b761d046d686d10e56329c2f586f7070a232c6b48815027d329e1a1836108ea12546b44c8b8c7a18ec31c8d05050236ea012c025005a473468242278086089c0884b758cfa0b92113c227108f035c13a8d05094b00fc8e642278ada15c4113427589c213746ef42278056035c31e82271bae36ec03f851906fa21ec3eb88150152446c07782b9055e0aec6be8d39108e333a113c02b01ae18f413a84a506fa21ec40a911b044e0ae41a1836706aa354c6e48d50894b035c31e825104ea366c6d3851f1aae129408a86d506aa089c405919f115a0cb433686750822350c4728d29055e2dd2642c67511590df66ed84af0a3a373213ac2750ae2035c3c685f90f361d041be8d131a3e34543958c1286fb0df42808d0496bf1b441b085d284eb00ac06b863d023609d45af837316ea0abc15d8d291a5a32bc28c807f006e064c6ed815710f6070c3eb80ac96bf00ac06b863d04461e343cd83c122461d0c5af8d691ada348c28c82af1b3d2d7e3c6821505722dbc5bd83cd07a62db45b98379093d09d62fe85ff23d609d45ba82b916be0dcc3ca821d075647cc6e4843696eb17e45bb42758bfe17f48f5867d05fe2394954841f00220a841d5833116be0ae413a8b751b0a361c2988d8296bf35a42658d6a84eb0ae41ac8b6c8087010c13a857c910b2214396872b1ae922166fb87311af9147e2fe85ff0c9e193427ccd2923d6365a13ac2750086035c3c685fd0f3617fc3a084f91b3636ec6d6872b0a3e169c6d384d5105a365c31284bc8a3f17e42fd8c9c89f31e6c021878d0e8209d406b863b005a364c43d8815110a13e4396872b1aea147c5af8cc5056a352a5afcb5f1a2a0abc45483551bc235725afc0372279147e06b88891a6a34ec26c8cc489f3147c27c48898bfa17fc69a91eb1b89221606b87c589c237da378c04d00e9147e31d86130c9e193428d8573005a17f42fd85ff095a46646c98877116e1bc437b87690a3e47ac6c18d591a1e0d54683451f9a4a3484687835519f1146e2fe85ff1a7247ac6e544f98a3e00b431d84a3013217f42fd851b1bae364c43a88810f8a15cc25691991ac2095c45684f90a5a321227cc5f90bfe13e4649482d8bfa17ec68e47c58bfa17ec30a86cd19a234746f5451b805a18ec6c98877116e15cc31d85fd0bf612b48cc811d0ad21b3430e86f706864a44280835509c23572280c4e11a2909d606b8db109c237b212ac67d0d1d089e31e802b04f1010e0218110827f0ae445441118222035a089c5a71955044667984e119ed010e06b856f1be613f403e8255022237b46f38dd31b62129c33a863b005a1464257887510f6209c44981130be2357c08a86d50aba001445685810086192c8d18dc682271e5410e8411086e470c68782eb1a31044606b856f1be613f403e82550132087411380970f2a1e343cd81111b9e37446cd863b005a147c257887510f6224c40a85010c2a04fc6ad86dd070217c421b8d0f236a342c3a48275078a0abc089413f8ade373c2538dd10bf217f42ff8115195615740028581008636f48d184a923d618a46968045197e00dc011852d027e2d7c2ea8c8a8a03224c41384a700fa095428085f11ab6045436a855d000a22b42c080430c96468c6de45018f2a087420884372386343c1758d0a82231e5410e86750222369c2d38cd11112221441687c51956355c2f88411086e470c68782eb1a09044633a851b00fa18ec01684af10ea21ec41388810fae2054668850105023444175811104ea02b41c982b9038611bc24a8d708d9f104c8db45f18dba046c1c0833e8a031e5410e8411086e470c68782eb1a2113f66a184e11a990446015863d10ea21ec44088930fae2054367911b05720abc15d84fd0a3201fc05680a901de329c6c78d890b4e044227ecd85069a044a088c6e919560444089cd2d1ada)) (q (ReplayFast.packedGroup 6 0x200640081848a0308d409684510a02061a566cacd10d130362cf8c0c9baf15346024dd582e60f0213bc03304ed21f643288c082c3058443e4dd3841e45226bbcd77182536260918d889ba308c422c88d49b9f1c0c3a04cc98bda49023e8c02b26421f4488d4c4b834e312c8ed41d584c2332470783531c75074e20f839a8317074c0ff81d4830f062c10081869b9b08140e74dcb9b52016435b8cc69b93107c2384dc78f5a36f2584c3ed1611370e02a82a69b83101403b4dbd846a49aa6bac0871ae936ee5f783c29b6f0ff403a4db1870631926d7c1bf087136a602c82a49ae301546b84da78e22452c69b4da3999238926b4c7ad046a35a26cdc48f1b27236439c4d8f9cca397472b4d8d837e06d42394d8988420cfa3fcc8490ff1361e3d286ef0e6936161718d838012004403a4d818e22056c8c54ccb800e332a6becfb506963da26afcd5f17d20f1c5fc4d7987ca2db26bbc5a1181135d60ee80be9aa300ec6a84d7187620a9a6b6c08703ba031a6b5c86b109e4b3a32fc0090cbd21f625992170b16226c43e4d69a5924bb42474d65884a0b926b0c3d907da2dba6afc3cd07be2f826aec1f10af9356e08d833c9ab32dbc5bd83d91591355e0f880c49aa7045c0ab4d5183d6055c00c80be9a9b04842b440af829a0e7a055c7110e7100060578001015522c6458873896fb2dcc5be844316e1352e04480c29a8f047c19e4bab847607ca5cfcbab08962e7a6a1c04f09812c8e5d584611645192608586489a7b004417145378ab214da2e9c6390ba5072e03e81ca9a7300c46ed4d3784664a6a69ac20f1d7d155e2ab91769153048c4544d3182024a2a1bec02f06f934b6322868e9a5700b46ed460b871a182a694c47f2635349606c92948eb706b43ad48bd8bda49c21c4c3891179348e22692d69a43179c3014d1f846248ca46ec24711b922fe12888be9a3b03848b64d199a32347451b844112f53476221845912c534665128a55089a259268ac4e709a23e8a688c25f04ba342e23684751a1306cc21c479b8c861e6a682c5b30a1d33e60a6806e99ef1c948d44cf38e220e9a677c5df047d323e55d854f191d333e02b84be957b085c10781f4956f2adc2a7855919212ade55b854d1579331e32984c09903014c1144ab5a22e2ad42a78c80997f32fc55e8553156932fe2ac8555190d32f62a78c72995f153c62d4c4f989e3c441a68ef6989f0d941a78f6c928708ec06e822891cb313c472932509b2250a472cc4f11ca39542688e58989f32bc9928c4f128532be4728e52989f4c9427590d09287250c8714c2f899613747d04945928a0d4c1b5905e928b3ccc1aa8f0c928713ac26990d491cb239473184cb1cb5239626e84c71cbd232665d82af055635e245ec281264522d68e882a702ca47d2454c21d0436228e370833e9113250c4a2863690f330940688abe905b0c7c1b645378d36034c437886d0fbe224445e853701ed20a63578636902f1774617479b806637522fdc24111e64b642fd8c4e8f0308f424f464d8e0e1d1a324c6d30655009644280248bf316b43c087ca8a3f0fe40cd451b8db615a228ac6dd0e150e46324839104f9142e322825489f3226c467437d86be09da13fc645236a09d6315868e84470e1c45a42158ad61d02088c019001602fa021c64904fd0096021802509ca32ba021c5fd0bfe13e2012ccab1b8200942858cbe804b0df4012812b013232ac0888d2b0086360c28a8d07009a09d431486270c4a188c30c8223042a08743cd91b50d2a147c28d82eb1a8e0bfc47282a1083e0efc1fd84750bda07d228fc215043a0d4c1af8ccf198e0eac24a833d08ea006495b451b8bf22f5a1beccab022234ac0218d830a2a341c02682750c461864111879b070e0dec66383bf05720a8417f8d4705d61a3c187837d153514561c8913e808732ac13a86190a1632fc021827f1a0d010e13a86250c7a010a285ccab1a560b560268cd68087010c16a84a2894b1864311868e894700bc41442d58bfa17ec084810d0ad232f2141c1eb1889044613a86270a360a0c6558110850717f42fd86d10da632f48cc8cce82230a0c68382511a56146c31c82750c4a188c28f82d5094600940888cbf105a22a465e8dbd094e22b433a88a31a8d128e1418d070a3618e4017836b0946331c39682b925f5128e695804d0a360a0c68382d5233e0dac40b82a10c7209d4311851f05fe351c6cb802f04a217ec2ff84a3115a19d46de88a90a1232fc28982eb095e49b445f42d58c72231416a836b11110b564628d2b0c7209d4312811105aa34ec2e98cc685ab0d541b08ccf198e0eac894428384ea186413fc03904fd09d66db8d2b009a0b546678da90c9a32f466382751a0e129401c82830a360d8c3968d970da2043431d80310dee232403a827b22d509d616a8ccf0c9a331c285834306c209d2285cdb71b2e0b54667864d198e0ae431e8db7006609dc40988790a1632fc6ed8d931b7a37946e3450b806618f46db85fb0bfe12bc289850b1b7a14546e04cd5821a4bfa16acdb71a560134111879b063a0b541df82a6994f467c12b88ad065a19b466a42d59b6e34ac8e9924f194e0b546838cf30a360d5c679851b0c7233ba679c38b227d33be69586d3102e467c4628889a622222216acca70c7a0d4c17a8d2b009a0bfc6a382d5197e335e01a8cd38202) (ReplayFast.packedGroup 6 0xacc7a453a59f7a0aac7fa4d779aee2ba29d1cfe905563e627ead08f1faa0abc7bc53a19d5640041758f78a73f3fc41558fb2950f002c009807494e32a1c4a485a114e14e761578eda89ab43e486884d521c543e627084c921f14e6e006801500e94e6686484dd214d331e0278cc6a72f3ebc7f782af22054e560c78228a727132427084db21f144667c78fe39d820bac8074c87a1923f8c1578f8a8a8f44642a38c869fc33cb47ab82ed1cf532467f08c911f114e4626384dd2165324615790be8a8f44642a38c908fe306243f8848aa71f01349b845c9842e17227efc2eb20153bbe73b81c51ddd3d4e73782ed1e793cb617782e927060abc74f4e999ea60ba41778e989e073f7c7c282af21513bbe7778f03055e3cb2745cf951fce0abc8714e779d1639dc1578ec8a71b022c29480c6a7170fa458a53898492068290ec6550545380e90e93589bfb380c1598dfca70f05340ce538596e62b241f58b7aa6af399471782af1c414c768468e4309d6425a5a9cb532639487690e935689ff020c27f4f539ea60bb473b538385de0ba4741500d9d7a3e2c175900ca7033a041568e8ea6fb4df46fd82ed1c254dfe0238806a6fb4dec1758e26a6f737f41578e02a6f33a0415a8e6ea6ef44d48ef4e319c6210329bac63f1f8538de1f483d717c138c61d5839c9c234dcc7188e231c220acc70b4e319c6e0ae41558e309c6f38dc7225373a6e60af415882b71e954dce9b98f41056a3e029b9c2bb055a3f6a9b8c655054938de1578e289c4f38dc1578e269c574dc47288e19055e38aa9b8d3711f1e0ad47a15371855a0aec7f2536f9c863df41568fd6a6db39847d782ad1fdd358e6b18bbaa6d74dac15e82b11fe14dae84782b51fa94da68478fd5056a3902955ce5f25554d9e83d8e4109ca423a9b2cfd7212e0ad4721536395a2168c5dd4c8d8cd2199c6465355a6aa0ad415d8f3ca6ab3d741568fca9cbf397c15a82bb1e8d397e7d982ad1fe138ce72f8e331c6e137471a4e5f9cbe13ac9aa5361a6c2394472484dd1c994d869b084eb09ca428a9b0d0a909be42fa976cef702f63df2916d135033d31be63792ec9ae71ebc6b9922ca6bf3db426e84d120f14d7611a83eb26b14d6e006801b018d1b1633186c4a4b3198c8814a1fa4b2287a6efcddf18f14d663d78492a64b16645885259a64a0fac92c53578f5e1b0a9aac4df202d4d4e2958106a6a302cc05c91368fa30bac3e8534f841e087c0834c6f846a08c45624b5398de110c22c8b5298df31bc2208b66a69b049c2bc534b994215346494a1f943e253a9a4c2450f1645228bbc73b22ed4d1e19e863122694d1610b821f012e44d29a1c205083134de2d18d36a68302842a58eb8a67f0c7c477885d1a45462e2fa870f23153336666884c888f176c96a4445888a111c5ae51658f5a4592428c83d10a14cf612292349e670d94799533ba11e1cac8485339a11a44143969102a66f3c5c81383531ee94cd60a291cea5270cc4949843499a317846684cbd997a2ac2269ce2109a63e8a992d25907a624da8b2c7a518f9421e8439165212d287e52983d1143d2c3e2a68b0ea64700cc0178f2aa63b2d64631844d18f94c6e82f834d1f6940f67c4903d06aa4302988c6dd06794c3e070853ea6131eb463c4d9b8f5a366a97fd2ff09c213b472452ffa152138c72852fb9cc2437c2729102a5f333dc588514b8ca612f288ad175229527de4fb91150bd60fac49949f793ee294c1f2893a887b10f4228845316ad4bb6583822d16b11b9e36e86e6a5d72a242ce8a72a5d3021c0428228a5af014c26052a18d020b8a94dc0910451487e89a921f00454a560eb80c6a527085c1df52918aea15f436d870aa4fb12b42b9527b800e004406346e78dce15e2700c4e51c01443e396910ea4e317a4972526fa50a44ac909526b8d020b8292cc93b07b2283a921c5cf0af548ce692889110dd487e09c8196830b04b4228822d091e21ac43787ed0ffa061290bc3dd0bd548261078596a3eb12b42548125138947761df83bd02de0a922b1c5630b2d470633b868ea35302ec8d2c5ed03f5373612d825f077906166e6818490531acc41451a3967e116460c519990d621241b65177a2ea18da46ec5e711b945d625684a90b251b9e12f84ad0dce18da497c92d125e18da8b6c9d113a618da4e6c9cb139a18da055c3d3015545ae0b383fd2281456e1b48fbea2af304c2ce8c0882c31c4c0b051518cc619a45bc514b82da166239dc56323751cde39d87790e6d44fe122860881db03b4114513d82d24a0a89dc08d05c543de88190df099643da88dc753034e1dbc92c81ce959b1e9422b8235159a446a401d285034a2174401511b88ae0fac46a4e5b91a6231c3778e5aa22f1e9495f84530dde2b32842cc050a8e2ffa7b6d08f210a132c83d4f1188b22cf2278c66909e13c363c587991b9d3afe19891609cbf408427290129cbb05cc1e14da38f161e643a04945928a3ed477983571ed107560ea8da29cb71db43be87349ca7013c29f4e3b898e3e6a42ac47d0e2621549674e15841a1722707c5a31941381e6178fb29bf3179c3004c2f985e3e526fbc217078537d60ad8cf29be71c3c2c548d1918e23426f6c84f0751363e8e08d8e9bd749ec8ed4de79c3e3e542728fb29bcb00cc2574de1822e05d26efc54d18e5376e38883d90e71)))) (q (q (q (ReplayFast.packedGroup 6 0x4c046aa8d4108264c1c6bf417b871201143c78213090a121c0bd87cf1afe337409993010fe6350416393130c0e307a087c343071201146818ca9197611dc2428487090209c46aa8293178a2f841698cdd02664c040958d410826105417b8d7f070a0e4c0f58d671b722cc415586410da608c413981cd10161fd48cf87cb021e0caa169c343008a340c01582d3265e09e2169c2711aaa0b4c0858cf11642121414982711aaa0e240228d031976104c6bf83851ace0aac5b742d390160114681802b1b32121414989b7090e2f1465d82530f7e0a245b7429384e235541c480451a0632ec24383250746359c1498d7f070a0e1c67881331b7200bc6cc88bf10160b4c4d6828713010b4e65d8253090e1efc148828d16d50a4e5a7838884e30d0c1c480451a0632ec1298483090a121c240930b00d2369401584a705a633c41b98379264e0e046b38d7f0d9a18ac6dc82ab05c219041388d411016204445b88cd13760a4c5e449bb88860f4c37948cd868612142408be10882110c59886f3028a4cc456e42d3890a0d0c4558b6f008a340c1698cba915701146818cbb05a61214241930b1b4a129c0228d03197601a40158d99021a094c243827110161efc1488b6a871301146818cbb04a6120c2428487071223346788133005e36643e78bc713760a1c14888ab068609c440587bf021604346aa930b1b4922ae02288cd02661f3c6788d0309062f4c1a988aa919b0e2465d8483090e1fcc5e3828716e11fce65d8483090205ec3e78d7f19ba01a40f58d5508d60e8c1c28d6687130114241848517be1f3c0348133071235523e7c0451a0602649408d26871312142418bdf02f635fc0228d0319760e241c28d6705562e5a1c4c48509062f7c0bd8d7f008a340c613834706aa359c1668db882f7011468182e9164101160228d5519760e246b383a302f6120c24287cf172e2dbc1638b20871347640228d55071233c43f983831afe05ec109821b19ba07cc0e288cd169f104c590d2811a81233665d8483090a2c841438b4e8fe7121c240831318ca00f48c84045808a1fcc6b3417b919a05ec3f98d5482f705ec65d8483090e2dfc65b8b8296ff2e044668cbb090e120418f8db3056a2e145bf8b6b070610fc6bf4b81997612142438b81196f0ad46d948cd997612142438d67008a35541d18b810f9f32ec1598db2808b32ec2418485261601a446687cf1b4a36646dc8cf1094e04340148363008a05ee66f8cb6808b094c022817b24454dfe66f81069cb7094c9bf48d58f520f7c46a886b1cb621a2018c03300623ba2a12cda901d64f9aa11c7030dfa18daa10c393070e066aa0fc37b22c150260de9408a83b05a4a0dc239033150662f38602a82f179c89854158c421a52a09c6450d2950460df87650869503e2028243093d50364768871092135be6b7848ea8171acc25c8542a7f712ac32293faa81306e40115407847606826d3c3d91b4d482696887192411499633d850e8ec306fc932475d8eba1d8431b54058d56206aa01c0e10a8514e63cc85390b35500602793f6a7ff00b425753fd8cf219ec2e253fb8cf618da9fcc6c90f414e363d893d09be300ec9c6408b8a52022c0614db585ea0c5a6d5cdab09ba136c6f84dab9b6a139c6d553f7807201d29fac0850116206a1bec2b906f9047608e8022a7e71c648dd538d83d64e329f8c6d506554fbe03591408c0b1ecc30251ab8d5646ac95453ed890a1c6c3d04da78b46369a6edc5a31bb5206604a8818a7cf01649f34603848a180a9f5c7190e854fa67638ecd09963b8a9f3c65b09814f963908598a4d3109c93452fd8c824bf29f1c6e30dbe1e8238ec71d0f421b8c2cd512ba256106a9f0c6d90dae1e829efc22f08c2027c0e853dd846e4f6e22b8490a49708dc2a7924aa41b036490647f78fee21a424553d98e2e1c5431b53d78926082443587ed0b55162e258858aa79f08dc9e753d58e1e168439c53d387fa49429e8c7190e814f3e91280f69be705742d08df2a4eb11a43c045ab846649d22c4c6a508fe17cc435886f10ce227469488af0b5616229e6cd330bd54f2e242840d11be232467f53c98e3216629e3c467257114061ee8500a78b1ecc30053c3897a452c9e0c6570f414efe3d98606a77b050c09b848701ce08a40d892789723198c5c853bb84b60c2228dc57d0a3615d29dcc053097d20de11b84908a6f08dc3d7853709210bf634e86c3106e0bf2362c7ab0d8903d691280f4a76f059c0cb53b58c5a187c34748d991b212329d9c4ad0ae9493692680f8a76301cc024804f0a854d1e12f816302ce4d1a9d7c2e506114eb602780729b27364c24953ab845e118404f8c4aa6bf114c3d48d6f257d4d0e33c868ea55f21ac433884f10b64d0c1d34dbb82e633dc8a98da91b7548ae2448318826b10fc16387af0d3a04d417d8203040e4aba09ac83923262174433841b03fe48aa012c02501ad04be12292d0800704d4001812e8f8f1f1c1384535840e14d2651c10d0216412a64dcc9b194617545b150898482051496d81f29edb3db49af9081098e42222b1c71d0ac54c263d593089beb0f646fa473b8e3a1cea6eac7251ba936a632d8da899f3055467c525d8be64972415c2571055482e2ac920a876b121c1da4dcb8d6e1aac18a46558caa372a9d4c14d0af94e9e84b8f7d055e3f5a9d2d3a50572) (ReplayFast.packedGroup 6 0x295c52986310c3e12ac2568c3121b6439c87685a7057226642b985750b8a05348df870a986330c42548d21898e43da618c4a9095643cc86990fd0a2e190c01982b91b3d295e4b384ad032615d2529c4a9210d294625490eb21f6131c8804a4d86ce0d9479c4a458a26290630f862d0d2910f6618843c947f12b42f48572947740cc1aa9098944f005c0078db6941f45642e249e192ce003c83f904d1e56064c09f49dda60e0c5a4dfc387070a15e24d8c4ab095a3eac2d38fb692cf12a46c7493b86620ef41dd87911361245e34e869b13c247bc52c48a18f221e1c3a248059446049453c4785895212ac987422b94ae08ac52645838b0616b22efc5ed0a5908ae1158967213e08ac4b385e90456259c11f82908457294406089dd08fe177c4508a53141e1e9451d8a4d04561e14477885d250a26fa3c2c5f30bee291440b8a3e84571e1411585df1a4229323c2ca51095a12ac5138761148a069c4508a530f4a283c06089dd08fe177c51d85f30f0a293448b88051a4a29040ae9419127534960ac930094a312ac256875523e528ee06089dd095212ac34c86a50a7a28fa450c8a11499245e06089dd095212ac06880d9228a245a450c5df0386223e3d985e7267a222a2efc291149a4c1c51f888f0bbe245c2ed92e48bbf12b42558a4d05224c1c51f888f0ec2289c06089dd01b228ec2eb822f0142152c2ef488f948a28ec2eb80c113ba13d48a388a1111e34942a58549122e2a9c5285307895212ac8c35145a61e28fa060d3b5061e0302291c52315192e162f1914497072e145c1530587660a9a980c4a9095a165294dd37905764e0292fc4a9095a056c0ae8fc194363dbe0928a729323083424f40c193220302769c1470ae91a46296869096e318c430f84ad0aea497c2b94991861a4ed2445c021001e12b42ba85730e0e055a3fdc40123591d6e7e08f6f06963dfa291c9750baa29f2060d1ef147e4a6c0608a27147612b42558761148a13d448b854b2602148c76940c18182295a291c01d001e030a060c523149a245c8f78a3f253628ec2a58991003a003c11f8967018202842eb8ed88a47293448b929b1476295c291822f0bd2259a291c5cf23de28fc2a580d30a46259c05085df8ff62dc2291c5cf23de28fc2a585df148a13d43ad88a11116148a5b8c0a116e1283e25484ad0e221c3c50781251481148e2919301814626fa94dc99125362932966c1eb0af54a6e2f39297a546007400784ab017e14b292fc1530e15177e2ef9144a49b12a4256920b82d216524c8d20b1321488e38c9174a41747bc51f8a510d36245c0698a570f4e2934148920b045e491c4b351ef8d6e47ba8f9ca270ea61d8452251ef895212ac0758544a363085c10781f6a30f1aac29e5145836a453284fd2a32769411607591449ee708e40a281f69ee30ff48f741d383a60e7a78ac239257530c622c8444887b111421e8c309dd342447da835921810d3e1a7836717050d3e1a78efb06a23ba21a7c34f06d23dca783c5a315ed3b36292881a9b1b363421491b09cbb059c1fc8de99b720f026f0c331081d36e632b8725262d36ce1fc8b989b4b110c9094d998cae1c6498b4d7f8b6a1d9a6b3c5bd0af535563558cc69a8319dc33c87a09a7b4ba40764d2787ca2e32682c36106b2432a5a7c67b1a06191436d8b4f0ae9340e2e385250af933c6093915299bb1e643c5874899833ef43968fbe996f1ed43fa4cad84724ef40cd40e3890e038c049822899531c6c1e145b38bde16cc2bc4c7f9df20d3c7b84c4b8c7e18ec84f4c379f021cac7c146db8db64fea614c525230d309e070940497bf1c642cb4bd3a2060ae47d74bc987ae30a25e3d42327a12f160b38dc295232f1454d806715212f16032806315912f0e3928e5c972f1d8c21c438b87160dfc8b04687812a1a1c1714b8586aa0d9c1b58f0697072e0c1a9836520892e0e793834d1e292e0638d93d296ff08dc22a809f24992dc60d2844d03a12dae2ea8c4a968b1ed4a074445968a10f42228b5086530ca40224b4f8a4a1a52590cecd098e3b1a012c02527c12c262fe929693771b841a045c78afa34142bc41b98372159c2e349b7860a0a92101c421068104763208cc081f300dc08e40f381e6080c07c46bd8f5621ac35e886c9363085c21a49ad8f52069c2ea8cac86671c7c1e083c30666103a4c0c2b1056a1ce249fc7a7242520e61438838927b0a8c15086231a7920e62258755058e20e4103820908364b341d448cd85be023494d483988960b1c3aa82f9107620e4427885d24be0ea2455c3f31ba91fd61fd87f38e361d223e7c93f127a008a3e5c66505811f1e0c38235186d1f0608a93f08f1f18f413946cda152428c26890a08c17378411444778c5e505220acde90a590e26321863d21010cae31d937485a70fa4584429796320f9c63f42938c5e188434642918c5a187c346427184ba4eea0e6ccf71b5237520bdc3df08a61bbc1b6410fa53a07ca034c7c1052d01160228d03090a0e240bd810f00d23664015829119e207346aa930506d622ac5e841cd997612141a981cd04e22f42148c0451a0601a40158d9902f6043c1c48cbb090612148f98d55039a09c45e88355068e36e46b3860b16dd09c61298325063e0a1c14889b10f8d0736242848717860c7c5e2406982f6043c1c480450906120466e80690266)) (q (ReplayFast.packedGroup 6 0x190c36891f11a550a6625484ad20961604823429580622d6a13cc495045500c621d85cf0c62008430f84ab095a1ba42b882950e16281c018833d067e1d844fe875304f20f141fe83fb126608ac3d482351add09e638d861f0c5a339c347403184f200c214ac38706f600c213cc6310c3e12b41c3870b244627ec13c85812096138483042798952411c2709056806312b413c80310b020a547b18ea31e1240a40158ca319aa1f8c3f2889310221574307837d209d0a5613c84c9006312a42559053208e3d947858ea5205600c43218d392366335213cc4a9095a412c264905484e704c413982ef05d23a72139d1e9026239fc1768f5a84df14ac063425792ea2dfc490421d8b9e12b44b48a5d14ce15e411881a71a3e04ac98c41138bda1a52023d1e90952044c7d184ab1f56011c30f862d0d1e1a542f38faf260e14c45364113808e187c31686950a56187c31681310d1e259c00b801d001e12a41a482e302260bac9f441138952405413c901c815308743d040838c62187c3854047808e259c010800f095a020c08980a90ae9044e3948b7081530e340544083808e1ca43188c8b0106095c25590db21d612b487385d30952434c02380170c4e044c44c85750f9a211414c87c11fd20e841e980c10551095e8f4801d0c5a12ac25682571f563edc7dd8517022a1b542d3855f113222544228883065a4c5420882e51eb5095e02387290c62187c385813112ce00749d9839302a6095c177827304de3b82139c15304e6259c00b84ad04da33e40808edc84e7259c00e84ab1daa09be0808c4484db00cc32184f684af00cc32184ab095a430c40490b6810747a41374047a3d20a5413680470106095c137cf7d20fe190c01988f084af259c2568257071a15d212bc4ad0bd615d40c9832f1115020e93e804784da095c8f48967003a128431384a9095612b41378083008e3e647d58fb71f463efc08a863f107e1bdc1d088c523a63d2432888ad194e19d47ad4047895a09bc041826d04ae259c00e862d0942189c25484ab008e434c86d90e721de045432086f7118a467c3e0832d074210448e982e51fd240543288c84808f190c01984ad010609b412b8967003a18b42508627095212ac13990d321b6439c87781150dee2314465919f0f820cb41d0841123a60b947f480472029020e36a86d32215011e0238083000909be137829514a509be136826f070e17ac24a8475065f4b74500426fa3d20cbc1378273214d09be0988967002e187c00e862d001e0bbc174826f1d3a0b8c3478349861e01ca137c967003a14ac8b7426d852a0c7409884a9069209b41a6826f06a60d5440a88bf0c6a15c47958f2f09963cda31ac34312ce00840078a3b0c6a3ce245fc349026209bc1368295095a4ecc47888bf0ae523c625584ad20fe424c84584f7212922fe1a18131069209b41a6826f06a60d5440a8967032612541118a27080d205625584ad214e430c86590b71e4615c4404d0c709ef145c27b81128c6b064c1a5c1ef02ad0d268f4832f8952294214ad1e9003a18b425584ad06960a541a483471dee3e647d58fb71f7e045436a85711f7626c428b8113113222544228883262a3d6c95482e5018210441e3832e852b47a414a93a5052a005c31382a7063a259c007880923ce030424491ef002e189c15383c523d2259c00788f124c21e240398241061e45249a58bd2852b22fc18e8967002e003c4c38815052a18d440489a484ef190c13b4815902a26924c3c34b07420e8c31a8ff7134a1c1c4c34295a3d212b47a48ff30c861f0414a827693170e4c23a48bf917e0e841d186351fd122fe2e9831d12ce005c00789a5131620268f280748ba747a44048f9886970d2c2e988bf0c6a0e844cc883f21d926662569108907f18fc369883e917f22fc1a586d323d212b49d1863f13320e8c1558fb7107f20fc3e04999a3d24e8c2548fed098e3fba45fc6e9078a1d1c4d24815878a0c7414283a313161efe38d83bc8ba71ba48f483c50e8e12a44d282b914a104c68f4813089f705342bc44b7836610c225ad0f704f3131c26e90fc826304c4139c4a91a4212a487e84dd21ed09463218d2a82633e644cc827904e643bc09883530ae23caa098c27321de09e47cc89990ae212b4873811504a2259c00b800f26463cac25a87e3026205dc03a44b5895a439c08a86d50956436c25490d3003a18b4250919f11260cb42ae8411096e1efc04182e5202909ce25690e704f23e6425590db0952434c250864106aa12d479584fb20fe174c1398809857243b22e9c4ad21ce1b5440888b70ba643b227dc967002e003c69742799f3212b487384ab21b612a486989990942413413c90ef096a3cac27d834306ce0d8485381ef13c113ee25084a921a612ac86d84ad21ce3e64826827921de12d479589b3095a439c3688967002e003c1b9907f09f64bf40158cd31d8d13ee39690ec896b1b443208251005e22fc086880b102a224c2ae855f096a12dc40484fb0f7d09e67cc89990ae24c8c7958a5706860dec61890a7095a439c0868967002e003c25182791d8e204c13d931e943f127c50f4c318c7a43b252bc9990ae23cac7cc89670c62008400b861f001e0cf428a89b306be36dc83f4299808e194414c83a10746448c826499989522664528cf991f46131c7d7499992ce005c007807514a2) (ReplayFast.packedGroup 6 0x12a425680ec865b12a425584ad14fa1d842f08a3114c22a34226829509421464076d0a50b02428206ac13f0062173c25484ab034e03545448a7314da47bc4f5847f091e2d14115823101da4c1c54287af09220cb4065853e894312a42568eb50b023aea196c5f3095212b4437886704160cb42c290ae84a34c6441b40d5827e00c42e780d483a329d4188891a821b11642288a8f12a2281c383814d08060e7a06ac1a7094212a45448a7311fe2a343a984c908f208c422c829509fe1ff443f925d039e07442d68533005204347c390a101aa21d412844ff90de347a264c22b168a123e2cf894a874f070c2f740ed8c62187c316862701d90a5625484ab095a42ac2c090b4827f04fc91184a9095a16548ba820f0f124524544413f80620cbc8ba870d095212b40929223249a1e242ca820f027e056413c83a71096219c429821f09561e642a282170f2217344a58a7d14da123c4ba822d034e0a5469489ea891f18c401084ab0bda07cc9618a610ae20cf450084f520b640ec1b38f668693179c2f48968865f45d43c484a9095a374c2ca42958fd2030213cc4a9095a165410791750f12049450d8609245247fc2f38a1d122225845088a2319ea155c06089d8827f0f1450f40ed88aa2732018c031068603b4911924d052a18c430f827881db00c41a186310c3e04fc39480ed04f31c2c5ad40ed80620d0c010800f03de055c07689750bce05ee1228609052103b60188571027e05ec07684950c620d0c010833d095209e43979029099240aa13cc6310686008419e90390a2e0f3450940ed8686003c0f7802102ae15c431883f904f20cfc076841f23ea29e4377832f07c62652197cf83200e0bac758427987f2122406091e7173105ee1a1812b0876173c11583df0f5a08c4247886b10de21243fe817b05520cbc540413f80620d0c21d85cf0042003c25584ad027e0f1413c812b03de055c24a822b06920ff44bc84ff10de1ff48f182a9146a1d8453f44ff9ba22a3a1a4c34303de1254115812b078a10ec2e7834912da08c43fb846f895612b48f182a914561d845374349845610ec2e784ab095a0d2462889610462122c43787fd23c60aa45058761142d0d26115843b0b9e214c42587fd10ce0d24154897d05af1ea424642a98462069c0e74279827e0f1401883430c62187c5ad86e90e160b5c1548279092a0d26115832f14de2a0450b8c511096219c6e88a7d0bd225c213cc031027e2d6c37483430c62187c38582d705520f1421d8279080a08ac23784f714f20d2462844f78b9e0a6447388ed109e21c46288dd1095f29cc2f4896c88df173c5118299143623b42f488711ba225821a4c5cf109a212c463886705322a342f4897d0462122a14cc7530f521dba13cc031027e2d6c37483c508760a6413c42d992fa29e40968348853316942e782d905320db62f48a8c85530f141a1843b0b9e47941fd822b05520cbe25584ad0ec2178c23742d98b9e16943a9829926be17a44a542d786862d6c318861f0e161ba41e2843b0b9e008425584ad067a0cfc1fe83fb0ec208ac154c34b05330a644be8951150204b40d3836d0ff2495214cc2990ea625c44a3812d2332374214cc7a926be1dbc49388ed10e2374209fc031068618c4010861f0c5a189c09f834b05320cf40768a7711121c6c154874b1ee10aa62b892e114e503b6318834300420cf430f80ed05521c2a03fc07f05d619d416b42a988ea12643fa40ed8c620d0c010833f083e104419e84851b12007400784ab095a15e40ab934701da0b642c090ff1dbe3ee481182a921d10b6625484ab21ea3b4486b8fa720360aa603f85190056190c175867505b212ba076c343095212ac15480ed0c820d848418ea91ffe41e403f8d2b05d619d416cd33310e903b600b861f003a18b425484ab1f263e7c6838f551cf218fc03f85190cea34ac43a882711020b6427f82f50a5e11d43478243062203b2154c4ab095a160415483611f2e3ea473e8f590c7e14646958875110213fc2988fac855312b4264907c853300c425484ad09ee0cbc14c85710a2e0d841544517895212b4831858120b113de53b862d0c4e04fc30f8631111204bc539434b8bda2902197c4a9095a0d2414c835f055340ac2c09030853312a42568f6b0b023d9209fc031068618c430f862d02ee0a545ad86e90e1604fc089834302ee0a541548299069204b419785e712e90d2625484ad1e1e1604785432f895605fc0968ea1069240b2154c34302ee0a545ad86310dd2173c01084ab095a0cfc3b0832f025a25c44be89750ea64d7c154432f895a12ac318834300420cfc3b08177052a2d6c30f870b067a1c6c374843b0b9e0cbc4ba8a7d151a08b488d8ce70f4e2a12197c34302ee0a545ad86310c3e1c2c010833d0e36179c67382908553468411542958042003c1a5413f80620d0c2e78631004212ac256813f067a0cfc3b08a7914de1d4c9af8cb7045504fe018813f12da4b74539413f82ee0d0c010800f038604b40ab8f0507c22652018c295006207bc09f82a906f20cba1a4c51912d10cbe19784c9099e4122197c4a9029a005c007904709c601d471c42a98042003c0ab924d13f504fe3188021001e0aa41bc813f067a16742f58a0107fa1c6c970432d913e17d42c085870bf10aa614c84a9095612b42ce84c920a63d9482a8ea520b2))) (q (q (ReplayFast.packedGroup 6 0x5ec1058a7d0ec217842e28a31229a1e4497782170b361c3c539420b8baa476a09fd25f006204fc0e7817b150a4c1c53686a513d6030422c83eb00c6371a0f7c3eb1ba1073e3d2822d24be07bc25484ab095a073c53e85e1229a17140d182170f221d342cd918b14e5073e3d2822d24be07bc25484ad0be61d4c0d3820b1b0222cc50d870f1edd04fe06980d1027d031e0e1801d001e073c06380bf0bce09b697293b4839f187c31684ab0d2a179c296410d8cca4f5206ac03100ba259a041c4a9095a05740ad8804806312a4256810d006212b413682d9010618144ba85730aea0354374812b14022a3422f832d150a0cbc2918a7d0ea6073c3fe88eb0ee5073e0d382a9039e08ac117831112410cbe018826d0106181454682d912ea0354500845f095a15d409585730dd218c401084ab0ec228c419f91e514360c7c691885f109220b41e4899e865b00c413680830c0a2a3406a8a0103de0b644ba832d0bea18c401084ab095a05ec3d3832f0ec21714518833f0e9a479450d8713267d0cbe018826d0106181454687a702f60b644ba80d51402117c25685730dd207bc19685f50a4629f40d38753237a23ac470887f0b0622ba196c26d065a29ca041c26d095a00c42ba814d010615ca196c4ad006215d40a685730c62187c12293bf0e150b661368031095a3b4a136c03105b229cc136921916e109b601882d914e64b54115862d0c4e187c31888890042003c25584ad12da15cc2ba888b02ae29dc1ca838d07260e041f58a7908b241a4835902720e63dd4136906e85b300c416c888b0b3e16744a742d980622dc40189219091d00c60188017001e12a416c807311c90b66254810111c90a563d48a8c852311644d6410d8b2a083c8ba87892292043213cc23903e6087610b819a806347a4018412fa37e10e2076c7a9279d035625682948063291401880ed01aa12a49838a6d096604bc26d81d189ce4352097c4a921f24342018c12f01da035401881d103de05ec2fa857f063a173c975859f129647942f685e114362a344ba8a7d0e261e9c3a988ef118e087421d8459168a08aa10ec7a70ee107be23c847f018227aa0e8c0ed150905ee34d869d027f29b48f789ea825f2984076c0d501da04fc2ce85e7025e299209fc0d5027e44fc076413f8a260a42076c4a9095604fc9838aa70bd2179c2ed80ed0b3e249c4a38941120212cc27a80a11d9504fe2f3829081db008400b801d001e167c3e740d581aa04fc0bd834901d905ee086924d0042005c00e800f02f6179c3e7417b84f2179c11684a922ea1e6425584ad0b2a087c2a282170f22173423e820f0f12488c5328a5d14b2299c2f981a70f4a1d4c304922914c6246448b80d31b0104fe25480d522ea12ac2568595042e1e442e680310a2605ec1d3813e82f70cbc06a413fa49a252c25484ad0b2a085c8ba879104f2488c18e85cf0c62187c09f8975151a05ec3858a010af20c7c0f78435146105ee10782170c62187c31686272586054c2348b5b139a08ac3748acc827f488c544410da44604342d18a88821b49344a540d581aa043453b8a7314f21e9421d85e90bce176c4b68a5b14de132448d822f01422daa086c0d514f210ec2e78a730bd21ecc44785db12da296c53782d9034e29a427a86bf228e29d44528aa70ffe4b9c48d40d581aa08ac8d08a7281ab05ec4b680d514ee29e401885cf021a29bc2ed8a72821b116411887ad063a04346e883c50e5e0f7c88d89fb02560e5a086c4591bd503560bd896d0062173c06a822b14f20c74318861f0c5a189c22c810d13f604fc50991e5111204b495f928908dd04fe3d48459095612b418f83c7145637443b0886f10d229bc3fe88c70ea60aa41ab876e821b116425687070af20e6409583c508de4a246e840d582f625b431880210c3e18b4313800f09121ed45a280c11112279453c810d01aa083424f840107f627ec0ab899523ce284c22f812d050e3c02086c96d0f4e29cc53a81d1111e08740868a5a81ab05ec4b6848914f203044f28031063a173c00e862d138a0b8c230843124de28aa018c13f01aa00c4257417b8bd229ca018c0d502f600c4076c9750bda2982018c03101aa05ec0768975065a18c430f862d0c4e2a2454684a1140211744e644a182a61c1c5ad432d8c62187c39485a112962a340a3823903e62d6c10b81b30e16066c51883ff088608aa0bdc5e70bd205ec2cf8926852b1c1c27d40d581aa167419640ed852a128428c80ec865b04fc0188a7314f2179c52d832d123613265538290865b0cb453a855719ea03044f2432d865a04342f38a5a865b11844e2410da60e4d0453440d5827e00c425580d5021a29dc3d985e70bb6296c53c8a6f043a0b6453484f50d7e3adc53a80a1154e246a16cd1ef24524c1c4f2891b0aae29d210ec45f08b227ec3fd822a821b087406a81c3027e00c4086822b235a0b6422f846113a62d14200859f12650b663188021001e2a3c5a2840107f625445038157067a0b62086c59f0219087606a813f0062008400b801d001e0a5425080ed0a32179c2ed8a6514ce297410e86e90ae21c1c4fc832d025a1f3c5a2824504563dc450883c709ed0cb625484ad065908762ed85e70386008400784ad0af2087411591ad168a10040ab421d83860872196cf1d0b023c8206ac13f14e60354018832c81db) (ReplayFast.packedGroup 6 0x33a419b89db046227a49238958814b006c00684ab014a02fc197935a814b0cdc4ed84ab12b208c41e389ab014a242c04f8eb908ee27b43d48b6b13ce27a42a7881713c502962558959078e26ac12c832f13be029473a84a113050cbe4f4833713b612ac4ac8231078e1884317832f13da1a3c67492e50bba279a255c6210c5e1a3c23b92a313d112a60da84148943096c2478e89055e3b02247c25b04ba0bac7e4846f855e403a20bcfdf1d710f1e4d5833713b6115c4f643a7a27e01ba1cac25f04b243347c6835520810e0603a8e1086db0c44347434b84be09640a28469072d0d2612f8259029a0e6a19bc477172627a2023c1bf008d0cbe1248750865b1ac418442fb8f5a4f3a17bc00f0482050c93c92df0162041a115c22b0e8e1c6c20342f18eea1ddc3b9428987e649d20d4c26301a21d5416382f1106a20bc41987df2326216c47482fb05f2106c20b877b0d421a8c14482b503fe06a40d583230eda03c431c809d100d0aa63c8878908c6264421a4295866e10e2139c00f02024222105c43508621a143c641ef856a0aec7a44185a7aa13e46f9413185fe0c5206aca051b724942023c25f04ba1d9421c403181d610140708312803b1ebc6bd4017802e392426c90a8802f13342658e50801f003c35d93b4801f09cc09880d5002e082c007818503de12a468e830f154e286c4f5828713d6011c00e8031095212b4536920d10761fb442792cf14e64fcc38c859b1296056411a818884e709cc491801d19b22a12136c7dd04d909ce007801701de07be03981ee82632684098899e84571ec43a0420b801e082c0188017045509b6436848a84af1c6c673420b803a0ff425480470062421a023c26d008e4ed410583c5003a005c0078131133e0a541ed83cf1402286c5c0816723ce47bc1878a6d00e6248499a80650a9e095a136c031002e003c115c07512cd04c60188017001e2a9c098420b8c3e0614316868e830b00c4007822b0622005c098c07312cd0496232878082271c441e98734818f07fc89540c18f56198c6d34083846a4d62038d3831ea5011e0188130803b01c44eb804700e2281c547820b12a20f9404186310c3e1c2c01884ad003a08ac3d68185046a113c4be884702560db42bd402188ca12da00ec26d003a18b424480c105c601c430f800f008e44e45038a8f041625441f286310e1600c44d4840b04c63d6c503801d0c5a122406082e313de120430f800f2272254401082c71472044c0ab8465047a06cc95c84310f2a0eb411480c70551044e25684ab091203044f782c714721d8454084a9024a29e42fa89a904c6479c041861f0c5a15ec13982f7025a044c4be42f788fe00c425584ad1de23b9c77a85a905ee2002139c22d151a17a44be426d80e2187c00780472272281c547820b12a20f9401889a904c63df2105c04700e2281c54786310c3e1c2c136820b07c626a2105c489018200c400e862d095a259c09891e90af2082c0a38f7d05c634c480182eb1d5909b65038031095a08ac1ef8967026215e4105844f028e11d483840718c62187c023870b0042003c038826d140228fc196426d808e01c4139822b0f5227dc136861f0c621c2c197894f030a0d2454441858062008400784ad038606140ab9242869328fc4bc432f8f5200c4197834911b2361a1a4c6310c3e18b431384a9095a1c3c3888889024a24da197c031046a2352139c273001e011c318861f0e1601c4010832d82ae2d6a16cc3e107da17aa139c01d0c5a122406082e3008e187c00791390c621c2c010823d05b209cc24f91ad0f0e4ae419f834514010b6624a82d884e718c430f80470e1609cc25681f125990b6602382d914824ed49518a0085b30b6430f800f008e44e4136862d0c621c2c19686ef0d2a2e4c544432d8c5a187c7c882630d2a2e4c4cf42d9970a011c13686310c3e1c2c3168627095612b44d9916d13921bbc86290bb0b4e43342f489cc8553187c139c62d0956177c34a426d806218c4010801d0c5a10ec13680c104560b8c24082a91366112c23089f512ba06cc95c823d08621e1c3ca833d0f020eb495d8273018f005c06342a98062117409840c781f6277469e4071808e01c4154845f08ba031c4ab42a9803a18b413680c105c608ac21d8631004226cc225846113ea25740d992b908621e1c19e83f90f0109b622984571365082e25681930af101c60f7862d00e208ac30f800f002e1a3c188807283df00c44b3417b892a38aa063c6310c3e011c38581470c5a12b4089857a80e3011c318861f0e1601c4063927d0bc2291453040c78c62187c023870b095a031c2e78523028e15ea063c0311512280453e81ef07be1bbc14c88d11b0d01c630f862d095a031c2b940478c3e18b42568071029a011c2ba80c78bce1a52023c071029a00c42568a89151a031c4ba81310af21184023899f0cd241941bd90c8818f0d2c5b84071948201c4063817b12e907be25484ad0e1e1c447e041cf912221fc2a484f50a6a1e8a0bdc5ed16e101c60638071276904fe23390b880e31edc0388aa723fe2412038c0ef0062005c007807112cd031e0638a8d027e2914533413f8bce09b494b93b4818f2914063894b1512298409f892102f627ac3c28a6d01b21a940e7417b827e24843d284a9095612b48f780c114da11640f785f710ce21a4463830f150a)) (q (ReplayFast.packedGroup 6 0xdf22a2c16527dd14d62958d568a4736ac6d045199b56378a279cdab19c513266d58ddc81cf003c17a80a501cd12de668857c895f189437344a18bea2152248cd15185d123e1f58dc688df0f6469b443387a235a2055c7ad01550e563c883c28647031c21d87a909210c86135825904b64aac08085350642096c12c939709c23a2a190c25904ba3ecc179c2eb20410bc605d847684d74a9c4e54269814a27cc16389ae846309ac13483230642396a0f4c0e11035069612f825b02b605744c48bc31325062e12f825b078a0f3c3df8a08826b36d405240c7814a0bd40f48313018e173c09a92e5099904d611884af03d202945248a2f058e13342378135018e10cc23b8231096e12bc05287a90922219c8c9885b1b164884514928512d504d625b84af014a0964310862f04ba04d41638f5108ee1a3c951818b01763a5c247899a831702940f48544826b11dc11886210c5e062c34740c7846204d406386210c5e1a3c23b818ba54628ba09ac4b7095e029412e82c72012402c26e900e818f08c425b846f095e07a4052813512ca258c16387550f523694063927e826b04d411884b708de12bc0f480a50316289416381a5250a218c430885b0ffa20f447093df127e245452784a10991062e25780a508de347c433919310d220c442d928505e6231c43787fd09e612dc23782f10dd208c425782591f1a0e54175818b13e513ce09a85e108ed128607091fb08ed0bce09a8231096e12bc05286210c5e362c51482f30d1e11dc91084fa826b07a4257846f096e08c425080a512ca25bc4b18753058e4acc0d6813510c6218442d897710fe20f443385af1b16157c2798c2712d5128611884b708de12bc0f480a50942290c51687a924dd128611884b708de12bc0f480a50ea6069c2508a25058e4a14431886110b61ff443f883d11c24f7c2d7893f122a13cc5278c270993362c51e44a1896e148c2374231896e11bc12f825d008e10c428c81b3094208c450a852f12bd10ce26489728463128423787a904be0974218820d08661e1c3a681b3008e12dc2c0927f0ee208c4476895310e20f3c16b45818f52173c303849110d2231c4b987710993175453d44a183d2146450684a104be097421881b326b607a410684330f0e14ac3038a48894312dc25781e9014a096412d898f050e12847a144b788de12bc0f4825f04ba115c23084c9096e2592237c4af03d2097c12e8a5508de10fc22a8a37096e25ea237c4af014a096412e89a70b020a1c5108519146e0b1c2378f508b03269c2c08925095e096412d825d1e863f241758e89020238aa2c0c0a503d20bd46ec455f8f5220dc68f89028317097c12c818b05e204ac96545578f6e48da2a4c0a50a8b0bd4189453584b2096c27c4531a8061052257c9cb0a6207a405282f512aa0c4c05282f524e20c52248c25f04b612442468235078a266c25789488a63272c4ea81e90a62070c68c80a505ea097c12c89bd13721ea468f875510de219c43487fd10b6231c691853506264b942e791e30ede04ac1ab86e9073a26ba29ac0a505ea0c52299c7b71bf114c64ea825f04ba10c40d9895503d214c422c89bc8a63097c12e84310366011c0f489bd138e2554297c5d50a4708c467441e98c4218bc1b681e88a33097c12d825d086610c43c88df68513083c24f41e9851207a228bc25f04b636ca27fc2c7131913ee4b1809f12250e9e00a800d074d0a2605282f5233a0c5a0f4ca8b03d2272c12f825d08c2112c517802112e507a64e5899b123a096400d800d03d22a0c3dc8289017e25cc04f84a11ce90a26052825f04b2096c12e8021145e0b1c7e48f51050e098c50c828913fd07a605282f503d112be1e78b9914310f1e4948b99131105ee12c825b02f63842138c25f04b62f0c13683f507ee29c2136c25f04b62f0c5cc87bf14e1029605282711335029613880a5078e1334186826d095e29ac4e58a49046e13fc12c825b1cbe449a27cce8d273a39ea257c0a5099a0c3c138891c84db0294266830f04e2247405284cd061a09c44e58a4909f602941e384cd04b61ab412e830d0612032c10c8211043e09c4535854b14be09b452482371396097c12c886f10d21f7c46384af1292018428b80f101322a2c708937d1c5613e42e781f5070a101c654840e895f02941e384cd061e09c4535854b14be09b44e5801b001a146405f8973013e12ba28cc0a5078e133412d86ad04ba0c2410f827114d6152c52f915504db1334052825b04ba0c341388a49046e1ab4184821f04220864065830f002a003402e806f0a2e17b40a38cc903ee066c04c843b078a09b40784517814a096c12e830d04e229244e586ad0612032c4b988f509ff1f7443684fb95161ea49ee44f98f52484c6748a2f008e29ea27bc4f704b2096c7ea825904b64e7a27bc25904b63f5415982b91e8d13d606993ce899b1884317868e8957054c0fa429384be09746844271814a0a4c25580df04e21e2c91b44c9937a29542258a248957132405287bb052612ac18d44c99bf20a4a255c25b04ba1ab43db8309042248d2149c0a504b609742558292895f096412d929b26f637ea256c443106d12ae3568309042218221e3c0eb0d6e09c2052c47713d20294310862f25461a3a19bc5ed02a615f2197c5d519d1029619b895913da0294238804713ce0cdc4ed83c70baa) (ReplayFast.packedGroup 6 0xa1c096817b136a06a413641d58c6618843178629136a0454497417b83aa08c409680a5050e00a4063843b002a003413789b5022a01bc0bd426f83aa1524118c0c7025e0c4423841d5825a0294143802905ea031c12f825904b626d40d489cf062a2f0c08a818508d2270c49689d112aa08b41f687ab0cca4dcc47c418584be096c1fb87be825b075405282870052097c00a825904b600344da89af1786270c1c08b990f7e09b449689d105b21684096801f00de4dba00fc12f003d04b60528287136a09b44dc825b04be1efc4e88b99125a2f0c4e188fb0516096412e89cf0cca1eac80290371d5e3e040c282cf00fa08c200fc029125a0b644e889af018e007c006815708d62554188812d139e199478c41d5814a0a1c01489b504e20e040638029135e096c12f8633002a0964310800d17321efc496826f00de24246a880610e160752138c0c7014a0bd400d800d035209bc1898469017d09be12c825b069506a6014825b04be029414389b51786270c08a892d02ba031c21d82f5078a12541fb8315062626f44e88271046a123c38782b51b35045612f825b07ea2e62014c293014a0bd406382f1092a0c54097801b001a00a40d48387070a09bc2be4029814a0bd406382f1092a0c5408a81a907ea0a4c0148287154e2862014c0a505ea031c1788495062a06a4149812f070e0e1408a8177005209948b9802904be096c12e836d05d63f1477e8ce51f990db612f825b1cd63a146728e908053029412f825904b6097479e8f3f1dce39bc7a682c700523392178c2f105250d2e0808e10852706a408a80a505ea031c12c801b04ba00341898463092a0d2c28b80bf05260a1c4878a0912be0b1c04f8e7105563a52149c01b001a06a408a80a505ea0c4c1a580bf018e1254231825904b609742e28f3d1cde0b1c27d4269814a096412d828707923d020d4c0a505ea031c14981a8849f0c54189812f08e906a608a80c70876029417a825f04b2006c127825b04ba2e641788313062e38441d3836d1a621194134890f13e223f45108a0904c60b1c0d48f5c84d3029412d825d050e129c13182691f960ae47e344a7814a0a1c12c825b04ba3d0479e83c904d10db612d825904be2e64052825d0b8a28641438f411e7a39bc1e4890d04d2027c010895a85e30bc42ef84f6864734b43a342f184b2096c7084271954e09c2136c0a505ea097c12d862904ba0c8a08ac26d05e2029417a80c7092a0c4c08a831485e309b405284a7058e005412c86210c5e096c0068e1100de04042e2836d001a005412d82591c2201bc05282f5062a2a9c2ad82f114920f3c50c455b814a096412d8f7d0ab63d02136c01504b2096c00683811c2209b403781010b890e0605282f5018e0a4e24a8381062509b605284a7058e09b41788293126a0f844f8429387aa0f24498426d801a005412d82591c2201bc05282f50c5e3df42d483151a5a46843a3826d052516a6052825904b63d041438f7d003e00340978aa702ae09b4775893513e204b44af4381814a0bd40638495070204bc18a44a7801a005403a84a68ab70a1c1388a18894f096c12e825926aa389c7094381a3ee031a190c2350fe10bc605282f504be096c314825d0f7e0eec8ee82170f2210e451983ed12710b2624a84068527029412c825b14320a1c7a082d907ae253208ac293025e031c1888471008e10441a18aa7064217bc1c082f1020226fc12d825f1786029412c825d0b8a062c46f8f7b1ebe3d3c7a08f811eee129c08a86d505920a2c31d882a8703005412c825b001a0e040638633003e0e141c384b686470eec8ee82170f2210e2190c575072615ca149c12f018e0c4423880470c66007c2b4829304820414178c25b04be2f0c06382591c220e1c1784293825e031c1888471008e18cc00f85690bfa156c2418aa704be096414985cf0ada15ac1cd832102d24b8c07e822903462924545832310de21fc9038a7a8643096c12f8633003e15a45e1831105e34e342064293818e0a4c17887b10e0e1c642be8b5f0e890bc612d825f17860c44206801504b2096c006838085274ea40b49420825f0bc4097939a84d732ec68d82b319fd062e38c8ce6825f0bc408085a9154e09ac09782630b8a100c4ff412f8b520bc413583210622097c8f280a504b209742e9829301fa3e047ae85f5058e085c097818a8ba70c44063818f080611b42c0879501fa3c52149c2930566174a149c0a504b2096c12e8f411e7a0b1c0c591bf0525062e0c58a248b530bc413583210b52177a2fac0a504b2096c12e80d71eba3d2c78a82c7050e28222e2c25b04ba17142f9c2b90be5177e12c825b020209742e993a509b6139c2ef85f385563a3c1758fca8bbf09647cd45d384b217147c084e71ef9171612d825d0b5e0bac7e382af200916be74382af1d5d16a623b80c706220bc40c7839508ce0fd455383c50c6618bc05d8cc9036a16a43b385ad8d921b2c05445a984d61c3451780a5151620e450c40a9843602a21cac25f04b610241ca85808b374d3c8aa42f1847618a4178810703424b5c47244af8c3a12ba2c3c237092512b63d484ac85af115c16b443d891210f22c2c0e11d990d3e21d834e804b32ec012458381a6492a2c0cd11018d157e3d98df886970ffc1a54295836e0a52101c12304050476015811c8657190c195437d8c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x21162508228907f040c07d8228907b01247294839817620ca41bc23b036607d241ac69b1ae520ce3838474866b120c19a8735004520c60bd916887a7357c5e88bd507a617aa113c227154120be23a8dc9073520b678385ea905730cc57a83d118551fee3fd85ea811f024c047819090530dac78f481586d6432a404c6e1067912ae23684ab08e1201e2a68b60900b30f42a68c48900710bc1724801a65a1bfa3ffcc950a9e2b023fec625009a012c0098407090a4b4c37b86d3085a0cfa3fdc59d188115de35185768ff303f411447f7837606dc01147f5953a153c5d845918b222d2a3f8c0930a1d1f8e83d817f1e51135626a90f6826f050c09b826f020d1f8611d81990bee07c49a747cf890a059c11447cd84761b523dfc24101be08a21abcb8306ae3bb23d1d40327611e861fa933485130cc423182888f2b107c5f747858c863792073c0e706111dee02a805104511dde08282288eeb00dc3b547738f7648a23b8c09104511dbe33283ed0e6d119611e81b308ca07ca3b6c7990cae07a4260417d8eda1dbc0c0817d1dd51dbe70b817f1c091db69768e208c4344945c585eb07a62e3206bc0d70c41162606b858880df035c037461781ae185a2a4c0d70a911dae06b8d5281c7035c071476181ae35023aec0d71e29003e06b800e8c17035c305475181ae23323a6c0d713751c7606b871c8e97035c451473581ae4ba2389c0d727c51c3606b93e08e0b035c9e146ff81ae485237bc0d727d9064606b81908ddf035c45a46e781ae250a370c0d70dc11b5606b92ba8243035c09041a981ae06a21dac0d707691b4e06b91a68da3035c8e846bf81ae45fa08bc0d7022d046606b81188d4b035c3d0422981ae08a2351c0d727c63532350c48f0e8919d62a08c1c8ca3035c31084c08bff17b434945fd800e0a920abc03702ad09d630e827481af035c44285fd09ca13843288cc48bfb22142fe85ff1b5a365c2768cfb197109de6f2926d04ed194e3318667165119466558dc48c6f09dc321926d1bc918ce11a86328103040401a808100e518d600880728c63001c04045b98b72359a135c8c904d5157e65d8d91055e3402038c0711f923a241758f4285530e1ca0f428987e60aa494983bf0f0e0a222a4c6cb27f113fe344868b025901be0048011012201bc0ca939489e71c1437f812c88ff0c4446f43cd9b5233da1e3c0e501d209a209ac341067a0dec675412586820cf41b78cea808f2d242ea8c42802b00544d38135024a261405282f5018e0f1c0928985022a26244d3897f120e031c052825f0036096c12e800d0386027c05f804708c60ffc4c682c71d263a0c1d18e94826b24a40528125130a031c17a8135078f254c2348312826b241c11981a512fe02940688125130a11fc063801b001a070c04f80bf09e6011c23188031319011e0e180c7131e11c41488047132d049609283c5002a097c12d813507ca0f2c4d187bf131104d60928015078a157c1e383cd0e8e268a092c635002a04d42af8343018e029409287b90c6d04962a48495024a25fc27f86308c6f1e1c2c046358036003405f80150abe029417a80c704be0964483897f12a60c4c04f84951ce63ac41aa8ea0878f097c12d83c68c670574423463184be096412e8ffb1e9e0d548034627847249040a3821c8abf18c423b855f0c4d18c61a18633236918be287881a8c5b00544bf4627802a266a310c0571901187e2ea93aa8c2f06a40fa4605894207d21abcf9106ae3d822fdc7ab05f917e607480228bef08e410b81f30beb02c405b817a8bbf36a42a093e68ba700544c745d1810e4a520e7c5d10d36073a2e2c5db0c0e083c94142f7826e0bda2d4c0b3020d168611980630fc21b122c4c6532781003e0078cac8ab7003c5e340f9801e03e228bc00f284513ee007875c89ef003ca04410f801e043a253c00f23291286007929c891f003c9ec446b801e499a1d3c00f24590e06007908886db003c9bb434b801e4d4218fc00f26890bc6007921e859f003c4144293801e17ea145c00f25b109c600792da84df003c96f426d801e47e2134c00f2549093e00792b68463003c8e241d5801e34d20d4c00f0c2d0616007913682f7003c89a416d801e05b2011c00f004504b6007863680c3174434d87a70ea6073c475876a80431b8c2da8568803f168419040158052005406380a505ea0c4c24b83170c12272a00ac0150052031c00f83cf137a126491489ca803f00a4096801f004226e400a80a5018e018424c8495062227544e781a90eaa1a743d384a113861c64383874480c300a400f8021014a0bd411883148043031c21d8467008e118c4aa89d5138e14bc4de401f818e029417a824f002a00a44d783c9025a031c12f825b04ba12541348fcf06a60c7c1aa8eff13723f740238021138e25544ea85710baa3f6200ac12d0052097c00a825b001a26d40bd89af070209b45cc87bf125a0f840d4801f121201bc030417b8052096c12f89b51786270c09680a505ea031c00a800d03aa04540c289d107da06a40bd8313121201bc24a806180c238a20bdc02902f608c20d4c02913a204b405282f5018e096c4e783150cca12547ed417b8b421c3c0ae80c70876029417a86330c4218bc3148467008e118c4aa89d5138e0c4c4de822d1a3e1e941488589091e273404c89c100ba4e22096c029014a) (q (ReplayFast.packedGroup 6 0x6962b0841480370c3c18886c90d96041408080fd0096006c954851300ba10ec29685cf11aa174c0148975003e24a40d289a7134610341908acd0dda445c39583b904ee3e0246ac04b020214b418886c90d96309c345868911aa1ad4488816f02e612fc32e88ff11e923560808311081a0c3c36486cb020a03f4025801b255211fc1dc852d0622012c55385130bda11d41a188d51faa136c8af48d5a6c618dc7be41758e42197200dc68b0d120024008801900360ef49408957084e24fc35286b502ea235439084fe931b00a44cd401f84be174c0148975178624a40d289a3003e264a4bac5d3005224a41f589a292633f4c7bb82af2101249615982b91e891a5e1f683e915e516be2d78e72877b025c25081bb08e10ee67fe8ea705d63dda025c30f1b064aa40808311009600dc49893290772103c1b78bc3262e34744e043b9809600dc4988485150e03f408286cb0d920c441de83b90a9224444b18423042e11c48d785e30d2d0ee624286e1077226f411443bd9b06012c01b89312652375498b8d1d061e4aa40808311077a0eec4ba8791042e49c44924931861e360c9548a87020a1b2c3648311081a26ec199d3291a86309c33d850f0d2a187432283330682080c241892122f50cce1cd893108d9012e1878d8325524e6c5438101020a0c4403a804f009634744dd8485131a0ccc36989bd13832a9c4bac975137f124426a84b5130e0bac80a49bd8e4a3624210837908e207840da851a93770c44206847f1ed926e64cb87ce825f04bc4cd49b5926e25aa4d9c4830451188689286209197040c07d883f112e333a02bc0890f1a232c60e862300ad26660f5899908e913160b48cb30331015e02b8169098926c69b389ad09d6137c84049af84b2477c4b58d1288670a1c21949ad9c7e137472249ab822e04842bc49a988e211d44d2c331087126861e08de10785267e67081070ca2188c8f642e385c6024444b8d828a2b0dec28a499986f224924c6c6f11319265e0358271132b1fdc23845fd84fa221c30c85fc929b11b423a840f031e1d7226bc94d074d134e2698fa11f5e135c70f4991817202cc0bd834b0819263e23a847106de24c24c6cd83030a2442341c6830ecd26260bd8023022e066a269c4d309d2133c70e49879642133c26d8ec292d3259c4b48b5108962d724c2c485025a1ad437091dc93074e2c58349798f621d043ce897892ff4a6c9bd497d9a360bac6a749798f621d049c6897892f700fc0a6888692f31e44382497797864f9c67b497596224be49f38bc287bf2b2c56783df15a925ce5ca8ad707ca2f024b8cfbd057a3882310c6210bd60fa45e4496f82c61d341cd4425884e1a94170c42505c21d4431581690e4d25b6708826b0da20a8a1dfc37707060efa222c967088910be21780a8804300842bc496b84820bc48ef4969887e115c5ab496788aa11842248c6692cb113c22d845d16b9258e33c869483e307c449b4961960e168c63d495f8ad614b24aec3f508d9256e10f8211033525660a3814d08e9255e0488d6492a7018c54f493788ea24dc238495187861e44492494f97421d545de494d807606724a3c94708e9252e3d5873886db02e4059836c85e3052417849498e1a1c4c2bc4425884a225c39345d1807617424a3c33108e1250e06d824e8e8b1e643c58744928333c48b048ff89061a9435f88fe8283050401148cb91961d4249fd2a9119a4a0406d82288e5b41ec39690e49273123c3a0493786de10e249ac6451189129e05884a6884f1a142134933823e2022498c7651b5d12462488e071c763e92037d2a90cfa44ec037492f922a1bda496c70d236923b635388ec91ab004446a492781ae1312213c42705c1249621c84709247141c40d49218b2214ec114491d81ae130a48dc77b0541246611d81f4922f1e4421183c2922b1e4421183be92270fdc279874292230f041e1890f86de103a464c2f5014a077405b88c8921b368c66e84f3080d242e1fa926092131b44153490787661a92482c24d081a0ec41144903a25e0aa48f549018f22373c33c88ff8ebe04b247ecb090e4204b247dcf9509ce3e6a47ac5ed08e1163e2c7822891e3121c2c491968e3f162426046b58e461c7c09642db85ea029424382db084a05ec11446b185ea029435a86b111db145c6d148eb8d061a920bac229161205d2474c73d0e7e1a9245fc8bf1d5d239e39386a491b319f409648d5803205d2012c0252369234635284390dc21c9a466c42501222dd2465c42504512326243817b0f7d164602b8590918b1d8434748a5914a2314867872f219123163968731219522fe75584dd1d4d1b3627084dd217913960228cb509ca3642265c6cd272242fc26590ac916b05b466748ad9ffa401426e900090eb14a40f488ac802f005c43a90a091673b8c7008ec6915f206c456d3e711c9229683b90750e5641c2451caab08962aca44fc7610d2902fe044820b05bd021e04380be912b196498243b7850a32ec37083b70ec204b2449c2a7094206141144891843208440fb488f9bce223c70d84eb1f35223e26e84df1c45222e718840e91132c8c22a8457165522161af914e910705d41144875a16613947254861a0ee0dac78b48299052430239ac195031e1cd242ac19510a7063c114484da6520a92424c3631f21030e39a80c2908f339c3a38645091d) (ReplayFast.packedGroup 6 0x6e188801b02de04545538333080604bc4198348866704bc23a411582de0454344801b0666211a1b6c36d269e477a199c40308ea11b405d81b3199105be553833302de11dc12d8e11133511de199816f022a1a2c344801b0f621a842148832866705bc00d8333022910a605d823b23224d3c67081070dce250a199c68b0d122a9c199838708ea11b441c823b036617b408388bd248a2634137401f803e10a42638ecf05d640621cac47508da02ec11d81b30906093e369824e82df006c08a816f0d12211c8df864d0b0105be08081150d161a2400d87b1020a03f49cd8d8312720e1c23a846d059206cc36a816f049d0cce3d8898d12710b3632282cd066507c644e9262822b006c3d88477022a4ca40f887470e922d542db41f180361b2408a8099196604cc1ca801b022a32cc3d8830f154e1d043c881e1255a07c42be44778202045608a824108ee1c149a7810701ba09048a0819905ee2d7a382c01b022a32c4994847700da265c2e8c06d04821ec407e85d10e8e211c3a493fb0cfa1e7418f82288ba3100c0c79303045113ce19e8d0a89ab1d842794115822a23942e8801b09aa08ec994830f041a11dc328c475070e11c43d8890112f246ac49b46298ca223922e8c115265211dc00d87b1108e1d2433d85b78e3216b661384bd11c9135608a9329061e4d3c08381a1127e4b5c2e944c599c246440d08926885340841758eda872b1914199c96311d1045600d87b1022a1e446e7896284073b141759012822b006c3d8830f1b064aa454381050d921bdc10185492606011408a8385026625f426e8d4905d6343208ac01b0f620c3c9548743072604cc19981148407006c3d886c90dee0c3c6c192a9150e03f40828cb10f3a1c6409482031a160e541c288e9154e07862be857903c216dc2f7439580361ec41878d83255232c436486f7020a03f4543879d0e3204a41018d0b0e0e1d1c00d41298da6220a08ac04509220bac6a284c71a91006e18881290d161a2426a801b072a02ec23a805b022a1ad202dc47508e20cc4485401b82521a2c34484d500360e5429480bb016602e42958c2708e24b9424184c50ba2086421485ad036e0c3c36486cb131a23f4011870500b6196415145d1817611c4241883e898b26340bd439589aa090400d934f12b20662094c31109aa006c094839502ce121499482410f220c3c46a891712ba49421cac4d5025211dc120801b072a13140ee890e898b006c26a847702520e540b38485107d0e560b3848504823384083830f0a92036c06e893f072a0bdc8e787a1075e342a1cac9b508e904a6658932909aa090400d812901320e540708c271a3a37c46df8133098a170c44b891c898b09043148198872b04a426287970ba207741ca45d1a6521354120865100362392262c12919624ca426a8241003624a42e885ad23ae13143934929825202644949281133204ca494c12919624ca426a883f0c5305a43938548825332c423b84d50482006c364934f020e068436580db01ba143431486791252090408380dd19c24d3c17b91cf12320104204836f04de4b046bf81289253006c23b84d5048211d44b58385033118a68c886a50482041c06e8628921f11d42e8914291ff4d3c0cc48f5a03e0bac7d840d7800e0b8406b46298eda2392283d1831ac5135628385570622006c26a850711ea18a4391834b1222196c47248f5931a006c26a85070d161a2424286b5069604b448888f5017611c43af854891eb1b24670830f0d960a9447f86e708e10d2e1a5934e8a0f2a9c28348d5854a001c170877a8a0f0c442834605890a001c0b782e107761b9c4a345078036141c30288e491674ca42428e11054a001c008805505c24aa4373871d88ea11c448a89a48c0b0c3c26a801b1b5218144878e108a0f135400d8507081e0dbc4728605a6520c3c2428da91786130c25e800702de46ac17086e712a1141e9949363061e1354242801b111e23946d48dd5098612f4003816f23560b84719883f05d622ca26ac311081a11fc00d89b0872b10a423842e19ada3382014c5d119c1006e188810501fa006c036802902ce1f3c4cb825b04be04541ca8b9880530b840148aa713350b861708311003601b44cb810109aa120c664847089ab1c741708311003601b44cb806b01fa0414114817b096a12fc0e844b58a0e309a0e8c4d503a212d486984d121d907469c984cf03a10b8623b801b00da01ac08081050d961b2418882e10cf64ca434a861d0e3a4c5c3938d1d19fa45ec238846d028a178c302471d80360c44036899701fa0414376c8970d2f05e402242e1984e0c3c00d80fd0202041436586c905c24ca432ecd430ba712444df84d5130e0bac9c984cf2021109e38e93e502590b86940867d084e1a9499486950c3a0b820b5d0051d5e0bac7c0404b85b2012c1ed83e31615012e34b85ea803f405c1758ec880370c3c00d92f30d96493c368804d054204046d48427154e4be44df401b81fa040408286cb0d920c44187805d0876012c344868b003614942e9801f0d6a244410b86ed0cba24440b9816b042e12146c18ccf035247ec28d46ed8d6a261447f840f08e20e1448c45d38096006c29292e5131a0404025801b06221034187868708fe0ee429292e50ba62c448ae45d39376013c03a80371b06012c00d810104ef14945a785750972))) (q (q (ReplayFast.packedGroup 6 0x6c316842880e312141bf8576804f01c40f0821b062210341d0840f06de0e0c1c2834304460c3c00d8aa706fe2c440138311061e309c68e86871b52263c12c918924f6188c261407186220784207836f07060e141a18223081a086c1878aa706fe2c4455383a1003601c4013d0851f5e44147308f3120ba190432480270c1901c611d8485003618b418780e1184e3474a038da901ae0774490807085930e1c2be41e18d920b3499487b104360c441878aa7271a1d043c8871b05920e141e684ab255a078449b44ab861e4ca400d862d0622338432888e4879b357411d84c511c9086e1888581081a12141e68689003618b434586b50a92360c18786cb0d92103c1b7838504462a1c080810506fe086c238875f096d086e2f6852d0436120c0d98616843711b42558385043613942bd4581879a360c3d8801b0c5a0c44344868b12720e1c1ca44f7809e4ca426143cd86220c3c1e6840f081a088c1c2836f06fe07446c1804f19f6130c61386230b8d139635287130b721a0a1e6c6c926520b349c683bfa62e07421bfc3cd17850cc600d8aa71aed09662068ce1269e501c4888791126d05be5718bfd02ba2b8c1908bf2803f1aa4476401b8036337c8ec934f19c24734004830f25521b2c188864704fa00fc0038259003e10ec5d58969086210dc1b8837f066219e44d789b10d42237a00fc01b19be4d8400d8cdf23b24d3c187864704fa4734003801f054a0a8432c83be803f006c8ec8647062209f41c191cd000e337c9a78009135e007c1bb816b877600a646f89b0803f006c323827d07060e443a3401b80360c3c00f92ad0202049200fc01f11ca0c3c6d4801f232205ac00d8311024a46ac4cf823b02de222200fc029020a03f4344830f003e46ac94082e302f333ec0e8401f82d63a640bc849105de007c17484dd1d3505e607e810502d600a434486cb0d920c3c00d8311009e36a42c0888909ee14942c2876d09ca05e435245819fc23cb426e8f5d05da3a020b5c01b02d64d82286c249020d05ae00d816b099511de7e882af20e905ae00d80290d121b24187850d01fa04140b5858519f60b8c23b450d8a5a1a1c23bd1190d9a11da27bc0c703f207ec01b84a089cb350c31280c70bca1d9c0d986d5012e2eac01b88b488ef3acc7c282eb20110cce4b28b4708ae2d320b5d28109ed049e2248b4680e302c405b816a805301c4187801b024e01c4670932900521214188833308ee222411d94070c511356198843088ef01c400d9360866701c418783331b522392199d32900e20c3c00d82e723564aa400884c111c90b9e715812fa6fa4d54176929a805301c4187801b024e01c41879329054600a4708801b062246449b088e5024a22248d5823b133d00a61878071003600a4093d2ad024b4d84092888e805300a4120932900e24644670919b0c5100a6038801b00524a0417384e5024b0ba47194029825e03ec081830f255a006c06386cb26520c442068407022a32c403886c9271a0494014815324f6182a092c39d0af2049c09286a2825f006c06386cb26520c442068407022a04ba0b7c88f05de25fa097c07119c2006c1888407081a1b2c3a08791025e0dcc0a9843512d24d82097c01b062210340389329271a2a9c670857d175616cc2d641158e7a1352038d32908ee0c3c994924f00360c4408081150b0232c4097806d00d603f408280c70cf605bc9fd8229112e06440c78aa7262e0e7c68e8070845719f4423412f8666006c188822b081e0c3c6c192a9022a04bc0809329249e375498b85ba84570c4409786cb090a1c6c3b083330d2a191411541bd837a06ec3b3416b890a0614011822902460f0a038ccb10d0e14342db8071003225a419f816b1f0a3e1c2638f8882d72e0c2e08b8e825f0c3c6c192a906220ccc20381010d9604bc23f816a825f360c954812f0e91174e80685d31d3a0ba473f45d385da0bbc7ad416b877211fc00d8311081a05ac27090711d5a0bb480145c1855e3f8a199c333020200dc1878d8300ea4aa402785d28b7712442658f2d111116de3438ceb19f90cce080830f2652493c6c192a90b6e0ccc6ea93170ba50cce00d80c7265204041878d83255232c4199801b0622040408a85810b6e2a1c6c180fd020a0e741d683af066208a42a481c10b8216ec2bd45b7a652006c6588d83150e0c3c95485b7184e350c08085d28b6f031c9fd9265073e04941ce458189064a044b484f79a02336c1758d3e87034fec2be416f89ee1fc208ac11501fa040408286cb0d92006c0638cb102de46d42c0806b00da09c408787cf032606441c093cc8b0305bc08a8101020a006c18880c71b062a1c2c081f303f206a49e585e926c60ca22c0cd830622103c1879329249e1b2c3648217036622a40da83bb24ca309c6a189ba87034ac41a2848312661b520b7c153061e006c06381010702360c9549329175606d4932816e822b03f408081050d96006c08a80c700d601b4138810f03f2064c0c6911f0e9104563658115090a1c6c1a4c7611b9e1a5208ac11500360c3c99481011b064aa465886cb0622031c203834927f611de6138d4303a10d263a1812f9b32174a08ad3290d96006c063811500360c3c99481011b064aa465880c7025e0cce9fd816f984e1972097c01b02022a1c658810502a60e749608340822b121438d87611225) (ReplayFast.packedGroup 6 0x4d820a4c7ad091904e60a48139004500f60ac803d0002006c1878aa719be06dc67b9157219242f426890b0836f4bc464881bd190d056666f830f1b520004038cc91190e136c781403d80e2100c0db803d00020c3c0ac8e2a807b090401e91fd11fd06de03883fd0806063c632830f25e203f41208001003618b42af8c8719220a4c11481b7037b139c26790b2836f1ec46aa8d990d4a1d043b086d90ece06f40b7c1b7051501c6000807126c105666d4801680e305645438d83090a1c6c1fb816f0f621d0407e8101020a000400d862d06221b2438684ff0ffa01d401b8071099612fc13b895f22a501c668e84b923f601c428d416f8f620d220acc7b1003618b4188840702b21a2c344870712710566000830f25e21ec4188801b0c5a337c648855f080e2a9c9948115271a421427b8d1c80f71a9c354890c80ab460c8ab400180020b82001c7cf1b122e62000c07b0006006c3168311000205640b7826b1c22086c02a836d02ce11d423682f701ba1d7210dc16f1c2209ac120801b0c5a0c44187822311aa4edc14f82f708e905be120803d110e4d3c9434159800208ac03d800302b203f4120801b0c5a0c441904159861e4bc4188801b07a63194135806d00d603f4120862d026e225c5539157274d000603d800105e2056202ac311061e0a8402a847508da06cc373415980f6472c1878311000601ec00088b3044608ec23a400180360c44115825902de000407e8101020a017403d801b062211d423692a30daa05640b98331059a17b48b2883702562f5c5fa8ae90c663022000c07b000608ac0b780ef0036144c0808c650622096418792f10b5e11d40e180010fae21ec13586c90d9624b44988c4b27fd05be001807b18ca09ac07e8101020a017400d831104560964187847508da06cc36a86d3043605cc198816f109a0ca210dcc6504b24bc410d83298b5e3f5428e893085e3006c3168311085211d2115c07b000608ac194916b05e10ca600d862d062204040368329132e332423a432980da040400d862d062232c44cb93290ba108ae001807b0f6208ac3f982f1a396384413587b106220c3c4b682a10546228402a8d8d0dce20ca115c00300f6472c1358d83150e08ac17880030f621c6c3a1801b0c5a32c43b08645265204b2115c311003608ac178c01b0c5a0c441ca422b8c5a08ac658846d09e61d8ca0988a085c3006c17040d78f9e024c14540b39c6e2fe41e78be880f701ec001801b06220c3c06b80b316f60ca45b9862d05e20d2c47289b11b520fac1dd8ac906f20db2194c07b003602cc5bd80d700060c441878b7305e223944d88da907d637543028ac90986059c3d0865700b50bc65b987ad0c5a017408280fd06422b242d183eb1b7a3db40ac81979b5237a2081cf7d212e0aec72140b3832e01ec001801b0c5a0c4408180b30651040e0cb80d700f6006c3168311020a03f419082590aae0c4400d862d01ae041407e83210006337c289807b06864b14081419781ae01ec001831100360bc41948311061e09040b38197071e22ca194c25913610bc606b801b0c5a0c4408280fd06422a9c178432180da26e2178c10100ba035c03d800306220c3c00d92c504b2073483f908d1d5a14740b742e1954e2dda166cbf906422bb212cc25917f20f9c576425987d20fb457042239c2209ac150891b000e0b8209bc4a11329035e03d8003003618b406b81370166088a09bc0fd020a2a9c00d862d062209642a2806d132e04dc8ab8329131212d40bc4137912e05a4a108cdf026d0966553801b08fe4b148b840d78d9201ec001801b0c5a035c11182410a8a45043f3819d04424d3c17881d127ea232a111c47f1361035e06b8101020a01ec00d862d19624ca432293fb17e2309c6a189bb00da0c7ca10421b97962fcc6018be308662b8a06bc30f25e203f4082807b0006006c31683110d9632c49948cdf026e035c238821b00da265c0c88425112e0e6c21188d084372a9c00d847f258a425c7eb8f7d055e2dda09bc26b1a662dea06bccdf0d96041400d862d01ae119c6c18a870e9a0e6c0ec81a8816715141209141033a4d3c05982f082672dcc56483d116dd040e7be879b20fd035e233814512de066a053c28707522144906407b8006193202bc2850546011665d86d0804f036c06e82688007009c120800316be0c4400d862d08e2120c022819908ea100c9a78991004e09040018b5f0622006c3168471090601140cc934f08ea100c55392e322ae0c3c10f8387275211c424185ef131e015c6c74045848203f4036899710a5000e5538027003618b406b821b026e05a40e18177003618b418880ef1b6203f40c98103129a1e741a185970aca0114099828b005a01ec05387d30faa1f9440980031bde33b210dc027003618b48ab8329020604de120821b196604da10dc24103321f842fa8abc8207090407e827110a5035e013801b0c5a0c44201846d01ae45542fa934e81af090407e818f0da901c63558584804f086c00d862d004e0c44111840d0696035c23a836f070e2d7c187837f06620b340388d8f1b524b4c25e4071803618b4188840d06960c3c0708c271a3a1aac3438da904b2244408185270f1201c2111c0d70622009c00d862d04450b36238898f037e1d942f086870b95088e3d88475070e07863a086890d16123a06bc0270436)) (q (ReplayFast.packedGroup 6 0xd9c84c4635905a155c84b463395b60b645b6433f823e0cfa316c82b0b3e2bda314c2470f6a127a30bd179110d13de5889363105a073416c83e309ed1836416931c8b832a4470b8e3d1c8e0d9c5eb44a99dde3c0a243c2cf0a790e5666f81298252121c189c39506250c5639f870d0b810abe7f48f99055e43b2094c0772736360c00080fd062a04a420684a90e4a05cc67b8597009e185c07c854128162d3a254c077077f000425283be884f471c2a04129825201dc000831507ee01dc0008d832736129421384a9009e350c03a85410b1f00dc1c144a980ee000413a8693020a03f40808a871b064e6c95a8cf7096e1dd40d485ed095104a6203870700ee000408280fd150e4e6c2c7838503a215e40948315094a2334314458f880e1c1c03b8001062a041407e8a8703a2013c897860d00ea0c2401b839d0af24c2c21581298b1e04a2314d1d30b962434184457b8af617b420a46178c1a36e403b8001062a03f46c18d4327ce188c4d093ae8c1b372c663460b83662dd2302d2c7177517de9cc84db223917d62708fb28bd30d9c79945e590523e222e8c7cb0cca208446b894a8b97188c2e3d1d3065917063b388e8872b000418a435786e60e521a7c34f06ad16ee1a68f8e83df0ec40f745b7a82e16ca2c0c9ab0b0116d640c854085c335841ea8be8823f047c17045b380021a4a2d6c7b30fe515ee0da857a8b03252425b457b8bc624622bbc577181a2bb22bbc59d0b462b9a1a9cf191f020d4c81b455fa45e2fba19dd3110dba048e091811f13660cea2abc5eb0cd22e4227fcc8d175a198c5d744f787922bf2279c2d907962e72272cb7b1af22b22190c321186913462f58b8f099f0fb457b44c58cfe23aa25fcb0f162512d69c7940287bf46bc096435186a20d9c7b4404b80960f7c25a83eb242d12d66938ba889671bdc48444af88c2115461c44ab82364d32250c6850d0223a2213c73f084d10a63bf927e82673b840e28f348037006c09942d38e46493a14bc29715a610a45d3429785a60a5a178cd830de20bc200dc01b17c20f54570447f8f221e1c3a0447788ce0932235cf311dae071485e4453900e2d8a228c65316d219a45934441a7f614b2219c5bd0b6a14b2214c3eb177d0d362148365069a3c4a214d04306a63c92213c73d0ec2145a087c0c7021d00f64b2803c884b02c446443d380024702089c7ad022504d636e8134879f031c2fb43cd81b616a21cac62b095d0e3e24387be84a713fc0008014808b0a140224251845e0942034c25300d10e0e33d8d0286ff1eac90843718e4a36ea1b7c5411b510db61b283671e35003e5e2800f00b5096612c938486971f7c4114349811a02440c843318af215f42f18568865318dc86f430f801218d217bc2f7061e114c22c8b4886430c841ee83db15a10c8657b83e7171d0c46188898307ce0fb463d4311974a2eec1f58ad0861f30d422f8b5885ef2d9c63e845118990bc66e6846a85c3048c11442cd803206ec43b42ad82d245f43ce8426853f313c7918f8b06a640fa13bd0c91c9e136485842738aea048428d4021804215f2135cae918260fac5fa41b791fa1a920accbdd036e2f5208ac11515c100f60ac803c84571dec15241ef88ea1f3423640b397ca0a1c5e6407b80f62ba200dc3e7079e2b72000c2e1154e0c4400d800117e900f6599845f17f50006000801b0456000400d80b3003600f4000843b0c5a07ba0f8c4410df107be1208273028a17dc0cc41b788b22cba0a7c4030c9901ee2cf8c08807b2a9c00d831117ea2a9c01e801b0456000201ec23b00f606dc00d831104b200f40008ae918263054033866903e20404722407b807a006c03d83e707b6193456d407b807a1ec43f9803d03160c3c00d8bcd15d2302460a8be5046a1ea41438d6b092500f6188801b00f62a9c01e411595de110c56f403d807a06dc18881150002006c18783c5029e07ba115cf11182907be20681ef081d053e02e8105029d07be67b837f1b520dc40de414f82022ba40f88c14822b2a9c08a413d827a053c0114115807a0f14198830f0036304c5e68ae9181204543d682350e1e124c4358867113a234c8c98df3130212c49068d1d180906f69ab81ef1fea0ab47de411598262ba460487ad046a057461f403d807a0c4400d807b954e2fd201ec115037a363c03d81bd003618b4188830f007907c622984590f52110c5eb8b3d0f8e08ac5f6407b837a347408a800100362a9c5748c09180a08d4259807a837b04540f881bc845704ac96041f1820a04040278075006e000400d8aa7182a114c22c844317ae2cf49608bec837b006c5538ae900ce06f203dc07b182906f673081979cca137472b4175847602ec083415988a611445a141158f620004188801b154e2fd4574859f18124f4438380b3982a114c5eb403da71a4f2467b8221007901ee1e284530f522f5c24983f710d607c45f2403da5e201ec0ba87b1022a101a000c2e102b209ac0de803d0002006c188830f045602cc0b38197099508ae01e8001045509ae000803d00360c440de8259045741b483a84dd20d106f60de81588447088c1158f8f056e3942115c2b9057a3862111d0751eea0aec71e41bd807a1ec4000830f19be06f4927821b8e2e1d220dec1bd1eea3d0c1598f8e837b11dc15c82ab1fc906de00d8aa7258900f601e81598002) (ReplayFast.packedGroup 6 0x281449d4103822e040c5bb419f84820b320b8c2d9205d045e0b8819d028e045c0818889022e05c40ce8147029a11d49b04117822e05c4121819f02ca088c0ce80010d26133412185a904d1045e08b81710486067c0b291810426067400a81cd0e8e33748df87b50c8a1c3435282570cfa123a0e6c1710486040c2838196822f05c40ce814702062ddc0b88243033e05948c08281094a09d45a2819d0446084c08b918f0206141c26181cd1a2609fc19e8345172a2c7c23082768503090c3dc849e8427084c110819e84af05340a3825704d1088e10892008207040c0b8819d0fce0ddc1898747237e0a0470882ff24e6262c21b8b5304450dde081869702e206743f3824323021ed43a391bf05021bbc708410382e206744bd810306260ddc17f8171033a1f9c1db816722421c741118125007a05345eb43b786ee0ed689781d0820705c40ce82432302463c0cf8377225e370c30c84fd033a040c02a814d0ff6098c269437782e206744bd8e10859b0f3426b4257859a11ca0e6d38702e3095c326817106ee073412c931c839b05c45bb8377076e05c40e6931d0782199c7328a9106160ed21e0caeb07da305a1dbc2570c9a0ddc0008171076e09645488e42876f0ddc0b8830d16ee07341dacda91b1d0dde12b864d02e24b12170d1eb11e20cb2158c2e115da0f5c56e417182e2065a14ecdd5097a333c32b83c08513144c34941cda6ca0a240e68e2e82fb1adc0be4197a5f6065c27584df21d90a2615982b11cc9073615e82b11fe9040e351810282fb03ac1844171839a0ed40be825705124d8c5888171061a258434083e907ce237c8b08ebf06ee2c0c97f4289876a05f40008257053a4d8c58882891baa1a0446f87b924ea0edc1f683d518c10ede56383d715f50a261448dfd057a0ac4747429da3b207361da8b1104ae05f41da83c907c21a5c000801507b607348b08ebf0e4a33dc14e86ad0d960edc2a485df0b7a46ba1edc3b5079244bc47243c99c224d8a1c5c457087e2c1215ac2ff12790aa6189831b01be0c22144ceaf1bfe0ad47434181820e0c6a0bec3b507921a5c12b83e3062205f48ec91cd001200fc0c08b1507ae2bec1448b7505520e2c58842a987ae2bec1448b01162619943978e69204a3b9415882ed058e3fe44528af106ee125c24c8305060e45842c086928303473401f818102fe38242708e0c82fb0f940be8b13162a0f5c397866515f611741448b01162e112c11182a9162105f60c0817f07b605f21f2c3e516262c541eb872f0cca2bec144845d16020e4c111844902a62b1222ecfc3056e39a21f2c3ed07aa31841448c6d194a112c111837922c22c421f1c3c907c62c4c1da8b150cca1a0c72243e387920ed433f43db857238321e5c6fb0c1e1bd21e4d363076b193412b41558f4e187a0a0c15502810d9e1868da88577423c72082bb1ef10d8e1b3906c823303ec08c42dd85ba0c4a190c30325410b6684883551ef109f62ea8aba84af09f412b84e484fb0b645c7825705b24d8c1e583210bfa09f4000865484fb095c19082d926c60f2c13e8ad515a6198c888836106c633046898f3684fb095c1e582d926c60c842fe804b07ca185c27983b5110e09f41858d8f000e18640e684c2876b0c8412b82d926c60f2c324865c8643095c31982d984ae0b6441685eb099e45c216cc3cb04ae0b642b1917085b30f2c12b832116221a0402582d907c60f241da84f715fa454c2b6830d07c62c6497f866706ba0d6c79d43cb8b26095e3a389b104ae2e3c4d883cb04af095c1ed432186421174272d2c509ca45c222ec45d0642164e4d88bdb0b260f6c5c7863515a1164e0258b1126c620b41da84f71c220b641f1826304460c341f08b1906b615bc3338ef887c3454c89785930b2a19646e1432186424c74340832188ba1a8419083db97b61a8a190c45d0d42095e1908cdd237e095c1ed831b0f6218b467343db8f6a32dc3a487190c19095e1e483e107b6170418d825715f1170665b85c08d4725c415b82b91cc90c865ed86a71c2246fc35183208d4f2f6c1f083db1c2246fc58386a38f6a32dc18580568d432e3c1e5cad107961a8465b8b9a8d430f745d24171839a0a846d482a302e24f9222ec45d22e21174340c68109da1a0e27190808d0339142708e3e8cff383c03386671c8918ce9b1917088bb1d1c22e83b50c920b6457b856389ca158c3194649971e19241da85fd0cab185c5684649876a2e3c32480010c6a2b543318ad28c9344441b083631f7a343c79b463587ca2eea319c2d907c617f40328a948c2f0f944a945fd9cce0d841b18e211a26382a272c4e505b22bb41f18ada8ac70b64000804b04c60f8c58c86671cca3ef4158830b0bfa3fd21dac04b16224d8c41684f705b20f241f18afd25f245840b991531baa50942b187950caa362424b83b48c1b2bdc2cf83d5185517061f083c915f5134606f913a88bb185c26887470c1a117426885c10e8e19249b182631c2e13b47c044d18e8e117430b84d1258a197431944d189a219749b182d904c60f8c54a80651c4a0d7470c462d8dee1c64316445d8c2e00043a3867f0c6a192496293630446098c22e8e17186e019c58d467f8002012c18584f70cba17ac2ab88a519824444732910d0ed20adc4b9465d9a0a3e2c1ae8fbe8ca721847ba46518f721e02324cf7d20e2)))) (q (q (q (ReplayFast.packedGroup 6 0x8c409b80270482000407e869703221f3c44b822902c611d432687bd0d2609d42d684b68517139404a838a8463009c00d416b82d6159209bc027046204da139c2ab1fd505ae8a8816a826f338400084cd026d08c610b824125e9048617a80a4804f009c090806d239904861188001024210141ff827e84df0d3463f85ba846304848d0802702420ffc202800107f2064c11883c90aae031c240818f048203f4185822902de1d441378bd70ba6446426d8e9884df0d745eb4231892a048209bc16f08e504862db8137004e063c0c9812107fa0fd411883f507fa000413f4231890a031c00085790656035c2de834f0aae1fec79b90c91dc641947de810b0945048634b8315004e04dc13780c70002100c3de87090e02009c0c780fd06260a4c11881210ad617bc28281f88243063c07e8293048208a40c98001071a09cc090828a84df031c036818f032609041ce857906ae12ac1a0838f261a09bc0b78896862b1a5c1b88027026e1024063818f048203f4189822905261ac40b783150942172a1b8c027026e1024063818f0326138c6d185790ace090400080fd06e226ac114828b925616d41454137804e01b4035818f0002133409b40278b82125406380268bd32814184817d229517963c887871269177e2ff86268a131cc488744258d2e08a21e7c3cf084a0ef624a8312826305ec5e281310c4614241de45cd98be153462d45c18482121e24381068ad319a43338ca0890f037c18943d5890e0f522b2d15116f50e3e98685bc86e301b4035824101fa0c4c0908229051615a40488625054e039a09bc137071e0c4a06bc06d04821594137828b112e035c0dd8bef06e215044bb45bd84be159c68b45b581220aa22b3c2410ace23cc14545ad926a1294393416f837605ba0fcd1c1094a07e2282d1bb241611743908d43009e14143b643afa2f60ebca0840b381662dda2d4c43f08ae2e8a257c5410625113659e8c15089a2fb204bd3fb012d0cce25783328ae7115c93f44cf899e20221c6c575071a15ca0f1c0c50076078a0dbc697036d16861018f948b2b3a647c244498ec211222c9c237244a03c21b1c4fb06c617aa1a4c34904d116061598fb285771ecc3a442b785760adc73182b91c3d0ade15e82b71f65158e1db91768a7f4ac41ad43e58cf20f92286c7a927b5141e12e88d8877b00441de42e3a2760b8a27ec25b1125015602a92c481af090406b406fa50201ba19ac25f066913de2ac85a0887b1e7449041f984ea4d0c3de88e6836347240fc81b116e9105e176880e868b40241758eb28097012c5b2432186b6356c1a241f786421a920d7c1f7035e06d42b4436d97762e6c1ec8ad086d316d40be435d86ba0da420b4127887a30b40938bd486d30bbc1748e9a86bb39ec7ab82ed1f110d6e1b484f706b62124776435b86ba0d6c77d43698ca60db47c183691dd50ede3c483b686c70d8c774835d06c23e2227dd33909f64cea1b1cee906c63de227dc72f0e62441a27bc35f06b20d8479344f38e5a438a276d09d212a1cac84d4339823e0ce2274c4e9149a456c77b4225844a1e7c40d44e99e4620547c544e5903614fc35984c2878715046d483c289c7121497b43db806e1f12195c3db06563e7431c8f9a89bf0ebc21186a489a731242ac8aa4899f120c19c432986523eba25ec02301ca248a243c3390dca10da025c04b19490f8e2f3857c86e70dcca0843c38a7e14f4074937083e7086410881f283cf085c21083c2832f065c0f383e309c213b472a43e383ce438c2718e62875b0eb41d783e3015208a2224c4490d49039607285f8804f4d3c1208107004e0662230c1c51df111761db859686a30d4481e41e789d2136c2738e5883b7079c0ed82288893011435c43e58dc635fa1f1c229085a0cfa1f0c6bd01050f6e19586410c7a43c21ebc6650d810f56894833d02c606621e6c5f511f504a6200840302510f262bc81fd069d0f060168e7a86a30d4498d43b78f221e643ce81b68247048c19e438ba56a44bc0be437787ea0fcc1ca42e182fa44bc82242cd859a179216ccda310120d3a166c5e91f6a0da477941e383c6030a158c1d923ad0a76048880284b313ec2e6424599121674641408d811a1dc2111c5551541084e05e80b502f5046e08d874a841f0ac46ac41179036121c07484c28207228c22b8ab3087e2aba025c5d5193900a61c58b0d08962bfa00dc1030036012c08b8692803700a4081820f00020054423867d0cf61edc3a48719237e16b48d08313227e1504170801b1ed9083e08180010052468489f8259152226b4720416b8cce305a014c10300521d1c3d987490e321c5c36b8cdd19b24b4400a821127f6206c25e81d081f73364025d1a1063500a608180fb0052088c8d0913f0a1a0c6a014c0fb0096040c8d0831302d6084c18d87b723fe4524106820f0e3a00a20b5c1030096468418980fb05fe0c04286831b0f6e47fc8a48471041e107c0b5419fa82e1a4a0c0c045045503ee02581032342060418d824901f644c49a986928303000429a87c88097012c0818245044646b40cf8181020644fc025419f818e040c8d6804b053a00040cf8692853b44fc18d42578626084e06f850c839b4f9c14e404b809600043498103282e012a08bd4170205012e081804b235a4a9c18d404b820646b44d8804b11be4d8447289691d7e) (ReplayFast.packedGroup 6 0xd46ba830f01fe1bfa042c0351aea0a0c04281910cbd073e11b80f08383126c114418787f2090c09140638ba6018a0aec0370335054623181c0824f0bac802410d89020084006876a8183009c4524083875a048a031c1fb024e0072030c7b1113d00f63748746803f008418d401d803a2b0c010803d0636007c59e403da3422cf200fc01d227e2b0a00ecb3d0442007c54b91a1166608d400e8b3902ba2c741f3859f0b561fac3f787ed11361f74435858309262cdc3bc858b2569007e8d08b33003a2ce40008b3f0f5e2c741f3808310d6234c66c810d1681007600e8b410e321ecc30082152411007600e801f167e00042998a970aaa2cd200fc5590aa62a5ca0b8b34803b007400f8a97039e2ccc125824109022a5c03187830b4605dc33180c10d3a1a6c5988b2d166e03ac58e807707da1744722828507e600f40be401f8b46000459f86630d3a2cb400f830b1665007e1f583e0803b007c54b8001167e1b1433188bb0fda207c469801d00022cfc3d586631bb62cc42d18b1d00ce0fb43e582c30ede061c1428060803f018c11981cf1666007c59880c108de2cfc3f7830d0fba44cc596401f839e2ccc3dd824b003e12140a882851baa2f0c45586e1075a032c27b82418c122cfa0a8c1cf1666018c394815101a22cb41868b3f163a05ac36283ed104a0b020a8c1cf166608cc03184f701ee2cfc3ec830d232605420e7c23300c6168c3d683eb27ae4f3a00ecb33046a0fac00e406186d622ac597401f84822d0c5618b3d04e22cdc3c59229152e37e459a854b003e018459f87ab0d321b0c46088c3039e21c459d935d0525018600f8ac3167a09c459b878b00021ab454b8b2d1bf21f248d08b351686176c599854b0f4a2cec1f592330b0d007e4aa8b41003e2d041458b3f16822b0c59e8cd9152e09c459b85510466368c374879905760f143c586991bf22cd45a180611c062cec149c44716650a2e01086b1062d09c63c5827124522a5a138c6ab0d6e03bc91591a1166509069a48b3c82a3238c59640a9804200046ef84bf2696114c40293090a0100fe0068197004201d402781d0801b46840068495007e0a4c01b8b8f02a22c9422d9360807f003401dd1a116ed003624a803700760c2c01f8009015236a4151800d006e0c2c0548da9007e008413881bc801b0034004800700420a2c38c872504810a4e0068009000e0502145c037061602a46d4803f001a00240038021051609040de9153258a15b496a428b893a0a2c5ef856f0e810a2e01d8037269d02a601d8037269e125401b803b061600fc0068009000e0084054824119ee0a2c14982a3a5520b9a149c49d0616001c2408001112a0a9430c88c4851700842bb8d8e8153125401b803b061600fc004800700420fec9e482a1037a38ac0548271a34201ea120c141081508c61fd83948443468418941f7a4d207da0fec495072907e6285832d1a59071e03b801a831b176c2b085c50c0e1e4470a417ba276206a0b7ccdf032d004e1c283728017002c009807282b30ffc03b413b809e0f6a09bc4b90b3104ce25c8562826315e409880d70d4904c62be83e50af104be1d982a28233008408c4127824e39b409941279e463af40e390c6812f0ce409181b30ebe025c21b408981123072087c10f17fd04861488c0e821f154c608403d978605cc01e822881c7468c5fb40dd80422ba206dcbeb17f5035e2c686570dbe1c9a06ac3bb05a64982054d2a9025d024e2c484c280db024c03680a8817f15a430240af884e0e2a04bc78d017e18ac091402384b60164011406d8b86143a035c307120d00f6048842b19860cfa010c03d0202000401085df007a063c036806b0042051c120810101fa1a5c0878229077a0484138403d8042051c01e9155079e067201ec59b004300840808196804f00f40ac4021804e025c0638021043e036c06e826901fa477a010c231012e031c0138241004205a40cd814d015e121406b40af804e09040108169033604ec0a685b7046201b48e68545012e031c00080af168a127c3c58693097a049a057c027048200840b4819b0462151404b80c702f6008439d823100da4734013824102d2066c0a68097064223dc063854504d216dc00086970626225c1a480e305c20c240b78745026d00861188027004203540e840218b6e08c403691cd004e151404b80c7048200040108481168a127c4c4878b0d2609d400c84bd024e05341cb80af0e12066c1a082550d1e085c947412784ea09fc1b18321100900862db823100da473404b802704820004010814d029e02bc0cd822102610086118806d004e151404b80c704820004010812702f719142b88269031a0904000869706260d2407185cb0d21049e04b80c7004e15140008241046201b401082690b6e473434b831303220a2c0b7853f0e8e04da010d1cd0336085c0b1817b0af200840fe84350e8e049a0bdc0c70c8a09fc37e84a504aa4fec18f40d781ae454a0acc33302b1049e310812706a64cdc222816a824f155c0939074826f20142ab8127217d04c632281f8812f08c407e813704821f3c01380970462468423a8471029a066ca0b806d0482000418992290c060bd416d878b0bb602941c581310551025e118806d026e00041498315043e058c0b4818d0d26129413a84cd096e05ec2858096862b120412087f88527)) (q (ReplayFast.packedGroup 6 0x53e34b86a482374a0c2b085c880c3013c66b405b953a15645dc4045808a2d141fe871b0042339c18d4045829e016c030811b008a11ca08dc2430f6a059c8f283fd0f26046c7b840458d2e090c3da8b8107fa1bdc0228307249e0ac40c040618d2e016c12187b502ce2e048f283fd08422454114804500a1016e38d827300c2016a139c14f08d9046e34b892f023507c64b4801d01b707c406d42618a8e000455a423d8d2e08e442240ff8d2e03fa08cc697023107160b7839c825f1a5c09741c18cd20a8a011c9410045060e11c823d080d03be0c98394805b24c47ea84dd020216bc07781571f023f54498851d005a40140938183264106866d484b4831302bc1894163846e1c44151401f87fe007a0adcec5038a428a097d16f02020882083d3ad03a1036624d81a10075032636993f681670ec448d40a783820d7201dc5b30166337c01d80fd007e029c0ab8495093a0c2c12380010902129408c818901060d3c91b81cd17ad02ce12380a7016500ee24e8401014e032491b803a8193091c059c10711ca000425292d6807702a40538157092a00841ae92c50075029e2d991d9014e12742d9852b243647640808157092a0004092812c814f1274295921b014e04040ab8495024a2dda053c10125560004349800109020c2c24e812f08921e4c080887480770f141858001007610041f980c9014e46845e68c050166304c06c85fa814f2de46038bcf182e2f9c0ad8711014d032601080c915d900ee130816300750986000824fa34230420b1d1a105c2058c24a8bd718260f5c45d88d30ede1ba41274163878a0c2c1fd91a1179a30140598be501b2483417e815b02c5093e01f82cc82c720ec3bc8dec8193008400080ef02c62bac5728ad915ba0dfc45c9193109603220e6c1cd06b9061605881d7030a20fa112cc69015e3082037c15700dd061e1ff818680a301444db41378e4204da0abc00102ad07e61a182d883630d0c1e44117859e045a0d4c23d0361067e11d84a682c72b240108a9a82af067c12a81970042055c0fe867d02ae255c3498647032e4a04285802104ba08946c18a870202041412781a882af065c010867d03f2065c285802102ae0e5433e80210c8e1d1c1b180a909a2360c0b1858f0ce9055e349850b066e191c0cb850b250200841ca8d83150e04141cf815716e9089633e802103f30c2c6c240bf817e423a0abc25d03f2055a0d4c25d12ae06a441741f9873210ac0d441cd815203840108d83183a07060e6859509ba07020e6c1cd1d320ba417784dd1d3d073688c84dd068907067408f5d05da44620c4c6770d7102a60008101004202a41ca8cdf0616360c0fe812d255206240bcc04f02f1062624884cb1d320ba426e84c7203105e625284c0825b375c60840a982f21a5c07e818901521c640e0831300424e6c00087470c8a129413a812d0a0e171a0e0c0010f6a24d43a1418982f202a40b981cd279102a60bc80a9039a33da054c001269605e42a38513004212fc077805d0202041407e86971b0602a41858cdf25e217341ec8f6d117e0cc402784c10712188c17188ad0fa20b9c49881838fae21ec3c24127824e3e02054c0012696151c01084bf1bbe237c9848313046a124c43587ed103e213c2e6815b1bea4b240c48183063a0a147079363025615ec33280a90382098416141c183f20e6a0a8c46902a102a6000934b004212fc2d180a881231a5c8f682ff10860ad418980910762070210fc8f51db105ee1398f9a826304c47d9863b1f2904c631e864321c500c6359881b043e0ccc09886b303d2206c018807682631acc40d853d0cb607a411285410c4a18640bd83390432002c03b813b0626127424a81591cba0cf4218870b02610ce6359881b043e0cce108821903d2089437f815d00ed04e609c91d482f71acc311868702f5022e01a8101011508561a3821486633ddc7c084dd1ef10b76552854f18790456502817d277217a2014c029022907b60f69202833b0c6c18986ad0611058e039804f0f461e2c18f8dca80c308e40a38f7100420054030819b033a1d1c8df821f02c60cc4199846519ce1c5c16e8516866708e40a38f7100c21d1c8df819b043e058c0ce833108ca007a198c021002a00d41098d4a82c706cc9e3833280c306cc0b1818f0eba0cc4030847f087210d418083bc80c306cc241873d067e0ce43818cc900c10cfe0b18021047206cc24180350dfd0cc60108405002a0cc4315861d0dba24e43d8801e8663058c0108239028e3dc4201800b0679058e0a3941b02c6507419c87b1067e1d0438a8330867f008400a826d0f621c0c39e86bf0d290ce6202801e86670cec21c432d836608e42338f730a4e4b02195c92512610c8634b8712863f091c24f4315804200fc1ca40838dc2020a173c02b05d64c82170c77301b90b6e2d48b7c85a7129492742bb971e0a9601091ff0f761edc18d412f8f221e24022812e85471eb41f48d9283c746fc66e84b28187087c0f180c3006a494a145c5db26521edc8a48211227e0a8c364828a85474ca43db914904221a5433d9405052707446a181968517000430d81d1032e350c32f862e85071da41e54271878a006a08cc64526864704474827e80eb07ac08c8d5080e701cc0108074848314d4119c52b0b65088639a865e842b417c83384dd20a107ee07e877681ff) (ReplayFast.packedGroup 6 0x2efa083c5dd176d033e08380cf0e9e2eea083cbbb020e2ca45e092a3175e2ea40008a9f046e2dec22b92bd19de2eda083cb7b17522f040008a9f1776041c2998bae820f08dc286886f013e11542eb85552319033e5e08ba916522efc5dd810d00422b540678459022e2ecc0838553175e205c0878bb6822f153441a410f88b214ba086cbbf1752116454f8d1f0a6e33d44378bb3175e21fc40b8bb714064a7c18c40cf96522eec5d48bc1177e116411a80cf09fe154c2eb842924b5033e5d48bc1177e1164067833f1765033e5d48235102e2edc2ea87530ae62dea02fc05f019e4f3a083c6c71a3d03a60b792aa81b30a2c3e44089842a05c2019c089006600ac762408987823e52018c0e90a7600c4261407b804200341ca4071a80602a202ac1e5022d00fe231847680770d0c08f8944804737540119114803f1ea4a068298801b05bc8d0803f0042007c038803b01c20c2c04492c516ee0154006807a80ab022401f8b7700424b1400f80710076038424a830b00aa0fcc03dc10d0379015601092c5000205ac038840b17ae09bc1d581bc807f008400f807100760384185849501120fec200810d19b22f5c5bb80012556043c05d801d1c56117c60a401f803e336406c801f025201540838021150e00ec0708495018e1274044824717ae0c540fc803f0e7a01ec198940b0ab500fe0948055062a0a7c19d81f8803f008406c8495011200040b591a1258a007c1f9803f17ae43247de83651e6d007e0108001003e102a083c0d90076127424a808903d24c3c018883d0d5e4c5c03980370286041c1f991a1004200049628bd704fe13a20a1c0c70ab5041e06c80210002102c34988dd003d02260108107061600ec34380e1011219d46c180d8821b36a490e8542820f12540838124801b0fcc24a80c7048e00340c2810c820f125408080a680e3040403b405b99be01c202ac3fd04610126121849f0f161e2414091ad168a031c024805500b6041c8ec81cc80b7065c06382430092016c0838055002206040eb8830820f065c66b804880ab00241a24049848646b45a281650286012412191ad168a041c02a81072372016a083c021020d05960108164809300840248165a40a041c0cb4049848646b45a280490287050c02d8165006e065a0b2c95b041a1bb46b181d1140a0cac26d817a8287050c13c4049a35a0a04121849f0f161e245a280c703fa00440e683a700b6174c0248165035107360108011074e01340e68d6327622adc19541fd80e6065a02dcb450502006c8b88243093e1e248d68021039a0c3c94581d1275a281401c8037274a016c2358451220507360b483010b3106e61e3895a82ff06e4507414182fe2212047c08f04d1018e0b38d46803f01dc0fe815702de04a406383950202360c00f803b06e6029c0b581cd0a4a018c41e8140839b043c881406382de04a40ab8101014e0ddc1ca830b25e212741a181cd16ed007e0cb801f02de04a40fe807702ae04041b9807702024e6c6c181d100c6013c0a0408d856247b40468b75060610bc21243498326065a050c0a106910dce0108157014e4b120f2c3c5042a1d6a0ecc1d903ca109208dc5db02350dc611c814725c50d6e0b4928c80cf019c47c413d827a07d20c6c343031a0d6a1b0c3791ab508561b0821481830d6c1cf80c10bd50dae34984a504ea110216dc2db173e2df21b1c47d08f211ec6294357996246d21aac15706b9087631b85a0841b083410e43378486059c28f41ef804207bc2034301804200540b491832376066c027830f01f1015e3a188a10e36015a16fc001002a12f2151d1650e7109f654c827d1581047e2678337054500661aa82a30032047c18082de86ab0c0c9354323864622c21a9c32325310d3619192ee83c30c8c47741af954215646084117a13a3dfc1aa903480d701ac20640dd81ba2a82077c0ef00020054423812f0cf6191467387190e2e1c540008015022e0a4a077c7b1025e1cf415886450d2a14ac00080150dfa065c01a8dc101de08841ca819501fe4eb42ba928b222a06ba097c7b1000200540f08747025e065a0c6c083069d046e0c687890f0e046a1a4c0a300390c8e291851909c21322155c2a50189067e070819f280d09c61388323078a0c2c0008cdf094a493c155817b09b64e92191c5b300420c8c9238310864709c41e28101000217b4296867b0645077e11d848681eb08dc07a41db806a077c400416580420054003801102ca076c4184345806a135a0aec169047208f40ae9182838308dc0e0433f8d36153492d433d80624c5c8c3432b85563f520bdc931065605ea155c33d05560ae47f8433d8b023d1a0e6c5130202000491b91a9039a00740b584a90f363a042308f8e830b1a5c0c240c98d2e0322059c69701650ce634b885484431a5c110408f8d2e023a042c697010901d634b8074811b1a5c04640c38d2e030a0fdc69703f5078e34b81e283ef1a5c0fb40938d2e024a041c6970105025e34b809680d71a5c03543378d2e137a115c6970455076e34b81da83f31a5c0fc411f8d2e047a0cfc697033d0cce34b85e486631a5c26242ff8d2e24b217ec69712090b9e34b871e85c71a5c48442e18d2e23a216cc6970ef50b3e34b84fc856b1a5c2a442b18d2e1d82151c6970e9509ce34b870c83231a5c0c842298d2e1b820c0c6970da5))) (q (q (ReplayFast.packedGroup 6 0x3bc1ab405f84ae08cc89840538fea0b741318226800b0fd420183ff054a008404d800516ee07345fa8aa11826058c5f2400587fe0a94010805f1562017c0a38239000a4b0404c8021027e119c0d9840307fe0a9400a8c7b00ca32f42aa855918e231e40a28213017a461c2a0940500a60cd41054065974a019433483c501e61f6c40f82c1050a03a202fc14704720014960809901360fd420183c5054a008402f8069019e019404e80cb0b261ea4652409d80420a941e2840307ea026c00281470472017c03480cf00ca04fc96080150daa084c64485551cc101a611b814704724b0404c846703660a943f4886f0fbe01a45cd8065038203c438780cb0dda3172034c2370fd221bc3ef886b11a6213c3d6811301561ba40e2831d19e608240e784eb01e9017e55f8a9d155219a405588db10e20b5c560400581360fd41e282a50042028c00287ad00be01a443588d3153a2aa433480aa80d3123421f8aac80bf0014051809b07ea0ffc1e282a5004208dc3f488672326017c0348c55173632bc0e080af0f06307c068922680d31c440e081890fe9017e11b87e910d6234c427889d0f5a0a9402f80d30e2202ac0e0866117422674081806900ba13649318371176901a638882370fd221bc3ef886b109e0bec43980f30412033404e80690751034e11b87e910ce216c43787df10d6207c62a8b9b087e19a403281c105f60b0c079877d247d00161fa83ff054a0084069800500420a9455882a500ca2e92069c18919790016051809b07ea0ffc1e282a5174a315c3348711000a0b0441088d70545001605183ff054a0fd462b8711174a19a4631809b078a00140768102800b0a941ff8ba5000a0a1404d867d02de0084172830f0379001615283ff07ea315c5d2828718460a141e280211562028c33480f701360374631814702fa067400280d318e503de04e826501e60d2c16140ed9096233c15140dd8cd2099c16188231042219446b84f10c7e1cda069c0d3064e1d5c06e80ed01e603dc04c820103e633cc21d8ccc81db1f6c3ec881f10b60b0c20c82e90839037610281ff19e636548934005854a0ffc14283f518ae2e941438c2302fa31cc05187110cd2292c631836301360f1400281ab051e1d6434f91650645001615283ff174a0fd462b8c63050e308c14280a30cd2026c0be8c7302c20d8c1ff82a507ea315c5d283c522ca001463e40a387ea100c1ff82a5004231ec06780a300ca2afa051c3c50146033c55f8c6118da153c11b843f1926122c0578867184a21e48c98287058e0be2051c0cf078a028c55f409b87ea100c1ff83c501ba075c0ea818f028e08e402e8021027e0a9404d80cf157e31ec051cc6d046e10fc245886f0fbe160c4398c93015e309204dc14704720174010813f03ca24ac2bf8363054a03b45d28c6318ae19a48b28c7d000a068c0d68c770bc60d6a002c75508961c441528a471496008455881c3000a0b0c411881d0fbe216c1a680f3083649dc34c809901460b146118c710612086466440058eaa112c04d881f000a0b0204dc7db10be48f40794005851a0994133875508961c4442788d30e661bac08182cb0836218c42d885d0fbe21fc47081e101e6028c04d8005051e484c44c88a70cde17642ae85b082070c940af8cf281db051c11c805d004204fc0f2892b0f5a008411c8147027e002c02e82a50e760d0408182db177a2a744a78ba1029203b427a8867040e03445d8885b08362e1c162817c82071eb4187813f00ba005433481b5123e2aa40818aad15821c440a4875510d6219c957881f11a6216c192832705860b04399826704ca1ba40e281550596106c92b81a3157606042f1813c836b1eb411b82fb09ea1fa4065820701a221ac4378867084a207c3ef885b036a0b0c07982eb05de089420d92570eaa327a0f2c2a5047200846b181e503f219a42ce81e918ea31ac435886f10ce0bec21f881f0fbe216c06582c301e6109417581b524ae325a0fcc2a50042326463d8c6118da08dc21f848b10d621bc433884f0fbe216c96780f7194a0a1406582070eaa31640ce41d5828e0a9411c8021002a4b8c0cc8d6303aa09140f28065014603cc3ee886d03d231ec16b8ca483d3167463a82370fd1075e2018147054a08e4010801503ae4b8c0cc81d5048a15540f2cabf0b3a2ae20ebc3c507fe05bc20183f501ba051c11c8021027e075c15280210fea0c3c27384db076a07447cd829300c2188c73b82e505d6405a0ebc3f507fe062206ec147054a08e4010915706e224ac09f80dd0312089a06ec2a522ae0dc402e817701ba30545fa8bed01da12b42218755040e034c0688867180a2f3442d8c5902f907365bb8669182504fe09f81db258106a618282d9059d061635582de81b7259c06d40b3842e02ca048c67d012105160a2832c81870084061406d866201b208fc11f0729059e080822082b300340ac4165801a370209cc0150271030e10880c281ab059c06a4155820203fa0a1c475028611c2073c30f001600d494588010c16039a0a1c423073504a65c98692823f003403b411784fa156464d410f80421032086c27327f5041e98b801a819f2dec5dd80cf0f7604345c4830d177e0c2c54f8bc1021e2ebc91c8b2925aa0554083410f819e04345c4830d051104365dd80cf021a1dcc54f410d9776033c12591670c12) (ReplayFast.packedGroup 6 0x256c0914009802200240394005802e004c18d91a10009004e00980d90009004e00285e70f92001600b80130636125424e8027012205bc002803100ee0b5469d804d02b20fe41ae80a706660b8a018c0270026005c18d8495012205bc09280270026005c18b8307060a0c6c24a849b093a05bc018840507fe0d240b58bd7010609ba018c0270026005c18b8307060a0c6c24a849b093a05bc0028a911cc605ac200809701060d445eb40278026005c0cb8027062e0c6c24a849b02de001403b815902ca064c1fc80a7059a155c7d990bf05d20bbc8108edb0606039a013c013002e0c6c0cb81590231004e0cb811f0d96004c34586890a26065c0ca818f0326005c005830f008205bc002801506261b2401383b7036e0ab422e808d00c210cc19082530266196c20a856b006200ec166403180624e5c1944031879a00c410e8b7680630f3427c8e8b09c20bcc3cd402780820c4c0e8819719f600c408a8027013e00fa013c04f0125004e00993290525004e3558197002e0c3c02083130d9607442a080eb24ca0ce40df806d1b7202ba002c017000a01dc0cb4005832e063c00b800b061e004c0028525069200545a780270a0604dc28d40278026009c0028525069214a40288017032e0c3c1c18387234a0dd42ba80410d1214442b0941119f62d4c265405180a2004c0028529004e0d240cb8195002e01043458689002a10243d8893900ca20cc17b85f680a3009c0cb8013000a14941a4868b06ee0ff49484005832e009c00b8077008212bc013801700ee01041e2816f0fea32f411387ff05ae21ac40f8051000a014a028c05d241e0afc161828509ba0aba002c0170fea0f140138077008232f411380130ffe0b5c43488c7000a0fd41da805b070e01449d44005844e115c227845516ce001416e40518f52173c8ed85e1191d00fe19c8196804f005c037801384c2005c65f816f2652009c01f8013092a0c348d58077024a088c5ff40138d961aac00b8015062612bc075817d06d24ad48e3809522f606fc2c8843d169e09340ec8013075e060a01fc6cb265232c4355816f002e00541e18d7100a219ec9fd85430d2a016450283671b5222542ad840f00d601b417e842502a6222c2dc803f235d009e3558017002a01040cb830f276200dc5a784ae802f005c0008157001a020415486930b0a4f9c0e84017801a00841ca80810002055c1548017081a0c4c01393e700f2019a013c00102ae003404082a90626008400b840d0536021c03c8395004e017c97c8b5304ed009e1d580c702ae0004675843103761fdc34980b90a61005e01380870002055c0068081055201e4010839507ee44bc0508693002e07c421b887519c10286000808108fe025e19982e0804f0084043800d00f20e540139360810f003418980df00420e540ba85b28103003418980df00420e54000808102ea1a4a040c08102de01e40068313060e00841ca80871c56372c00092ab1bbe114c22a812c810f00346e5869900f205bc010839502ae00041e2808118de0494051812d1c062dca040c78b001a0c4c06f8021072a0004349824926a6486a03cc079001a055c0008087010202ec058823b016e0774995831303520aa2040c087048200340408474810f00340108395090e084403c800102ae0aa404386930a4a22ba043c00d00420e54243821100f200040ab82a903de02061c282c880f30034010839502ae1e4c03c808119c224da040c00d00f200841ca81de80f3000491d8799001a11c403c8313060e079c0878f0d07a501e6006879302ae24da033d2b502ae05f402c82f5014a04540cf85410d2614a4670806726c101be0b78015156e0c5c18d854101d64ad424a85250a5209d41b58197023e04ec0ac8187069e134a032c5ed03ea49248d24041869201bc89f83ff0082221c24a83f9014e01e489f83ff0082221c18684950f72101412186c900ca066492992e3016606343fd81bd171d019624a806480f344fc1ff8041110e0c3424a83f9080a090c01080790102031431880c325c60a8404b834f017901e689f83ff0082221c186849507f210141218021015602840888ccb010e01e4971818505420f541a787fb171e0b749b640ab80420054109915503b615f2020c4950f720ffc1fc804102de064c01a806500de4784053c1b117ad01be20283ff00dd0196186806480df1ee4055406582de01bc0534041808201940a587b907fe1014055852b0af902ae36482fe80cb01041ff8065092a008402080c501564764121814b25c60c341fc800705420ffc20281b1017b0aec3fd81bc815700845c982aa808305bc0a5804081472ee4094831b0d26505c5dc40a182ce4a2a04fc6850539027654985591625026e06a92f081330acc06740898572033a033c1f109aa009a00fc08915d6007c033801f078a0224575824f17ee0f741e88bd917ce1c1c38d92e11821019e04d8c16803f304460c80fb182e1e9460b808915d60264116801f18162de40b58066813300743a78c108113093c5fb8c1118320a9400e80211546506430180890bb6048200fc09915d600845518c11054a0074117811b1832303c0d385d5049e2fdc07187a90522007c12880890dd204ac1f1409b87da2de204ccc110e9e00741168c19049e2fdc0718c11065e046c60740898142027c600406982e202246be40658d26)) (q (ReplayFast.packedGroup 6 0x33c9b192588047008401c940105e21e64a01401f803a041407e80210012007c18592f1183a008ca0080430192500c10b8799264a00ea011c101004a001c010832b019e198c8478fb320420bac107401f8042000446f80be803b00040bc81d0801b3abc0ab8126800f0014003800101460adc080800d0002007c0518007056e0cac02681e30e8e055c1aa93a104e2126441940078002007c051801d061600140ab864719be47348ec83d3055233842438007004a08ec25280290d1e0a9c17686791352008a00ec00500020c4c006862907221ed4051805719be0072006c001003e00c40518041001a4764000801f0062028c0208005001a0c2c123937f19be129410c822b003900361aa8101001a0ada020c03100020c2c1de80a30082337c00e8da903a1010600082b705a60caa018c0450002007c01080a306260a5c06f800502ae00c41248041230a4dfa022c001003e00840518297000a055c3238041a742040415b40318042000414b80308033107c8b1841f003100c600580be804b3b5c76284e11db5003e349800b83a2003c00080050036337c0e393ad00c2002c140803704f200940c580c10c8a1cec8da8397006230ec09a913d0cae141a018c001001e001400d81c70502009403093ad006e09e40c58cdf0182256c18780310c4619eca028d42806319140b48001002a0edc34a813300621052012c0050002071c00d93ad006e256c0058d5519f64c5c994833d225a149428d400f8002001400d8025001e0c3c2c793ac801f003c36580050036013c00081c7275a00dc4ad940505ce33ec3c880412375003e002800106ce006c32d91d3002a071c6dc800e804b1b2c36480050036013c0008015008a0a1432d8da903c60094086854112050116002801b008a36646734045800a00040e386c90d960bfc1c986450a2a09cc002801b009e000400a913f1732256c10680450cae035c393810d04a609642ba815d0bdd0116002839312b61b2c36482730c8a006c00082b50562258c18781f7033a125c23183010ece47ec67d400f8036013c32d8da9001e474a020c0050036163402084bb09724ca40028001002a071c66f830f02aa0c0407c8243047201142b581a4808b00140a182b4806b18dc01a4041800a16340008015038e006c66f830f0602013c6a180f90422090c11c940508e211d436d81d3033900fe1b7853c807b16146a14035879a3eba019cda9065500be5889170805704040424023804641b2014d00120420af471a40239c9a0af485f401da6d64da471682b31cc5004e871800520f600bc011801d2026001412e802921ca19140094029800a00f200ec00500521d1c0148729000a41ec0b78f9521c60ae400e90a3058a00ac2b7839321ba15c437e8cdd237e00cc01a904904be0d84022871b00ea339c1b54035863a0d1c68587c10912210442b83ee8067007485183930ae24f14870856f21ba1914002907b058a05bc7ca83a1224641246858347074612647f3814f0436096c247810d27fa43645eb85a70406311c0f5804680570074851800520f605bc7ca90e3057204c4794803320920dec01a83a1262204240154035800a41ec871816f1f2a3ca41be881110b20d7c0148729057201441f840339e52042c002907b21c605bc7ca82b9026200ae0a090de8053001483d816f1f2a438c15c80cf000a41ec01790e28047001483d816f1f2a0224871401d80463b1400e90e5000a41ec0b78f9506b20ba421d84f30052144c3498001025e306c2f58769073e07b4870402982de3e54002907b06b2438c15c82e90f1e204445b801d09e6008c76290e5005214ac14190e080531a4c0978c02804705bc7ca801d21ca1904002907b06b20ba46ce802b00fa047440588131022203441387d5116e21643e18023238646dc16886110c2a19c433990e309e60ae4379866b0f4e1da41a986c3118222e444691930a4202b4990845911c60e941f740238822008c0b78f95003a439408e88130faa01f401582e9087600143498513015a070c06d91ad0899008e0b78f95003a439408e880d0f86204445b880b104e1904002907b06b20ba435d86cb21c613cc15c81d10cd6184432586130c9e470c08386f31fce4fac221836717f10076002907b02de3e541ac82e921c604c415c878f1016203441387c300463b1400e91c30c2200a435d866b005f1cc486f402982de3e5417480231d8a0074002907b06b2438c15c878f1016209c8e1866d00fe436401988130faa19143468c290a26072c870401d80463b140b78f9505d2001483d835921c60ae43c788130faa104420990490be23ca421d815b0066191400e8279007e437c32887e30051008e0cb816f1f2a001483d835921c60ae4174878f10162204413843b018e040401a808b21b21b3c8db9049082217c47948053005e438444891b10082144c05a93150b4a169c86e930b1a2e1c9401140418876031c00286930c621944077823f047a09aa017c16f1f2a0ba4002907b06b2438c15c878f1016209c04590d90d9e41248db84110be200bc0204053803a480c0e490e0805f3ca40b78f9506fa204c13d835f005e335486f40518fc6437a020c56b21b900fe12a86932026144c20b403ba2e21d1c27d910301323fba018c56b0b2d009e1cf839b08c64c2a00bc74709f601a42f540138cfa211c12a401186c2) (ReplayFast.packedGroup 5 0x2468400e4001800a006c000802d001e00140018147041a001a001c009001609d40168cdf000a11d42398497003e09fc0018011001a008400b400d805a002423a8497001609d400280030022004c0068473003e09fc66f800f246200ec00b4003805a0024005827508ea11cc24b8005008600dc00a803900060644026802e802b004c006802d0012002c13a847508e6007c13f849719be0014010801709f63624025818100660052009c00d005a0024005827508ea11cc00f827f0932125c66f8005002601042f580550032018c6c484230022066c2128295005600dc0128021043d003600584a5001e14940068292802700b4004800b094a09d423a8473003e09fc24b8cdf001e001401880130a4a0a4c00b854100c600449278de903a1007e24b800b000a1d1c65b850b1a5a00445cb82190b96007a009c00b000a09fc0208c128013002c0048023007a0534004800b004600f401380130af1009e009814d0086009a011c1770001004e00580090042129413a8023001b150400f40098686002c0168cdf001e144c002800909f6142c1bd8d2d0726004c01a800101360c14106800d0b96125c3e740098686002c252827519be003c28980050012191401191c1002600a401f8035865600d2014c00b094a0a4a004ccdf000a1d1c0048029004e15e2014c0050052010e00583370019009e0058cdf000a009c006402d8016003400280490051002606782b706560024026802c808313b428491130e5e443200ec00b001900562af817e800f0054003801c807b001c04e403b800e045a01cc015037100ce00a808e8063001c0d7402f802a1fda016c007027100a600381c6804b00540724023802a4fea010c007156d007e0038316802b001c00a4001800201da00ec5ed248203fc136400d8636001e002801b000301ec00381d100424e6c08080010e8e3374349836b094a00f2003c0070b6644c42f380078042001c05480e102020024543939b003a0c2c0d08c1d077e375400f800d041e008c0bd85f309ba136c7de402380420db2006c00700420024543939b003a0efc00f80a906160684080800d005a2dda00fc105015200846328039280203240b68071261e14e43c585bf02a20c7a00ec021003a0c44017401d800e02a4070940b00420c4c95a804f00e600dc2a08dcb2736000434982750b0a0e02006c00d09ba055c1dc4007803e007401080012736008c0e884b11b72009418585410d6e1ef4198814f000e0cac32d8a0502e645840fd8229085a170c1ef4007800e017401080cf26c6198c277887d0d81009600380210066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28851 : (runProg 6 (evenMask 217) (s28851,get4 s28851 0) p28851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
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
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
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
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h48 h84 h86 h88 h98 h104 h106 h108 h116 h118 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28851 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R Z7427 u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z727 15),(R Z4408 u48 48),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1433,(R Z5387 u86 86),Z1433,Z1433⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6726 u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩⟩,⟨⟨(R u1 Z207 1),Z3661,(R (R Z7649 u98 98) u116 116),(R u1 Z207 1)⟩,⟨(R Z914 u84 84),(R Z4708 u126 126),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5792 u48 48),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2739 113),(R Z6914 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3976,(R (R Z7823 u104 104) u108 108),(R u88 Z391 88)⟩,⟨(R u88 Z1158 88),(R Z4998 u48 48),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1896,Z6190,Z1896,Z1896⟩,⟨(R u106 Z3001 106),Z7057,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z585,(R (R Z4191 u84 84) u86 86),Z585,Z585⟩,⟨Z1324,(R Z5209 u84 84),Z1324,Z1324⟩,⟨Z2191,(R Z6496 u98 98),Z2191,Z2191⟩,⟨(R u63 Z3240 63),(R Z7235 u116 116),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3512,(R (R Z7471 u104 104) u116 116),(R u65 Z32 65)⟩,⟨(R u79 Z752 79),(R Z4466 u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1479,(R Z5450 u48 48),Z1479,Z1479⟩,⟨(R u113 Z2529 113),(R Z6759 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z262,Z3738,(R Z7688 u98 98),Z262⟩,⟨(R Z964 u84 84),(R (R Z4795 u48 48) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1659,(R Z5869 u48 48),Z1659,Z1659⟩,⟨(R u63 Z2821 63),Z6959,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4036 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1241,(R Z5061 u84 84),Z1241,Z1241⟩,⟨(R Z1945 u54 54),Z6244,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u127 Z3061 127),Z7122,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4244 u84 84),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1341,(R (R Z5254 u48 48) u84 84),Z1341,Z1341⟩,⟨Z2252,(R (R Z6543 u98 98) u104 104),Z2252,Z2252⟩,⟨(R u127 Z3263 127),(R Z7258 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3555,Z7584,(R Z87 u98 98)⟩,⟨(R u79 Z789 79),Z4532,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1503,(R Z5573 u48 48),Z1503,Z1503⟩,⟨(R u49 Z2550 49),(R Z6822 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z295,Z3831,(R Z7717 u104 104),Z295⟩,⟨(R Z995 u24 24),(R (R Z4900 u48 48) u126 126),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z1814 u100 100),(R Z6002 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2882 u24 24) u54 54),(R Z6989 u116 116),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u106 Z495 106),Z4092,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1287,(R Z5086 u86 86),Z1287,Z1287⟩,⟨(R Z2027 u104 104),(R Z6310 u98 98),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7176,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z669,(R Z4282 u86 86),Z669,Z669⟩,⟨Z1392,(R (R Z5312 u84 84) u126 126),Z1392,Z1392⟩,⟨Z2340,(R Z6576 u104 104),Z2340,Z2340⟩,⟨Z3319,Z7289,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z158,Z3594,(R Z7620 u116 116),Z158⟩,⟨Z864,(R Z4608 u48 48),Z864,Z864⟩,⟨Z1520,(R Z5648 u48 48),Z1520,Z1520⟩,⟨(R u36 Z2655 36),(R (R Z6864 u104 104) u108 108),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u79 Z335 79),Z3873,(R (R Z7750 u98 98) u104 104),(R u79 Z335 79)⟩,⟨(R Z1071 u86 86),(R Z4941 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u36 Z1832 36),(R Z6074 u104 104),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2953 113),(R Z7027 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4140,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1303,(R Z5168 u48 48),Z1303,Z1303⟩,⟨(R u106 Z2110 106),Z6448,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3164 127),Z7216,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z707,Z4336,Z707,Z707⟩,⟨Z1408,(R Z5341 u86 86),Z1408,Z1408⟩,⟨(R u106 Z2379 106),(R (R Z6642 u104 104) u116 116),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3399,(R Z7346 u104 104),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R Z7434 u98 98),(R u65 Z20 65)⟩,⟨(R u15 Z735 15),Z4422,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1442 u84 84),(R (R Z5404 u48 48) u86 86),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6738 u98 98),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3670,(R Z7657 u116 116),(R u65 Z226 65)⟩,⟨Z923,(R Z4716 u48 48),Z923,Z923⟩,⟨Z1606,(R Z5812 u48 48),Z1606,Z1606⟩,⟨(R u118 Z2782 118),Z6921,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z406,(R Z3986 u86 86),(R (R Z7834 u108 108) u116 116),Z406⟩,⟨Z1181,Z5009,Z1181,Z1181⟩,⟨Z1918,Z6202,Z1918,Z1918⟩,⟨(R u106 Z3011 106),(R Z7097 u98 98),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z590,(R Z4202 u84 84),Z590,Z590⟩,⟨Z1328,(R Z5220 u84 84),Z1328,Z1328⟩,⟨Z2212,Z6512,Z2212,Z2212⟩,⟨(R u127 Z3249 127),(R Z7241 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R Z7568 u98 98),(R u1 Z40 1)⟩,⟨(R u79 Z757 79),Z4482,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1483,Z5510,Z1483,Z1483⟩,⟨(R u113 Z2533 113),Z6767,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z270,Z3756,(R (R Z7694 u98 98) u116 116),Z270⟩,⟨Z969,(R Z4834 u48 48),Z969,Z969⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5915 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2837 127),Z6973,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z455,(R Z4054 u84 84),Z455,Z455⟩,⟨Z1256,(R Z5071 u84 84),Z1256,Z1256⟩,⟨(R u118 Z1960 118),(R Z6256 u98 98),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3071,(R (R Z7130 u98 98) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4252 u84 84) u126 126),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1366,(R Z5266 u84 84),Z1366,Z1366⟩,⟨Z2313,(R (R Z6550 u98 98) u108 108),Z2313,Z2313⟩,⟨(R u63 Z3268 63),Z7266,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,(R (R Z7590 u98 98) u104 104),(R u65 Z115 65)⟩,⟨(R u79 Z793 79),(R Z4538 u48 48),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1508,(R Z5581 u48 48),Z1508,Z1508⟩,⟨(R u113 Z2576 113),(R Z6829 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3848,(R (R Z7724 u108 108) u116 116),(R Z299 u86 86)⟩,⟨Z1027,(R (R Z4921 u84 84) u86 86),Z1027,Z1027⟩,⟨(R u36 Z1820 36),(R Z6018 u116 116),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R (R Z6998 u98 98) u116 116),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z499,(R Z4106 u48 48),Z499,Z499⟩,⟨Z1291,(R Z5111 u48 48),Z1291,Z1291⟩,⟨Z2033,(R Z6322 u104 104),Z2033,Z2033⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7183 u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z690,(R Z4296 u86 86),Z690,Z690⟩,⟨Z1396,(R Z5316 u86 86),Z1396,Z1396⟩,⟨Z2344,(R Z6592 u116 116),Z2344,Z2344⟩,⟨Z3326,Z7296,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z162,Z3615,(R Z7633 u98 98),Z162⟩,⟨Z878,Z4628,Z878,Z878⟩,⟨Z1538,(R Z5683 u48 48),Z1538,Z1538⟩,⟨(R u36 Z2667 36),(R Z6882 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u79 Z344 79),Z3877,(R Z7758 u98 98),(R u79 Z344 79)⟩,⟨Z1081,(R (R Z4948 u48 48) u86 86),Z1081,Z1081⟩,⟨(R u36 Z1836 36),(R Z6090 u116 116),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2965,Z7040,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z545 79),Z4156,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1307,Z5190,Z1307,Z1307⟩,⟨Z2135,(R Z6456 u98 98),Z2135,Z2135⟩,⟨Z3196,(R Z7220 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z711,(R Z4354 u48 48),Z711,Z711⟩,⟨Z1412,(R Z5350 u86 86),Z1412,Z1412⟩,⟨(R u106 Z2387 106),Z6670,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3420,(R (R Z7357 u98 98) u108 108),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R Z7444 u98 98),(R u65 Z24 65)⟩,⟨(R u79 Z744 79),Z4436,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1447,(R (R Z5412 u48 48) u86 86),Z1447,Z1447⟩,⟨(R u49 Z2514 49),Z6748,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3686,(R Z7672 u104 104),(R u65 Z237 65)⟩,⟨Z934,(R Z4735 u86 86),Z934,Z934⟩,⟨(R Z1630 u24 24),(R Z5832 u48 48),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6931,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u1 Z421 1),Z4000,(R (R Z7847 u108 108) u116 116),(R u1 Z421 1)⟩,⟨(R u88 Z1228 88),(R Z5043 u48 48),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1923,Z6212,Z1923,Z1923⟩,⟨(R u63 Z3025 63),(R Z7102 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z602,(R Z4212 u84 84),Z602,Z602⟩,⟨Z1332,(R Z5232 u84 84),Z1332,Z1332⟩,⟨Z2235,(R Z6522 u116 116),Z2235,Z2235⟩,⟨(R u127 Z3253 127),Z7247,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,Z7572,(R u1 Z44 1)⟩,⟨(R u15 Z761 15),(R Z4500 u48 48),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1494,(R Z5531 u126 126),Z1494,Z1494⟩,⟨(R u113 Z2537 113),(R Z6776 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z275,Z3773,(R Z7700 u108 108),Z275⟩,⟨Z978,(R Z4855 u48 48),Z978,Z978⟩,⟨Z1765,Z5982,Z1765,Z1765⟩,⟨(R u127 Z2847 127),Z6981,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4066,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1262,(R Z5075 u86 86),Z1262,Z1262⟩,⟨Z1978,Z6272,Z1978,Z1978⟩,⟨Z3091,(R (R Z7153 u104 104) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z646 79),(R Z4259 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1375,(R (R Z5288 u48 48) u84 84),Z1375,Z1375⟩,⟨Z2321,(R Z6556 u98 98),Z2321,Z2321⟩,⟨(R u127 Z3295 127),(R Z7274 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,(R Z7596 u98 98),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4544,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1512,(R Z5586 u126 126),Z1512,Z1512⟩,⟨(R u49 Z2610 49),(R Z6836 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3859,(R (R Z7734 u98 98) u104 104),(R u15 Z308 15)⟩,⟨Z1044,(R (R Z4933 u48 48) u84 84),Z1044,Z1044⟩,⟨(R u36 Z1824 36),Z6030,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2920 49),Z7008,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4120 u126 126),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1295,Z5127,Z1295,Z1295⟩,⟨Z2040,Z6404,Z2040,Z2040⟩,⟨(R u63 Z3126 63),Z7191,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z695,(R Z4306 u86 86),Z695,Z695⟩,⟨Z1400,(R Z5327 u86 86),Z1400,Z1400⟩,⟨Z2356,(R Z6612 u108 108),Z2356,Z2356⟩,⟨Z3375,Z7332,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3619,(R Z7638 u108 108),(R Z189 u100 100)⟩,⟨Z885,(R Z4678 u48 48),Z885,Z885⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z5721 u48 48),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u49 Z2713 49),Z6902,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3881,(R (R Z7767 u98 98) u116 116),(R Z374 u24 24)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z4962 u48 48),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u36 Z1844 36),(R Z6130 u98 98),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R Z2986 u42 42),Z7045,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z556 79),Z4172,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1316,(R (R Z5196 u84 84) u86 86),Z1316,Z1316⟩,⟨(R u106 Z2181 106),Z6472,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3201 u54 54),(R Z7224 u116 116),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z717,Z4370,Z717,Z717⟩,⟨Z1418,(R (R Z5362 u86 86) u126 126),Z1418,Z1418⟩,⟨Z2401,(R (R Z6679 u108 108) u116 116),Z2401,Z2401⟩,⟨Z3437,(R (R Z7380 u104 104) u116 116),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,(R Z7458 u116 116),(R u65 Z28 65)⟩,⟨(R u79 Z748 79),(R Z4454 u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1470,(R (R Z5416 u86 86) u126 126),Z1470,Z1470⟩,⟨(R u113 Z2525 113),Z6753,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z247,Z3706,(R Z7681 u108 108),Z247⟩,⟨Z941,(R Z4764 u48 48),Z941,Z941⟩,⟨(R u88 Z1647 88),(R Z5858 u48 48),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2806,(R Z6936 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z4016,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5054,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z1931,Z6220,Z1931,Z1931⟩,⟨(R u127 Z3050 127),(R Z7115 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4236 u84 84),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1336,(R Z5236 u84 84),Z1336,Z1336⟩,⟨(R Z2240 u108 108),(R Z6538 u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3257 127),(R (R Z7252 u98 98) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3538,Z7577,(R u65 Z64 65)⟩,⟨(R u79 Z785 79),(R Z4512 u126 126),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1499,(R Z5541 u126 126),Z1499,Z1499⟩,⟨(R u49 Z2543 49),Z6809,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z286,Z3826,Z7708,Z286⟩,⟨Z985,(R Z4890 u48 48),Z985,Z985⟩,⟨Z1808,(R Z5992 u98 98),Z1808,Z1808⟩,⟨Z2855,(R Z6985 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z488,Z4074,Z488,Z488⟩,⟨Z1282,(R Z5082 u86 86),Z1282,Z1282⟩,⟨Z2015,Z6292,Z2015,Z2015⟩,⟨Z3096,(R Z7166 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z657 79),(R Z4266 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1383,(R (R Z5307 u48 48) u84 84),Z1383,Z1383⟩,⟨Z2329,(R Z6566 u98 98),Z2329,Z2329⟩,⟨(R u127 Z3299 127),Z7282,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3585,Z7604,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4592,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1516,Z5606,Z1516,Z1516⟩,⟨(R u113 Z2635 113),(R (R Z6845 u98 98) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3863,(R (R Z7741 u98 98) u104 104),(R u15 Z320 15)⟩,⟨Z1049,(R Z4937 u86 86),Z1049,Z1049⟩,⟨(R u36 Z1828 36),Z6054,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2943 113),(R Z7018 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z512,Z4130,Z512,Z512⟩,⟨Z1299,(R Z5144 u48 48),Z1299,Z1299⟩,⟨(R u36 Z2049 36),Z6416,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3139 63),Z7196,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z703,Z4320,Z703,Z703⟩,⟨Z1404,(R Z5337 u86 86),Z1404,Z1404⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6630 u104 104),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3392,Z7339,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z3639,(R Z7643 u98 98),(R (R Z193 u84 84) u100 100)⟩,⟨Z889,(R Z4692 u126 126),Z889,Z889⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5747 u48 48),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6908,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R Z379 u24 24),Z3886,(R (R Z7779 u104 104) u116 116),(R Z379 u24 24)⟩,⟨(R Z1150 u24 24),Z4980,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1885,Z6172,Z1885,Z1885⟩,⟨(R Z2990 u42 42),(R Z7050 u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z577,Z4184,Z577,Z577⟩,⟨Z1320,(R (R Z5205 u84 84) u86 86),Z1320,Z1320⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6482 u116 116),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u63 Z3233 63),(R Z7231 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z721,Z4388,Z721,Z721⟩,⟨Z1426,(R Z5371 u86 86),Z1426,Z1426⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6706 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3454,(R Z7396 u116 116),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,(R Z7429 u108 108),(R u1 Z5 1)⟩,⟨(R u15 Z728 15),Z4413,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1436,(R Z5388 u86 86),Z1436,Z1436⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6728 u116 116),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩⟩,⟨⟨(R u1 Z213 1),Z3665,Z7652,(R u1 Z213 1)⟩,⟨(R Z915 u86 86),(R Z4710 u48 48),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5803 u48 48),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2743 113),Z6917,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3978,(R (R (R Z7824 u104 104) u108 108) u116 116),(R u88 Z393 88)⟩,⟨(R u88 Z1159 88),Z5000,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1899,(R Z6194 u98 98),Z1899,Z1899⟩,⟨(R u106 Z3005 106),(R Z7058 u98 98),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z586,(R Z4194 u84 84),Z586,Z586⟩,⟨Z1325,(R Z5210 u84 84),Z1325,Z1325⟩,⟨Z2192,Z6500,Z2192,Z2192⟩,⟨(R u63 Z3241 63),Z7237,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3514,Z7478,(R u65 Z34 65)⟩,⟨(R u79 Z753 79),(R Z4468 u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1480,(R Z5460 u48 48),Z1480,Z1480⟩,⟨(R u113 Z2530 113),(R Z6761 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z263,Z3739,(R (R Z7690 u98 98) u104 104),Z263⟩,⟨(R Z965 u84 84),(R Z4796 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5870 u48 48) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2824 63),(R Z6961 u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4040,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1242,(R Z5062 u84 84),Z1242,Z1242⟩,⟨(R Z1948 u54 54),Z6248,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u127 Z3062 127),(R Z7123 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z618,(R Z4246 u84 84),Z618,Z618⟩,⟨Z1343,(R (R Z5257 u84 84) u126 126),Z1343,Z1343⟩,⟨(R u36 Z2262 36),(R (R Z6544 u98 98) u104 104),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3264,(R Z7260 u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z88,Z3557,(R Z7585 u116 116),Z88⟩,⟨(R u79 Z790 79),Z4534,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1504,(R Z5577 u48 48),Z1504,Z1504⟩,⟨(R u49 Z2551 49),(R Z6824 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3832,(R Z7718 u108 108),(R Z296 u86 86)⟩,⟨(R Z996 u24 24),(R Z4905 u86 86),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z1815 u100 100),Z6006,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z6992 u98 98),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z496,Z4098,Z496,Z496⟩,⟨Z1288,(R (R Z5087 u86 86) u126 126),Z1288,Z1288⟩,⟨(R Z2028 u104 104),(R Z6312 u98 98),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3119 u116 116),Z7177,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z671,(R Z4290 u86 86),Z671,Z671⟩,⟨Z1393,(R Z5313 u86 86),Z1393,Z1393⟩,⟨Z2341,Z6580,Z2341,Z2341⟩,⟨Z3320,(R Z7291 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3595,Z7622,(R u36 Z159 36)⟩,⟨Z875,Z4612,Z875,Z875⟩,⟨Z1527,(R Z5659 u48 48),Z1527,Z1527⟩,⟨(R u36 Z2664 36),(R (R Z6866 u104 104) u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u79 Z340 79),Z3874,(R (R (R Z7751 u98 98) u104 104) u116 116),(R u79 Z340 79)⟩,⟨(R Z1072 u86 86),(R Z4943 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u36 Z1833 36),(R Z6075 u104 104),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2955 113),(R (R Z7028 u108 108) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z539 79),Z4142,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1304,(R Z5187 u48 48),Z1304,Z1304⟩,⟨(R u106 Z2112 106),Z6450,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3165 127),(R Z7217 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z708,Z4338,Z708,Z708⟩,⟨Z1409,(R Z5343 u86 86),Z1409,Z1409⟩,⟨(R u106 Z2381 106),(R (R Z6643 u104 104) u116 116),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3412,(R Z7348 u108 108),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R Z7437 u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z741 15),Z4424,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1444 u84 84),(R Z5405 u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2509 49),(R Z6743 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3675,(R Z7662 u108 108),(R u65 Z227 65)⟩,⟨Z924,(R (R Z4718 u48 48) u126 126),Z924,Z924⟩,⟨(R Z1627 u24 24),(R (R Z5813 u48 48) u126 126),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u118 Z2791 118),(R Z6922 u98 98),(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3990,(R Z7836 u108 108),(R u1 Z414 1)⟩,⟨(R u88 Z1216 88),Z5010,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1919,Z6204,Z1919,Z1919⟩,⟨(R Z3013 u126 126),Z7098,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨Z591,(R Z4204 u84 84),Z591,Z591⟩,⟨Z1329,(R Z5222 u84 84),Z1329,Z1329⟩,⟨Z2214,(R Z6514 u108 108),Z2214,Z2214⟩,⟨(R u127 Z3250 127),(R Z7243 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,Z7569,(R u1 Z41 1)⟩,⟨Z758,Z4492,Z758,Z758⟩,⟨Z1490,Z5515,Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z6768,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z271,Z3763,Z7697,Z271⟩,⟨Z972,Z4838,Z972,Z972⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5958,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2840 127),(R Z6975 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z459,(R Z4056 u84 84),Z459,Z459⟩,⟨Z1259,(R (R Z5072 u84 84) u126 126),Z1259,Z1259⟩,⟨(R u118 Z1970 118),Z6260,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z3085,(R (R Z7132 u98 98) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z632 15),(R Z4254 u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1369,(R (R Z5267 u84 84) u126 126),Z1369,Z1369⟩,⟨Z2314,(R (R Z6551 u98 98) u108 108),Z2314,Z2314⟩,⟨(R u63 Z3269 63),(R Z7267 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R Z7591 u98 98),(R u65 Z116 65)⟩,⟨(R u79 Z794 79),(R Z4539 u48 48),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1509,(R Z5582 u48 48),Z1509,Z1509⟩,⟨Z2594,Z6830,Z2594,Z2594⟩⟩,⟨⟨Z300,Z3849,(R Z7726 u108 108),Z300⟩,⟨Z1031,(R Z4923 u84 84),Z1031,Z1031⟩,⟨(R u36 Z1821 36),(R Z6020 u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7001,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4108 u48 48),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1292,Z5113,Z1292,Z1292⟩,⟨Z2034,(R Z6330 u108 108),Z2034,Z2034⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7185 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z691,(R (R Z4298 u48 48) u86 86),Z691,Z691⟩,⟨Z1397,(R Z5318 u86 86),Z1397,Z1397⟩,⟨Z2345,Z6600,Z2345,Z2345⟩,⟨Z3327,(R Z7304 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z172,Z3616,Z7635,Z172⟩,⟨Z879,(R Z4634 u48 48),Z879,Z879⟩,⟨(R Z1547 u86 86),(R Z5694 u48 48),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2669,Z6885,Z2669,Z2669⟩⟩,⟨⟨(R u79 Z346 79),Z3878,(R (R Z7759 u98 98) u108 108),(R u79 Z346 79)⟩,⟨Z1082,(R Z4949 u86 86),Z1082,Z1082⟩,⟨(R u36 Z1837 36),Z6098,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2966,Z7041,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z550 79),Z4158,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1308,(R (R Z5193 u84 84) u86 86),Z1308,Z1308⟩,⟨(R u106 Z2168 106),Z6460,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z3198 u54 54),Z7221,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z714,(R Z4356 u48 48),Z714,Z714⟩,⟨Z1413,(R Z5352 u86 86),Z1413,Z1413⟩,⟨Z2389,Z6672,Z2389,Z2389⟩,⟨Z3432,(R (R Z7359 u98 98) u116 116),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R (R Z7446 u98 98) u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z745 79),Z4448,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1452,(R (R Z5413 u48 48) u86 86),Z1452,Z1452⟩,⟨(R u49 Z2515 49),Z6749,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3697,(R Z7673 u108 108),(R u65 Z238 65)⟩,⟨Z935,(R Z4747 u48 48),Z935,Z935⟩,⟨(R Z1631 u24 24),(R Z5833 u48 48),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6933,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u1 Z424 1),Z4002,(R Z7850 u116 116),(R u1 Z424 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5051 u48 48),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1924,(R Z6214 u108 108),Z1924,Z1924⟩,⟨(R u63 Z3037 63),(R Z7104 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z605,(R Z4230 u84 84),Z605,Z605⟩,⟨Z1333,(R Z5233 u84 84),Z1333,Z1333⟩,⟨(R Z2236 u108 108),Z6530,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3254 127),(R Z7248 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,(R Z7573 u108 108),(R u1 Z45 1)⟩,⟨(R u15 Z763 15),Z4506,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1495,Z5536,Z1495,Z1495⟩,⟨(R u113 Z2538 113),(R Z6783 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z277,Z3774,(R Z7702 u116 116),Z277⟩,⟨Z979,(R Z4858 u126 126),Z979,Z979⟩,⟨(R u36 Z1770 36),Z5984,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2849 127),(R Z6982 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4068,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1265,(R Z5077 u86 86),Z1265,Z1265⟩,⟨Z1990,(R Z6274 u108 108),Z1990,Z1990⟩,⟨Z3093,(R Z7157 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z647 79),(R Z4260 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1376,(R Z5290 u84 84),Z1376,Z1376⟩,⟨Z2326,(R (R Z6558 u98 98) u116 116),Z2326,Z2326⟩,⟨(R u127 Z3296 127),(R (R Z7275 u104 104) u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,Z7597,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4548,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1513,Z5587,Z1513,Z1513⟩,⟨(R u113 Z2632 113),(R Z6839 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3860,(R (R Z7736 u98 98) u108 108),(R u15 Z309 15)⟩,⟨Z1045,(R Z4934 u84 84),Z1045,Z1045⟩,⟨(R u36 Z1825 36),Z6032,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2921 49),(R Z7009 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4122 u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1296,(R Z5134 u48 48),Z1296,Z1296⟩,⟨(R u36 Z2042 36),Z6408,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 Z3127 63),(R Z7192 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z696,(R Z4308 u86 86),Z696,Z696⟩,⟨Z1401,(R Z5328 u86 86),Z1401,Z1401⟩,⟨Z2357,Z6616,Z2357,Z2357⟩,⟨Z3376,(R Z7333 u98 98),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3620,Z7639,(R (R Z190 u84 84) u100 100)⟩,⟨Z886,(R Z4680 u48 48),Z886,Z886⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5728 u48 48),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u49 Z2718 49),Z6905,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3882,(R Z7771 u108 108),(R Z376 u24 24)⟩,⟨(R (R Z1100 u24 24) u54 54),Z4968,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1871,(R Z6132 u98 98),Z1871,Z1871⟩,⟨Z2987,(R Z7046 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z557 79),(R Z4174 u48 48),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1317,(R (R Z5197 u84 84) u86 86),Z1317,Z1317⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6474 u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R Z3202 u54 54),Z7226,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z718,Z4374,Z718,Z718⟩,⟨Z1421,(R Z5364 u86 86),Z1421,Z1421⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6680 u108 108) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3439,(R Z7383 u108 108),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3506,Z7460,(R u65 Z29 65)⟩,⟨(R u79 Z749 79),(R Z4456 u48 48),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1471,(R (R Z5417 u86 86) u126 126),Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R Z6754 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z250,Z3716,(R Z7682 u116 116),Z250⟩,⟨Z960,(R (R Z4768 u84 84) u86 86),Z960,Z960⟩,⟨(R u88 Z1649 88),(R Z5863 u48 48),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 Z2814 63),(R Z6939 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4028,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5056 u126 126),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z1933,(R Z6222 u116 116),Z1933,Z1933⟩,⟨(R u127 Z3051 127),Z7117,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4238 u48 48) u84 84),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1338,(R (R Z5243 u48 48) u84 84),Z1338,Z1338⟩,⟨Z2241,(R Z6540 u98 98),Z2241,Z2241⟩,⟨(R u127 Z3258 127),(R (R Z7254 u98 98) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3539,Z7580,(R u65 Z66 65)⟩,⟨(R u79 Z786 79),Z4520,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1500,Z5557,Z1500,Z1500⟩,⟨(R u49 Z2544 49),Z6817,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z288,Z3828,Z7711,Z288⟩,⟨Z986,(R Z4894 u48 48),Z986,Z986⟩,⟨Z1811,Z5994,Z1811,Z1811⟩,⟨Z2859,Z6986,Z2859,Z2859⟩⟩,⟨⟨(R u106 Z489 106),Z4080,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1283,(R Z5083 u86 86),Z1283,Z1283⟩,⟨Z2016,Z6302,Z2016,Z2016⟩,⟨Z3097,(R Z7171 u116 116),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z658 79),(R Z4267 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1388,(R (R Z5308 u48 48) u84 84),Z1388,Z1388⟩,⟨Z2331,(R Z6568 u98 98),Z2331,Z2331⟩,⟨(R u127 Z3300 127),(R Z7283 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z139,Z3589,Z7611,Z139⟩,⟨(R u113 (R u65 Z853 65) 113),Z4600,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1517,(R Z5628 u48 48),Z1517,Z1517⟩,⟨(R u113 Z2636 113),(R Z6849 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3864,(R (R Z7743 u98 98) u108 108),(R u79 Z328 79)⟩,⟨Z1063,(R Z4938 u86 86),Z1063,Z1063⟩,⟨(R u36 Z1829 36),Z6058,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2946 113),(R (R Z7019 u104 104) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4134,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1300,Z5146,Z1300,Z1300⟩,⟨Z2083,Z6420,Z2083,Z2083⟩,⟨(R u63 Z3140 63),(R Z7197 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z704,Z4326,Z704,Z704⟩,⟨Z1405,(R Z5338 u86 86),Z1405,Z1405⟩,⟨(R u106 Z2375 106),(R (R Z6634 u104 104) u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3394,(R Z7340 u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z194,Z3641,(R (R Z7645 u98 98) u104 104),Z194⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4694 u48 48),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5748 u48 48),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6910 u104 104),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u88 Z382 88),(R Z3911 u86 86),(R Z7787 u108 108),(R u88 Z382 88)⟩,⟨(R Z1153 u24 24),(R Z4987 u48 48),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1891,Z6174,Z1891,Z1891⟩,⟨(R Z2991 u42 42),Z7052,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z579,(R Z4186 u126 126),Z579,Z579⟩,⟨Z1321,(R (R Z5206 u84 84) u86 86),Z1321,Z1321⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6490,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u63 Z3234 63),Z7232,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z722,Z4400,Z722,Z722⟩,⟨Z1427,(R (R Z5372 u86 86) u126 126),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6714,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3455,Z7411,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R Z7431 u116 116),(R u1 Z18 1)⟩,⟨(R u15 Z731 15),Z4415,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1439,(R (R Z5393 u48 48) u86 86),Z1439,Z1439⟩,⟨(R Z2503 u108 108),Z6731,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3666,(R Z7653 u104 104),(R u65 Z221 65)⟩,⟨Z917,(R Z4712 u48 48),Z917,Z917⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5809,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2744 113),Z6919,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3980,(R (R Z7826 u104 104) u108 108),(R u88 Z396 88)⟩,⟨(R u88 Z1161 88),(R Z5001 u126 126),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1900,(R Z6196 u98 98),Z1900,Z1900⟩,⟨Z3006,Z7095,Z3006,Z3006⟩⟩,⟨⟨Z588,(R Z4198 u84 84),Z588,Z588⟩,⟨Z1326,(R Z5211 u84 84),Z1326,Z1326⟩,⟨Z2193,Z6504,Z2193,Z2193⟩,⟨(R u63 Z3247 63),(R Z7238 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z35,Z3515,(R Z7487 u116 116),Z35⟩,⟨(R u79 Z754 79),Z4470,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1481,(R Z5504 u48 48),Z1481,Z1481⟩,⟨(R u113 Z2531 113),Z6763,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z267,Z3741,(R Z7691 u98 98),Z267⟩,⟨(R Z966 u84 84),(R Z4822 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5871 u48 48) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2826 63),Z6962,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4046 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1247,(R (R Z5069 u48 48) u84 84),Z1247,Z1247⟩,⟨(R u118 Z1958 118),Z6252,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u127 Z3063 127),(R Z7125 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4248 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1350,(R (R Z5264 u48 48) u84 84),Z1350,Z1350⟩,⟨Z2295,(R Z6546 u98 98),Z2295,Z2295⟩,⟨(R u63 Z3265 63),(R Z7262 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3561,Z7587,(R u1 Z91 1)⟩,⟨(R u79 Z791 79),Z4536,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1506,Z5579,Z1506,Z1506⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6826 u116 116),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R Z297 u86 86),Z3842,Z7722,(R Z297 u86 86)⟩,⟨Z1023,(R Z4917 u48 48),Z1023,Z1023⟩,⟨Z1817,(R Z6012 u108 108),Z1817,Z1817⟩,⟨(R Z2884 u24 24),(R (R Z6994 u98 98) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z497,Z4100,Z497,Z497⟩,⟨Z1289,Z5103,Z1289,Z1289⟩,⟨Z2029,Z6314,Z2029,Z2029⟩,⟨(R Z3120 u108 108),(R Z7178 u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z688,(R Z4292 u86 86),Z688,Z688⟩,⟨Z1394,(R Z5314 u86 86),Z1394,Z1394⟩,⟨Z2342,(R Z6584 u108 108),Z2342,Z2342⟩,⟨Z3324,Z7294,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3613,(R (R Z7624 u108 108) u116 116),(R u36 Z160 36)⟩,⟨Z876,Z4616,Z876,Z876⟩,⟨Z1529,Z5661,Z1529,Z1529⟩,⟨Z2665,(R (R Z6875 u108 108) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u79 Z341 79),Z3875,(R (R Z7753 u98 98) u104 104),(R u79 Z341 79)⟩,⟨(R Z1074 u86 86),(R Z4944 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u36 Z1834 36),Z6078,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2956 113),(R Z7035 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z543 79),Z4146,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1305,(R Z5188 u48 48),Z1305,Z1305⟩,⟨(R u106 Z2113 106),Z6452,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3166 127),Z7218,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z709,Z4348,Z709,Z709⟩,⟨Z1410,(R (R Z5348 u48 48) u86 86),Z1410,Z1410⟩,⟨Z2383,(R Z6650 u104 104),Z2383,Z2383⟩,⟨Z3417,(R Z7350 u116 116),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R Z7439 u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z742 79),Z4426,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1445 u84 84),(R Z5406 u86 86),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2510 49),(R Z6745 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3677,(R (R Z7668 u104 104) u108 108),(R u65 Z232 65)⟩,⟨Z925,(R (R Z4720 u48 48) u126 126),Z925,Z925⟩,⟨(R Z1628 u24 24),Z5814,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R u118 Z2800 118) u126 126),(R Z6925 u104 104),(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨(R u1 Z415 1),Z3994,(R (R Z7843 u108 108) u116 116),(R u1 Z415 1)⟩,⟨(R u88 Z1217 88),(R Z5011 u126 126),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1920,(R Z6206 u104 104),Z1920,Z1920⟩,⟨Z3018,(R Z7100 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z593,(R Z4206 u84 84),Z593,Z593⟩,⟨Z1330,(R Z5224 u84 84),Z1330,Z1330⟩,⟨Z2229,(R Z6516 u108 108),Z2229,Z2229⟩,⟨(R u127 Z3251 127),Z7244,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,Z7570,(R u1 Z42 1)⟩,⟨(R u15 Z759 15),Z4494,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1492,Z5521,Z1492,Z1492⟩,⟨(R u113 Z2535 113),(R Z6772 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z272,Z3765,(R Z7698 u104 104),Z272⟩,⟨Z973,(R Z4845 u48 48),Z973,Z973⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5962,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2841 127),(R Z6977 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z471,(R Z4058 u86 86),Z471,Z471⟩,⟨Z1260,(R Z5073 u86 86),Z1260,Z1260⟩,⟨(R (R Z1972 u98 98) u104 104),Z6264,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z3086,(R (R Z7134 u98 98) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z634 15),(R Z4255 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1370,(R Z5282 u84 84),Z1370,Z1370⟩,⟨Z2318,(R (R Z6552 u98 98) u108 108),Z2318,Z2318⟩,⟨(R u63 Z3271 63),(R Z7272 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,(R (R Z7592 u98 98) u108 108),(R u65 Z117 65)⟩,⟨Z810,(R Z4540 u48 48),Z810,Z810⟩,⟨Z1510,(R (R Z5583 u48 48) u126 126),Z1510,Z1510⟩,⟨(R u49 Z2597 49),(R Z6832 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3854,Z7729,(R u15 Z302 15)⟩,⟨Z1032,(R Z4924 u84 84),Z1032,Z1032⟩,⟨(R u36 Z1822 36),Z6026,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2912,(R Z7004 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u106 Z501 106),Z4114,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1293,(R Z5114 u126 126),Z1293,Z1293⟩,⟨(R u36 Z2036 36),(R Z6332 u108 108),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3124,Z7187,Z3124,Z3124⟩⟩,⟨⟨Z692,(R (R Z4300 u48 48) u86 86),Z692,Z692⟩,⟨Z1398,(R (R Z5323 u48 48) u86 86),Z1398,Z1398⟩,⟨Z2347,(R Z6604 u104 104),Z2347,Z2347⟩,⟨Z3328,Z7306,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z178,Z3617,(R Z7636 u104 104),Z178⟩,⟨Z881,(R Z4636 u48 48),Z881,Z881⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z5703 u48 48),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2700,(R Z6896 u108 108),Z2700,Z2700⟩⟩,⟨⟨Z349,Z3879,(R (R (R Z7760 u98 98) u108 108) u116 116),Z349⟩,⟨Z1084,(R Z4950 u86 86),Z1084,Z1084⟩,⟨(R u36 Z1838 36),Z6102,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2976,Z7042,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z551 79),Z4168,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1311,(R (R Z5194 u84 84) u86 86),Z1311,Z1311⟩,⟨(R u106 Z2169 106),Z6464,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3199 u54 54),(R Z7222 u108 108),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z715,(R Z4366 u126 126),Z715,Z715⟩,⟨Z1414,(R (R Z5359 u48 48) u86 86),Z1414,Z1414⟩,⟨(R u106 Z2392 106),(R Z6676 u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3434,(R Z7365 u108 108),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R (R Z7448 u98 98) u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z746 79),Z4450,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1464,(R (R (R Z5414 u48 48) u86 86) u126 126),Z1464,Z1464⟩,⟨(R u49 Z2518 49),Z6751,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3701,(R Z7678 u108 108),(R u65 Z239 65)⟩,⟨Z939,Z4749,Z939,Z939⟩,⟨(R u88 Z1643 88),(R (R Z5834 u48 48) u126 126),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z6934,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u1 Z426 1),Z4006,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5052 u48 48),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1925,(R Z6216 u108 108),Z1925,Z1925⟩,⟨(R u127 Z3045 127),Z7106,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z608,(R Z4232 u84 84),Z608,Z608⟩,⟨Z1334,(R (R Z5234 u84 84) u126 126),Z1334,Z1334⟩,⟨(R Z2237 u108 108),(R Z6534 u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3255 127),(R (R Z7250 u98 98) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3533,Z7574,(R u65 Z62 65)⟩,⟨(R u15 Z764 15),Z4508,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1496,(R Z5538 u48 48),Z1496,Z1496⟩,⟨(R u113 Z2539 113),(R Z6786 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z282,Z3794,Z7706,Z282⟩,⟨Z980,(R Z4872 u48 48),Z980,Z980⟩,⟨(R u36 Z1773 36),Z5986,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u127 Z2850 127),Z6983,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4070,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1267,(R Z5079 u86 86),Z1267,Z1267⟩,⟨Z2001,(R Z6276 u108 108),Z2001,Z2001⟩,⟨Z3094,(R Z7163 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z648 79),(R Z4262 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1381,(R (R Z5299 u48 48) u84 84),Z1381,Z1381⟩,⟨Z2327,(R (R Z6559 u98 98) u116 116),Z2327,Z2327⟩,⟨(R u127 Z3297 127),(R Z7277 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3579,Z7599,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4550 u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1514,(R Z5594 u48 48),Z1514,Z1514⟩,⟨(R u113 Z2633 113),(R (R Z6841 u98 98) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3861,(R (R Z7738 u98 98) u116 116),(R u15 Z315 15)⟩,⟨Z1046,(R Z4935 u84 84),Z1046,Z1046⟩,⟨(R u36 Z1826 36),Z6034,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2932 49),(R Z7011 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4126 u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1297,Z5136,Z1297,Z1297⟩,⟨(R u36 Z2043 36),(R Z6410 u98 98),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u63 Z3128 63),Z7193,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z697,(R (R Z4310 u86 86) u126 126),Z697,Z697⟩,⟨Z1402,(R Z5329 u86 86),Z1402,Z1402⟩,⟨Z2358,Z6626,Z2358,Z2358⟩,⟨Z3378,(R Z7336 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3632,(R Z7640 u116 116),(R (R Z191 u84 84) u100 100)⟩,⟨Z887,Z4684,Z887,Z887⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5739 u48 48),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u49 Z2719 49),Z6906,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z377 u24 24),Z3883,Z7775,(R Z377 u24 24)⟩,⟨Z1129,Z4973,Z1129,Z1129⟩,⟨Z1873,(R Z6142 u104 104),Z1873,Z1873⟩,⟨(R Z2988 u42 42),Z7047,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z562,(R Z4176 u48 48),Z562,Z562⟩,⟨Z1318,(R (R Z5200 u84 84) u86 86),Z1318,Z1318⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6476 u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R Z3203 u54 54),Z7227,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z719,Z4376,Z719,Z719⟩,⟨Z1423,(R (R Z5369 u48 48) u86 86),Z1423,Z1423⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6686 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3451,(R (R Z7389 u108 108) u116 116),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3508,(R (R Z7469 u104 104) u108 108),(R u65 Z30 65)⟩,⟨(R u79 Z750 79),Z4460,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1473,Z5429,Z1473,Z1473⟩,⟨(R u113 Z2527 113),Z6755,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z259,Z3719,Z7684,Z259⟩,⟨Z961,(R (R Z4780 u48 48) u84 84),Z961,Z961⟩,⟨(R u88 Z1650 88),(R Z5864 u48 48),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 Z2815 63),(R Z6941 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4034 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1235,(R (R Z5057 u84 84) u86 86),Z1235,Z1235⟩,⟨Z1937,Z6230,Z1937,Z1937⟩,⟨(R u127 Z3056 127),Z7119,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4239 u48 48) u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1339,(R Z5245 u84 84),Z1339,Z1339⟩,⟨(R u36 Z2250 36),(R (R Z6541 u98 98) u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3259 127),(R Z7256 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R Z7581 u104 104),(R u65 Z67 65)⟩,⟨(R u79 Z787 79),Z4522,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1501,(R Z5562 u48 48),Z1501,Z1501⟩,⟨(R u49 Z2545 49),Z6818,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z291,Z3829,(R (R Z7713 u104 104) u108 108),Z291⟩,⟨Z990,(R Z4898 u48 48),Z990,Z990⟩,⟨(R Z1812 u100 100),Z5996,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2880 u54 54),(R Z6987 u108 108),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z491,Z4086,Z491,Z491⟩,⟨Z1285,(R (R Z5084 u48 48) u86 86),Z1285,Z1285⟩,⟨(R Z2024 u104 104),Z6304,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3101,Z7173,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z659 79),(R Z4270 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1389,(R (R (R Z5309 u48 48) u84 84) u126 126),Z1389,Z1389⟩,⟨Z2338,Z6572,Z2338,Z2338⟩,⟨(R Z3316 u126 126),(R (R Z7284 u108 108) u116 116),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3591,(R (R Z7613 u104 104) u108 108),Z141⟩,⟨(R u113 (R u65 Z856 65) 113),Z4604,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1518,(R Z5639 u48 48),Z1518,Z1518⟩,⟨(R Z2645 u116 116),(R Z6851 u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u79 Z331 79),Z3866,(R (R Z7748 u98 98) u104 104),(R u79 Z331 79)⟩,⟨Z1064,(R Z4939 u86 86),Z1064,Z1064⟩,⟨(R u36 Z1830 36),(R Z6062 u98 98),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2947 113),(R Z7022 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4136,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1301,(R Z5147 u126 126),Z1301,Z1301⟩,⟨(R Z2107 u42 42),(R Z6432 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3162 127),(R Z7199 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z705,Z4328,Z705,Z705⟩,⟨Z1406,(R (R Z5339 u86 86) u126 126),Z1406,Z1406⟩,⟨Z2376,(R (R Z6635 u104 104) u108 108),Z2376,Z2376⟩,⟨Z3395,Z7342,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3652,(R Z7646 u98 98),(R u1 Z200 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4696 u48 48),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5749 u48 48) u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6911,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u88 Z385 88),Z3923,(R (R Z7788 u108 108) u116 116),(R u88 Z385 88)⟩,⟨(R Z1154 u24 24),Z4989,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1893,Z6182,Z1893,Z1893⟩,⟨(R u106 Z2994 106),Z7053,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z580,(R Z4188 u126 126),Z580,Z580⟩,⟨Z1322,(R (R (R Z5207 u84 84) u86 86) u126 126),Z1322,Z1322⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6492,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u63 Z3237 63),(R Z7233 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z723,Z4404,Z723,Z723⟩,⟨Z1430,(R Z5384 u86 86),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6715,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3456,(R Z7424 u98 98),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3465,Z7433,(R u65 Z19 65)⟩,⟨(R u15 Z732 15),(R Z4420 u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1441 u84 84),(R Z5394 u86 86),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R Z2504 u104 104),Z6735,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u65 Z225 65),Z3668,(R Z7655 u108 108),(R u65 Z225 65)⟩,⟨Z922,(R Z4714 u48 48),Z922,Z922⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5811 u48 48),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2745 113),Z6920,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z401 u104 104),(R Z3982 u84 84),(R (R Z7831 u104 104) u116 116),(R Z401 u104 104)⟩,⟨(R u88 Z1162 88),(R Z5008 u48 48),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1901,Z6200,Z1901,Z1901⟩,⟨(R u106 Z3007 106),Z7096,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z589,(R Z4200 u84 84),Z589,Z589⟩,⟨Z1327,(R (R Z5218 u48 48) u84 84),Z1327,Z1327⟩,⟨Z2198,(R Z6508 u104 104),Z2198,Z2198⟩,⟨(R u127 Z3248 127),Z7239,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,Z7567,(R u1 Z38 1)⟩,⟨(R u79 Z755 79),Z4472,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1482,Z5509,Z1482,Z1482⟩,⟨(R u113 Z2532 113),Z6764,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z268,Z3749,(R (R Z7692 u98 98) u108 108),Z268⟩,⟨(R Z967 u84 84),Z4824,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5910,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2834 127),(R Z6972 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4052,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1248,(R Z5070 u84 84),Z1248,Z1248⟩,⟨Z1959,(R Z6254 u98 98),Z1959,Z1959⟩,⟨Z3068,Z7127,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4250 u84 84) u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1364,(R Z5265 u84 84),Z1364,Z1364⟩,⟨Z2300,(R Z6548 u98 98),Z2300,Z2300⟩,⟨(R u63 Z3266 63),Z7264,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3564,(R Z7588 u98 98),(R u1 Z104 1)⟩,⟨(R u79 Z792 79),(R Z4537 u48 48),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1507,(R Z5580 u126 126),Z1507,Z1507⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6828,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R Z298 u86 86),Z3847,(R Z7723 u108 108),(R Z298 u86 86)⟩,⟨Z1025,Z4919,Z1025,Z1025⟩,⟨(R u36 Z1819 36),Z6016,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2885 u24 24) u54 54),(R (R Z6996 u98 98) u108 108),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u106 Z498 106),Z4104,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1290,Z5104,Z1290,Z1290⟩,⟨(R u36 Z2031 36),Z6316,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7181 u104 104),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z689,(R Z4294 u86 86),Z689,Z689⟩,⟨Z1395,(R Z5315 u86 86),Z1395,Z1395⟩,⟨Z2343,Z6588,Z2343,Z2343⟩,⟨Z3325,Z7295,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3614,(R Z7631 u116 116),(R u36 Z161 36)⟩,⟨Z877,(R Z4620 u126 126),Z877,Z877⟩,⟨Z1532,(R Z5662 u126 126),Z1532,Z1532⟩,⟨(R u36 Z2666 36),(R Z6877 u108 108),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u79 Z343 79),Z3876,(R (R Z7754 u98 98) u108 108),(R u79 Z343 79)⟩,⟨Z1075,(R Z4946 u86 86),Z1075,Z1075⟩,⟨(R u36 Z1835 36),(R Z6082 u108 108),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2958 113),Z7037,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z544 79),Z4148,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1306,(R (R Z5189 u48 48) u126 126),Z1306,Z1306⟩,⟨(R u106 Z2116 106),(R Z6454 u98 98),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3175 u126 126),Z7219,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z710,Z4350,Z710,Z710⟩,⟨Z1411,(R Z5349 u86 86),Z1411,Z1411⟩,⟨(R u106 Z2385 106),Z6660,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3418,(R (R Z7355 u98 98) u104 104),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R Z7441 u116 116),(R u65 Z23 65)⟩,⟨(R u79 Z743 79),Z4428,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1446 u84 84),(R Z5409 u86 86),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2511 49),Z6747,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R (R Z7670 u104 104) u116 116),(R u65 Z233 65)⟩,⟨Z926,(R Z4732 u126 126),Z926,Z926⟩,⟨Z1629,(R Z5828 u48 48),Z1629,Z1629⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),(R Z6929 u116 116),(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u1 Z420 1),Z3998,(R Z7845 u108 108),(R u1 Z420 1)⟩,⟨(R u88 Z1218 88),(R Z5032 u48 48),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1922,Z6210,Z1922,Z1922⟩,⟨(R u63 Z3024 63),Z7101,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z599,(R Z4210 u84 84),Z599,Z599⟩,⟨Z1331,(R (R Z5231 u48 48) u84 84),Z1331,Z1331⟩,⟨Z2230,Z6520,Z2230,Z2230⟩,⟨(R u127 Z3252 127),(R Z7245 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,(R Z7571 u104 104),(R u1 Z43 1)⟩,⟨(R u15 Z760 15),(R Z4498 u48 48),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1493,Z5530,Z1493,Z1493⟩,⟨(R u113 Z2536 113),(R Z6774 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z273,Z3771,Z7699,Z273⟩,⟨Z974,(R Z4848 u126 126),Z974,Z974⟩,⟨(R Z1737 u42 42),Z5968,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u127 Z2846 127),(R Z6979 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4060 u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1261,(R Z5074 u86 86),Z1261,Z1261⟩,⟨Z1977,(R Z6266 u104 104),Z1977,Z1977⟩,⟨Z3087,(R Z7140 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z645 79),(R Z4258 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1371,(R Z5283 u84 84),Z1371,Z1371⟩,⟨Z2319,(R Z6554 u98 98),Z2319,Z2319⟩,⟨(R u63 Z3273 63),(R (R Z7273 u104 104) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,(R (R Z7594 u98 98) u116 116),(R u65 Z118 65)⟩,⟨Z811,Z4542,Z811,Z811⟩,⟨Z1511,Z5584,Z1511,Z1511⟩,⟨(R u49 Z2598 49),(R Z6834 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3858,(R Z7731 u116 116),(R u15 Z305 15)⟩,⟨Z1038,(R Z4926 u84 84),Z1038,Z1038⟩,⟨(R u36 Z1823 36),Z6028,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2917 49),(R Z7006 u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z502,Z4116,Z502,Z502⟩,⟨Z1294,Z5115,Z1294,Z1294⟩,⟨(R u36 Z2037 36),(R Z6338 u116 116),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z3125 63),Z7190,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z694,(R Z4302 u86 86),Z694,Z694⟩,⟨Z1399,(R Z5324 u86 86),Z1399,Z1399⟩,⟨Z2348,Z6608,Z2348,Z2348⟩,⟨Z3357,Z7320,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3618,Z7637,(R Z188 u84 84)⟩,⟨Z882,Z4676,Z882,Z882⟩,⟨(R Z1549 u126 126),(R (R Z5704 u48 48) u126 126),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u49 Z2712 49),Z6901,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z353,Z3880,(R (R Z7762 u98 98) u108 108),Z353⟩,⟨Z1093,(R (R Z4951 u86 86) u126 126),Z1093,Z1093⟩,⟨(R u36 Z1843 36),Z6104,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2978,(R Z7043 u98 98),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z555 79),Z4170,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1315,(R (R Z5195 u84 84) u86 86),Z1315,Z1315⟩,⟨(R u106 Z2172 106),(R Z6466 u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3200,Z7223,Z3200,Z3200⟩⟩,⟨⟨Z716,(R Z4368 u126 126),Z716,Z716⟩,⟨Z1416,(R Z5361 u86 86),Z1416,Z1416⟩,⟨(R Z2398 u126 126),(R (R Z6678 u108 108) u116 116),(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3436,(R (R Z7378 u104 104) u108 108),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R (R Z7450 u98 98) u116 116),(R u65 Z27 65)⟩,⟨(R u79 Z747 79),Z4452,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1469,(R Z5415 u86 86),Z1469,Z1469⟩,⟨(R u49 Z2524 49),Z6752,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z244,Z3703,(R (R Z7679 u108 108) u116 116),Z244⟩,⟨Z940,(R Z4752 u86 86),Z940,Z940⟩,⟨(R u88 Z1646 88),(R Z5853 u48 48),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z6935,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4008,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5053 u48 48) u126 126),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1929,Z6218,Z1929,Z1929⟩,⟨(R u127 Z3049 127),Z7107,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z612,(R Z4234 u84 84),Z612,Z612⟩,⟨Z1335,(R Z5235 u84 84),Z1335,Z1335⟩,⟨(R Z2238 u108 108),(R Z6536 u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3256 127),(R Z7251 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R Z7575 u116 116),(R u65 Z63 65)⟩,⟨(R u15 Z766 15),(R Z4510 u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1497,Z5540,Z1497,Z1497⟩,⟨(R u113 Z2540 113),(R Z6790 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z284,Z3823,(R Z7707 u108 108),Z284⟩,⟨Z984,(R Z4879 u48 48),Z984,Z984⟩,⟨(R u36 Z1774 36),(R Z5990 u98 98),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u127 Z2852 127),Z6984,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z486,Z4072,Z486,Z486⟩,⟨Z1273,(R Z5080 u86 86),Z1273,Z1273⟩,⟨Z2002,Z6280,Z2002,Z2002⟩,⟨Z3095,(R (R Z7164 u108 108) u116 116),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z656 79),(R Z4263 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1382,(R Z5305 u84 84),Z1382,Z1382⟩,⟨Z2328,(R (R Z6560 u98 98) u116 116),Z2328,Z2328⟩,⟨(R u127 Z3298 127),(R Z7278 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3582,(R Z7602 u116 116),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4552 u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1515,(R Z5604 u48 48),Z1515,Z1515⟩,⟨(R u113 Z2634 113),(R (R Z6843 u98 98) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3862,(R Z7740 u98 98),(R u15 Z318 15)⟩,⟨Z1048,(R (R Z4936 u84 84) u126 126),Z1048,Z1048⟩,⟨(R u36 Z1827 36),Z6040,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2940 113),(R (R Z7017 u104 104) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z506,(R Z4128 u86 86),Z506,Z506⟩,⟨Z1298,(R Z5137 u126 126),Z1298,Z1298⟩,⟨Z2046,(R Z6412 u98 98),Z2046,Z2046⟩,⟨(R u63 Z3137 63),(R Z7195 u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z702,(R (R Z4312 u86 86) u126 126),Z702,Z702⟩,⟨Z1403,(R (R Z5336 u48 48) u86 86),Z1403,Z1403⟩,⟨Z2368,Z6628,Z2368,Z2368⟩,⟨Z3380,(R Z7338 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3637,Z7642,(R (R Z192 u84 84) u100 100)⟩,⟨Z888,Z4688,Z888,Z888⟩,⟨Z1553,(R Z5743 u48 48),Z1553,Z1553⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6907 u98 98),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z378 u24 24),Z3885,(R (R Z7777 u104 104) u108 108),(R Z378 u24 24)⟩,⟨Z1141,(R Z4975 u48 48),Z1141,Z1141⟩,⟨Z1879,(R Z6152 u108 108),Z1879,Z1879⟩,⟨(R Z2989 u42 42),(R Z7048 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z565,Z4178,Z565,Z565⟩,⟨Z1319,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1319,Z1319⟩,⟨(R (R u106 Z2185 106) u108 108),Z6480,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3232 63),(R Z7228 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z720,Z4380,Z720,Z720⟩,⟨Z1424,(R Z5370 u86 86),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6688 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3452,(R Z7391 u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3510,(R Z7470 u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z751 79),Z4464,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1478,(R Z5439 u48 48),Z1478,Z1478⟩,⟨(R u113 Z2528 113),(R Z6757 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z261,Z3733,(R Z7686 u116 116),Z261⟩,⟨Z963,(R Z4782 u84 84),Z963,Z963⟩,⟨Z1655,(R (R Z5865 u48 48) u126 126),Z1655,Z1655⟩,⟨(R u63 Z2820 63),(R Z6943 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4035 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1236,(R Z5059 u84 84),Z1236,Z1236⟩,⟨Z1942,Z6232,Z1942,Z1942⟩,⟨(R u127 Z3057 127),(R Z7121 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4240 u48 48) u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1340,(R Z5247 u84 84),Z1340,Z1340⟩,⟨(R u36 Z2251 36),(R (R Z6542 u98 98) u104 104),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3261 127),Z7257,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3553,(R Z7583 u108 108),(R u65 Z69 65)⟩,⟨(R u79 Z788 79),Z4524,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1502,Z5564,Z1502,Z1502⟩,⟨(R u49 Z2549 49),(R Z6819 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3830,(R (R Z7715 u104 104) u116 116),(R Z294 u86 86)⟩,⟨(R Z991 u24 24),(R Z4899 u48 48),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R Z1813 u100 100),Z6000,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6988,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u106 Z492 106),Z4088,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1286,(R Z5085 u86 86),Z1286,Z1286⟩,⟨(R Z2025 u104 104),Z6306,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3110,Z7175,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z660 79),(R Z4272 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1390,(R Z5310 u84 84),Z1390,Z1390⟩,⟨Z2339,(R Z6574 u104 104),Z2339,Z2339⟩,⟨Z3317,(R Z7286 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3593,(R Z7617 u104 104),(R u36 Z148 36)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4606 u48 48),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1519,(R Z5647 u48 48),Z1519,Z1519⟩,⟨Z2654,(R Z6853 u116 116),Z2654,Z2654⟩⟩,⟨⟨(R u79 Z334 79),Z3868,(R (R (R Z7749 u98 98) u104 104) u108 108),(R u79 Z334 79)⟩,⟨(R Z1070 u86 86),(R Z4940 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u36 Z1831 36),Z6068,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2952 113),Z7026,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4138,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1302,(R Z5161 u48 48),Z1302,Z1302⟩,⟨(R Z2108 u42 42),Z6436,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3163 127),Z7215,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z706,Z4334,Z706,Z706⟩,⟨Z1407,(R Z5340 u86 86),Z1407,Z1407⟩,⟨Z2378,(R (R Z6636 u104 104) u108 108),Z2378,Z2378⟩,⟨Z3397,(R Z7343 u98 98),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3658,(R (R Z7647 u98 98) u108 108),(R u1 Z201 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4704,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5750,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2738 113),(R Z6912 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z390,(R Z3958 u48 48),Z7807,Z390⟩,⟨(R u88 Z1156 88),Z4991,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1894,Z6186,Z1894,Z1894⟩,⟨Z2995,Z7056,Z2995,Z2995⟩⟩,⟨⟨Z581,(R (R Z4190 u84 84) u86 86),Z581,Z581⟩,⟨Z1323,(R Z5208 u84 84),Z1323,Z1323⟩,⟨Z2189,(R Z6494 u98 98),Z2189,Z2189⟩,⟨(R u63 Z3238 63),Z7234,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4406 u48 48),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1432,(R (R Z5386 u48 48) u86 86),Z1432,Z1432⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6719,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3458,Z7425,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28851 ok28851)
