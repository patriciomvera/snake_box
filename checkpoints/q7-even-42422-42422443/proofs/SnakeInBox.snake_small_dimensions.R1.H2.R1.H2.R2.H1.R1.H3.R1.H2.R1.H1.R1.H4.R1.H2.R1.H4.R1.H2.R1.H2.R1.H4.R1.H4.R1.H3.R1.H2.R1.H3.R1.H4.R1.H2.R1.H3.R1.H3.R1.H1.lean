import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s35051 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 846758103201513484) (lf 57349)) (node (lf 1237135) (lf 1117012567442522202) (lf 8707854105766852788298) (lf 1237135)) (node (lf 14832672909) (lf 1080969471201902644) (lf 14832672909) (lf 14832672909)) (node (lf 1974509) (lf 105015306240036) (lf 1974509) (lf 1974509))) (node (node (lf 2885902347) (lf 3277173) (lf 801722100888158228) (lf 2885902347)) (node (lf 59926403915789) (lf 8855446040869469945872) (lf 59926403915789) (lf 59926403915789)) (node (lf 999917328870719638) (lf 8855446067257749012544) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 1098971775352168490) (lf 2056315) (lf 2056315))) (node (node (lf 3422773267) (lf 1135014318682636312) (lf 108864268189732) (lf 3422773267)) (node (lf 16711688345) (lf 8265105198911463276568) (lf 16711688345) (lf 16711688345)) (node (lf 1827035) (lf 9298167939321234718810) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 122608834904134) (lf 2023663) (lf 2023663))) (node (node (lf 3959644171) (lf 981886984287633466) (lf 7305793452179133595690) (lf 3959644171)) (node (lf 1459221259480481796) (lf 123151745187884) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196222757368004680) (lf 860285394758287372) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490077) (lf 81370839941128) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3178841) (lf 765688905285812236) (lf 1204363)) (node (lf 6510092321) (lf 83572547584016) (lf 6510092321) (lf 6510092321)) (node (lf 131405532717255) (lf 16643981364) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 6980100132) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559941) (lf 3359103) (lf 801722104512135188) (lf 15944059559941)) (node (lf 1974447) (lf 900803493190008856) (lf 1974447) (lf 1974447)) (node (lf 1549304248285069336) (lf 8265105225299742343240) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 16846250171) (lf 1062954527366152242) (lf 16846250171) (lf 16846250171))) (node (node (lf 29139004497941) (lf 1134996726765027356) (lf 1098987168514752548) (lf 29139004497941)) (node (lf 138001260109995) (lf 864776894657495068) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 122604941836296) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 1099000918181838922) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129237020685) (lf 1080971125838446656) (lf 7305793456577180106802) (lf 51129237020685)) (node (lf 127008023109831) (lf 981894675969933356) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 990896930777956364) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309863) (lf 107756703236104) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 9002812825677532119052) (lf 10000375941)) (node (lf 1400995) (lf 95667175669776) (lf 1400995) (lf 1400995)) (node (lf 16175079569) (lf 119858981978166) (lf 16175079569) (lf 16175079569)) (node (lf 1135043461982863588) (lf 107758515421222) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154255887) (lf 837759150552727568) (lf 909808495569223700) (lf 3154255887)) (node (lf 133603213631667) (lf 963853888912785432) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675210) (lf 138552290541646) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719069) (lf 12819333224) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3691192343) (lf 136350381572140) (lf 990889780730806310) (lf 3691192343)) (node (lf 138551150198940) (lf 8855337961075482624028) (lf 138551150198940) (lf 138551150198940)) (node (lf 8929278100447367282850) (lf 14966816776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 1098999263142862940) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682637) (lf 1135017068199903304) (lf 909834889485434948) (lf 121506840682637)) (node (lf 7047028745) (lf 1008926169741606956) (lf 7047028745) (lf 7047028745)) (node (lf 16980517101) (lf 81370236108820) (lf 16980517101) (lf 16980517101)) (node (lf 3506485) (lf 97863514603528) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13745036271623) (lf 3178861) (lf 990868890815528972) (lf 13745036271623)) (node (lf 32438747504683) (lf 8043681215233716191248) (lf 32438747504683) (lf 32438747504683)) (node (lf 1089988771729391762) (lf 8043681241621995257920) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 860285396771553322) (lf 16712130743) (lf 16712130743))) (node (node (lf 9346855575561) (lf 89620398637080) (lf 134148203528228) (lf 9346855575561)) (node (lf 65424633159703) (lf 7896107267041817853976) (lf 65424633159703) (lf 65424633159703)) (node (lf 139103322218715) (lf 136354072559706) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056879) (lf 1004418178778546244) (lf 1056879) (lf 1056879))) (node (node (lf 1253401) (lf 131952334995508) (lf 1098987168514752550) (lf 1253401)) (node (lf 1581245) (lf 9150593952646429409308) (lf 1581245) (lf 1581245)) (node (lf 1892455) (lf 129755190755336) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 882782497342062600) (lf 3293453) (lf 3293453))) (node (node (lf 221207) (lf 14631329882) (lf 891820485338775620) (lf 221207)) (node (lf 1663173) (lf 8265042160611307880494) (lf 1663173) (lf 1663173)) (node (lf 16040943791) (lf 945837291984273428) (lf 16040943791) (lf 16040943791)) (node (lf 3440961) (lf 1062957271447273480) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548869) (lf 3260747) (lf 8707529812508821061644) (lf 548869)) (node (lf 1826959) (lf 1117015863829921888) (lf 1062964968028962898) (lf 1826959)) (node (lf 1695823) (lf 981894675969933364) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 107764957872164) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403029131) (lf 3375481) (lf 909808493555662868) (lf 10403029131)) (node (lf 1433647) (lf 9298275985030361579536) (lf 1433647) (lf 1433647)) (node (lf 6510272585) (lf 113263120072776) (lf 6510272585) (lf 6510272585)) (node (lf 8389615675) (lf 882810542271004722) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 864780749122306076) (lf 12617318436) (lf 10403094675)) (node (lf 32439015923739) (lf 9298140881439586730008) (lf 32439015923739) (lf 32439015923739)) (node (lf 8657838173) (lf 9298276029010826690656) (lf 8657838173) (lf 8657838173)) (node (lf 1958079) (lf 1004418179181199434) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 1135009371618508858) (lf 9002893906963499352106) (lf 12550643867)) (node (lf 1630279) (lf 900822184887795756) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 122608164110348) (lf 7449960523) (lf 7449960523)) (node (lf 3440927) (lf 93461307228168) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 909804095509151756) (lf 7158066364012550996100)) (node (lf 15100813469) (lf 7084252365015470014480) (lf 15100813469) (lf 15100813469)) (node (lf 1843407) (lf 1135024762163740724) (lf 1843407) (lf 1843407)) (node (lf 16309182643) (lf 134153237332004) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 990895282047385620) (lf 9887580933094851559428)) (node (lf 131954281660560) (lf 981868287690637336) (lf 131954281660560) (lf 131954281660560)) (node (lf 67626206978123) (lf 8855419050058031251528) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732019293) (lf 107764958855236) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10182836929063844724740) (lf 100060054863916) (lf 120953259130916) (lf 10182836929063844724740)) (node (lf 9224227824150620029098) (lf 1008892084880834588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925349) (lf 12818087944) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 115455701016658) (lf 17249050849) (lf 17249050849))) (node (node (lf 10478164980977407000588) (lf 1135014321366990912) (lf 9002893911361545863218) (lf 10478164980977407000588)) (node (lf 8486466154191170060422) (lf 13825065004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792478765) (lf 76972794044428) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375405) (lf 882798990016725000) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3162467) (lf 1062952875548573708) (lf 1105927)) (node (lf 10773132750418740527108) (lf 981863889644191760) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 63227757748243) (lf 8265042167208377647162) (lf 63227757748243) (lf 63227757748243)) (node (lf 138554908754148) (lf 111063492804646) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3154239495) (lf 900827137522073616) (lf 9003001981259928535060) (lf 3154239495)) (node (lf 1089973376418857106) (lf 1116976278525083672) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956382669815962) (lf 8265123242996786741326) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527069) (lf 129754989428831) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5838659591) (lf 11678277678) (lf 107764756545574) (lf 5838659591)) (node (lf 516151) (lf 8265069172313467502620) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 122608834625544) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 129757338239080) (lf 3318163) (lf 3318163))) (node (node (lf 121508719730837) (lf 981897979403911246) (lf 1098986073835339844) (lf 121508719730837)) (node (lf 58829979639883) (lf 864786790262145070) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211051) (lf 860285395295158292) (lf 7584211051) (lf 7584211051)) (node (lf 3473719) (lf 108864268189704) (lf 3473719) (lf 3473719)))) (node (node (node (lf 40133852274697) (lf 3309933) (lf 9003074034455920082956) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 9298059812248247402512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151175) (lf 9298059838636526469184) (lf 5839151175) (lf 5839151175)) (node (lf 16577781943) (lf 882798991828877354) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224996691971784716) (lf 900809545872900120) (lf 891806189405683748) (lf 1224996691971784716)) (node (lf 12282388631) (lf 9298059816646293913624) (lf 12282388631) (lf 12282388631)) (node (lf 139103053766813) (lf 138553498501216) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007711) (lf 107759119622212) (lf 1007711) (lf 1007711))) (node (node (lf 1677893641) (lf 12215148598) (lf 1099008059235991590) (lf 1677893641)) (node (lf 581699) (lf 95661001654316) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 134148203995144) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 990868890009567240) (lf 3457297) (lf 3457297))) (node (node (lf 778263) (lf 15033983072) (lf 8117513256112264724548) (lf 778263)) (node (lf 15906463941) (lf 119858445107246) (lf 15906463941) (lf 15906463941)) (node (lf 8855513644349823500462) (lf 105013293416468) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3547567) (lf 1098987168514752520) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 103363488546828) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 1117024659922944112) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339945998) (lf 13825065012) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255332435) (lf 111057050353700) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624270987) (lf 3187075) (lf 1062930883167961108) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 85772107743256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5839069209) (lf 9150512912042392404040) (lf 5839069209) (lf 5839069209)) (node (lf 8255135803) (lf 909832140035276850) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 10469269532) (lf 909834881834975268) (lf 14161207443)) (node (lf 11585104751532957843482) (lf 9150666008041444212760) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 843877) (lf 122607492390962) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 111063493050442) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627467) (lf 927848738507571264) (lf 9003001993354556440618) (lf 12550627467)) (node (lf 98531217821735768226848834) (lf 12885426220) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846266603) (lf 891789698409218060) (lf 16846266603) (lf 16846266603)) (node (lf 3178789) (lf 108856349065224) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3178845) (lf 7231889365801174908940) (lf 2483101701)) (node (lf 15100813457) (lf 8855139796094808195088) (lf 15100813457) (lf 15100813457)) (node (lf 16174932169) (lf 102266795671606) (lf 16174932169) (lf 16174932169)) (node (lf 68727597867061) (lf 122606955348006) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537246859) (lf 113260637044803) (lf 7305793440084505690132) (lf 10537246859)) (node (lf 63225610018867) (lf 7084333434206809341976) (lf 63225610018867) (lf 63225610018867)) (node (lf 104576584825608357357961242) (lf 9298167929425630068808) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619420) (lf 111063291650122) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 86321931657349) (lf 107215269134380) (lf 134148204068900) (lf 86321931657349)) (node (lf 106115557187741) (lf 7379562406379015110684) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925351) (lf 14965587976) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 1098993765584724050) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572230805) (lf 13422362691) (lf 9002920932959310135346) (lf 121506572230805)) (node (lf 57729259987013) (lf 14630469676) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792429613) (lf 1062972117002059788) (lf 68726792429613) (lf 68726792429613)) (node (lf 3408175) (lf 1062942977795899400) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 882782499758440460) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 102264245534736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12470512451469747699730) (lf 123157785346106) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147479) (lf 120959097602086) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956871) (lf 981874338628845584) (lf 93461307244580) (lf 9731956871)) (node (lf 64324987412501) (lf 7379562404179991855128) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605853) (lf 9298276019115222040654) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131228) (lf 134155385405556) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12282175639) (lf 102265520603188) (lf 129754989428774) (lf 12282175639)) (node (lf 1564855) (lf 131951865233436) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 115455096930312) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 1099008064269221996) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939732) (lf 1117005968225271886) (lf 115461338234962) (lf 8117414157133615939732)) (node (lf 12175328513094792527882) (lf 100067235512366) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960495) (lf 122608164175892) (lf 7449960495) (lf 7449960495)) (node (lf 3391803) (lf 12617318408) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205143286557491204) (lf 3408241) (lf 103364025417748) (lf 9740205143286557491204)) (node (lf 837765199679471754) (lf 117657408552976) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5839052823) (lf 117660629778496) (lf 5839052823) (lf 5839052823)) (node (lf 8121147497) (lf 1004418177033715754) (lf 8121147497) (lf 8121147497))) (node (node (lf 1187983) (lf 13087473688) (lf 1098971775351734308) (lf 1187983)) (node (lf 1581239) (lf 9150512885654113337368) (lf 1581239) (lf 1581239)) (node (lf 16980353181) (lf 8265123247394833252438) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 1062972120760156228) (lf 2105591) (lf 2105591))) (node (node (lf 10805780629) (lf 1008906383028650038) (lf 801734199140040746) (lf 10805780629)) (node (lf 1630403) (lf 900815587817930796) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1004384090159480844) (lf 16577781959) (lf 16577781959)) (node (lf 3195157) (lf 81366276538376) (lf 3195157) (lf 3195157))) (node (node (lf 1319063) (lf 16644595832) (lf 8707854102468317904964) (lf 1319063)) (node (lf 15906463885) (lf 138550143057966) (lf 15906463885) (lf 15906463885)) (node (lf 13577380161132323242088) (lf 1062930883168428052) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260741) (lf 1098999263142838280) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3227987) (lf 990868890009763852) (lf 1335429)) (node (lf 4362346521) (lf 1135043458626453624) (lf 4362346521) (lf 4362346521)) (node (lf 16040714443) (lf 14362001460) (lf 16040714443) (lf 16040714443)) (node (lf 16577896691) (lf 120959097602084) (lf 16577896691) (lf 16577896691))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 8707628896098669903892) (lf 7453250302387237781643)) (node (lf 16040452239) (lf 9297861658262689251352) (lf 16040452239) (lf 16040452239)) (node (lf 8120967193) (lf 131954818023496) (lf 8120967193) (lf 8120967193)) (node (lf 16980598971) (lf 990889780932476978) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 1008895937198424092) (lf 1098986069003108388) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 783712100559470620) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 14966128703) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 1062960569982378058) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 981890282822516800) (lf 990895284060651570) (lf 1286173)) (node (lf 118211393167559) (lf 1116998268757737516) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943787) (lf 1004413776973873164) (lf 16040943787) (lf 16040943787)) (node (lf 3309861) (lf 129749620129800) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3342685) (lf 846774595876175884) (lf 4630618117)) (node (lf 303139) (lf 9664036880) (lf 303139) (lf 303139)) (node (lf 1974473) (lf 8265042165009354391606) (lf 1974473) (lf 1974473)) (node (lf 13724936101522781798452) (lf 12616982566) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 702640716170477700) (lf 734172510832263184) (lf 9002893894868871446548) (lf 702640716170477700)) (node (lf 63225878470707) (lf 864774695634239512) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439131) (lf 119860592590926) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245757) (lf 120959098388572) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 83572884127876) (lf 1335340) (lf 1062942977795899430) (lf 83572884127876)) (node (lf 105565801365660) (lf 109961632350236) (lf 105565801365660) (lf 105565801365660)) (node (lf 1925315) (lf 97862910623752) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 122610311299164) (lf 3162371) (lf 3162371))) (node (node (lf 88521223348365) (lf 1080973872671359048) (lf 1062947375842918450) (lf 88521223348365)) (node (lf 57729259986953) (lf 16912449580) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788191944845590572) (lf 105013292859412) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522863) (lf 891810587452260360) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4765048839) (lf 3228009) (lf 8707754992490189996044) (lf 4765048839)) (node (lf 10847144912193109418018) (lf 9150449830861283524624) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 120410953375891) (lf 8265105217603160948794) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 129755190755366) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 1134996725959720976) (lf 111055640772644) (lf 13892706439)) (node (lf 1387172460461588500) (lf 8265006119719660945432) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12839492374438441861148) (lf 136353804124246) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9335178535360133824700) (lf 909834883244310596) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282159239) (lf 113260637044788) (lf 990899676335603750) (lf 12282159239)) (node (lf 175930450911294) (lf 9150548916650155622428) (lf 175930450911294) (lf 175930450911294)) (node (lf 16443613413) (lf 122610311200776) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 76968229961736) (lf 3326217) (lf 3326217))) (node (node (lf 270363) (lf 14362632278) (lf 1098999267974873180) (lf 270363)) (node (lf 15772377291) (lf 9150449847353957941294) (lf 15772377291) (lf 15772377291)) (node (lf 16175194343) (lf 891794096455729172) (lf 16175194343) (lf 16175194343)) (node (lf 3522875) (lf 909834881834975240) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2885787659) (lf 3539313) (lf 81370840072212) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 136349106503696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118211661586583) (lf 136352327729216) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259515496) (lf 122606955855914) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1204243) (lf 1080971123154092056) (lf 97863514603556) (lf 1204243)) (node (lf 2039991) (lf 123155503644696) (lf 2039991) (lf 2039991)) (node (lf 778331) (lf 9298167937122211463254) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 1004413780866187334) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 900822190994817082) (lf 990895283523780650) (lf 3959660571)) (node (lf 1459221259681833026) (lf 102258474123308) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 66528037642341) (lf 105012756004876) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326229) (lf 103364025286664) (lf 3326229) (lf 3326229))) (node (node (lf 1269911) (lf 1008923975214694486) (lf 9003074065242245660740) (lf 1269911)) (node (lf 1941725) (lf 12482723892) (lf 1941725) (lf 1941725)) (node (lf 1657395039200706664) (lf 12818104356) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3211591) (lf 666609713080860684) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 7231790286609372577804) (lf 90117)) (node (lf 1564823) (lf 1135026963804553306) (lf 1062960569982451786) (lf 1564823)) (node (lf 15906414733) (lf 927851479636181044) (lf 15906414733) (lf 15906414733)) (node (lf 2105585) (lf 122607492284452) (lf 2105585) (lf 2105585))) (node (node (lf 5033385995) (lf 3309941) (lf 103364025434132) (lf 5033385995)) (node (lf 1351104630041640972) (lf 9150593946049359642640) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1108007568553951382) (lf 9298167925027583557696) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615731) (lf 105015978377266) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570256915) (lf 89620667007004) (lf 111063291478052) (lf 5570256915)) (node (lf 2039961) (lf 8855401009271242670104) (lf 2039961) (lf 2039961)) (node (lf 1827031) (lf 9298276025712291807322) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 1062972120894373958) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 1008908582051905594) (lf 7748515309948968140842) (lf 6107389979)) (node (lf 15369576645) (lf 837769590141796396) (lf 15369576645) (lf 15369576645)) (node (lf 1925227) (lf 801717705861644300) (lf 1925227) (lf 1925227)) (node (lf 3522845) (lf 1062930883167813640) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3211609) (lf 801717702841647116) (lf 1335435)) (node (lf 10805813401) (lf 7895891089861657165840) (lf 10805813401) (lf 10805813401)) (node (lf 113813078204559) (lf 16912449588) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 14966128676) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740152582149) (lf 3383707) (lf 8707664924895688933396) (lf 24740152582149)) (node (lf 1581201) (lf 927825091356885016) (lf 1581201) (lf 1581201)) (node (lf 1794139) (lf 9150548940839411433544) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 1062972119552196658) (lf 16846119099) (lf 16846119099))) (node (node (lf 29139004465157) (lf 10939170860) (lf 111057654333476) (lf 29139004465157)) (node (lf 138001260109979) (lf 900805692213329948) (lf 138001260109979) (lf 138001260109979)) (node (lf 942115) (lf 105013292728328) (lf 942115) (lf 942115)) (node (lf 8657838145) (lf 990907373118521426) (lf 8657838145) (lf 8657838145))) (node (node (lf 10477894764999764770828) (lf 1116998271643877440) (lf 8117450195821876772914) (lf 10477894764999764770828)) (node (lf 8486466157489772093634) (lf 1008916274136809516) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941613) (lf 990868890211549196) (lf 1941613) (lf 1941613)) (node (lf 3326247) (lf 129749620146184) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 882808890453426188) (lf 13221601413)) (node (lf 1466531) (lf 900799095143563280) (lf 1466531) (lf 1466531)) (node (lf 1080987069697294480) (lf 123157516910646) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1135043461982863588) (lf 122608700391462) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301739535) (lf 864780748316999696) (lf 9002920916466635718676) (lf 5301739535)) (node (lf 837769598262853778) (lf 981868287690702872) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8191345281055680184474) (lf 8043744299713359953998) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719037) (lf 14966816872) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5838675991) (lf 136352529055788) (lf 97863514603558) (lf 5838675991)) (node (lf 138551351550108) (lf 9150485866255372320796) (lf 138551351550108) (lf 138551351550108)) (node (lf 1876069) (lf 107764957872136) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 1099000919389798492) (lf 3260675) (lf 3260675))) (node (node (lf 121508719763613) (lf 13825761358) (lf 945863686504464452) (lf 121508719763613)) (node (lf 13490512069) (lf 1080987063388209196) (lf 13490512069) (lf 13490512069)) (node (lf 16980484325) (lf 122605478920212) (lf 16980484325) (lf 16980484325)) (node (lf 3359031) (lf 1062947375842476040) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133315338247) (lf 3195245) (lf 9003001976861882023948) (lf 40133315338247)) (node (lf 58827026571307) (lf 8265042144118633463824) (lf 58827026571307) (lf 58827026571307)) (node (lf 1089990970752647314) (lf 8265042170506912530496) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 105015978311722) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143082815497) (lf 837759151089598488) (lf 801734195516096548) (lf 18143082815497)) (node (lf 11437512784544503578662) (lf 8265042148516679974936) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709890977949) (lf 138553095848026) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056863) (lf 990899676537126980) (lf 1056863) (lf 1056863))) (node (node (lf 13745439023113) (lf 138549404860468) (lf 1062960569982205990) (lf 13745439023113)) (node (lf 1581217) (lf 9298167905236374257692) (lf 1581217) (lf 1581217)) (node (lf 7449944167) (lf 129749620613128) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 891789696731021320) (lf 3326221) (lf 3326221))) (node (node (lf 221199) (lf 15033172003) (lf 8707755023276515573828) (lf 221199)) (node (lf 1810635) (lf 9150485876150976970798) (lf 1810635) (lf 1810635)) (node (lf 16040911055) (lf 1004418175557320724) (lf 16040911055) (lf 16040911055)) (node (lf 3473729) (lf 1098986069003108360) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 90119) (lf 3293515) (lf 9002677717688710758412) (lf 90119)) (node (lf 8191210140627507527822) (lf 1117015865977405536) (lf 1062970465587101788) (lf 8191210140627507527822)) (node (lf 61028197556295) (lf 1008916274136809524) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 107758515421220) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476770955) (lf 3424633) (lf 945837291111497748) (lf 11476770955)) (node (lf 25841409253391) (lf 702645108243398680) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120967255) (lf 7896134315027861192776) (lf 8120967255) (lf 8120967255)) (node (lf 8255332443) (lf 882803389875388466) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013707411) (lf 878307490923020316) (lf 129754989428772) (lf 12013707411)) (node (lf 67623924949035) (lf 8855446045267516456984) (lf 67623924949035) (lf 67623924949035)) (node (lf 6510321697) (lf 9298276037806919712880) (lf 6510321697) (lf 6510321697)) (node (lf 1827007) (lf 990902981514461258) (lf 1827007) (lf 1827007))) (node (node (lf 14698127515) (lf 900825489529700416) (lf 891806191687614506) (lf 14698127515)) (node (lf 47834058006599) (lf 12482723884) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255266891) (lf 882810539720867852) (lf 8255266891) (lf 8255266891)) (node (lf 3473695) (lf 97859890610184) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3440987) (lf 1062926485121449996) (lf 1089541)) (node (lf 10805780625) (lf 7379400270195359711248) (lf 10805780625) (lf 10805780625)) (node (lf 1974479) (lf 1008926169741606964) (lf 1974479) (lf 1974479)) (node (lf 9224480056519836713138) (lf 134148203995172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887652990688889487364) (lf 89619861889040) (lf 103364025974804) (lf 9887652990688889487364)) (node (lf 1466419) (lf 1008889885857513496) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 9150566955237920948296) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926889492573) (lf 107764756766788) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10182836931262867980292) (lf 102265520603180) (lf 1062970465587003428) (lf 10182836931262867980292)) (node (lf 9224227824150620029082) (lf 1080949679992504348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 6375637000) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 122609640210514) (lf 17249050817) (lf 17249050817))) (node (node (lf 10478164982626875768844) (lf 927851485340483656) (lf 891810589734125618) (lf 10478164982626875768844)) (node (lf 8486466157489704943750) (lf 963883575726948396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 122604942589964) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391789) (lf 891806189405683720) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 1098981672567603212) (lf 1006706695)) (node (lf 10773348927599370608674) (lf 1008885487811067920) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 63228026183699) (lf 113262180548666) (lf 63228026183699) (lf 63228026183699)) (node (lf 138555110105316) (lf 122609103093798) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5301723143) (lf 927831143100301328) (lf 1062930883168501780) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 1134990677303001112) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 8855419053356566134862) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 129757338894444) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5838921751) (lf 11677491246) (lf 108864268189734) (lf 5838921751)) (node (lf 516143) (lf 117658213859356) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 111063492804616) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 134153237332072) (lf 3326211) (lf 3326211))) (node (node (lf 121508719730829) (lf 1008919577168183374) (lf 108864268468294) (lf 121508719730829)) (node (lf 50033081278475) (lf 900815587817979950) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211047) (lf 801722103908155412) (lf 7584211047) (lf 7584211047)) (node (lf 3506487) (lf 111063291478024) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9739988966106397196292) (lf 3342701) (lf 81366410887188) (lf 9739988966106397196292)) (node (lf 90068884532266470469812234) (lf 113259361976336) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7986667603) (lf 113262583201856) (lf 7986667603) (lf 7986667603)) (node (lf 16577650871) (lf 1004410480452206634) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971784712) (lf 900827138058944536) (lf 945849385739436068) (lf 1224996691971784712)) (node (lf 16577388723) (lf 113259898847256) (lf 16577388723) (lf 16577388723)) (node (lf 16980386013) (lf 136355548954736) (lf 16980386013) (lf 16980386013)) (node (lf 909407) (lf 122608700686404) (lf 909407) (lf 909407))) (node (node (lf 2214797321) (lf 13087719478) (lf 846774597889441834) (lf 2214797321)) (node (lf 614467) (lf 819750793317302316) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 134155384815624) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 76972793364488) (lf 3490065) (lf 3490065))) (node (node (lf 778255) (lf 16107462768) (lf 945863680867319876) (lf 778255)) (node (lf 13624713357) (lf 123156980039726) (lf 13624713357) (lf 13624713357)) (node (lf 1974385) (lf 81370840555540) (lf 1974385) (lf 1974385)) (node (lf 3178821) (lf 111057654333448) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 882782497342259212) (lf 1106053)) (node (lf 4362346525) (lf 1117024662070427760) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339913230) (lf 981897974504865844) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332403) (lf 122609103093796) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476885643) (lf 3219847) (lf 1098959680723795988) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 8043483061248158040088) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120885273) (lf 117661166649416) (lf 8120885273) (lf 8120885273)) (node (lf 16980599027) (lf 1004413779524010034) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 10940022812) (lf 990899676335603748) (lf 12013756563)) (node (lf 103916399648939) (lf 9298275989428408090648) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 122608834625599) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 111057654505546) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111115) (lf 12886237248) (lf 1062942977796407338) (lf 14698111115)) (node (lf 98530627489893313900199942) (lf 963875879145439276) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726091) (lf 1004411577950584844) (lf 15906726091) (lf 15906726091)) (node (lf 3195173) (lf 115454224138248) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3244381) (lf 7305676342096147333132) (lf 4630585349)) (node (lf 15101075617) (lf 9150287701274697891856) (lf 15101075617) (lf 15101075617)) (node (lf 13893181585) (lf 7379562420672666271798) (lf 13893181585) (lf 13893181585)) (node (lf 66528306044981) (lf 97860763140134) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 86321394720901) (lf 123156241842243) (lf 8117450179329202356244) (lf 86321394720901)) (node (lf 32439150206995) (lf 95667712540696) (lf 32439150206995) (lf 32439150206995)) (node (lf 104576584825608357357895706) (lf 9150666034429723279432) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227553884) (lf 122609104027722) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 702645114753925252) (lf 109962102112300) (lf 1099008059235991588) (lf 702645114753925252)) (node (lf 139101174472891) (lf 105563585773596) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990887) (lf 105014769303560) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 1099000918718709842) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914386186381) (lf 13423370312) (lf 945853785262669874) (lf 103914386186381)) (node (lf 40136939708425) (lf 15033172012) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594314408036) (lf 1098983321835044876) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440943) (lf 1098971775351734280) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 8707745985290935238668) (lf 2617368583)) (node (lf 30239724199943) (lf 7379562399781945344016) (lf 30239724199943) (lf 30239724199943)) (node (lf 12470512453668770955282) (lf 131953878499386) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147447) (lf 122610311200806) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222795) (lf 1008895936393117712) (lf 97859890626596) (lf 11745222795)) (node (lf 64324987297813) (lf 7600923333064909127704) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057693) (lf 119861129461846) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131196) (lf 891820484734795844) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14429659287) (lf 109955995041827) (lf 134153036005414) (lf 14429659287)) (node (lf 1564847) (lf 136349911810076) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 122609640030216) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 1099008059235991647) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615939724) (lf 1117005970372755534) (lf 1098993770416734290) (lf 8117414157133615939724)) (node (lf 12175328519691862294538) (lf 102266258800686) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449927727) (lf 882810540257738772) (lf 7449927727) (lf 7449927727)) (node (lf 3440955) (lf 129754989428744) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205143287027277830) (lf 3457393) (lf 882786895388770324) (lf 9740205143287027277830)) (node (lf 1053944579064422562) (lf 119856431841296) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 65426781003847) (lf 119859653066816) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926621122665) (lf 990885382885965866) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10805715085) (lf 981891931351760920) (lf 103366038798372) (lf 10805715085)) (node (lf 12953510041) (lf 9298086838244058185752) (lf 12953510041) (lf 12953510041)) (node (lf 1135030266232520860) (lf 9150566962934502342742) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105583) (lf 1098986074036666436) (lf 2105583) (lf 2105583))) (node (node (lf 87971199107220) (lf 1080963977066709046) (lf 882808892466692138) (lf 87971199107220)) (node (lf 1663171) (lf 927837185984806956) (lf 1663171) (lf 1663171)) (node (lf 135255904018630) (lf 105012755988492) (lf 135255904018630) (lf 135255904018630)) (node (lf 3227925) (lf 81366410756104) (lf 3227925) (lf 3227925))) (node (node (lf 1319055) (lf 16912449571) (lf 9003002007648207601732) (lf 1319055)) (node (lf 1810629) (lf 8265105211006091182126) (lf 1810629) (lf 1810629)) (node (lf 1657386792662171752) (lf 1062972117538930708) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3293509) (lf 129749620686856) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 76972793561100) (lf 1138823)) (node (lf 6509830169) (lf 5756068777307456864272) (lf 6509830169) (lf 6509830169)) (node (lf 16040714439) (lf 14630469684) (lf 16040714439) (lf 16040714439)) (node (lf 16846332147) (lf 120952655151140) (lf 16846332147) (lf 16846332147))) (node (node (lf 1155085) (lf 3473789) (lf 846774596413046804) (lf 1155085)) (node (lf 1071961176664260750) (lf 783709901133545496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120770585) (lf 136352864600136) (lf 8120770585) (lf 8120770585)) (node (lf 16846315739) (lf 1004423675128807474) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 1080953531236483100) (lf 990900775847247908) (lf 1220629)) (node (lf 138001394393259) (lf 7084333436405832597532) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 134155384815679) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 1062972121162809418) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129237069845) (lf 1008911880586788928) (lf 103366039240754) (lf 51129237069845)) (node (lf 127008023060679) (lf 927851479636181036) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250187) (lf 945860934504169484) (lf 16846250187) (lf 16846250187)) (node (lf 3326245) (lf 134148203511816) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 7231925394598193938444) (lf 2483200005)) (node (lf 319523) (lf 1008885487811002384) (lf 319523) (lf 319523)) (node (lf 1646737) (lf 9150485880549023481910) (lf 1646737) (lf 1646737)) (node (lf 13724936103172250566708) (lf 12819333158) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1171471) (lf 89619861700624) (lf 891794097059708948) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 900803493190074392) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407855819) (lf 123159127523406) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180221) (lf 120958896300124) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85771907383428) (lf 119857706909740) (lf 103366038798374) (lf 85771907383428)) (node (lf 138551351550138) (lf 7896107269240841109532) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925283) (lf 122607492284424) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 1062970465587028060) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638229) (lf 1117002666804314147) (lf 1098976173398753330) (lf 103914654638229)) (node (lf 7047028805) (lf 1008923970718318636) (lf 7047028805) (lf 7047028805)) (node (lf 13429788193594314358828) (lf 81370236092436) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3162419) (lf 909824986230177800) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355835527) (lf 3260777) (lf 909804097522712588) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 9298023783451228373008) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 133605092909203) (lf 7600959383852160712768) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 129757338239014) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892968591) (lf 878287699444989976) (lf 120952453382180) (lf 13892968591)) (node (lf 1499191) (lf 9150449835259330035736) (lf 1499191) (lf 1499191)) (node (lf 1567320846287716380) (lf 138552827412566) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9445872510601273245884) (lf 1004413780731969604) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14429642887) (lf 1335348) (lf 107759119400998) (lf 14429642887)) (node (lf 1441222253865320480) (lf 8265123215508996046876) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15906676933) (lf 12818645000) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 765688905285599240) (lf 3178765) (lf 3178765))) (node (node (lf 270359) (lf 14362894422) (lf 129754989428840) (lf 270359)) (node (lf 14698504331) (lf 9298023799943902789678) (lf 14698504331) (lf 14698504331)) (node (lf 16175194319) (lf 909832138022010900) (lf 16175194319) (lf 16175194319)) (node (lf 3350935) (lf 945863679390810120) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033271307) (lf 3539315) (lf 1062930883167944724) (lf 5033271307)) (node (lf 24741897609229) (lf 138548129792016) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804116164759) (lf 138551351017536) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130805) (lf 1062954526829281322) (lf 16712130805) (lf 16712130805))) (node (node (lf 3422724115) (lf 1116982327987077144) (lf 1062947375842476068) (lf 3422724115)) (node (lf 16711606425) (lf 131951596797976) (lf 16711606425) (lf 16711606425)) (node (lf 778327) (lf 9298276023513268551766) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 1004418178912763974) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 927843788759089210) (lf 103365502369834) (lf 6107144219)) (node (lf 1459205866317692932) (lf 109955995041836) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 66528037642313) (lf 122604942049292) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424537) (lf 882786895388639240) (lf 3424537) (lf 3424537))) (node (node (lf 1269903) (lf 1008926174237950042) (lf 1062958370959196230) (lf 1269903)) (node (lf 1810573) (lf 900825483422728244) (lf 1810573) (lf 1810573)) (node (lf 16175194349) (lf 14965588004) (lf 16175194349) (lf 16175194349)) (node (lf 3227975) (lf 666609713215078412) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 7305577262904345001996) (lf 155653)) (node (lf 1826967) (lf 1080987066810892384) (lf 1098989367538286666) (lf 1826967)) (node (lf 15906611341) (lf 13422362676) (lf 15906611341) (lf 15906611341)) (node (lf 1990771) (lf 12819333156) (lf 1990771) (lf 1990771))) (node (node (lf 5033517067) (lf 3342709) (lf 882786895388786708) (lf 5033517067)) (node (lf 1351139264859291684) (lf 9298167898639304491024) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1108007568553853078) (lf 9150666030031676768320) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615723) (lf 103366039167026) (lf 8389615723) (lf 8389615723))) (node (node (lf 5570453523) (lf 89620667072540) (lf 115461338054692) (lf 5570453523)) (node (lf 136352328237208) (lf 9150548914451132366872) (lf 136352328237208) (lf 136352328237208)) (node (lf 1827023) (lf 9150666047623862812768) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 1099000917913403462) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 1080966176089964602) (lf 882798992432857130) (lf 10537361555)) (node (lf 13490495621) (lf 900819985864507436) (lf 13490495621) (lf 13490495621)) (node (lf 7315742795) (lf 1004400582834143244) (lf 7315742795) (lf 7315742795)) (node (lf 3359007) (lf 1098959680723648520) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3277145) (lf 103363488563212) (lf 1597579)) (node (lf 10805813393) (lf 8264825971336519286800) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092016033906830) (lf 1008923970718318644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 129755190755364) (lf 16846315731) (lf 16846315731))) (node (node (lf 24740957921293) (lf 3473791) (lf 882808890990297108) (lf 24740957921293)) (node (lf 1974465) (lf 10200907800) (lf 1974465) (lf 1974465)) (node (lf 51133398278219) (lf 9298122893429356281928) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 1098983324385181746) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 83417800140907063963435012) (lf 4496719916) (lf 990907372917112868) (lf 83417800140907063963435012)) (node (lf 138001260044443) (lf 927827290380206108) (lf 138001260044443) (lf 138001260044443)) (node (lf 106994141370981130044981282) (lf 81370235961352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 1004423677276291154) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164982626875818004) (lf 1116999922857476160) (lf 882803390479368242) (lf 10478164982626875818004)) (node (lf 7896134315035445444742) (lf 1117002666804314156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930667) (lf 1004423672578670604) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162411) (lf 134148203528200) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 990895281510514700) (lf 13221666949)) (node (lf 29140078338053) (lf 9664102416) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728595) (lf 105565599039546) (lf 1728595) (lf 1728595)) (node (lf 138555110105330) (lf 108864469516326) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3154239499) (lf 878307490117713936) (lf 945837292588253204) (lf 3154239499)) (node (lf 1089973376620322978) (lf 1008889885857579032) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675162) (lf 8265105228598277226574) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653501) (lf 129754989428799) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3691175955) (lf 138549404860460) (lf 1062947375842476070) (lf 3691175955)) (node (lf 532543) (lf 9298059818845317169180) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 107758515421192) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 129755190755432) (lf 3285391) (lf 3285391))) (node (node (lf 103914386137229) (lf 13826023502) (lf 107764756840516) (lf 103914386137229)) (node (lf 13490503876) (lf 1117015860944044076) (lf 13490503876) (lf 13490503876)) (node (lf 1135039063399416036) (lf 860280997248581652) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3408183) (lf 1098976173398310920) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13745036271621) (lf 3244397) (lf 1062926485121990668) (lf 13745036271621)) (node (lf 32438747488267) (lf 8855337954478412857360) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206034056095482002) (lf 8855337980866691924032) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 122608164356138) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035172900632860393480) (lf 864780748853870616) (lf 103365501861924) (lf 10035172900632860393480)) (node (lf 11437512784544503578646) (lf 8855337958876459368472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16980353243) (lf 131956428636256) (lf 16980353243) (lf 16980353243)) (node (lf 1007735) (lf 1004423676336767044) (lf 1007735) (lf 1007735))) (node (node (lf 1677910037) (lf 837769597188259894) (lf 129749620686886) (lf 1677910037)) (node (lf 2105537) (lf 9150666010240467468316) (lf 2105537) (lf 2105537)) (node (lf 7047274567) (lf 129757338238984) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 909804095508938760) (lf 3375377) (lf 3375377))) (node (node (lf 778267) (lf 15033720928) (lf 9002902928456405270596) (lf 778267)) (node (lf 1941707) (lf 113261375242286) (lf 1941707) (lf 1941707)) (node (lf 16040911023) (lf 990873288258060308) (lf 16040911023) (lf 16040911023)) (node (lf 3506497) (lf 108858631045128) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155655) (lf 3342667) (lf 76968364376076) (lf 155655)) (node (lf 1318945) (lf 1135030262339436640) (lf 1098999263142936668) (lf 1318945)) (node (lf 43435743043599) (lf 1080973869248479284) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896979) (lf 122608700391460) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624254603) (lf 3449251) (lf 990873288056291348) (lf 13624254603)) (node (lf 61026049810471) (lf 7084252369413516525592) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510272537) (lf 8043708267617806041160) (lf 6510272537) (lf 6510272537)) (node (lf 8255332411) (lf 1004410480989077554) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161191059) (lf 900809546141335580) (lf 134153036005412) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 9150593950447406153752) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12987084341976450695200) (lf 122605479125012) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 990902975072010314) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 900827140743299136) (lf 8707755008982864412714) (lf 12550627475)) (node (lf 56630687948871) (lf 900825483422728236) (lf 56630687948871) (lf 56630687948871)) (node (lf 7181262891) (lf 882782499154460684) (lf 7181262891) (lf 7181262891)) (node (lf 3490079) (lf 12616761352) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3490139) (lf 1098955282677284876) (lf 872488965)) (node (lf 12953329817) (lf 85771570872336) (lf 12953329817) (lf 12953329817)) (node (lf 1695889) (lf 1080987063388209204) (lf 1695889) (lf 1695889)) (node (lf 2007157) (lf 134155384815652) (lf 2007157) (lf 2007157))) (node (node (lf 9887652997285959254020) (lf 89620667195420) (lf 1062952876085444628) (lf 9887652997285959254020)) (node (lf 32439284441139) (lf 1116976278525018136) (lf 32439284441139) (lf 32439284441139)) (node (lf 67626072694859) (lf 8855446071655795523656) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 122608701374532) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182836931263069331460) (lf 102259078152236) (lf 1098999263142838308) (lf 10182836931263069331460)) (node (lf 9224227824150619963546) (lf 100066027552796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876163) (lf 14965571592) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 1062964973599031378) (lf 17249018097) (lf 17249018097))) (node (node (lf 86322065875085) (lf 927851487487967304) (lf 9002902918560800620594) (lf 86322065875085)) (node (lf 1646665) (lf 1008919572671741996) (lf 1646665) (lf 1646665)) (node (lf 62129722662957) (lf 1062954524816015372) (lf 62129722662957) (lf 62129722662957)) (node (lf 3457325) (lf 945849385739436040) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543577607) (lf 3228003) (lf 7305793435686459179020) (lf 1543577607)) (node (lf 10773348923200854310916) (lf 100065222246416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12470512453668972421186) (lf 8265069188806141919290) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023543) (lf 115461539381286) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 10939924496) (lf 1098959680724336660) (lf 5301985295)) (node (lf 29140480991253) (lf 100065759117336) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057755) (lf 9298167932724164952142) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 134153237921908) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10268893331) (lf 1008913530592428078) (lf 120958896275494) (lf 10268893331)) (node (lf 1581247) (lf 119857237147676) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 111057050353672) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 134148204068959) (lf 3350935) (lf 3350935))) (node (node (lf 6936696433977169445004) (lf 1008919579315667022) (lf 111063291723850) (lf 6936696433977169445004)) (node (lf 12175328519692063694914) (lf 11677368366) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211023) (lf 1004400583371014164) (lf 7584211023) (lf 7584211023)) (node (lf 3522871) (lf 115461338054664) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 765693303332306964) (lf 79791760533807327459983364)) (node (lf 102816082649227) (lf 8265069165716397735952) (lf 102816082649227) (lf 102816082649227)) (node (lf 5839151127) (lf 8043708263219759530048) (lf 5839151127) (lf 5839151127)) (node (lf 9150697582724241866934) (lf 909832139498405930) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224996691971768328) (lf 927831143637172248) (lf 990885382684229668) (lf 1224996691971768328)) (node (lf 16577388695) (lf 7896134288639582126104) (lf 16577388695) (lf 16577388695)) (node (lf 15101304989) (lf 138554572243056) (lf 15101304989) (lf 15101304989)) (node (lf 115457138689183988937637950) (lf 1062957277017636932) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330320810210796666888) (lf 963870386754863158) (lf 7231925411090868355114) (lf 10330320810210796666888)) (node (lf 680003) (lf 837765192095219756) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 860268902083624972) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 1062926485121237000) (lf 3522833) (lf 3522833))) (node (node (lf 86441664369572614215221262) (lf 16107724912) (lf 8707809066472044118084) (lf 86441664369572614215221262)) (node (lf 15906611403) (lf 131953073193006) (lf 15906611403) (lf 15906611403)) (node (lf 62129856946281) (lf 122605479460884) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195205) (lf 1062960569982205960) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 891789696731217932) (lf 1138821)) (node (lf 6509830173) (lf 1135039058432458864) (lf 6509830173) (lf 6509830173)) (node (lf 100949364644899552838074382) (lf 1008919572671742004) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7718199347) (lf 115461539381284) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 3375485) (lf 846770198366470164) (lf 13624369291)) (node (lf 11745452175) (lf 8264843990133075312664) (lf 11745452175) (lf 11745452175)) (node (lf 8120967241) (lf 119860189937736) (lf 8120967241) (lf 8120967241)) (node (lf 16980599019) (lf 1004418177570586674) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 13087506460) (lf 107759119400996) (lf 14161240211)) (node (lf 103916399648923) (lf 10469343260) (lf 103916399648923) (lf 103916399648923)) (node (lf 942181) (lf 122609103093823) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 122609103339594) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698373275) (lf 963875884313002048) (lf 9003074050948594499626) (lf 14698373275)) (node (lf 98531217785703672605851654) (lf 1008911876090232876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 909832137485139980) (lf 15906726059) (lf 15906726059)) (node (lf 3227941) (lf 120952453365768) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3277149) (lf 765688909446594572) (lf 1409392645)) (node (lf 8265006124671490523280) (lf 864770297587662864) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 16174932113) (lf 105565330604086) (lf 16174932113) (lf 16174932113)) (node (lf 13724936103172250681444) (lf 105015306240038) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537279629) (lf 131952334995523) (lf 882786897804951572) (lf 10537279629)) (node (lf 63225878454323) (lf 7895990173451506008088) (lf 63225878454323) (lf 63225878454323)) (node (lf 121510733439179) (lf 9298276015816687157320) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245805) (lf 115461338161234) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 702645114753925252) (lf 109964249595948) (lf 103365501861926) (lf 702645114753925252)) (node (lf 139100906021021) (lf 8265006121918684200988) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 93464864047112) (lf 1892515) (lf 1892515)) (node (lf 17248821441) (lf 120959097700444) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506572230797) (lf 1008916278633300040) (lf 990889781536456754) (lf 121506572230797)) (node (lf 7047028807) (lf 16107044908) (lf 7047028807) (lf 7047028807)) (node (lf 13429734148749317144620) (lf 1098955282677751820) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3457327) (lf 103366038798344) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3178857) (lf 9002893890470824935436) (lf 2617434119)) (node (lf 56628540203047) (lf 105562780467216) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438020456222074355730) (lf 136351925076026) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896983) (lf 12818645030) (lf 7986896983) (lf 7986896983))) (node (node (lf 13892706443) (lf 1080953530431176720) (lf 12616777764) (lf 13892706443)) (node (lf 1387172460461703204) (lf 105563317338136) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1567320846489067610) (lf 123159664394326) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445872513900345000124) (lf 1004411581708681284) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282159251) (lf 109962102112308) (lf 891820483057057830) (lf 12282159251)) (node (lf 1581121) (lf 138548935098396) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 120959097602056) (lf 7852564517) (lf 7852564517)) (node (lf 3260681) (lf 1099008066416705644) (lf 3260681) (lf 3260681))) (node (node (lf 8117414155484147122316) (lf 1135020366734786638) (lf 120958896373852) (lf 8117414155484147122316)) (node (lf 99740291233317385788735498) (lf 105564793733166) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 882786897200971796) (lf 7449731119) (lf 7449731119)) (node (lf 3473723) (lf 134153036005384) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205143287027277828) (lf 3482023) (lf 891794094777729044) (lf 9740205143287027277828)) (node (lf 1053937981793255562) (lf 123154966773776) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 47834326425623) (lf 123158187999296) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131113) (lf 1004423674591936554) (lf 8121131113) (lf 8121131113))) (node (node (lf 1187981) (lf 1008913529116033048) (lf 882803388063301668) (lf 1187981)) (node (lf 16711688375) (lf 117657945423896) (lf 16711688375) (lf 16711688375)) (node (lf 1826911) (lf 8855446079352376918102) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 1098986069003329604) (lf 2105567) (lf 2105567))) (node (node (lf 1269787) (lf 1135007172595253302) (lf 891816091721449514) (lf 1269787)) (node (lf 1728707) (lf 11677319212) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 76972189581324) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277077) (lf 765693303332175880) (lf 3277077) (lf 3277077))) (node (node (lf 1564833) (lf 16912769148) (lf 1062957271447568452) (lf 1564833)) (node (lf 1941701) (lf 837769590141796404) (lf 1941701) (lf 1941701)) (node (lf 1657395039200723052) (lf 1098983322371915796) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342661) (lf 134148204068872) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3293523) (lf 1062926485121433612) (lf 1204359)) (node (lf 4362346513) (lf 684626311687372816) (lf 4362346513) (lf 4362346513)) (node (lf 13893165199) (lf 15033172020) (lf 13893165199) (lf 13893165199)) (node (lf 16443662547) (lf 122610311200804) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944059559947) (lf 3506557) (lf 7231925398996240449556) (lf 15944059559947)) (node (lf 1581231) (lf 83566373732376) (lf 1581231) (lf 1581231)) (node (lf 1549304248956272712) (lf 138551887888456) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 16846315707) (lf 105015306682418) (lf 16846315707) (lf 16846315707))) (node (node (lf 29138736029715) (lf 1116982328255512604) (lf 108858631045156) (lf 29138736029715)) (node (lf 138001394393243) (lf 7379481341585722294300) (lf 138001394393243) (lf 138001394393243)) (node (lf 843843) (lf 105012755791880) (lf 843843) (lf 843843)) (node (lf 8658034753) (lf 1098989372571549770) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237069837) (lf 1008913531800387648) (lf 1062952878098710578) (lf 51129237069837)) (node (lf 118210990497927) (lf 13422362668) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250155) (lf 945832893937762316) (lf 16846250155) (lf 16846250155)) (node (lf 3162407) (lf 97859890626568) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 8117369110137863028748) (lf 4630683653)) (node (lf 352291) (lf 7084333429808762830864) (lf 352291) (lf 352291)) (node (lf 1974497) (lf 113261912113206) (lf 1974497) (lf 1974497)) (node (lf 139104933028083) (lf 14966816806) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140973579) (lf 89619861766160) (lf 8707754996888236507156) (lf 1140973579)) (node (lf 92487031319405306755432466) (lf 927825091356950552) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120410684874907) (lf 131955220676686) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067049149) (lf 122610311987292) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85772108734596) (lf 123156241842220) (lf 882803388063301670) (lf 85772108734596)) (node (lf 1135012671898730652) (lf 8043681221830785957916) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990851) (lf 12819333128) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 1062972122370768988) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682645) (lf 1117002666804314179) (lf 9003074055346641010738) (lf 121506840682645)) (node (lf 4899512329) (lf 1080981565829988396) (lf 4899512329) (lf 4899512329)) (node (lf 139104396091627) (lf 122605478903828) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375413) (lf 945853783786012680) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 8117513225325939146764) (lf 13355901063)) (node (lf 10847144912192639614982) (lf 7600959357463881646096) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1089990970954113218) (lf 109964048269376) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 134153237332006) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842263877932630150) (lf 89620398571544) (lf 6979633188) (lf 7600842263877932630150)) (node (lf 30239992635415) (lf 7600959361861928157208) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567320846489067548) (lf 123159932829786) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1056891) (lf 945863686705791044) (lf 1056891) (lf 1056891))) (node (node (lf 14429905047) (lf 119857706909748) (lf 1062957271447273510) (lf 14429905047)) (node (lf 1441222253865320480) (lf 9150566931048665137180) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16443547845) (lf 6980100104) (lf 16443547845) (lf 16443547845)) (node (lf 3195149) (lf 801717702841434120) (lf 3195149) (lf 3195149))) (node (node (lf 270351) (lf 14630469667) (lf 134153036005480) (lf 270351)) (node (lf 129207314800843) (lf 7600959373956556062766) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 909808494965243924) (lf 16175194287) (lf 16175194287)) (node (lf 3375425) (lf 990899676335603720) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2885804043) (lf 3178869) (lf 1098959680723779604) (lf 2885804043)) (node (lf 59926403964965) (lf 8265105194513416765456) (lf 59926403964965) (lf 59926403964965)) (node (lf 135804116066455) (lf 8265105220901695832128) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249018101) (lf 1062972119015325738) (lf 17249018101) (lf 17249018101))) (node (node (lf 5570207763) (lf 1116999920173121560) (lf 1098976173398310948) (lf 5570207763)) (node (lf 1581209) (lf 136349643374616) (lf 1581209) (lf 1581209)) (node (lf 778319) (lf 8855446081551400173658) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 990900776048754758) (lf 2056415) (lf 2056415))) (node (node (lf 3959644179) (lf 12483584058) (lf 1062952877561839658) (lf 3959644179)) (node (lf 11953940559313576148996) (lf 113254932578348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751488355205487820872) (lf 860280996711710732) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391773) (lf 891794094777597960) (lf 3391773) (lf 3391773))) (node (node (lf 1564827) (lf 1008926176385433690) (lf 1098987168515031110) (lf 1564827)) (node (lf 1941645) (lf 12885426228) (lf 1941645) (lf 1941645)) (node (lf 1974511) (lf 105014769303588) (lf 1974511) (lf 1974511)) (node (lf 3260743) (lf 6272559594774731063308) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 666609717644263436) (lf 286725)) (node (lf 1564815) (lf 1080987068958376032) (lf 9003074068540780544074) (lf 1564815)) (node (lf 1062970471896088716) (lf 963880277192015924) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7986913395) (lf 14966816804) (lf 7986913395) (lf 7986913395))) (node (node (lf 9597722763) (lf 3252619) (lf 891794094777745428) (lf 9597722763)) (node (lf 1351139264859291660) (lf 9150666003643397701648) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 9076798001593970114710) (lf 9298276011418640646208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 122608164421682) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 837759151358033948) (lf 120958896275492) (lf 10134659219)) (node (lf 1531963) (lf 8265123213309972791320) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 9298240000213807661152) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 945866978798223434) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 1116994973108994106) (lf 8707746001783609655338) (lf 10537361547)) (node (lf 1026930679425286276) (lf 12214255660) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742763) (lf 105015978065932) (lf 7315742763) (lf 7315742763)) (node (lf 3408159) (lf 2550431752) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335443) (lf 3359067) (lf 882782497342275596) (lf 1335443)) (node (lf 12953329821) (lf 702640710196887568) (lf 12953329821) (lf 12953329821)) (node (lf 1695945) (lf 1080981565829988404) (lf 1695945) (lf 1695945)) (node (lf 16846315699) (lf 129757338239012) (lf 16846315699) (lf 16846315699))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 909830488754569236) (lf 80999653353768227677749252)) (node (lf 1974417) (lf 963853888912719896) (lf 1974417) (lf 1974417)) (node (lf 51133398278171) (lf 8265123239698251857992) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072701) (lf 1099000916571226162) (lf 2072701) (lf 2072701))) (node (node (lf 10182728842672787832836) (lf 100066497314860) (lf 115455700910116) (lf 10182728842672787832836)) (node (lf 7010609527555859234970) (lf 10469408796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892581) (lf 122605478772744) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 115461539561554) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164982626875817996) (lf 1135012670153392192) (lf 8707746006181656166450) (lf 10478164982626875817996)) (node (lf 8486430125394151096454) (lf 1135017065582231596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722712109) (lf 105012756545548) (lf 62129722712109) (lf 62129722712109)) (node (lf 3309867) (lf 103365501861896) (lf 3309867) (lf 3309867)))) (node (node (node (lf 107762072780933) (lf 3539297) (lf 103363489103884) (lf 107762072780933)) (node (lf 55528894341157) (lf 963849490866274320) (lf 55528894341157) (lf 55528894341157)) (node (lf 50033618214931) (lf 109963645616186) (lf 50033618214931) (lf 50033618214931)) (node (lf 136355885498596) (lf 122608834625574) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5301723147) (lf 900809545336029200) (lf 990873288862040084) (lf 5301723147)) (node (lf 1089971177395601554) (lf 1080947480969248792) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029609626) (lf 9150548944137946316878) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224522429) (lf 129755191410796) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5838659603) (lf 11677319203) (lf 1098976173398310950) (lf 5838659603)) (node (lf 516155) (lf 113260167282716) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 122608700391432) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 129749620686943) (lf 3293443) (lf 3293443))) (node (node (lf 121506572181645) (lf 963883583041880142) (lf 1062957276816310340) (lf 121506572181645)) (node (lf 1663051) (lf 1135030259721961516) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1004396185324437524) (lf 1957999) (lf 1957999)) (node (lf 3424567) (lf 107764756545544) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133315338245) (lf 3260781) (lf 1098955282677825548) (lf 40133315338245)) (node (lf 58827831894059) (lf 9150485859658302554128) (lf 58827831894059) (lf 58827831894059)) (node (lf 1761367) (lf 9150485886046581620800) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 882810541734133802) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224988445433233416) (lf 878307490654584856) (lf 882798990016725028) (lf 1224988445433233416)) (node (lf 11437512784544503480342) (lf 9150485864056349065240) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832853149) (lf 136354475212896) (lf 14832853149) (lf 14832853149)) (node (lf 1007727) (lf 107764958167108) (lf 1007727) (lf 1007727))) (node (node (lf 1677910025) (lf 864791194952532022) (lf 134148204068902) (lf 1677910025)) (node (lf 565315) (lf 9298275991627431346204) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 134153237331976) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 945832893064773640) (lf 3408145) (lf 3408145))) (node (node (lf 188431) (lf 15033172035) (lf 909834883848290372) (lf 188431)) (node (lf 1663117) (lf 117659421818926) (lf 1663117) (lf 1663117)) (node (lf 16040714415) (lf 1004423673115541524) (lf 16040714415) (lf 16040714415)) (node (lf 3522881) (lf 1062958370958917640) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3359055) (lf 801717702841630732) (lf 155659)) (node (lf 2214830105) (lf 1135030264486920288) (lf 1099008059235991656) (lf 2214830105)) (node (lf 12322848423038629232654) (lf 1135017065582231604) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7986896947) (lf 111063492804644) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476787339) (lf 3539321) (lf 81370840088596) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 7379400274593406222360) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8120885321) (lf 8265069196502723313736) (lf 8120885321) (lf 8120885321)) (node (lf 8255266875) (lf 891810589130145842) (lf 8255266875) (lf 8255266875))) (node (node (lf 12013723795) (lf 927831143905607708) (lf 891820483057057828) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 9298167903037351002136) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1153045214564941984) (lf 14965792806) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105473) (lf 1004423676739420234) (lf 2105473) (lf 2105473))) (node (node (lf 14698111123) (lf 927847087293972544) (lf 909820590197129258) (lf 14698111123)) (node (lf 47834057990151) (lf 927847081589604396) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040960235) (lf 1004410478438940684) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 107756703219720) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 846770197829599244) (lf 1409359877)) (node (lf 15100813465) (lf 8264843985735028801552) (lf 15100813465) (lf 15100813465)) (node (lf 15101190345) (lf 1135030259721961524) (lf 15101190345) (lf 15101190345)) (node (lf 68727329415221) (lf 105014769303590) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 86321394720907) (lf 109962102112323) (lf 1098981673104474132) (lf 86321394720907)) (node (lf 30240126951443) (lf 1134990677302935576) (lf 30240126951443) (lf 30240126951443)) (node (lf 50033349713947) (lf 9150593976835685220424) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227619436) (lf 108864268394566) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 86321931657363) (lf 105564055535660) (lf 129749620686884) (lf 86321931657363)) (node (lf 9224227823600260169882) (lf 102265050841116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 12818104328) (lf 1876131) (lf 1876131)) (node (lf 17249018081) (lf 1062972121699680338) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186389) (lf 13422362659) (lf 909824988243640370) (lf 103914386186389)) (node (lf 4899528773) (lf 14362001452) (lf 4899528773) (lf 4899528773)) (node (lf 68727060930605) (lf 1062926485121916940) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359023) (lf 93465468026888) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 7748515293456293724172) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 7379535378184181071888) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12470404365078690807826) (lf 119859250413626) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147507) (lf 122609640030246) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956875) (lf 13087408144) (lf 9003074038853966594068) (lf 9731956875)) (node (lf 64324987412517) (lf 102264782405656) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555816989) (lf 9150666037728258162766) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104127525053) (lf 134153036005471) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10268893319) (lf 1116999921649516590) (lf 12617318438) (lf 10268893319)) (node (lf 1564859) (lf 123155772080156) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 122609103093768) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 134155384815720) (lf 3178761) (lf 3178761))) (node (node (lf 8117288054694580748428) (lf 1080977171206242382) (lf 1062960575351193674) (lf 8117288054694580748428)) (node (lf 12175256455500754599946) (lf 1008901980485484590) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584210991) (lf 105015978131476) (lf 7584210991) (lf 7584210991)) (node (lf 3359035) (lf 120958896275464) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205138888510980100) (lf 3375473) (lf 801722100888141844) (lf 9740205138888510980100)) (node (lf 129205167055019) (lf 9150512881256066826256) (lf 129205167055019) (lf 129205167055019)) (node (lf 7986667591) (lf 8265069192104676802624) (lf 7986667591) (lf 7986667591)) (node (lf 2039929) (lf 1004413778987139114) (lf 2039929) (lf 2039929))) (node (node (lf 9731956877) (lf 927848735823216664) (lf 93465468026916) (lf 9731956877)) (node (lf 1107989974220161174) (lf 8265069170114444247064) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139103322218653) (lf 138555109113976) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105595) (lf 1062957271447494724) (lf 2105595) (lf 2105595))) (node (node (lf 10268893333) (lf 981884785264377910) (lf 8117369126630537445418) (lf 10268893333)) (node (lf 1614019) (lf 864786790262095916) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 666609717040283660) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 1098955282677071880) (lf 3178773) (lf 3178773))) (node (node (lf 1319067) (lf 16643981347) (lf 990899677141106756) (lf 1319067)) (node (lf 14832722061) (lf 136351119769646) (lf 14832722061) (lf 14832722061)) (node (lf 70926084186217) (lf 1062954525352886292) (lf 70926084186217) (lf 70926084186217)) (node (lf 3227973) (lf 1062970465587003400) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 909804095509135372) (lf 1204357)) (node (lf 2214797329) (lf 1135043456478969976) (lf 2214797329) (lf 2214797329)) (node (lf 13893198023) (lf 1135020364117164084) (lf 13893198023) (lf 13893198023)) (node (lf 111830139851395719213236274) (lf 122609640030244) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13624500363) (lf 3391869) (lf 765693307493105684) (lf 13624500363)) (node (lf 16040452267) (lf 9150287705672744402968) (lf 16040452267) (lf 16040452267)) (node (lf 6510157849) (lf 123158724870216) (lf 6510157849) (lf 6510157849)) (node (lf 16980599003) (lf 990896933328093234) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 981874339434151964) (lf 1062957271447273508) (lf 14161436819)) (node (lf 138001394393267) (lf 981870486713892892) (lf 138001394393267) (lf 138001394393267)) (node (lf 827459) (lf 122610311200831) (lf 827459) (lf 827459)) (node (lf 8658067521) (lf 1062960575552520266) (lf 8658067521) (lf 8658067521))) (node (node (lf 8043618171440365453450) (lf 963877535526600768) (lf 882808893003563058) (lf 8043618171440365453450)) (node (lf 98531217821732469624815622) (lf 1080969471201902636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 909804096918732812) (lf 16040943819) (lf 16040943819)) (node (lf 3260709) (lf 6979616776) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3293533) (lf 9002776796880513089548) (lf 2483134469)) (node (lf 1335331) (lf 900799095143497744) (lf 1335331) (lf 1335331)) (node (lf 1843401) (lf 109963377180726) (lf 1843401) (lf 1843401)) (node (lf 13724918087124272316468) (lf 122607492284454) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10537246853) (lf 734170311808974864) (lf 8707745989688981749780) (lf 10537246853)) (node (lf 32439284424723) (lf 837753097467363352) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139091) (lf 117661569302606) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245789) (lf 122609640898642) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85772108734610) (lf 113260637044780) (lf 882798990016725030) (lf 85772108734610)) (node (lf 139101174472861) (lf 7600959364060951412764) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990891) (lf 105015306240008) (lf 1990891) (lf 1990891)) (node (lf 9482761497348356702400) (lf 120953259155548) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 121508719730843) (lf 1008916280780783688) (lf 9003001997752602951730) (lf 121508719730843)) (node (lf 4899528713) (lf 16643981356) (lf 4899528713) (lf 4899528713)) (node (lf 13429788193594314407980) (lf 1099000914021089292) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3506479) (lf 882803388063301640) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 891789699013197836) (lf 4764917767)) (node (lf 10846928735012479320070) (lf 8265006115321614434320) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 133605361377491) (lf 138550948364346) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896951) (lf 14966128678) (lf 7986896951) (lf 7986896951))) (node (node (lf 11745222791) (lf 1116982327450206224) (lf 107756703236132) (lf 11745222791)) (node (lf 1387172460461703188) (lf 7896071238244798824472) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1567305453124927516) (lf 131955757547606) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9445872513899808129212) (lf 909834889686761540) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429642899) (lf 109955995164724) (lf 909834881834975270) (lf 14429642899)) (node (lf 175926223028256) (lf 8265105201110486532124) (lf 175926223028256) (lf 175926223028256)) (node (lf 6778560549) (lf 120952655151112) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 666609712007053320) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615890572) (lf 14362001443) (lf 1062970470955843676) (lf 8117414157133615890572)) (node (lf 14698537163) (lf 8265006131814288850990) (lf 14698537163) (lf 14698537163)) (node (lf 16175194347) (lf 1004410478975811604) (lf 16175194347) (lf 16175194347)) (node (lf 3506491) (lf 891820483057057800) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138699) (lf 3506545) (lf 990873288056274964) (lf 1138699)) (node (lf 1053944578863022218) (lf 131951059927056) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804116164807) (lf 131954281152576) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658034793) (lf 105014769811498) (lf 8658034793) (lf 8658034793))) (node (node (lf 1319057) (lf 1080953530968047640) (lf 891810587452260388) (lf 1319057)) (node (lf 1499289) (lf 119856968712216) (lf 1499289) (lf 1499289)) (node (lf 794719) (lf 9150593984532266614870) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 1099000917779185732) (lf 2105535) (lf 2105535))) (node (node (lf 1946378259) (lf 864793393975787578) (lf 909830490230964266) (lf 1946378259)) (node (lf 1613893) (lf 100059182432300) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 122604942032908) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293461) (lf 801722100888010760) (lf 3293461) (lf 3293461))) (node (node (lf 1826977) (lf 16913031292) (lf 1098986069003403332) (lf 1826977)) (node (lf 1613965) (lf 12214255668) (lf 1613965) (lf 1613965)) (node (lf 1657395039200723048) (lf 1099000914557960212) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162439) (lf 1099008059235991560) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3342675) (lf 1098955282677268492) (lf 1335431)) (node (lf 6509830161) (lf 7084234350616960499728) (lf 6509830161) (lf 6509830161)) (node (lf 16040714383) (lf 16107044916) (lf 16040714383) (lf 16040714383)) (node (lf 16443662515) (lf 12818645028) (lf 16443662515) (lf 16443662515))) (node (node (lf 24740152582155) (lf 3539325) (lf 7305712375291212873748) (lf 24740152582155)) (node (lf 1433745) (lf 864774695634173976) (lf 1433745) (lf 1433745)) (node (lf 1549291054145536024) (lf 8043744296414825070664) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 16846250203) (lf 122607492726834) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004465171) (lf 1116999920441557020) (lf 1062958370958917668) (lf 29139004465171)) (node (lf 102816351084699) (lf 95667980976156) (lf 102816351084699) (lf 102816351084699)) (node (lf 843811) (lf 76972189384712) (lf 843811) (lf 843811)) (node (lf 8657969249) (lf 1098989367538212938) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129505521685) (lf 1080969474624847936) (lf 1098981675117740082) (lf 51129505521685)) (node (lf 127007083520135) (lf 963880277192015916) (lf 127007083520135) (lf 127007083520135)) (node (lf 15772246187) (lf 1004418175020449804) (lf 15772246187) (lf 15772246187)) (node (lf 3211559) (lf 12616777736) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 801717706465624076) (lf 4630814725)) (node (lf 417827) (lf 7379481334988652527632) (lf 417827) (lf 417827)) (node (lf 1843345) (lf 8265069186607118663734) (lf 1843345) (lf 1843345)) (node (lf 139104933028069) (lf 107764957872166) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973575) (lf 819744752043212816) (lf 9002902902068126203924) (lf 1140973575)) (node (lf 102816619585683) (lf 10200973336) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855771) (lf 136353267253326) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719085) (lf 12617318463) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237015) (lf 131952334995500) (lf 891810587452260390) (lf 1237015)) (node (lf 1135012671898730652) (lf 8265042150715703230492) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990819) (lf 12617244680) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 1098999268176199772) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638221) (lf 1117002671837872200) (lf 891820490975920196) (lf 103914654638221)) (node (lf 57729259970569) (lf 1117010363385823276) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484331) (lf 105013292875796) (lf 16980484331) (lf 16980484331)) (node (lf 3424565) (lf 990889780730806280) (lf 3424565) (lf 3424565)))) (node (node (node (lf 108861718642823) (lf 3342697) (lf 945832894541742092) (lf 108861718642823)) (node (lf 1400875) (lf 109960827043856) (lf 1400875) (lf 1400875)) (node (lf 981902380672499858) (lf 7896107289032050409536) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 134155384815654) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 107212584615960) (lf 129749620146212) (lf 1187857)) (node (lf 65424633258023) (lf 109961363914776) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101305051) (lf 131956025983066) (lf 15101305051) (lf 15101305051)) (node (lf 1056887) (lf 945863680263340100) (lf 1056887) (lf 1056887))) (node (node (lf 7896026202252887867526) (lf 123156241842228) (lf 1098986069003108390) (lf 7896026202252887867526)) (node (lf 1441222253865320480) (lf 8855446047466539712540) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 134156258156740) (lf 14966128648) (lf 134156258156740) (lf 134156258156740)) (node (lf 3244301) (lf 103363488350216) (lf 3244301) (lf 3244301))) (node (node (lf 778273) (lf 14631067738) (lf 1099008064067895404) (lf 778273)) (node (lf 8634058124478159274122) (lf 109962840309806) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 1004413777510744084) (lf 16040943823) (lf 16040943823)) (node (lf 3408193) (lf 107759119400968) (lf 3408193) (lf 3408193)))) (node (node (node (lf 5033287691) (lf 3195253) (lf 765693303332323348) (lf 5033287691)) (node (lf 59926403964941) (lf 8265123208911926280208) (lf 59926403964941) (lf 59926403964941)) (node (lf 1108007568553951430) (lf 8265123235300205346880) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140754200477940) (lf 1098983323848310826) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5570224147) (lf 1134996726496591896) (lf 107764756545572) (lf 5570224147)) (node (lf 2040001) (lf 138548666662936) (lf 2040001) (lf 2040001)) (node (lf 1843423) (lf 9150593986731289870426) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 1004423676470984774) (lf 2056383) (lf 2056383))) (node (node (lf 6107127827) (lf 963872585778118714) (lf 1098981674580869162) (lf 6107127827)) (node (lf 11953940559313576148996) (lf 426028) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960349040712) (lf 1004396184787566604) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473693) (lf 945837291111350280) (lf 3473693) (lf 3473693))) (node (node (lf 1826971) (lf 1080983768276009050) (lf 990902975675990090) (lf 1826971)) (node (lf 15906611397) (lf 1008911876090232884) (lf 15906611397) (lf 15906611397)) (node (lf 17248952557) (lf 122606955348004) (lf 17248952557) (lf 17248952557)) (node (lf 3293511) (lf 6567707499954620760076) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p35051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a361a3928ca50b0da4942522589d2489214dc35305351096282842484e309041384275848209d2139c24104e5130628084c087bf0dcc1ef464b8486192a177c35105dd11761ba845c865f0d3c1974329869e0ca2193c34f064d09de12082768587090c16142c784860b1a232c37508c9117e1ba845e87530dc41d444878a06121a242c5030909120e28184828597090c16542c584860b12164c243059109e6120827887570dc41d543a786e20e9a1d1c37107450e961b883a488c70dd4231447f8a0611fa240c5030901143e27f850e8993140426444c58a021312261c5010985131e28084c6a5f30dd497c52e584824b92920c50324814a2e121928aa637072409b477b911a1dea98cc1e303451e1e3c381ec8f8f22343e353178fe6220a98ac295011e09d2989c0d701a600a21bfc36706fd11861ba8460a623054c983530f842605e40d2530d842a211c0d287838fd21e0a985c6990651175e2ec85d70a81222e446888aa6131bc437c86d088c318a423053078a06199c1cd848488c3045c2305305878a105c1d5530386e6167c2a05301808216ea97fc4ff045e1ca4287432b869e0caa97ec22f0a1d4bee0868462a5f31404281845c857708fc15d52f786ea043423052f58d320caa979c37508c14bc62b280510b024bbe038926190ba1d5e41d87568f5f49843d752ed81820a4a975c56b0c1e0b7c292825d0e9a214a196c34f06594ba61a7869906594b9e0c481d2a5cb167c04b8276a5a34b4496f52e38a921602970c5e50bc215021bdc36706f54b7e11e807904d54b761e2841b07551e9613f87a4a5b748741e252d98936328296bc493091a124465752d5877e15241bf52d388320f7a968d2590eb54b3e0a98482a59b0d3c30d861f065d4b2e01c92c6a59307bc0fc8172a58f153c1c047a58a9e161c1b3823d00f200e413587a507011fce41d87f28eef20ec3bb52c58ab21b2c32152c38d9a1912960c7f50ef31f6c3bc52bf8a6214cc35252bd8e561b5a95dc5cf069603041484871912e226443852b98e2a0d7a95bc5cf0b5e17d21adc71706b54ad627b871f0a194ace94b87250e194ac61b885050a060eaa957c08504d11e7630580fb0c721e7415e47bb91221eea956d2ad0aaa15448fc52ada22e153488c52ab822e1192172c34905c94aa63a887ec86bf0d141af437d80660df2953c37100b6036c1d552a5891a2bfa951c7dd2543228c3d7529f907e1df644c877ca53b1c7c27b85cd08264a6e2fb9299a4c2203a94bc6950d26150294ac5970bd14a4e0f180e8a5231a5c27486d6a51f1f94421c84510850d7e110835ea51b1a440c1830e8d430d3c35085d70e194a2e3148117058d075e30c85410cba191a0eac1d503de075a938c52524e216e2944c2d101f604aa943c54b049d4a162b68059072d4a0e126806f25031e4c3a8c8930ea149fe02081c5027549f60b08070a4f71a6438652798e4e1b4293bc24d0b6e49d64328794a4e71ab42dc527190c22244424526f847200dc1408250a4db16142da526b8b0e09fc2da5269817206b40dc820aa4b71fbc432c88710c91e9692d87a4a4cf09f412647498fe61d24932c7990499200e401925b91221faa1c3c80311221e42012c025002a0e1a92bc553007a0e02929c6270d460b22924c55505a60942920c66b02ba120a91cc7970eeb21b43ba521b900622443ad413d8d2e131209bc13d002e04da2ddc08b017116de2dd85130b6d444680b81710265405e033820b02de04ca3ffc5850b711fe62a085e90c361c32033c109020e082a004c00900ce0fdc03380330062495a3cfc47d0cd91e763dd889110f9001e2b380070b021b6e92d879c80cf00cc018802d2471002606080c300ce1b6c1fb80088e7f14142f38424801300cc018800900060f9c888858507a2201439f879f000e435a36dc3f70ff11b6636c86ef0db51fe6019803122291e8e121921a8e9b1d343d1473b90761ffa033c067018600cc018802d0056002400180012482404c1b7873b203e1574929473b806200b401990132482151400480030ff20f841f99017203216141e886ad10061cec42a886110fa49242d985752499498e37685f711424986451886ea4bf224440147f78e761fda003c0070002159c12d525d8fee496e4488854a4b322443d2525787fa445a92ac0210275494e1c383e10786405c80a858507a215941ca9247a49620123fcc031005a00cc809836f0056002400183e1202e16141e888050e7e1fe492992472029206e0a9820a8e8b1d1440d525380120004928c5650729493e2c088578e7e215a926c5810a3618d2925c73f0ff149262a1855d0b0219d480f524787860e1a922c807110e2062921c36f070d4906018802d203548fe401889110c148f638985f6a477224c3cf5239a0260fd480e5237821604ea405c749101548d6448879ca467159c2c0511187ee4442918c10d027548be076922d90821da643a8768a457055c0ad8028a45305640aa8028a44f053c0a68028a44b1a5c0c584c4a447030407552218f9e228c44a435d868a0d72325c10b058d1916325852b0c89487e53c8a75091629c290ec3a9084e0eaa90dc10b0c3e0b1a90cc1f103f2074a90bc1f303f6074a126c2390499485681c9011059e412a909c041027548469089213005a00c47fc5213a4223dc401b8f56a42300bc01a803b1eb1) (ReplayFast.packedGroup 6 0x1312a03c81110815016156928ca8070ab4187540182160b0a9ffc15d09094ff60a98484a5ab4b5435853fb85ca1f3442952eb8e2a4baa9f8c26125764fc418853f98cb20b921edc3db27ef064c26353d18b9a1d943b5880f10ee4f429fac713042216bc9f9c0a525111e0e3c181a6a7e31f443d8533f8b5e4cfa9f7c04f0ace4ada9f6c04101714e9642b884a8823104c2088565274a0f4a9f5c7630fe91e9e135804f0e8e1e9a0bbc11f02ed1d064038740a7d316049f3c8570fd94f962b883a8a6971a5c9a553e3853e09d29f0c5290a6e191a9afc27504e2167c9af489990e222629efc69504ed4f76414883ea7b70d740d393d98f021f929ebc0c301d14de69bc837ea7ab1ebc2fa53d3830a061c01453d188260ed42fb53cf8316074a9e6c61d25ed4f2e3b4878aa79321bc2fa53c78e6a143a9e2c18925d14f0e2ae8646a75b173c0608815101e1db43dc886f27594f062e780c1107a2104950876910e64eb695d93ad01d14efe37886f90dad4ef62dc93bb8ec621aa9dcc7290d321b5a9dbc6630e194ed62ea8410a767188c38653b18baa0a429d7c22725cd4eb613f85f4a75716049d4c8570f254e9e3058848a74b202c3c653a38e721e4412853a18182173c944539fa64603a29cec0c101d14e6e380829aa733134c38a850ca72f05e43448310a72b165413953938aba490a40dc50310354e4638b938f86ba1acc9c6c87b0fbd4e2e098812f00514e264098850a70f01a4075475d815a160442b875ca70b1a5c9c1c18b26954e06110928ea6ff173c9b1537d90ae218a9bbc0a526ed4d8e3909362a6f7093c9bcc79b0fe94dde060826101d24aec9bad2a10ec94dce0668412a6e316bc944536f89a64a7a9b6c21309a64a3a9b5c6a3099105de0bb81a4a53f0854052931d253e21040f1876901d14cd62e69334a6d3030c20983b90bed4d9e060936586ba4cec0745363a6864d8699785f4a6bf0654263535d8efa1e1a3c1c783113d4d6e0c1869106214cf695087cf267a0a429acc1a7260a03a29abc18309654d560f9820102e54bae975850ca5274a4c0d35353a6760d729a8c18b098d4d3e2e68410a69b05ec268868709654d2e1eb84c6a69349d42dc529f842a4a7a99fc713267e4c72995c6891132173c130886f25421f3c9958290a68f0f5c9a2c1950d46131a2fcc701090917ce2fc86e10be54d0e1099340a67f20fc420887b10e64cfa9a0c72106b94cfe35986e70be94cf63738310a6771dac3f253398f5a1f8a99bc72306b94a7e98e929f034d4a3e391835d251e143299ac0c308214cce43985f6a66317341c58412a65f1f9c43c532d8e721faa995c1e306214ca62869327908621da992d28701d54c8e4078764a643175414953058ed21dfa978c7450fe14bb634384b090e321c435952eb8d664b5643d883ea5a74c7491680eaa58f02d40e752b78e8e1e32917d22f26394abe0f68850a51303a42fa92878eda21e2941c399090949ce06180eaa4d3045c31482c8a4a3004c00e813aa49b1ac42a686b2a4930104934521d86e64c12454c37325a5229e2a3924c914b08ec97548a387724bc23cec23f0f392286018928291331c4c95b48978a9a49ca449c03325a922461a592ec86b70d141ad488d86ce4b1a1bec36706f9221e2c692ae91030da4928487580764922422c239250d20ee01e9288849308e4124429186960a42135c23d04d509a611e826887ab0dac1ea482d843a488a286c4f70a190e461b48390872f0da41cb42e786920b9a12ec23b04b9096611d825884b708ec12d42578476095a149c34b05250a3e1a5828e87a30dac1e842e386920b8a186c3470619093e11c824e849708e412542518472094215ec23f05790d661a2835886af0d141ab47e986e248721bcc36706f10e061b3838088a30db4228439386d20e4a1cac369072911361b6844c88ab0db422a444f86da113a259c4f90965104627e84108f131fa43c447e78fd21f9a3ecc7e90fb11f363f487cc8f731fa43dc476d8fd21db20f6c84503d91e0642287809027211440947db908a20b23b5c8450ed500463ed80108f371f6c3cd47638fb61d8a3acc7db0eb11d1e41d8746906f20ec41b476190761d8240ec83b103921ce43a8872902321d440847b590ea1ed23d6c8750f591efe44687be90f7226444b4829913220a23e8c8990fa11eae44c87aa909f228c427474b91461d2a413c8a3104d203e451880e8f9f228c3e747c391461f0a436c86d110120d64368834904b21b44124833910e20ca403c887100d1d7e443875e9047224c41148499122212239cc8910e71205e44888168ddb2294376485391521bb2428c8a70dd9213e45086ec8c2f21ec30b4525909e1492426c84d0a49212e425852490932124292478f90a614923c6c8510a4907b63c681ec8f171e2c0f647898f1e07b23c2c78903d91d2e3c281ec80231d2c00847478e8e00423a1c74300211d063a080108e7b1cf400847398e72004298fc41707bd0c3e1a3830e86230d1c18844b189f212c2207c4fd081d105627e8414882713f420943cf86d60f3a1e9c36b07a50f361b583cc88a70db4229531584824c52985c34f261504f6280813ca5fb13fc97e52cf8a064b3a981c24126054bd61a792f4a5f70dd497d531d843e4ad21afc72306bd4aae31492aaa4af0d9c92b526f8aa249ba929c24324a5)) (q (ReplayFast.packedGroup 6 0xd3c1a8835305a60b0c16280210a6e187c13c8db31cfe5474126827d29623d42a8ece5d0f313b5e155834f06a23b5ca0094e105a6374a76bce451dba0db46c58d2f0ace08ec1a7835106a60b0ca0082c50042374c3028537007609e44228e670f2221242c3858d1dda0fc476b54df869e0d4c2ca94deaa3703d4a4a551985020932a8bc587112d545603d84a507a5544e1df837eaa2349d42da550f877253aaa6cc5b529b221aaa86c0ad09a21ffaa85c06f24c215faa84cd8b04f6399aa83ce6704fa0ff4776550580f60f42a6bc5870b0a39dca6b8f10aa0735f4a6b8d94aa0302b49dd87fea9ff004c92154fd8076532c69154fb8c3a1502a7cc53704f153de07d80fd1c02391470a54f580f201ec73394d71dad53ce019837f255201baa78d4f10a96152470454f19dce155c70f47858f8e1e12a77c1050e7153b6a3e87af112153ae0288070a9d314dc32154e78d965272a72c013003a04e2a71c6cb0c914de69bc824ea9c30d3c1a88ef31b7e3a22a6fc08b04f1537603c80aaa9b7215c2bf54d98f360932a6bc34f06a653562cf809704f1534e2498580a74b4e942c054d18b0e2122a67c2cd108953362c683d0a99700c40178db8a9931ce43c8824ea98f12646784e558a8e0b4472a54c58a964eac42254c3891a33faa60c555297f0b3c12754bda5020932a5dc5470cea228aa5cc4fd019a07b2a5bd24b0e79394607d82cd1ca139563058e54a96b15547a554b38e8e1e62a58c353069a180407a82a8a6f74dec1c054af8f36093aa56d3d9034952ae03d94a98f321d8405654a188d233621c8c56507215216042858d07a5520603d80ac9cbb1fcc1c04e598d9a0cfa72ac6750c6d392624984509c8b0d3c1a88e3f822e18a41654e3b9c7e02aa71ac34f06a6526a717c34f06a64e526fcc1c5067136fe30f82c49a5f34bc6fc4d7980f202b2697d4811c6a39141668dbf1c76521469783031caa152c09b81c51af200dc1268e2f1c7f1d7c3ca4e2f869e0d4c0cc81c51af202b403b807900f638bc724859f04f134bea4294811c6a39141678e5d1c7634bc0188e3f0f3209342a894a91cb15216a408e351c8a0b3c72e8e3b059a36fc1a7834d06720cec0e286cb290938fe69780310eae1fcca508e3f0aae529aa50d4811c6a39141668dbf069a0d441828d2f006205841678e5d008a1574a509242a9531b2c32254a7877a0dfa722ce550a96391471f94a5807e21143cc87f329470eec1bf549f838e484a726c6c90c8939166978e4d075a39542a58351069a00c442287990f261d5c42b8e450cde0c140b0949e9c8b0eb42c085651c8952861d6949f80e20144722c3c31c8952761a7834d0675526e04582709ca304a491c88449c9b0d341a88e4d060a07d40fe949b24860fcc02280431ca2073c6df8d7903422c9aa4dc6f70e0a157433f4e4d9caa05841818d2f006221143cc8777293639742ae86450c8e490c30e8045008639346df8d7901fa04940d08e3b0d9a3942a4dce55060619d46105499877215940288396a92f48e4127549586a60d3415454938c2a04142285491821a04e2a47cac5291b2b0c2668acaa9030d3c1a8834d058a0b0ca00861f01f236fc72e82d30076155412787990f2e1ddc43681292902522e0b094898cde0c12a43c86d0f2d521672c82811af1520e365833aa9030d3c1a882c50c0a187c31b8e5ca8ff187497d547d8b9e17d2a3dc14b0cb20ab4172835b0f861f72a3cc72128ef08749b25475807e1d241bc547388b6121a9d9c627276551c634486b2a8df1bc424253b5819a4ed29ccc15302e54b5626686870e2a085496a9398a8db02d411281d2a8d701c4940824ea8d3013c019807128cf4aa41bd40d1832a1a8c26240cf819e034401454658e5e516aa31c17928c31a24187545f8cd20bbaa2ec715099a1432a2dc2290a1d516640a94578fce0d7aa2ac21f27ad514e1309396a8a31f1c3e9544f8be2513643986eca883155c1bf52d98b9a17d296bc8730efd33ee2688ce885cf050432982e699ef124c66a4b0d99ee2c34571848f160133de96b92d919ed32d65e28ba309362aaa582d44115f92b865828ae0952f125c24a8a96962f13342698b16994b33ec652848b1956133465a4ca59676134c6524cfb892a122467984cd19f52c1624b8b04a8971734427544982ba121a975c4cd1531328e34392ea95c35124651849915c15126245848d15cd2c1624a84891609511e0c281cc82230454088820aa88b074c973818704ed510e24b8c9aa883125456f543f84320d6aa1ec34f0312082aa1dc189065950e60c583d9098d50c61309430a66f08843ee9336a62f4c5c31a53f982964fe2a1bc26126b550d60dd8066a867011409c5431855a45aaa17c31128560d72a16c22104c21a440c19337062250ae3e887dea853022c9e253e9a7d20dfa9e2c59504e94e1619a93c4a6af1a449ab47ad89ca4e123d4c261050e1ea43d692a10fc60a44370835ca84f062497a54258c3e191aa11c3db032a4d7c19654218d224fc29e4c84f27914a4e108876b0f024a4aa0fc0c3042250769cc922da45a03a2a0dc14b0cb207b43e582e4a8331d1422953cba79603a2a04d409031e0b0aa0bc5590c855056027825ca8134a2ca0482c4a827167413b54118242083c0d2540f842a4e62a06c6870d65502e08582c924a618a426254098c4e) (q (ReplayFast.packedGroup 6 0x13fc2818a231cba132c761836118e24e0466a4e5d8bd63ce4ab983fd07ee0f9c7a48eeb1e2a153cab885852af255dc2d98e5d10d155e627f850319a955ce27f850319aa36ac79c85032aee55cc2e08f4916062ebaabbc5030a0255d62668cd2aae7140c66d5571807e388a960d2c1024d4cce24f882390461fb263ed5651e552ef639085cd043a2eae56b835c97271c7c98e8aeda64e17da511ca2309fe140c2828aed177a2eec5d5871f0b9a17dc43c87e706be0bf45c94aed94462bb47a48b031b5603d41fb8eeb0a9e141427f8443075a357c7118e5700620df402792a92add2c0e1408e2295db140c2d182fd19ae13fc28185f310f21f9c5768c7d16031c841ac4aed8a060d7c6384a238a06288c5534ad7a6661f8a511ce230a0613fc580850515da288c58185cd0e3e17dc43c87e706be2b5c55ac3611d85288e15282a705422b5c5118ab50e4608841ae80c30fca1f743b592a1273a09ec9d8556f89fe1414038806b2abb0eb406f8442a71b08843918687099a0d6c9c686b0aab736ac2a4955b2aba55bc1bf85a30fea1fb442b87590fd648d46908dab0cee35ec2b3804f04b615fc038806f0182173c0b59288aadf00fc6bb555d9b56556c2a4955d10ba1fcc1bc556d821a1192ab5c5eb0b8955a62498c24aacf140c2809562aacb187497c5563821a117aab0c3752555557e169824eaabb15246bd85670b02556e1df8d2089df1ca4277945aaab32d542668b4caaaf1a8c0ca832ca71f1c5c343938eaaab1614a92c54f2a494bae309868905792a4e54992eb152949ee393927aaaa74f9c2bf55458eee2074aa2555180b2096aaa7c25b04ba174432993fa90eb0a0443a554d8fa20c3a7c5c27b1f613dde7bb82cf05a23dc27bbcf7705a63e2aaa5c52108a5552629b8276aa8f03f40d084a51af2114c40b875aa4cb1d8493255459c9204a2aa1c6750c6949de3569276aa831a5c260553f8a960932a9ed3a90499099e13382bc814f0184053553b80f602aaa9ccffb2a67159c027825aaa0701ec2c283d0a5bf161c13f92dea9931a6436954838ace5052a24c565077216029bdd23b0e793a9633594489cb300dc0188f609adb155c01f86ff03fa36046c38d6d1b4239646cd947f098e0f1ca81951d0aae00fca73824d04fa36b272cc557007e547472c95311ccf4bc41c04e599b0e539c6d68557007e129493395029bb748ec3c94d6d869e0d340e48e58896b12d497d4c31807e155c1c04bf789362d82132c7230a190956202825504c90ae62aa860b049e0aec133c7bb0f2109966c5870b1d12374c1668353179a38d4733834f29062fe212ac267080a1c2c6188d6d0e1636041328d7d01f60b342ab803f06ce0d3c1a8835317ee2fe45e682b9049e1e443cd825484cb03ec16682649b931d2c3ee42659a5e0d3c1a8835317ee2fe41328bcc9b8b084c9ed4c319c6a155c01f8c311cc24dec6e24c319bb630c474e8dc91d4a0b4c6fa4ddb9862376c7a5426584ca53226fac5572949376e16782cd1be930c62ab803f069e0d346ed8c3107021fd43cd953504fa0cec3658deea90709845bf4c31810a34bc1a9953329060b3407d8c31179a53262ab803f06ce08ec12994c898630d3c1a8835318622f441308b86a9070d3c1a694831d41376ea9d8557007e3a446ed82cd01f654e478b827d2a5554e62ab803f069e0d343659538aa7754cc1f88def1d42155c01f937b859a4deaa9cc33f033254dea4b812aaa630414a9855358aae00fc126553384fa1d262ab803f0e920e02a98c61508a5099e202870b1d063aa46e78d87007e155c166824f0f321fcc133888d1d8d537ea5c885084cf00fc2ab8e831b9e0b34127879106ce537c1338e62aa5f1b24a96c5590c91099e697823b069e0d441a98bf717f22f3415c8266aa57547412842559a5e08ec1a7835304aa094c3c787390b0601dc13c552182d201c27a5c557007e4dea447c7e7111d10162028e049bfb1c741ae44058e1638047048f4b1c2a041430a8d73069e0d3471a833b067237f40e281cb1b7254842028e24aa431bfc37b85a32a5a1b427a5cd732a4203eca9588832a5a38a430582d11e9554b601e80fb069e0d3419d83392a5a06643fa8779024e05a4694552b807a0d3c1a687770fe654ac714833b2a5b1b2c4468e24aa570d3c1a6883b03320ce27a5c553007a0d3c1a686390d4e0cfc0cc8f4b025501f611d807d00a60042a90cdb900825482a94c52929d154860e29230aa3f12942294f4b8eea1fc41c04e7f8e9a1fd2385ce7f0e1635ca3b7c7390edd101620283f11c32383c042858d094a114c92283d28e1739141a7835106a60d3416182c5004214dc30f82791bfa381419d8e150dfe0d3c38586f706a60d3419c81cb244a386436883f11c1e12946278be904c22ec2793d23504b539fe1558e7f0aae1554a704e7faa3e52bc73f8e451bd23c9c7a5803f2a413d2ea918f4aaa4f161c2da55258702496c2da552185a65482a91c34f06a236faa8fd4af1c8a0aac76e8dd3007652c4a8f9521849e182407e87910f321e5c40b877710da114409484930c6d547e15594e0a9630b4ca7054af869e0d44a00426784aa099c4244885a95e221276bc04f00e139fe1a7835128023b5c73f803f06ce34bc2b38351069a348c02783bf11261fd43f6875910ae01c4a4592e29cff3b5ca528ed7007e) (ReplayFast.packedGroup 6 0x1f4ab28f2b06da346427a8c190c76114406386151d3e1d0c6f6816502422d2c41586cd066e3ce463884a70a1237241ae482b83ee07fc3ddc4f103a11d0e22f807c8c7701f4ab28f2b01fa04146f68e9f08bf0be43d142bd9926123464b412d87c23c5203ec12d1e2a01f4ab9412d9abe04b415e8f3887df1d143a142bd800a117c0b484a51e0104b6ac4807daae23d3c2a983810fe221b403e8609025a0af431b82d31c450b9e25781831e2a56641f683ef1cf23d243d28daa857b00147a7807d0c12154c1c087eb102e04b407e8e48825b001427f8503025a0aee24c8cf6825b37b47a7807d0c1204b42a983810fe221b43fa8763000a058431a82bb1e724c6c76142bb8a02141425284d10d5a3c547a4959907e2164c1ef8e791b5601dcac580ac80fb04b47a7855307021fc443687eb0f761fd40028d190a0613d42808f2b06ea4aac74f95950c161de42a9836705a220ec07d86390c6e083c0bd92eb057a0aec26884b1028220ac41787c70fb21e24173807d272d117e00286f509fe140c38185010cfe117ca618cf288bf13fc28185010926531a096c5030a02495c6694005a5f23c54096858514463bac22f8f3918fa3cac25288190c763d3c3048453001e00141e98b039006223231dc63b1c4520662c288190e8a201c3f883d30006223231dc63b1bda288c775845f1e7231f479592f91e2a12940968585007e22343f5925f102e0f4ca9880851d3e39e430f810b05920c4c761463b94463bac22f8f3918fa3cac97c8f15094a04b42c2863b007a03f444687eb0fea497c40b877907a654c42298127010a3a7c30281991cf23b0c189833905e60b1222fc4ff0a022c0c279819914463bac1fd8dab007204b4281888d0fea1de476181c91bda55fc0938f2b01f2117a581ca231dd60fec6d5803925f23c54096854f0b0a1a9c44687ef10ca2c0c2dc4f01a6ca37b2511c3f318fa3cac5118f4f025a168c97c8f150dfa1bd42808f390da2129472bc6ad19c531f6ab3863b040a07dc0b94a2398fa157431d8a23040a07dc2348f0102e60114239c3c3248504b60968dab07fa3d22096cf4925f23c5409683f91e72559479584a50a0a140465c84ff19ba18ec511848b0912338464a843908760c0466f8a73177a31ca096d2f91e2a01ec7a48f4f025a3ce4239949707fe3bac01c85530702395c3f55497aace3cac511844724af13fc2808cdd0dea1c0c33f848b19c1395e72b823b25f23c541b58739009e357a239cf4f1bda00d4a4b8f2b2b3a1dd43f8925708e5567607e803509fe140409381991d861b3c27954978a0614041ba92ab08be3a7c07c82d107fe04a477587750fe2495a239c3ff1dd504b67a4812d00720fd4775412d9e9e04b41fa847326c94a761b0834288e73d3c775855307021fac40b925f25f23c5403d8609094a54541e784530b16040c97c8f15094a288c68c84ff0a0233742398489192911ce27f850119ba13d421c843b19be29cc38f821f018611cc94e412d9bda0684711855505a6525c0965595aace37b2a8bc27f2a2d4be628185012b2a3cac28292f907be008422f52f9ab2a3cac29b92f8ab2b56541f38daaab3713fc2808b5519c6133c67455959c463b0c01b83e51e920a042a895991cf201e4aca819924ca02b2acad5992b2a39e2accc5010a0a565e04b859f07bd56561f28f492b2a55caabcc3c32af156561b685870502154496587a50fde0c1c43285b90d4e564e1b0833cab23042cac7c61f0591562e13d8e22aaff00d407e836d25824b2a9c6c6cd09e511d635384f288e711d4239840d08164aba55bc01b017118ee55b958b2afe18b427f85010c761a9c27981f703fe2be4ac79591039a4e341b08ad4ab230fec31d558f89fe140431d8ab70d4e13ccac6c1c91d85562e2808af6a6cb559c7954aed877a357a55bc63b15fe13c455b8ded26ca3d2426584ff0a0a0f8c1fd83f31e2a36ac7758585006a01ec2a7838115f22a4457587f50fde1d8c43287ff0b664a7c2e68aecab130fcc77540c7818e032c39c558790da18d255bcab715fd55fe51186f509fe1c0c33f957ea6cb0fe431dc63b1e7214049b284ff15f14d962668af68ee70c4c19d463b95fe388c55b8ded1d861a9c79c8a230076561c0cc83350c762afc1668e9f0c3e0b2407c81270ee620cc9b2848b09b94d9655b8ded0c762afc1668e9f1d86561c19a861f058a0be457e463b9d86561c19b8199156e37b401d86a71e72288c68c86fd0dea13fc7a786d10aaa0b4c562812d15721ddc391888326ca194431d55879e7255f627f85012af9561628185012ac1560e28185010a0a0e8c1d2853100360f7a55bcab7026d5606189833895870bbc1824ab79c46560474f8ec3038a36ac19b8335156e0b3cac18f4e956f13fc2808ac515862adc55c8a9d03061a44391822104f650baac1c1c51b561b2c7a482811549560676181c51b560cd4353810b0592181430f8f4f1c46155401b95810cde18d444187f3070250cc7755581944613fcabfcaf909162bf2a27c10b02714d962d184f50a0214145618abd099e2a2c19a85c1156e2b1c34885cd289d2c2610f80c326c92a4e549957f160e134c584557f899e1344587557d95ee2be42678a90aaf7187c324557988d23c029d8c0cd276155de2e08442aae70f847754e5d87fa1b42576c71f01520854576850c9447)))) (q (q (ReplayFast.packedGroup 6 0x31e04d81f703fe031c0718de7039e1422285c5671b8511b62368ce08a1337dc00286f509fe1c0c33f867505cf0b9c236cce7099e2d4a225c3c11a4d040e5a184cf195d038e06380e30206112c37a87030cfe1bf437a84ff0a02338467384cd19de0fd4368444b81c6031c081846d2ace13fc28185010896129e33a800488db001479084a70cea11b2253c6f50e0619fa236c0052ace3c242368c9b0782353a236c5030786528477c44658ace392a223c5671c850fbe927887e871f0dac415810507dd040e07180c7000a1bd4381867f02063b6c77b867505ce1294ab38ee085cf140467041038e06031c37a867f01c600141738675007215241c087ed10ae111c08142e7800a0b9c2b38e5e85cf00141dd80390a920e043f5925f1e420b9c3f688570fea1d643fb83670e061bd433f85030a02040c33b867108ca0e3c299846d06ea4aac753823f1092397c1c484ff0a024a141ca848b07920f14653446d9a3648d400284f51cbe3c1411d88490b1a16242c588530f724ac40248d6b0afe01bc95d825a88cb13fc281850108973ccc2528cdd0916334a223c0390a9213fc280851b0ace397c1c08ce119ce1fc426695868207040c79095670a023ccc2528ce0871f140c280956c85cf140c28085210c0a5454ab68f32820700e42a486fd0dea13fc28083810fe221b40818ce119ce1334267863519de2d4c302860b0c121b5419a87431d29040e2a485030a020dd4955810d08ca181429b852b0c6a18dc35386ad05ce0b3c0818ea285cf15247138103877655ac2be40e3818e038c0168d5881c73d0cab38f250c12001407185471e1e01ec1b586f50a061c0c28081031e7a161433f867519b233844f784470f1e0b9c008410382060fd477241038206559c792860901c6151c787807b06d613fc28083810fd621241c78cdd1d7a4e041b08c72871f559c792836b0a06141423683c9196d038e2b38e52818f026c002883b0a12031c0718ee5080e00e42a495651e4a01ec1c087eb24be205c1c783d32a62163474d8e752b220c4c75e438f8206156400285492aca3c941b585030a0a11b44ed8cb713b20f241c7810508963a6c424861f0ac219242df854088db111c1c7c73905cf394c0278d58820708e470e40e38136101c063807b2aca038c2528ee10a9200e41c087f50ec6040c056819909a23adc365959a8207156470b827b1d6e39c4365860101ff16542e240e38136101c2ac80c700f6559407f8ee10a9200e41c087eb0fe2497c41a83d30b06038c26d86a7025903fe04d8407018e03fc75685010a06334c4ee85051972156403d836b0d96383432480370a66187c746882b020a207c0088049071e4ac476a40ff8a0a140465c84ff19ba026c20385590b46031c03d862d09ea152401c83810fd61fd43f8925f102e1d8c41a9515105614842c5845301fe040c07184db01521a9c38a80c3043e1abc324889d0c3e34440f640e3818e163427f850119ba026c20395650332134cacd86cb1c0e0b9c73240c7aaca3c2476d854900720e043f588170c763c6c2ac80c72a623a4c30f88110c91031e78795651e123c6c01c854907021fac1b684ff0a061414253850b19aa32ec4f18447018e13fc2828cbb0a06335468a84f5077611b42348c97081e10ec40a8a751a9e038c3c4450baaca3c2478784a706da345428184f50a0a13344088cdb13e6330422380c708da11a42858789102a103a408c6cb1d6518ee04d85a3080d1426ab280050a0615740229243075a0fd41e1843b087214247848f1b0c763be42348bae8a1355944eb88111e5e354c77d8545005a01442b285090ff621641cb4509900e142242cc75310b2534cab745098ebe1422408c4ff0a0613d42808505094a337465c8cd314e6337c10f80c30b9a1c7c2348d131e06104c2c2846d08d6205440895150f121bb440481030c2250624ebc07b06d655942818f251e7a356477f85450b0a00b4028856508d20e5c40087fb0e76201c1e989d70f1a112c008483baaca026c0fb81ff0a02379c6ef81cf1bc6129441d8b4d1bbe379cab28de3094a13fc2808dd119ba134c67186cb1be6288e1408dbc907712942808bb0905f00dc126482b894a54c2284c8650a111d0e08582c88c770a04709450980f61614a8a83d30a120a0470b450980f65432173c0370a9605947568ebd1d6e3acc25283810fd648d492f88172a2a54c428c85211d0e114c3d1800d05b6097471e41658b2a1564365812d8c02171203ecd7927d62232002c5091e7200146f6807d02ca3bac2ae804524865594795957900fa559479581651dd6140c2808cd3094a04b2002c2e700091426ac481658a1255c40b245098aae388a20acb4b091a2d3a1cac0590ada0e520b2caed06fe00140b28ded05cf05a46af416582ca13fc28180050a0a32ec03e95651e560db44f187eb0a02337466a8447018e11a43f8883502c204dc0cc82e70d4e13742788f3885cf13fc03e800502c204dc2828cbb0a023374ab28f2b0e0e0824674958d1e72129478a959905362fac2ea8415102a1f9ca1f8ab518e905963f5881700fa559479580051a32140c27a85010a0a123424c8cb713ae334c66c850919b6133479c82e702ca37b43a1863b1d3e1854228416584360db407e8165018e1e24423945c8a1300142468503093233642808cd313ae141465b821b102e) (ReplayFast.packedGroup 6 0xc47288e372b0a393c1b68e470782152c07184ff0a0a187c104857f0b0217ac33792c51cb6147ca9f87990eae1fcc03a889301be390c3b8c3c30885147e723837109fe140c282827d050238c46bd808b062603d413b82c9088614c400e83f725b5082669881690062394471b95851c9e03f41b08e470782140c282885d0eee1d5c093807500e2066406f804906720e9418984390411147636585c488cb07149f644478076557a094c1c5026d038e2b38d310252159c2238e3708ca0b3407144658ac2159c2b28e4725620074063844b1a3635ea223c1290ace1dc42238e5f05a6038a223c61f0ace1594ac28e4f0ee203f40b4802f0a3a147c2b08e472562349c2238e3d009200743a78d7b0e720b2403c83131c61111e2b395851c9e03f40b4802f0a3a147c2b092b11a4e38f4024801d0e9e1d6439c82c90fea0c4c4498e31088e02141f584648ee3159c063844b1af6042c68d412989fe140c0948c1d091a3062094cd5f0252038a288c7510ee104a62b38d3107821444018824f0f321ddc3ab8071001a04a46d5c0c71ae30fdc6bd4129807604a26afc4470a2252940714d4f90ca16ca693c5030a0a0e8c95883ad009201c268dd27f1c793466ab38e4e9a2b096c689d2350e9d34460858d0d808204e267bc04f0b021b6c12d4b17811609d2560c55929c52ad63ac880093e700c4027946a8c7718ecab48ac48c77122c24c8ac08afb556c6c7450b8ab2191a225c0c71ae2112c1fe8df28897031c6b88ab5000a112c6de8239162e15f46fb89f3000a142c2a5836b0f1a1fcc31d8dd719c300fc1bf463b818e0fdc6b8457d818e35c4002857d0c752bb601f93788afb15f4576855d1bad18ee58b80051b7a152c11c850b018e35c431d85290aba375c1b3803f06fe1fac3fa923510921e6c6708dc71ba2370c127808b04ee09d414483131b9a0ac412c4ce18a96499a63ec5010a0a02341ef4b178b0a161c6ef95991b8d2bb61d6857d1bae288e02192428c7718ec6de80c71ae2001451183f71bad2ad61f38dde944708e42a5850b06da00fc1bf87eb109218143f6885725c619bc32349f38a061404304860b1bc655846e649ef91420de24eecd7f2b3236624ecc21f245d275e11e854529a11e9678d84a51e5d162e06383fd2ab60fd46c74475854e1712063c0c707ca162c23a8dbc8c7755946f1458b8b1611d40639599000a37fc1f18e1d0c760f84706463b8b0e09fc03c854506ce00e431d8e2d2ace385c96587a50fd61fd43f78307102e1d8c4329591015a16e470184d12a6122869f392e290ff0eec9f4463b86ce545c92d92ca8b17389c23ac0c7000a162c23a854b2b3217bc31d8037049a1e643f9837f07c23bc242cc021026518ee1d69583076a3c0a2dac04f114111d631d80c72b32162c2f78037000a152c23a81990b6911d631d80c72b32162c2f78037000a152c23a85b59af21d843cc951888eb031c2c5863b0b0e01e4acc85ef006e00142a585b508ea54622dac5872b3217bc01b854b09fe141442c85b50b7217ac43f83e11dca09343cc87610fe65374aae837e90b300dc2a5885890ff13fc28084d1162e2f0231dc0c70b160014acc83e10c752166435879b2a3118ee73e80370a9639aca8e863a84131c1c104883b85360aa231dc03710b117be140827b1cf9162e1f280c68a131564365957a8197042c09940c7818e032c2c585090c7620ec2f7807b0b0a00142a289d90d4e16e443487f308ea21fc4eb49d9818e032c2c585090c7600142a285ef107601ec2c2847510fe13fc28084f3033202b43b187f513af0fcca518e0c88eb13fc28087990f2a1d8423a487f800a18ec2f788598a8a546241dc5ef000a18ec2a28e132a32559c78487990fe620ec1f98eda90770db4965481f877e0df223ac865015a16e40cc84748ce70664279463b8c7600b46b2463b800a18ec3fa879b0ce518ee6b28f1b000a20ec713863b00f60dac11c854b0e72093407c87990ec2207c02295131de120ee3c88672903f04ec0cc80ac8ce754fc713463b809e396a284c58b018e032c3398ecb2ace17bc0e4881107e63cbc7aa8609000a3bc431d8e2704f639f428487f110da3d541b0929d06721a9c1898639059e3a8a408c1c909fe14049c64673818e0fcc14080050a8a031c06585ef2ace001427f85011c1a385c70381c909e61a9c3668e2d0a1219d430493168bdf0fcc01b85ee8c77152c2a48e0c8bdf00e4706458b87f2031a2c4c59504ed1426a51800481c7159c6fd40cb818e377c06583f31bae00e4002854907620dfc1fc8df300f61fbc43284ff0a02038c0cc84f30d4e288c3ff40e387f237cc6eb8039000a15241d8837f0fea1d8c51180ac8197031c28480c71bbe0fe46f98585018e377c0718dc30476001428580390a920e043f9836b0f1a1a2c065857d877e349a065cdc30476142c01c854907021fcc1b5878d0fd6497c03d83d10fda215c2bf8dc30a16343427a85ed0bde1fb442b87eb246a160432788511026104c06580cd04b5038e1f98dd7000a349c01c85491b8608ec03d836b0a16343427a804f077e038c1bf8df70fd61fb4ab2923524be1ce442b8de304ba0f4c0a281050b0215fc2c587192a9d14261f98dd681c7151c027802d00f60efc1bf87eb0fda48d492f885704ba096c1e983cf0b0215fc32980cd0b9e162c33993890825)) (q (ReplayFast.packedGroup 6 0x1502addc8130fc956e600f83a6ab6f084c1ae55b588ae18aa5b9c0c116e556ce29985370bd14b2e19492cb065556c60c88274ab5f56bc17748df91be2ecaad7c1f9065d56b62c785c49c63178c71855ab976e2a9424d8b9cab53010409a55a7890611fc0ad83a6aaa70dd41b8847e978b090c1ba86290a81237eaa98aa491bb237446f8540928725044a18540977f569c5e28489177d569e24a848f1775569624b8bb2ab4748ac24255a18c3a191aacfc18b08c556760c581ceab370854514559589ca131aab4c4852ad211faac6c08f04e9562e1e393b4ab131f1c17255878316139c263558389d24d42abfc021003a0372abcce511caa0ee47bb557396a2048460f55718de61c0433f530da61a143287bc499169d394672890f72ae244c2a35c05129322ad40374f779eee51aaab8c2d105a643e2ab7c333059155b639d951caad73e5c1678fc0aad3055c2314e5f8042061c72f555f83f20bba3a8c1411df11cf63a8873caabb131c260818f25e543de72890789cab395487b555b891a335aaacc06702bd554e24c8bb6aaa3044c105554f832a0634231554b8aba101a793cf270f2154de7f991f5076647eaa95c6fb0de6547e19a86d6aa3b15b4aa855199026104aa11c1132845544e41487deaa1b044423154ed806e4994a6e54e39f060b347e154c782f61e0ca0642678c16099a7cec2cd1f393dde7bb8f85059a3f121c3d4c71f010d061a084c683570e1c1e941a9835207640d554d380760932a63c2cd1f81371e1698dc6a243123c57a50f7a24241d416890f6a987370c19885baa97313943685443a88633aaa52c195065d528e9548074a943013ca7954978ace54cca39c6db0afd51ae7bb8f9aa8872bec24c8ce4a87f18c467654399fd23fd41d88fe2868306540c58340a8470c541644b05a45e2c1268acd1500dd506e3298141255d2ade0098ab6a8330c4c6e1540785a2434a9bcc04126f11cee3d0873b2509443e8878f8f075e3e42887c3b7077a443a9ffc05129e54f9e1d994f2a7b700bc7c753c7892a2a829c6d067200e0b4481f538980ce04ca8f1c3b9077e478a9c1d26100dd4de60e2813326d3008405c5367a5520df29b2c18906554d2e3f9881ea62f0ba497cc10f058d4bae02795331a2601ba971d55306fd4b2e04982749c9700c4725438f847e0e3a43fc54910fd4b1627d941a9153165c454453d8cc614f26b6c70b1ad94ac601c94a285730b3c15c4ca3899a328a955c5cf29d94a3e3519422a4ff08749b3479d85a21e72711c21f1c45371e2ab8dc69abf133c6af527b806e546228ec5590a39499e1a7927a90eb08e443a525b80720e0292bc54f0ffd493e1a594b899f7133c67d522f8932510a912c21d273946b610f928e99c3155c670426984fe09a285fc0312a7d396601f8e58a13f198ca394f5589ce50e27a7c21306b53d26272934a9e73139c9c14f2f86ce4b2a443c23d110d3cae28092249e2b090c1208f0986760d0c782c189065d207e2a4881e84d301e42c382689e07154ca5340a786d601ec05387389e03072409d453d8a7e14f49158029073a121277fc06702753bee33593fe9df3194c1724ef78a1a501c2094eeb83161312751c69b1d453b5602e83a49d8707e40f881ce9d47062c22b84e709893a7e2cb83de9d2b139c2314e7d8ade0e9a73cc7090e02140c0ad84851ce3016c1054e6b8186103a732cce9193a125c57f4e5f8272073a72dc56704b5395672a82cf059a42fa72ad09f05a646b2728ce5123760b4c8504e51859e0b348664e4ba97a01aa6b6cd6d1b1539269d982c89437084c10e82191435391e5998bfd02422b52721c2ad05ad38f62e680c30fca1f8c3b5881310e64da40754e318bbe1502711c0c1245a4c726fdc2150e464f6a6f9c5af0e2617d26f6c0c30b9a104a6ebc233278d371e01f952a9b87022c13b4dab8de61bec3684d7f8e4a19fa6bdc5cd1725357e0bd8d5e9ae308540d24d5f842a069a698c2d305a2380a693c0fd2a3d2d5e37e81ff06562d5c1974d19899e29ca687c03b2a6d2d5e0e2930094e3566413e8d7e8a3f55645a744af8ab2165428e440d9d0e0b34703440b894a552ca8a4057841208140fb83b500ae102c7218dab023634c40b9851e881708241da80e30a92102c206844b1a3211a41bf87eb0fee0e5c0288d30881b102c2a4805704120ed4281837f0fe221b42068e4f095b11a4649440d8a061404206445189a22d5a205c03f1bf5015e6af8e430a92349c7258209076a140c28080571af60fec72983790fe221b42058e4f08d21294669440b8a0614041ba92ab2ace559471b840b0895015e6af8e430a9208246938e4b076a343c07184ff0a0613d42808505018e00d4a5187eb0fe21fdc40b886d00ae393c206c3752556559471b840b9caa397a02bc0fd08d233546698cb7072e114421d8439095e12b4206840b00ae18345388cd7043e1c7c9574d5f9ae208140fb81ff0136031c08d83f31ca6073c0d08d3102e605a45484d278412346e1c48ac987c20f12449c73b0f31162e1fa8f3c841308246fd451f82d22b7a104c209089634641b68209018e35ec28f83f71c85147e1048d310062224c2c587f50f3654fc104844b018e35ec0208e5b04fa38c471e80f5038a16ea104ce3d023607dc10281731a6205a437a87030412397c33f82d30cea2b22104cd3102d2) (q (ReplayFast.packedGroup 6 0x4d4c075565f8d2e1a4c37c8d7f0c7e55a41cd9296acbb1c94368565b9ff20b4480756598c7a35fab2bc47900ba0ea203ac65f090901ce03a800100e55956293852b2b4e55a4231801d074d594e1d195df2c9f15c438655f38a5214dcaf9564d8ab6490a795cf2b0d2e4f3436856258e5e143ab0dc131025e0d4c989820b030e4e2aaf9c6952be514b6b0d829d0a594e6e0e9818707bd492610e932e8ca34e6c177452dac360d4c32884ed045213fc28786f10de610a421b9239025e04c4296955302a64ff496788c92626206ca1e818b030e4bec29b964c8a5b08a421e84ed0ca2586c277850f085210dc91c86ef09fe14b49244f158a4e490a296d239026204bc296833b1e2a4c4c0b7943ca49308a4287872f0de61bc427f81d32432485c92481872c9e0a6c02f82412715586e27695b9887a375c21f82a8a9d3016c1d2544d8b9e14e2924d5532c4a26ca91cd2c9039d38f610e835c98d308743908c659c7a0d7229cc7192c3514b61b9836f0a7214b42e2840698c300ec12792390249317e2ac94e90b8930ce38e947694cb187422e465189da10f411484ff1bae143c27786ef0dee1cbc214843707ee0f9cb01865106e202c405b88c9244e594c619805b2715232629a95b88ca31bc49fe86f70dde1c3c05a809b18be318446482f714ca1942464c0b5016202dc05d8c331192489a630c8c71356262c0618a6498bf589462f8f152bd1317e05a80b1016e489c0b98c33025e4c4c1544c33816249240b94a698b9a4cba4d6d35301d9232646480c3135919466338c5b171a317c6328c6918c230cc27e85cd0ca21a1c1a4944d1be52996a3b8a6514ba29a451b85af0b9a4d8249ac0c328f124ce49989350051594e9cc8ed502e5594629385310b89593eaef83a31daa0e94298805b287a593613b829aa98f084405294c68f8b16442e241db83b607643e241e18fc21f743e387cf03c20b92a17c2610e42173cb26829103ba078ca17564d8f624a843e887dd062207649a0564ba7624ed4b24c8130f6d015e02b8004a6c31c849b08358ac8f08e402794b3a9660922924c0b5249158be1b89646a94f00bca5352b18a924ac2b00c5572c5d57862d195e0ab07085cb004c818e3232029b9c5d526e53c0e0198f02908b00c4422527b8aa249eaaa2c6972b05427e0ab909e9eab1a7c7aa5427866a509a053c02d014d4b7607e9544a5b7582496d4e7dac124b72654c41b1cf92d066568ca9099e2d02b23c56f0a81584615d961119cd41267c49048ab4b2a94ad28b9c9927325c64d848b192559165528bb3091a2eba818d031050209fc8735031a06209f48095193a25e464c8324f899f12404413e902e9f130a047c44bc5978a4902aadd55b19c9590e884904704f645eab20cc751666133c639483390661fba576c55715d95436a86932eaab7556c57d53298e3e4ca42fa563f971a4e045d1563d973a2a942488bae9f1309fc8724f5b9eb609fc1408f88ac7715bc20d85e8a65f4cbc9a056399ec60ec47b55637877e0ecc8fe532fa65e582aa66c085299958d602c92b6ac67154c89856318a96483ab17c54f0a9244bab16c54b0aa2155c8fa46398c1618e2b15c7eb24be0f4ab14c6090c71589e40183d0ac4b27c424789da9c97013c7254f5b9eb609f47ac519384f6464a7c5cf6d1f163e62b11c4212529528e1be80332945588673e9619003a118ab0fc281269157f631495fca77b00ec7bd40ab8b0e09fc03c93bd015557862a792acaaa35544af04ad78e422b5c9a155ed82f23712af0d5ed2bc15876823828122114126824917d04f6442ab0dc57b0bed579e8908adf2bce326ab0cc7010ade569caef550d8442086457147078e121c1ca864d7182f6133c6b854a18aae5282917c54b29d92c16582922f15f1585e2ab9474a64f4c9c2f95615a0a2584e1d99056ab9331e4ae48ad4ac2333642468afcac1f159ca62560d955a125c5d255cba65e4d0215dc2bb2b962be2a76c27b29d956c698595b125e9582e39085f4951f2cfc24c8a8ea78f32d424c93c6ac130dc41b783c4aaa357b410c82131529063637d818d2aa20cbab03c7bf1c85581626592e68f8b1f1477c47d9868e194c15688530f9a1f64aa6cef903c30784187425d80b209723e2d54d0f894c1e983854087330e64243560389c64d423bcc77910bd1f263da87c8ac0308641078a28abff0fec6eb55fd822e118aafdc4e10da13bde38a8ef6a97b52f4038522f82c22c14917849b192d55463848707021e5542863d0c722520b348da55f9a49e1f92afbc5350a7617a2afac10d026957ce32386d0a1f741ec16890faabe3187c1634c818e361c7464055ef859e428aaf6c221042a086c54655eb981e302c2668c08abd357a41dd83c11f8d57a68e283bd1fa1579e2498c92a2434484248849b19b144868908afcabcb133c64a55e39df62b82aefc56f074508c6118850e961b149caef4ae195c22c32ad1d5532b45578656c820f16694b7696e856f07892d662448b58abbf14a42f455dd8a9e53caaedc2132b6e4f640d155d98112021c10555d7808602e2aeac013002a0372ae9c113062a0b0aae8c05b074d573e2cc8274ab9b024c10555cb89162bd2917d22f19cd2f160ae8bc505dd572624c8c74ab8f09041218999294a25daae2c01b074d570e09f82eeab83166413955bf82422cb2adec9351266) (ReplayFast.packedGroup 6 0x4f7425946e58dca0c3a57ecd1715f90f661ec955c9a2f0a741518a21054a2bec5528d171522382457c936f15fe02945598b831c462b3c26584cf06664a3c57b4e098546288455282a515f6345c54880a5042210a421b8aeb15be030c2e680e9250e14e26fcc6992579379e6de8d311c59374e02785491b4b0efca794d8b8a4e14cc3244d179a2e2bf26acd3272639345e68b8aff157e0bc45668145159e0cc414e8d59054a2bea6accaa51a2e2bfc3888ab3044e35b457c8d590b9e16bc060821f26564a249e0850d159e026cb024d6d86ca089c276850e9a2f345c6acc2a31441345e1528d1705e22b326a1c18b2a8a13a494883f103a5345e57d8d1715fb0bfc57e4d1786920cdc39587190ca60a745598aa50b9e345c95d92a10f6a21bc2fa85a325222bdc27884f90dae1a043764d1784be09849c28ace97eb09c404795cc970708449bb4b799ada35ca5bbd55904152db69f580a896d742748d482cd21712da62a496329617090414d4a25a7a60732496d031230e445c13d905292534dec12d49259c1224b45858b6d29ea00dc4948dd3124a3a24a7082d3144924966978351059a2da44928b76925338245b6803729ea2c2c4968d2f04760d3c1a894011d122da4492892916ee0acc7738d43009e4deca41492584760adc1568253124a52ca5b4c35106a62da41568b6a96db0d3c1a68d8b04aa37e47544b0b9c122c2c6c58e352a0d28961a8834f1c7e3b741b68e091a5e1c2c01b94f501fa591c6a1492d925a09545858dd31c120d3c5bc82cd296124b65128e091a5e08ec1a7835106a62e0c5b6892d04a62fd4a7a803728022de474482af0e721e44a78824c97eb362c754834f069a37e25c1c34f069a2c2c7548df91b1528961a7835117062c2c3858255144a3a22585ce0901360a04a848e2f1dd928961a8834f17063aa4704834d17ea0ce416781c51de6362ca7382811dd922262a8951124f5221610c821d14491de62c385b882c708f403c873880ff01fc70e4083847658d203fc07f01060fdc77240838106356203fcd591b4a00dc03f81631e8615543bc8f0f049a1e643f983e11dca22141bf477982c63d0c2aa8da500f60dac444803700fe08e412687910e721de4063416382c622260278e528b1711a4a4c41639b4a1bf40ff81631e1e566473a807901063b942ae95651e4a0db42c580f90ef204144448de682c736941b5807b0b161de40b148899d360114ac8861f02760cb419a86488b1700dc03f82390e8e1e6485f800482c7031c6d2408380fe155c442947480ff08e42c58ee506ce00fc2ab88891ab22c2c787807f1b4a031c03d877906fa3c9c996407f96163c3c6ac88890b163b942ab803f06ce08e468b84f501360ff479e837d1d7a1fac3fa87591e4e03d403895dd02c2085c9bc8de70ef2058c39c808300fe4f2a793c04f00ad2c2eacc8e7504fa09ec79e83f11b4922262c58ee51ab222161df80048b170fdc6d282810b151f0e2aa88852c511ef607a93ec8ef303f407d8e9b2b0a3c92229c7170b5e59849b042e38c12114a16ac557077a51d20f4c54b217e4ea4a2441db9e4e09320a2c2ad0ca61a2438886310f861ef444488951c860b5433c86af0a8a05143e99463061e0c340f2817d04fa1f642f68563007609343cc87930eee215c093849b0afd051631886890e220ab43e188950d5e1ac42658653111219e42a287bd1c860b5401d811b03c2076c1ad82db0cde1f1c17187511df2159c09f81e9028a1f642f687792a9a31d417e82a5161555366eb8305045e05ca3bcc4d3092a049c3bc857e83b70ab40ed47c38f861f3caa65607ac0e1f4a688d42703124b9c68881d0ad7f197c23f56bd86a6179438656bb9eba3dbc1678f5883271874967418f8326063ab5cc1532d6f088c0b956b59066135a2c9c69b0b26131a3c1c7830d615ace2ae8640ad63048460e43dd8d3615041ee84c6ad5f186c30e8eeaa507197c94156ad8aba490c00c85408b270dcc2ac8592831f063c01456ab88ae198cad3536b832a4daa34fc4f909ee337234dc69b0d3e1502b54c04524855a9e1528c72ad4b0064013813490b3005442c56a389fa13dc65d400389fa13e400156a1ad0a0684404883509ad164e2c98540ad3f492c1c845fb8bf61c32b4ec4fd09f202142c683d4acfb5a24b3e9692ad371cb4b4cc65f0cfd5a5e3cd927aad2b13e427b84e709da329a9a4c5872691224e28c8580879f224c1c840038ff61fdc40387eb079e000c1bf568589fa13e4b42569389f213dcb46569189f213ec304844cad1f007497952f189f213ec30492f111195a3635684d4a5e34bc4226568b89f613dc0b4849f2d02205c410568989fa13e42c283cc872313f427d8390ad0f209424f568580f60f3a1bdc03d06f64bc4b4056838342135ab40c4f909f603f4227567f879e59f692f8830a60f0dbc1c19306acf71fdca4c439380a20e4a040d259010209ac0be8738acf316141e956778c7a18fc718567186a21984386509dace20b4c167909caceb46048c283b91f5140f680c82cf207959ce3338484a8270c6ca095671a0e60b4487a566fa7660b12b36cc9d180a18c464d46258c4a1884386566b8cc61c343128486a443488418856698c3618643865667842202940d356658d320cba9f9c21127e54c860669320acc7197432d8540acc31b9c3575353843a))))) (q (q (q (ReplayFast.packedGroup 6 0x31a448d8a11014a30ca632c53f0a5e14ec29a88bb126e24fc49795bd1282087438c8c64841b1cbc00c8023017210dc297924326ba2324150853f004e14eca6d92f329be143c10681ef03e62c2c2e386fb098a0f7c20385a313264cbc4f554df8e5e13ac1fc94df0032008c05c824304821be4380829b03f60cbc19f90491271537e29f852f0c9219faa6dc65f00ea55a40f884df0a1d52b610e9340a8970064297924294d3030c534890913461c649f95367843a29a29aec0db0bce2c2a960c6910306085c38c941aa4bb029449a52218b9a582a8c8c5cd23170884997516f8c020aa282ec0f501713e2e15380b89dcf026caf64baba3b2441c167919894331c4c2d786ae8dcb1b9417249a18e262682509c2431dce44324dfc195137d283e297853f0c9117862f0829a94170c043224a078e3a4d4a500c3312aad26b610c89ac93fb0cdc95e49f786560c9c4f8c59d162d27b66588b3f09a2329a4f4c5670a9616024edc03d13b5197632e857293c300f407e89dba5820dfa4e6c56d0105271610a82130422295a4dfc24304821a8c19749b78426084446149b394360d5a4d4c721175526464c88fc7077247124c8c3b307623f424b5c55306fd253eaee8b6a929b13aca8349319eb63e2a48fc6fb0da924561df918a920303049ae966691fb09d419648f980664d9a47ac333055123ce052905c8d0b1a14341884a91e31be436a41d983b248821b8c4fd06e123be39e807091d74974a2448db824235c2467c3312ab113268b782cf232111ae1b090ae86eb0d84824437382fe4bb21b8c5d529bd0dbe1b7893108d60dc41ba836f090207c41b995530de2143c498960911e90dbe1b984c9119e541c1b748cf93b6233c21b836f93d20dbc4ed47d3ab121f4a264c9db099252b2467c9b3091e27c2235d4db11e10dce23589e906e60dbe1b78371078a12244d948c58e4217da235c43706e6132427589b3091e132c4f889f709da137c17d891513c225ac21f843d085205ec34383490296233c4f689c504221c4c06185cd08d5132621b88f1092226ca1b9c9db2a1224c41b9962511b6247a1b9c3712aa61c041b983750902080421281f90df21324b0083490c9a24c4a8496292c0a567447588ef087226444628a0b14022864509894f09ee1a1c42888431e852316107837106e610941a4849913fa27345038a0f09f205ec2e686872836213c06687dd118a2532477c9b7093226fa475c8f511fa23cc47789a9120223ac38d868708723d0c47c944b1079581649888f12a1210dcb02562989d624c4b12c8f12c13536c4f456059366126c4f8559daa12567424b849b14155676498950911ea125447e54ad93d21234478491f89da247a414c17b21391e1ea568e3c88d713e40f6878710a220a423548db9262567427688da918b37f4462560186e20dd4752896aabbb0ebc72a55cd814a3712acec49b086e26caac7c1ff0e19399e01f85571cce20aaaacc189064d115627d84f908a95536008880d07a94e8e11c803700f64e8aa7dc5eb0812110aa6cc0310aa253624e9c54f06f9253e2e785cd13a653ec4a75367a6ce01c212ec56d04b91636042858d2c55544637c86d2a45b0304896c21f01d111ae23584b0a0c7087c916850ca07b173c99448c5853e23127b4ceed1dcd3d9e2c28082938f05041a4935d282126a61b8837509f613f4477890b138d26969828d5e934316bca384997a25a0b348db49919322282c38f8a1293231c6438d8a06918b0a74462498d9ed23d9c2528f6491cf40f483148c5854253ec462899711ce5824221493186e20dd4485c1530901239e21b94fb132226842e680c3131a01a4473852d121626944d493f512612696117899d8e5213ac2874997934223144d2871f132e2672a83c22f2c49269646289a129f62644061836f06e2265c4ce821f01d64f441e2898c932f53ec4c885cd0186541c07584370eca1dac4c6880f10ee4cc429c8997134a542632f9552aa0f084410b890b0a5a239aa7dc5e706e20dcc06d8424a9eb475c8bc827d220d5386a2a93752761536e24c848d29b627c432f89daa9b71234aa989da8e7f036c39f413dab1e49a4089813ca993088ca1e54b384465672a58c49518f151d6856910b05a6477a54eca9d092e2deaa31c4951839514620e95d4a13b0854267930c812b02541ef4b6ba13a2daa9f5c371073653ec81845918b1e16443864bc58cd62f129eec559276f187432453a982ae40c29bdc61d08c54ddeb169601222e151488a532d8c7a18fc2a045198f261464a6d53278e565322971c27504e2167419552958ae2197c1d5528f838a56a2944c3ab0a620f7a22dc3710736055c241845b0a814a1e2a4856725c5461e0ae83aa95ab2bf456a509ba036068483c505382a640c632f84829e870854267850c91430efc450881e96d72dac88c4f3d855a5014a2893f8889301441b687f70e721124a4c4f2788324a52792d2610b01025e04b859f04e93c3e31284628ffb5a1c3fe4ef38aba1922776c2cf05a6426a773d0af059a467a772c21d014a26b276ed33b01cd1e160a087850ea13af629485370c913aa607c84629d371a9c19d4e898a6e118a73ac503276d394e9d982ca83bb057433582ee81db11f41d540e781ce07740764789869205043c44e1d83ea080c0b94e098e2e05ec2688dc49a2f0ff436b44b38a1a) (ReplayFast.packedGroup 6 0x23248bd917322ea0ec44c5927f118d0ca6106897c83b30834145893906120ca44bb81d90b5e261421e938113050766184820d065225dc0ec828b0a5e14ec21a812d23ad10d627684e713062604110938e8653076449c8065048209848bc832907f245f2194c24100ca24e413090e5048645ac0cc828b1f1216c40e3909501f60b3468741d9841a0a2c49c830900ca008c12080190652242448382610d1250bc48d81d91f163e220ecc6890e2e51c40ec93908653083414589390612019421a897704c205e41944435841a0a2c49c80651e9e1f743e7945312f90ca6a2987d70faa1f3c3c087b5112a599c4d088c3133e10d49d8898e841b23ec1218241064e06244df828b041a10fc16fc7b309a6190a106c24304820c9c0c48475013623ec16f828b0e2e05d41948681137e371447f82a7041923fe9c88221087e246223ac47511f724e41218241064e062429780230a76006405c812d20911ece48b84cd1231190e26889fa85bf090c120832702ea06243d989bf051624e418480650696008c00c899912ce242427c84d105be230c05c89b7014a240481282dd20710b7e184824304820c9c0c48909051626fc4cc84d109f21ecc4b383290d0224e423a83fd0ea20a2c49c830904820b7c8be85af054e267a16fc30900ca0a2c49c834b04860a34153899f0e2616bc359919d05be225223ac9390a5e14ec120847520910a2e49c80650a7e090c297824112c60a2c4c4826122d6439415682cf12ea45fc17c86428517258c47d88d912720c244d382430a5e14ec1208327031205d4490821306ae1f943c0828b22d6439415382cd0b8a068c04d904885170c244d380650486090419381891242084c1ab87dd0fca26fc50184f90f6625d40ba83290d0223ec46c834b05160c0c50b871d0ca6213c2e782a714290a2e18489a71242084c4b180650696009c00c88ff0266050409081ed0516420a47dc0651272090447d898904c224744ba82f921ca090c8b5853f0a5e190c4b182cf22fd24760328939048223ec4c48261048624a48b548fb8612269c10e80650182037c49c834b0486008c1208019137e0c9c3d98189140605d44ba80b9124213e4052902520720b746e4835691c31f7495087e50696030410e889105c207b2467c7171c7a3d3c45c42df85be213a3e6c64d2b851ece121824106520c9c37c955e8ea344d486a827d22a11bb6032824104c244d2184c2a300ca090c297853b04820bc43d98309054a25cc37688cf12ca171449385af04c245f2376c30905e20a9429780230a76090400c85c50172412449343098f6601941a582fd05fe25142e7871311f622f461088e10182194c10b891d12a21a244a081e50dda214c3da87cd25760c243a8494180ca173c0608217123a25449f88922923b01941a58243048226fc19483271292257247dc7b305fa0bfc297853f0c8625142f582430a76090447d88cf123a051431885c5125616bc8ef491d80ca090c1208987055a45ac130894091f7090c01380190266284c3188eed123a23ec0909070928b257c152894511a9257e1528960928b0194060824304820a9447b8a11042e05144c289bf119e0c9c4ff891b02ea13e426889c68f670bc446c897505fa1ecc1528a148f6723fc10b82ff142e0194060895f13121ecc4a2495f8e3201942e7834b048609044df8329064e280c4a4c68102ea13e4a0d47b391fe0bfc50b806504c24aec3d987c70ea224a615689628b5b089c9e7438d920e02944604065929201942d6838d053a266a1c6c9490542252414f80650b5a2814390894926ba272c2e689d11166090c11b824111a6087449a932f18d238f405180a5013e0a0413f85af0fca246486890e3141a1dac409942724e637b44c1895f009e55b41c6892893a3019449e85ad92920a7c2d649c182a601d24d6c3c7081d16b64e089ad12924d7403282a1088623344a485ad26ba270a2d6c3ad127224d42e682210e3e0904051932f0b5a0a0413f835f21a21f943f1876b102621cc9398ded0bee55b4245848d114527064a4829d132526b64a482a113d50c2e18582dd05be4aba4aad29d2cca0ce2476c7171c7923a6061935291cb267c3918a15130a24fc297853b0b8a090419f891b2092134c77348b78486090478248af93ca244c26789de80cb252414f8064841b083448d8a151c1227fa106c721041a2484501817b1b8908362d789031c1224ea032c949053a25241508437041a13b429688b726ba019445789cf133e23dc0618069140e519450848afa6ba09044578937131e23b410e8721268201a44d687e326a6026c43980bb1eb62c2c2e3960a915f1734634892f11ca085c03492730ed621dc6f984ef134d01964a482a1086e083429684ed116e4d7429f82430a5e14ec11b8535048226ac45789b9131656f447480c30b9a08743908bbd265e4d049a985af0fca019403089c10ed6204ca1380e91bda25e404f828104fe159487190d112aa24a61598928916f4d7446588d5118e22dc14e88c3043217344d4857b28ca235a106c949053a25249ae843711920a8429780230032490c05c820d18ca27444d588c7121a26e492e898a93a329a446589cf131e243c4e88721014a15ecb0a8ee494d329a446a88c31172235c2e6857b15ad29a612094db133e24244d185cd136e02942bd8a69206a09f480d54db8186)) (q (ReplayFast.packedGroup 6 0x563a321c66f278d11d62e788c4888314ccb5540d781ae017a076c57101d90e3634b95948693155c5b443098442221216fc65b2cb10b76045941285730dbc144806526250ade10a930c84a70ee4a3541d986924b12096c54f0b6503161208065056e031413081d90c0245ec824809b01ea10f421c842b07ee23248b991750762231c4da94e1135503160ec82b7018a04b4032834b048613c42e0830905be4efc27c818304a622ec060821f0572026c1c689370baa51549e58765027e4a843e782ef11224a3416e8926871b10ac0ec42b9825a03140ec87270b824a44011853b057210ac1ef42b983b204b42e084390719094e15381d9856e03140ec82530572110423a892f124e190c49e835f0fba1f3ca36818b127650144914643887e076223ac24100ca0adc13090e5226a076406f80c5016a4124216843b07ea23248b98fa722ea155c02793e688830314278812c8573076406280b5018a04b4013801909e2075417b813884a70a8c0ecc2b7018a04b403282430482094c39582271a860ae417881d912e650c44b042b9857203140968253044e1cac6a182b700ca090c12082f103b209848b5843512de0ab44ae44358306508215cc25300ca23542e782ff05721c6446b42b9856e031409682270e56350c468869109f20bfc17888d7117e1f6445e42b780ca0a2415b84350552090c120812d26160ae221ac2a5025a180415b824104864c2c4959049087a260c04d88c100ca25dc391927e856f090c120812d261624ac1218241025a4c2c21f8983086a261438f80650b9e031405a8f890bea21e43f382b6886b031405a8243048204b498585c1209224aa1c6c0c5025a13c429780192486101a194c46321d50c260968727018a1704948893a85bf10f449e42b985fe0bf44c388e3093625e421b849913050766032834b0a7e14bc29d853505fe0bf417888bb127e24ec4a188dd124e03042e784f9258103160628243120a0904096930b120e076415c82df00c90ae6121824122d60ae487242df84c2240a0ecc027003204ea062c2df048204b40328289004600640ec80c5117602e482485c10551031621f80c483b30d5415182df04860904096930b00ca008c00c88bb118202e40ec42df80ca0d2c29f82430a5e008c29d85350032037c060821105be0d54184817901720ca417882ff05fa249c491894311ba0ab4742878486530764032430985be037c1218241025a4c2c0138023003202e449580a52072404417e813312a20b3480042df81be090c120812d2616008c00c830901720b7c495860120910b7e16f893901be008c00c80b9042201940608241014a3e243d4430980ca037c0c042df81be090c120812d261625dc0328023003202e449781d984c20762146c35f25460a4a145c5cf265d032627b80650696090c391835f0fca1f740f687cd109d031649c80c504860904096930b00ca008c00c8261120e260c064827b04fa0a2c05c88c120924094060828d0c02261438f93f285170a9c1218241025a4c2c4838243048204b4985828b00ca090c120812d26164dfc4c240c980ca0984011801921aa0a3482e80c8856f0d7c145c2a312ed03261218241025a4c2c4838f89209240441c685c1130a0a8c9b18976818b0324062812d00ca0a8c15288bb120624f449f92bb0b9e1c7c3db92a1108621bc98e8f430bea132c49d85a30d2e4af2064c0c5127a0324062806505160a9c4978903127e4d0c3ee92a1276210b449b428b80ca24bc48188bb02f203041af933d0fb9094e032818185120aa2064c0c504860904096930b125503161218241025a4c2c03280c5130603244bb818106be1f7495093b1085a25ea064c243048204b498580650046006415180b911823e2410682a51309031612982a3056e094c03282a705be266c4598a052686173ca1787dd0d1e1a3495082910192031414542df81ea090415380651f120b7c4cf85cf0e3e10b44c793d527610b7e1208f89042a05e41af87dd0f9e0c44373842d00ca0d7c3ee92a127620a9c99789ce85730b3484a42b784a624641208065054e246c89a85cf115a0a8c4848fa706be50bc02787dd0d1e1a3414592a1018a0a42145c24121ca090c8b59135046e45ec7d385670a9600c43c6884b0e8e48ec15b941484a709040328023003202e47c4818103b2246445c820d123604b412085c1209108362e7871f27aa4aea0ecc243048245ac81780a511860bc445f82ad1179060600c802301720904032828906aa45bc824412d80ca090c0118237048200641848939051608340ec812d086a02e47c4832905be11d432184a30e2e233c13086ed0d121f743ef916b21ca40bc95087cf10f600dc9d8945306221abc456890f03c604040c082b907ae0a4412991770ba25532194c309127210d400c8023025a02e4145806504820ca4130902f0882242405288c28883019413088cf0fba4a843e793b128a610a44874435841a24e4032843508821ecc130897c8f6714bc29d89390b8a04b4106828b061209048be85af130a246c4cf939728563d3a21ac12d03b20834145893900ca190c13082a70869190e48384d3130511d648484d3133510d6096820d051624e4184852f0a7609042e2917d0b5e2394502412d8a5e14ec096824100ca24e4194826103b20a2c1848289209245f404d80b50d560aa421c842b07ee) (q (ReplayFast.packedGroup 6 0x1f743f1884f0ed64a84439856b105a4aec23a802d078201e4338875c803f03240c0801f0106065c0628065141a246419889651279065e00f8d6d1225060603281810106007c06280c9066e0ccc48c8903120e10d40cb89168193019406480828303007c04180c500ca22e446588d30302236419b83350716230445d8261285e592c3408691078e580c468418183020314032833112de22ea0c0c065019317ac0c0401f8106032400f88cb11a6230445d817900ca4cac13088d927621ec495087d10fba0c449a18691118623440cbc4e11bad007e00f80c90332564c062401f810603240d38215032e007c49e823389d6375a00fc72b003e14d41d683a7069a084403280c1051217acafb85cf0a7e02945c1939d130625ec3b2876b09fe203c43b93310a7225fc4c3865f0e1a1a5cab4421580ca24bc5c18976832f084403280c1042a03a43b292a1257601940cb8261130610dc4bc4197804e007c0118019032d0856013801f004600640528197832e24f20d3c0650182009c00f802300321c844a88937127a31a40cbc437126505fe2c0948b00e1032604180c90bd627d40628065051223d2064c083137e01942e780c901824fd449c40c98e26019446888bb0d0e13442d788988107019404180c1046603244f5819702fe069c10f8215121e24241af87e50ed6204c075937308720edc4864215843e019410a82b3014a4e743b488410fc6503c1af89a712ee1a64ae34215899e08549c0892e834f019449e8983123202944df8211273a27ec3b3817b0efa22bc0d3430d8efa599a159c92b137e24ea10ac21f00ca02944d2939c810708cc0648197018a01941a588b9119622ac46988c1042a13f406685d5137e23440bd84cf11760acc19988d9117a503c38a8ca30d0e3bdc96a883d096642742d885a9109e18bc3ea83cb0246047c2b4808285674e044614233919a03240cb80650466272c49e891904c2084405293b126ea4e72119c065018203244f582a50466243c4c789370e462542119c0650466240c497872306be4e0493f87e50fba133c050876b10264a841b8882c8467019413094e127620294950933712110326064817f854a27aa064c9eb032e2334062806504660e2c0648a0d13960cd44c1893d04c2592c9d883c70f6255143e8943713f5032603280c1018a08dc391835f24fe1f943ee876b25421f3c416802d019222c44ea833512b225ec49b942d04c2027c4e48291051e55142e086e70ba61744027830d07c20acc15a9377256d0326032872324fe0d7c3f2876b105a00b43ee92a110264e042ea93b526e64ec4990807b019212a41b840c9876e01441b5835f0fce1c8c10f84f700ca03041a5823710a611bc94288010ff60044403948502fe0324470896887170314032898f134e0cd44bb892f04c2592c9d883c70f6255143e89437133108ce303838b0d1208cc4b3468986be4e043f287dd099a204c95089c300ca4ed49b993b126425214406874d04b90e2e032899b13961c5c93f8e3d0fca1f743b58813254220b49b99321005a090c4b881dd13f20e2c12e82f90f4228243ab849329d5181e032834b0c0e266c4e5871709fa175493f8e3d0fca1f743ef8813254221ec9da93b10d12260c45b89bf127a1a044fd827f109e503425588e08d130194130893c8c0f019438a899306be4e0493f87e50fba13343b58813254220b401689c306e34ed49b993b126420edca42880d100a1d6492594eb091a4a12119c24303ba0be44ca848b1345065e01180650512007c06e88f7087a57dc4e78975142a235448d821109fa019406084ff069614fc01380230a762584303834d04661cd435989850d1205e445a89ff032e1a94105870d027e19340f683710fae1c44a028a112ce225ca45ac4df1bad1ace1088065137e27fc49f817b09a20294b3393052739181e4b08a1511aa246c10880650baa13f445a80c506960cf44cf89bf0e2e233c4ff927f0fca1f743ef868709a2027405087810fb6204c950887b109e1ac43598177249a4d349b993210ad6181c7b34975887a235447b891b0422273c0628065051224fc052939d0eca4a849d8826111ea261247bc065051210f4154843d127e235429688f7018a090c00f852f0a7614d412083370b8a283c4b08437074e26e4abc8069038a24c24b7d32b11812596995898292c722540b9494589ce062c4a2495f80ba39c24aec4d1298d25460529476929323940e74945844a4b1a4a1d607280925068b590f304fa4672168d10d05a243ca06cc0d9005124a60bd92ed2a263d3a259c17b042a12ca493c21f25a5248e23f8efb0cc60b1a490c21700d24c9429c491d808a524239dc73b04b924160179520920315bcb27436f86de4cb247fc36f2d59164e1b7859287bb0dbc1ee469b86de1a6a0c7c36f031d23ee1b78a2491cb0dbc9e948e386de597a46ec36f2cc5235e1b7961a91930dbcb3b48c786de38c2067c36f019d23161b7938a917f0dbc97045d786de175a459c36f2565075e1b781d6915b0dbc94b47f986de1fe244bc36f245122561b79226910b0dbc915402986de00a22a0c36f0a811b963f087dd0f8e1f3c372463b8c76308243cd65b203d148629088968fb300e45b6837e8fab090c16994068f9b009c00c81388f6709f414090208f53403413f90d08e8f133c6fd46eda27209ec815468f83fa) (ReplayFast.packedGroup 6 0x308a2e0c4f502860f1c26581ff03ee0fa40e780b5013617bc71685c101061ab41fe8e2689eb050c30984ff0a02307466e84a503b216c42b541d982860f1cab285c08287132c0ff81f707d2073c05a809b0bde13fc280814303b2020c66e41d98286184c26581ff03ee0fa40e780b5013617bc27f8505095212ac0a3814903b20cc419b8c23198229ec62b82cd061e0f2e3eb876b28a90766281850518e231ac5fe8a55059a087c06181d9091630d417c8c7882931c8c0a48c11161229120a4c2cd06be1f943ee876b0f9e4a340a4945514f60cd4528414999820cd4625414794ea307467482cd066a0cdc6288c75061e0874a1583568287184c01d823906d6132c0ff81f707d2073c05a85ef033213fc28184f50a0214143448a75183a32ec66e8cd5079612ac3458c750bfe050c0a481470ede049a345c50309fe33542808cdd0662314479e82f118851a2626581ff03ee0fa40e780b5013607842808505099a1c5465c8a730186087c3388cdf28ee5a9a338c0c30b9a4dc2309c3e90895020e2808505197229cc67180c3066e020c639460787d2132c0ff81f707ce073a2e9cce9254a336a2e8c4ff0a06324c24a85a9891e33521f4c5ef03c2559c0e2811b09961bf437a8501018e35dc2d483e90ba215742ad86d11b6e395c6d843e987d2174a2e8c0452486559c6cf85030a02334c23483c31b2516a626585a9080e29c46d843e9818e174426580c70b520fa46cc45ff868a030c476821d1b9107862808bb10bfe2ee42f78337172213fc5d983351716140c5d78b7f0e461a4411081e1170e123417b8aa48bff13fc2668bb28bf736dc1678d848bdf07fc26581f703a6074405b85ef2ace140475b83f707ce0ff47568eb31d96129440c8ce32a621ab47438ed102161e8c09c82fb0c8917be26581f703fe074c37e86f51a2d078632c82ad03c20d722e9c5d30bf656642f78e2704fe37fa2fdc7a5050217022fbceb31d2607141668dde8ba736c46bb8d9f04fa12944ee45d1894a367a2e0ce13094a385a2d8c5030a02559cac28a651bcd16a60fb81ff039e15f408d80c68ad73ccc1698e168ad315a46fb8dbd059e37322b4cd311d4e0b347164209809e014410445398a8e152c716453589da5192259d135204a09ec86a44b18bfe17ea238d0fb05a657ba237d06904f6465221ac5bf0b862372208cab309322fba1e4cc8f1922126456e438b837e16ea1bac8eb29310dc6491815709010ca633a83bb06f21fc43f6886d10ae229a185c1950d46555c195809705c34a2c9b542b388560aa2146c0a52839020e39194768003000404142618d2e52e211bc27f2265085685f80310f221e643c992350eae083642b948305b605fa0d3d34924f500062158000832f0bfc15441818e3e17da064c0c1124d020e0628065051202061b082a8803f1344494400180ca0d2c04185cf003e13dc38f80c9119a030410f802300024924a3c835f051a1f943ee87e30ed64a84439882d257611d4016804f0b0e09fc2a28567078216e4430886910c6496491a87570ec2215c96f948300e235e42c0817906161e12011c21f01821c7c27b85cf102a203c9d687b90eda21bc95d829301d603a4a3e85f7009e00b42c38545078216e4430886924b248d43ab876125be520c0388d7902f21e22000c083019223340cb801f043e019438f84f70b9e4cd46f68023042a000499484a909560832000c06504c20f241e5836b018208dc000931d124e388c6bd883d005a01442a28565104e16e493888610d16020422484b08003019413084cf095212ac0c0821f00ca03041c4871f09ee01942e7834b048600042fb926310ee21bc326846f249e4a8409f81a7052500062a28565076a1ffc430886910c61fdc3b088571af21604000848b072d09861e5821f01821c7c2e792bb29c21edc95088430ed621bc7a180eb28fa17dc01685452a010856251801f119a087c041871f09ee019429f802704824f0428684a9095612940c0820d050209fc194420d871201942e7834b04864aac2fa93c910ee1934237924f027e069e17082ef090a25b20c0c21f00ca030438f84f70b9e0d2ca2a93cb0eca4f4423892a1109e0a4c170873a8047233404180c9032e4cd400f821f00ca1c7c2e781810f6e21dc95d947d0bee15140119485033a20249e0883509b61432011c0650182173c3db82931bda016495d9335010a1c7c43b947d0bee15141b58023033b1de491f94848047066403285cf0e3e21dc2fb85450b0e1edc14984f70696090c0118237003209fc13e80b90822403c30988a510a1065e062806513aa263c19b8333126e243c5c1897a8303087c03280c1018a1dac074818113aa263c19b8937014a243a0c0c21f01821dac07480eb0e3e210c28684f706964cd46f6807b076e060423881ed033a136c418925f2cf2521410641818182173c0c0886f25424aec1499485248e4a120c0c5cf28fa17dcb3c9247293103264668083003e1c7c03285cf0182087c06481810bea4e84651887710de1dac40992a101d600b40cb806506e2263a0cbc01f043e020c38f8065019206049d080c10b9e17d443b876b01d600b443792a11026026c65186a70bd614bc29d82410b8a0dd40328371126d06062d7892f06c20312064c0650106173c00f80c10e3e13dc1a5936d249251e49c0835f051a16bc2d586a90fca)))) (q (q (ReplayFast.packedGroup 6 0x133459e476d88fa4f920a8c35102a2082a3aec22508950b467b482d120e11d5618992688e7b1ca4270850e897311dc25b84b90e6b0b8c0028ca88e1b0ae414d47038a8e48ca37ec02102711bd627f86b3835a082a354c483259e055c09c46a19d9a0b3c74146918d320ccc36a468b8126082a344c22703120cc40e646778416239430946738ab254b475e86190c3612c42e2424b8aa2092a002c00512bd18e60028900896300142584625800a59ba309c0052711164600285908c0f001478745ff800a53222fdc00516ed17de0028bf48bdf001472945d1800a5af22e0c0052cd516360028e488afb001446b4569800a5762288c0050c49141600296688a070014b294501800a59c227fc0051dfd13d6002926689e700149d944a7800a50d2225c005287904460028110882b001445943ef800a1a821f6c00522210fae00287f88797001480b4067800a019a171c0050e19082e002820a840b00144af83a683ef151c1f7863683971cbcb4c4149812e4d12071d26f006e38ea063cc0b0916301a041c48919b101fe2b6884880af071c09b4005810601fc0a48005040a072a002c1f71a5a031c337800500ae038c4f494c510be00fc3cd8d471a5a031c041807f08020ffc690926f1ac908161bb83ca829305240fbc0c71842031c27f8503183a122c60c41498cde0b8c063820503ee001407183ed0292046c0b4817307d50fb601894c487d7031c55f42e3810601fc1f983ca83970fcc6a341278a66191a063c0c703961bd427f85030e0619fcb0840c78a22020c03f820503ee05cc0e4811b02c20b8c0e584ff0a0213cc35383eb07da049c085949f0276004c22584a709ea10540638d7689eb031c6db44a78a0614141d683bd09e9105620a86091aa651a4727444b818e363a20ac55519c21fc443684a70c69049e0e581271c0610547468e37077a51a21f6c511010601fc0e4811b024e0114200813b0216031c6c243eb810601fc1f981cb07120fac37a84ff0a061c0c33f83c51925082655a82e683b300c42e894408397112c0e583ed03b20014706803d0a920dfc3fa87591a5a082448243ed83961444041807f0d9a049c1e5855d0c92187c70143cb879600120e5c00507da072c1e5c3bb07950fb6002854b0a22020c03f86cd1022049c2ae86490c3e163469d41cb80ae00140e5844b007608e4041807f2aca15a41f6857d0b82351c7708edb02d208241b680fd00f61cf42b545c18396020c03f85110896001402b85690a96038c01d86cd06fe1fb442b89e90afe19bc2f595290a3915a62a585690b8234840b494a70ba34aa42b545c18b6235940b494688b630a04b0b45699a8e363c778816924f64a042b541cb810601fc28085110d9a13fc0e584f288971444041807f1022112a288cd41000a15a4093808300fe144470181490c3e046ca97858d0a8a389a288c0050a96163408d85108b1b00141e0820901c6081427f850303ee112c0b9890505763c922b4c5691da115ae0188ed68ad3049c7438e0705a63744085808300fe031ca4f8d8885c71114ab2956705c514e60858f00881b008413b4149810601fc002844b018e015c6bb8401038e383409b83bb02c251a46964127855605242068149059a03ec08d82ab010601fc27f8501000a15a436680571a5a00bc02783c102d224143aa87750ce6049a0a4c5110292112a0ecc08307e601fa0a4c0c7010601fc40882ab029217ec041807f03920d8419c80f516ad0526041807f1022001429c80e32ace08fc70b8e2d06da185433a81490d4e1b3c31a8e2710fa076442445119ba2020c03f8005018e015c6c48401038e3ab409b83bb02c251a46a0407d84fe01f227ac3a51a91102e92f8817081511a613e8778882b35ac1678d3a87d70edc1d78d4687d30f040388511024d0f2e1e08d468623040c65541498896031c0a442e788d24a12171c5010a0615a4ab0856b1bc507feb3c800f05c507862aa82cf0c7105260a48d7683b316142c38e132b3237fa0a4c1c5253904b62a4803d0701020e09681d9000a020c10284ff0a0607dc28085052c22174433b82fd02e610ecb20811b243e031ca3b81e30186576c5a3412d825a020c27f85030606052409b844b024210520ecc08309fe0b9a0a4c0832af9051e027890482872d3c5a5848b16a504b604184ff0a02307460d84cf164d020e26586fd0dea13fc0fb81ff0a020fa40e78083025a17fc60e412d8286020c3038f210c260b4c7094083899607fc0fb83e9039e0ff426581ff03ee0fa40e785ef2aca050c30980b5016e026c0f0850503b204b4041814702920c441f387a48623026c041850504fa0c4475e8c7b18fa530c7374311866a0cdc6228a5518d61a440c183cb0621051e26581ff03ee0fa40e7814307ce384a096c1430c26132c0ff81f707d2073c05a809b0bde066427f85010a0a29d465d8cdd19d2137419a8337106a314463a88670d22060c49a81471c26389c63e83eb0b0604b470641d9899607fc0fb83e9039e17bc0a181e109fe1a9c75e8c7d1c263c6c344827d183a39bca0c85f68287184c26581ff03ee0fa40e780b5016e026c2f785010a0a050c27a85b103b232e4539808301861a9c38a8ebd28ee0fdc1fe8c731c1a389ca61803d0a9e0e042c68dfe8b6313d40a184cb03fe07dc1f481cf0dfa1bd428085c10b6217fe60d84cd1cba) (ReplayFast.packedGroup 6 0x309e330867e949712345f34a478ab2164435a85c4943b292c50e848d148d2b1e6168ac7091a309a698c54b275609322cdc6b70d2e166c2034b538d72192225fc4bf16a534b6af8861f140b044c0878a0505893486775833c9a2f2b7c60281211671344ead985049a233a241ef42bd857a2b7a43ec58710f9343e4f4854b2a79341e20a88f7018917e62ce8599122d17062fc85c099b31b9c9c84cd38e4a1b5265ac1f3084925c61a8897098fb13a40ea42cb863e53e41654c658df21bbc33f49cd8b0e273262bc53704e92a9e3928aa696972d3c5a5848d1521309629585c49833466c16690aa980f45c4166909697eb448c8d782cd21812efe0f881cc801b0ef40064bb7806252fa5d7c219051523ee06288fa8afb088c2be479f8ae21e7a234c55108d101f601c807c8167189c059499b8e32266a348c72b0d21035e0a780d681db0174076478784221e1a5cfd3eb00e9148e1b593a28893148c2244b8b866a3442444c28111112e1e2748f2a9707088c91c4b79a10a0b3489e445b854e000422d4b7782f25042314c6292a9e49a25b6c113041516a62d48ce696d3031406741a9a7b206a249fc93f19612d5ea588c5c93432214241445b8bae2682013c02708b5020e24a808296a70444303496792ce0b8a5a2caa1174a12645d14b0b8e4e1b5a553c8dd13221ad417140b3862e0b12057c0af016600a23aec3430eba0cea552caa5154e2c2c55549c38d32270a585caa709222eea584c6fb0dad2a9e5528489092e2a9a57fc71d06b129c65db8a7117652ad67e883b51f912a965508ba3091a2e7a321c6432c1a32d2538c48b175d29a65ce8bb7092a2eca512c85f0675285e13d8fa6942b38bc5074a13a2f2411413d910694232de412a4a0f9c0a361c13d8e62941b134c59c4a0995ee2be42668afe8c83141432045c18b8259cc2a04a078cce15ca4afc66712bd28161a7820a93db442413e917a8edf27b43b795e51689280e02e8153075527fe2b3947329051bb637690de93f700fc94349f984fa0a0481a49f79f1a09f47d349f58b3a09ca4f2c051009e452a4e6c3691399277e2ce82e293a31cb433f870513a12776120816f00ce0114105805f012600a24edd01b04fe43ba4e8c72d0cfe5a6c4e849d592da236413f88e093a31be428149cf87463b54a2f49cb83ba2b8218cc983138e0d3c31c89c7063208124e4d10f11c20a044b649c784e609c429895c493871c9c36949bf9842518c60249b9808a59324dbc313058a14dc6e149ab893230724d3c26f0626269633282ee934711dc17149a18b4215024cfc09304ed14f629e845b213d266e38d87111a0d26662a985572bc244ca4cac5050c8d264e72a8b6b1eee253c9ff469d9b5610521f7c34f05c60fbc34e498b8df2262a481c9030bed264646e867e931f16442e249838b3a260a4c5c5a10cc91a8e35194a49313057410549878b8616fc332453b8a7614bc2e2415f8036057a4c2c34916d5260e18d827293031444979493f989230e449f8c0a92ff55cc57d497d878239424bdc005075125e601080dc92ef141432385270cd925d611281ce92571af44954973aaba11724b8c66505c525b64b69639077e584a4b7c3f91bad25b6826905107723d821b8d28b06e125a608c80288d3b1a742a049679cea199c2a04965a34e0b3485b496195aa31c42468c7492bf0e6c2b949599a2601c249fc145195d24f6631806915b124ee23c820a927329cc2668a7a926f086c50f493386a618e4953469b8d3656d2497c11125e524ae36382e29253088c0e749278c720e9a491c923216a3e041d990ba9247248c1df83b11ef9248e7bd83b92161199633486650a81246e144806506a609b418c8895041524667f98faf04fa3e5a0c7c69b031e131a48bc67b0cfa0b8a48ac3c1076a3d8a489cb6b1eee0efc728490f8b2a15020afc02102bd230e25381bb035e230a486c4f30c95242618c8338920f0c64049858892070c641054901851201941a986c50b7e170c288854091ef1aec36282e2917b411c45e90428edb01743b648f584460732475c9251a7a0efc76048e1aa6e478c7f083b11fcd2366b3a88d9122a3eaa46cc3b107663eba46bcff3076a3f9a46acc972bca2ce2460c991118246fa469c5731159234604589f704e1233e04480b8919b1524a5148cb8e4a1b4a0e0c1fb03e607420dac1c1036a082a006c169294e276c3fa800d0eb22412461c15f041523068e583bf1f9122f61df8f5e91771afc28248b9920a41ea45bd109077e3e32459c2d3209522c602785672a1522be0858028915703cc077820a8f0705ec3438782914f15749db48a5944229140908a2c9133226480e8545203522662a5855120c921f696894dc90bf08940c481ce90a722b43684851831e1312426d4a90491111e2aa84468fa31f4497248278d5a1f0a40cd25f102e59e4007844e902b00dc93280372a752046412849c8ff3197cad347d58502161444440c7818e30820d5c58503551f4606895968f7313cc16347898f121ee482c827b23191ee613e82812065166e2cd83de897f12fc34747b7864a09da3d8c69b098d1e9601a954681c701ec0714525a4d24d14ab041ff8a9a16141b584a50c12213429288070e8a07fa063c0c7092a123c6124789a02a447c13f90e88f0b43b480c827f22551dd65df8ba5173e122c5d1476f89a6)) (q (ReplayFast.packedGroup 6 0x45fe790830496bb45fc13d910c865b0cb45b08b67099a2d728bccb0d22e945de2698bb29d8307e41008ec0a2eb0944ad64c5597de3154677932b19d5213601b884c9b9b4d9c65d4d03814a412a67fce1305510e666f182e2865b33fc26984cf1a05055e1638dcd0589044e178834d053a0d8c168928b058e0b1472b8021003a044c0ab93c501ba0cb437c8398979f042c3258bcf05850ca62a38328a2e31654ad8939488fb11f4105440d881a0b8a77fd12b0551262616382c502264ba2314c3511dfe11843148295131145be14c82a8a2d70b444c0c9811841350e6a19610940b1bc4502514b843e566a89cc10f058544ae953829aa05f42a488382d323b1350e6a182031c8a40ba88fce0924d144467ac8f5705a63dba4cbc9972191247e80b891f1f9143ee1e18efaa09b558c0c5904ca1e33c1490b805ea1db24e453a46a98cc61aa2875d5710cb9403e80783492232151c88a50e99c3206846dc49ef8ace15244f7431785d60c5c1714bafa14a0b4c8e44b21869e0b0a25fc8592bea2682088c111097d2c6685a82cd23492a2e5458b2a8ccb510c33295c895172c645908baf1515439645b90fea1c70b4c49150d18a1e07c403a50b187623ee2834d06903a9427e7f182cf1f6d34260f9850e8f5f51f43d792ba85c30b84162405b80b60372056c07701591996184932e85831994160955f25e933fe67f8d089e0b03147828b829a87350c4b34979a4a213fc4bc813a896f144425b509d85b60c12834c1390212074a82ec033007a3dc27adcf5b1939416635f89939a26191a4c2c9851325413697b95630a661ec273fce7f290507360fd81f3039929ce65c8a7318e64d9c66f4897883a0f1218ac1f9062a0bba347c6fd0272225c08582ee86470ba417583230d1e082a7c5cbc5221131fe7c591d0978b19d4886491f89a6134467e8c7f19924d9c53f40d989a62a2206ac0d501b10946379891e83c339642aa8251290e0782478c6f111e105665e282ef02b24b6a503c3a1140d411649283bd0776356a819c5cf26c140be50284828d431a84702502b82de082a7d5c0050af906f60de81b10415268e0ee8eff24811bf600a86fc896f4bec25b89a31f5540869c08b56a03b29549b18a769d83026444241db8ace076a4c0c9ab157d24ee33a8ec0897f12fc3808477130112fe2c8963b130212fc49d4bcb95762f2c6068baf17f52ffe87f9197059e47225e7c62728752b165ff8bcf158a2ebc616432384160c8c6e450199f9218c463c8ceb14f24d9c65f501796a22ccc5169367168d405644b82eea01f0d242aa854b23ed3f2663d8ced19824d9c53d4d438df6350a20fc2c30c4a0b14087841f2b653eae28892f69f1747348cd91c51cce44227b4d2531dd53d9e61184cd18353d6e2668c949e7b088c3a14f3382a6120c787c6f11e1d3cae5fe938118393c8692096109e37062c2614f0f8df21c044b34f0583a6061c462414d8c960b1c0a681729dff3bfcafe474383aa4b9c3a14f019faa44348a981d92391020e0418c929dff555c9344ef7826e4b9ca004ef18cea406a502c6f90e021c144b345a9940a0b1a041c0830b513bb631c85409dcf441c83881a120213b86a1c963723ca0ee48fb47b7969e029453a45ef81261eda206c59d064210342f74edb993a2ce452f8c97283e32222bfc04f0ace15fa146c21f05193b5e7aa8ea30a813b4620e82049d9700f40198f789d6f0014105820501aa00a2345c2a1162d16de047868a849716dc93a824a9a9f353c3ca4eb3802e4da2756d58d12053a9e05b80b111293a4e2b493ec8b1b042c2c64e8d9d1a3dac1dd8f609d1b0ef41e090509d13007406e810e9d0f238446c827d221d3a160e883fb03991a9619086a496e749cc5b980ea9ceb197c28149f793ee3f4a4efce3513be370a738c5872a4939be34c83389cc70a8404b43ef8ae60fba67fc4d119fd39760fd805e8aff4bbc2bf492f8aa249da352c59d0d4911ee23d892e9caf043c163419382a6259c2e08701032658ba729c04509fd393e1e08fd69c9325dc1714e3b877e16c2264c27b099138de2c388889c630e7402f48298e3e20a2716d53326961e82713d5330db61c0a709c5e71c25385e1538ab708560e9a709c0db0535383621680f7040900960128276846f407c11b90f080db00cc0364e09a68a57f2589c5af1625381ead488590212041c45593ec95d32b942d78ae8826b0f949a240f3826a03bc079806690231fc433a88109c07173465d4dffa5b24a646f6495d8b5e1c4c4ae4dfb8fc621cc50c4df79bda030c9cf4de78116378e14b95ce9bbf0d7c3ef887b08a51b9e3738df2943316bc2f946e78dce28626e8c0a51abd3736089832c9b93043c1644dbd858e4a2c9d44d05a6820d746408d049b6f0b348cb4d2181a234826d8ca09091a336a6cfd61d23b536668289115050247d2612c5371849007e59f8ca7003e32c26c9d091059a4512469cdab11a5363e6bd91129b132e449c08bb29b0b0c6c19d4d7ba3e60b3c8d14c2ba8564d6a594cb2918562ffc00f8c2e9aef0ba418a820a9adb483c14090669ad730648844d65a2621ab48944cdbaaea336a5dfc1f9177d06de0e181b70415354e06281c52d49352638286f70cfd351e0df81b30415262e380898a96db0b24ad9858c821f043c5b64d4392be22b26a0c067027134ee39787290c89) (q (ReplayFast.packedGroup 6 0x325c64c8b3910523252238c471237a44cc16690ce933326649564b598aba5aa25a0c5e91a0d2cee498892d1332528a193c955064d2ad62e6936281574ddc0554a47926224b41df8456824f149c09340aba21e39640554a138d2e5572501c645054e15642169058863f024c18f95491b91121e502848691d7249476388eb0b623812480c10f120127e63618d132785277618f913880db27745ff89f900da0b3c7ea49f997fe01b47da49dda1fe01b47c649db9b6e43fa4cbc3591b1e0efc7df498d84fa3ea2036c03328ce01b249bcc0b17f630243a38b22818f0dc4063491ba2e203fa480ce572b661ee2466c4b32c8657a4478890104f643fc4668f8c92033d7c6e9904291e33e9c6e9917291cf21f47d448bb9f1e0f0488a41e1859e078243ec3c123091e1614d8e132bbd1c5e4b68923006a275446c896d10fa2382055c8e112da02ac46c46ef8df21bbc523470f88ae24c41dc87888dab151caa146738cd244bc2a691308cd3152c2a3854522650f2e7e18f99059e3fda1b8c37109920edc1e5466598024e0461644c9aad63fd21e5d11d23fa0b3c8d54371876a0f042478fb9059e3fa21acd129241a0b3c8da43258db20c940fe86ff1d7213141b843258db20a9c39b822b079610b40b78775209217dc192850313b9040e3ba845712620f0406384c902060c445a08c391942052c1ac44c991ce13243c240e385a230840718675178a477c140904a88af464c22b89da891f0f041da8f9088af27e48c944519fea3e041698f9687d7031c4cb8e512af2040c5a0835906210b2e105810f0595055e72b958d02ad0e7e55a83c1076e472a071d1cd23b64424071904686e31dbc1968ca5091e33e42288cf086b332042bd8ca7167e2f846318c8f02f656dc10995f88207040c24a848b06b1040e1b88103099e2d621b8ccab091233ca1accb3b099e327a1a0c309126d09461848251042e295a06cc0d915050b8613e903685bf0a5448d4251861224dc56c421984fa45ca0accefb06e104463008001292a04442ac86730d7e1ad40ac867b0c7a39741e2415982221804a4a86730d921ad435f86cb0ab2168c1d680010c8e509429985370c32187445d83fd084e0f9421b83eb09820a5c144829d078a05641828193075601245398a711426590c2598e5b0f421fcc0a191c3094a47020a1c54906f10446300811105fe0aa410c8725292a0f14ab88c651afe0b7c31c865f254e0a6c2e1890e82231804a4a82190cca0bdc1fc92ff07ca0ff421385c30b7e0f141c481110552403c2d183ad00020d040a186c50d7618e45018251251624042e382e11706088c0d78faa85c30ce480b9345203a29cc3348d89014a239a128c389068205840008f3309820eac53982511706088c0d7800484a30124928901714e2487c052898d11f20b820a1c5a30c0204441e2838904320fe433292ff05ee109c1a085c30b7e0584154900f075a0004478814308ce054c988839d259e1504945845717562ffc16883790afa1fc4412849f202e133c53941438c0208641fc82510b4604441e283890cca4bfc21383fd05521a9c1cf85330d26280c1d592a722561b5400d870f0b1231542ff921f06b2050a1cfc3c504320fe433292ff07fa170c2df86a7000215041cf8a71243e0d640a182231e090d66052904b208e0ca482143419842320477642e1a026400c16990548433180421b83fd084e0f941fc8ef105f20bfc18182a9078a0e2438b8c652ae2168c17083411f9229cc10c865f0cfe1c3c6e6940d113e1f9c1ac8c75126e328a6e6ca731f9243b42668ce51b9a31d210cc9612ab608649b08ca31c050b8661282e10dfa04dc325921705364d942c447178b46308c5fe87171dd90b860ea82e09de318041fc842707fa5944a4a85a3075a00041e2838902220aa4778866514063c0419d834303122e0c1118faa9e03058480c8f008ccb180408886649de3109c21b85a31842266c776cc1f148a37fc6084665884e10dc332411185fa0442590cef1203d19962d186648433086410e8a20926f087c49b47b996421ee272ec5911dd930be0d7813282230d840884669ac82133c9b18ce48ba319a42e84c29808e3b0c0e78e5d12912a36614848d185d286e50d8a8c9f7f3e547f882cf1f7d265e7bb8e511caa52ec4cb4cc589ee13ec27e8cc4a09b3b0403a502f86de23742e8496991ca25a27b3cf671dce068416690389ecf441c1669198842b152c10a46718e2619c2165c09305952ede2aa8bb681c70a040714ef786624eba503c5e3140d33ee1999326915f090c457490f8482243a4f5c001054e27aa4bbc6f112ed14f6295853c99c708449ac41a78aa2069a4d3c241134d1e0e26887828deb010437a45938ab2164a48fd0ed0a3e33ec0528cb919c6507c66e42e185a2168c61282e1123e40ba704cf671839350e6f1840c98ab2ed451c8dff17511996a2186650b9a18a25aed3950d2203fa4d1c6fd0b1118a65758cbb093232fa089d3450d2e0f6c2c4411187f20f941fa843707fa0f142138629053a0bc41b28363022204dc8bc80012c22260408982d10a6e14ac6a18c2482230d3490b921903aa4ebc08886fd1dee162446f96111302284c241921518fe23c45ae867518a918a600082a9060a268c11a81371e4218a48b549a3860a075437e917f209a268c0ee8e090b114136826852b25ed) (ReplayFast.packedGroup 6 0x240e00c8136920309d4138859d26c923c60ee95e69197167413a48b3a4324b9c2fb476f859e44f2352d00111664042332c0c51afe319421a88ca8c772bb47c64623a26a23c48bd456f975e43fa29dc6ad1939111636286bb0b7e259a1d4cf9702d241e202ec56f2c45007e00c843f003e0be43b7401f80ba007c00c82a7054603c414f80f7060a16a429985370a56188c612842d1681017602e843f00320b44222805d05a210fc00f85a300320a9c151829f01ea0c1456283a90996075454584d318ca334c61143a9854e0ea2222c2f90c750ea64dc866480bb10fc00c843b00ba0be4582405d803e0fd4216843b01ee03c415180f5053e0a9c1fc801901be0c1402e86c50d7616fc2e189010752403c7bb891316d62614a798049124d0ea6362895b1321017602382a70a761d741a18c2900ba25220afc1dd2c21007e15180f1053e03d407b815f075210fc4be890305f210ec82489c900320a9c63288cb085a271c185844505a2007c26583f30cca26e4af485af181d11162d489dd0a66081200fcc6505a24b2c195853103f20e8c818844516521a9400f8bfa8d4b125ca4686a492fb10fc21d8829803256921d4c43b087e057c07b80f501e20a8c1d482f9085a20a242fc97d1eed20a663288290e4a39d46bf482986860cec0c4885f040a132c1f985330b523cac48980c6875310fc34e439fa61235fa165c457078224c20afc0f701ea0a7c07882a3075224fc17c843f087620a4824809700320a9c6329571119610941cf82d10b5205640af82ca93932efc4e485f6873f0e7c6018c0f18162fec60689f98b9a16bc8c548298876006441482d102b22a924e4cbbf0895264e174899282bb07740ae8993863e082a4bacefb2bcd240e21d869d80322c121d4c01907520be421f843b2bc518ee0ee863a875303d490880f7053e03c4151801901be0c14337843f0d3a242c1d489831206264c0fc8975099610ec1f989c917f64e0460549b980320a9c562938115722f2410d903c92eb073cb2e834292171c3c3c4845712ea24c234ec43f08760064182866f2422037c41489930486574c2d485330a56188c34e84cb2c7e0fcc88790e31dc11a7634e890a932739547bb8e512af225d62b2805100de19a4792493f803210fc3b7c43b1609007e00f876f270105260a486a284a71e2422b82531261057e0af8c56921725d41a148fd876e47ea469c3b72239233632f8d7e90532a745c04717871a59443d8414596f62e9c5c2814517111a968ea83c11f9d188627986a505c51706368930911a515c6ab8867f0f72007494a422b88ee15c4310866c80db4e0c2c040198e2e170400c806d04560c0c05a864503fa13c40e9471781ea170400c806d03fa0d3411581d309960c0c21d902107e60fe437f86f70da60d3c1a890450a5a24fa2e0c0190b8201b437b816101be07140e4945b06061c5ca73843b14d22d64492904529e22844a518d290502358238bc06d0b8200641018207069a1d740e481310dfe1bdc1a982a70da2168c21d964d208a31745ef9033193114be0d7902a80db03d421d801904561704098812f00da5aa44dc842d0a5a14a429780cf02de1c5c2ff820b178a06bc0c3818b2caa197c13b8c548e2f0064098812f019e1c5a036c5c100da03c400c822b02de17fc10581af08760064115829f060617dc5018645209213bc5344627a5f656cc303406d80321704098812f01e208ac17b843b02c2037c0b786270bfe082ca0081af1e0a0124af4806d18091c5e00c812f026208ac0b78627041606bc878462783922da40de45c186060064296822b273210ec04143eb8de61bec36943a9862644e2192d617213d06462a8961f24f5006621d80191c3a0d3c103870506a60d340b080df06060ce407a8191008a59345ac813b087e0fcc08692cf0649064669794f11b0e34f470288eb142a392a087d1390c96189c29b88fc820718e41d440e3877a0eec7cb40c798ba02ae9c08c9681270774a2f83aa803303d4181822b087610b421f8019012603c47299399178a0e7c6494093887600641f083f307ea08ac14f843f085a0c0c17e8161054e03c419c83431ca64d144fc9399242205cc5e28775027e024cac083ea81271c3c649401984560a7c21f842d08760c0c00c80f10156031c9e280931036020a063c30302c2037c4668a68815708ac14f830305ee315404b840701560b2c0a98082815708ac14f809706060bdc06f80c71036082c055877502de191407140c783f24b2404985f724a209d42988537074e553c534890b180102ae04b881b041632043ba816f0d82038a00cc2fd06860ce434c843f085a10ec18182f704560a9c07880ab14060fe41f285bf0d8a170c9a289010032206c1058ed5018e324a00cc1f92592046c92884ff124e00642e080c7105102ae21d842d087e03c4181822b0156240c0a98ed5185902ae21d842d087e03c417e8339060e0c0c17b822b02c2037c055814d021e4a2cae995f10a66188c967820b1c1a1dd40b78717167502ae1a18339054e255435180ab25861b0c20389930a520252055c9552592494419c819102121a8c1a1869902c20a9c06f80ab0de21b1c20381031a224b3a055c6a70da2249c26580ab167658fa640d2f52b8227d472486d298ab41245344c2d8eea30064e48c92978b0e941d180131e292eae03d96789053)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x287a07fc32101fd09061208e2f003d12be2ca8e2f1d59090614f84af0ab203fc12094251235090612085590e4a165435a902f123609d401082f92be130be2c785e897732c548bb8bb8985b05a450b471b985a1c6c38e8c62985b32bc3918c66985300ac05c9210981709f484b420d85a647da0d5c20d1f09064603d927b0356161414085a909a206420f4c3b903d10836866820d20f907a602880310d9e09340f4879107a7124cb3d420d841a0f4c805846b07ee42e2235c3bf2c2d0f4e10680312a7e1e4492f854b08d6433c1e98e3b21710f4e1f090c30b0a01ec2d4819107a60fcc26890c888d7302c106d093041a402c14090cf215e18041fa90b9077e38b4a50828901be0202106d0930a9600c4027856707ee42e41df881f0fd61fd43f6846b0419302e1fa82d52171300602894b729312ffe84d91288d37198c34d4bcb83f607cc0e74bc983aa2c523c2ce1329d21e125e2c6fb1dd63a7a5d7cf4b23d108fe11f94ee910b00a400288851cf212120a2c145174926163f587f50fda083691a8759041924ee9df890308291a86a5786f70e0a261433f8baf0d42308449d8ecc8b6b155c1de85b4930b261421c951a930b026c5ac8405208a0d443d18baf16b224941a78351186e311c4c28aec975f38d40fe834d038a25525d3d4d71e892ba62879610954300641538ae9154105660ac846097134b2447a4b8584464b240e84b81803200047534b6994ea4e0452a4b5d8136039a23ec47d05c513ce0848c2e864713cc1914b43a2a20a048124b41806e343a59dc6f105d61ee231bc6090c6d2ca6787847e8fff008400a826d0e191f162ac87c52b5a245c62f417fa1fa2cec3cc87f302fe46a467083bd1f8905fe594817f237a2d0487e855116761e54432879124be0f841f991b1236e01ec3ff85a909a259e20bfc3f5235205fc8dd4b3b967646ea0bfc3bb02fd2cee59d8b4123520eec59d8b41235205fe8cf8fc521fa00fc2a5837f0fda215c3fa87590fd648d48a38567009e520c16d836102fd2d0687e83f720820a041fa91bc967743f42a59535105e46a4594c3f720812c260df8ed11a8d2b169bc81c502e205bc7494ab995723fd41dd8fe295730ef41e091f6954b49a40ee4a9d9dba52b2547c41707890c26184835c95171bc4a8846798e3a19e250bc04f0d9d280e34c951e93931e1439f49c78a6214a49f08852937300044bac8bf055120ce21495968e8720cc1c0462184ee09c4298859906a610522d4c037295620ba2adcd7927761de2190c321053a16a2264d15321aa0b3c89d43218ab2156c26483210b86188408883fd06860c0caf4966d173a297c6818b388c43156c264811106420ff42ac86210b860d0caf48b9d180a297c59c80a50d49188619081368b53132430082a90c42156c26481110b51188626486010c0f0bf41544485890a120437886f9098e181a23dc47b04151326151862086430c8426486218032156400f855906a2352418244c985460c86300855b02220f942e183f907fa156429585290a4e26e4a4a83210992110c29a822928b614b418286f30c4220ecae88efb22411886182931502ba579a264c2a9292a33fc06d873f0c4213249a3818b098e3c6c93486f918ca595c56144c988521d0c4ba94e525f61fa4920864b132e43b45048069099125d60ea877312251d0e7048f2a864318044dc82a9292a156c08883e50b860fe41fe85590a5614a4293874319fe10a406d85e7064218841828c651e72271a310c223170614bca22432185f20bdc39b89cb05d60b8c310832124d23c6a3a1c4430a6a08a4296830511e21d0ca11820512e9271e0638f5b192d26e62ad811105fa16a617f83f91bae2c12191c3230b51132626483bb213e3e3a068d28b01a250224c8c8c52c2126161568e82924303042e7892092b70b0c16280212a91252682488de8733504c1cc426b8b0e09aa485cffd201209f47fc4475ab9611d2481c6f31611234e17182eb0c491b3e01894bc8bff090444a827704ea0ae42ff444591a6180436586cf120638bc4698241088a23dc21a8429084e020a481c5e716ba10b415448d3885603fa45ec4f103a91fe630094948fb30e8424246c5877a0ebc7f246bb99323174644936714bd189e7af8a171f19188e24788d31f2d17ee5478b4283634b9420340f3a3ea0ef47f9401f927e06c4332801f127e0be415380ef184a192c0d883f507f203cc21d85a305460a7c4818199044a22cc80780df0c4622f44ad921517fe01e43ec41b1803e03bc15383e5127e10b421d82f9003206c435d86c5053e2524112954501e2019ca7286271186249cb5f41b1803e03bc15383e507f224fc216843b05f20a8c00c9651184a0d0c19d8225035e4d1407894e525f61fe42fd410f892e5232077c90b087e10ec0778949044a0a7c49f82f9003e0064078899103621bf408792e313092646485843f087603bc4a48225053e00644598985a0925692485c01f1292072448593091afe24fa4bed6a9080d242e49f82a30676007c4a481c9087e03bc112829f085a0be43378019087603c4253844b0dfa539409c88c300560114203809712160e9c23c853101a24c7a485c01901be242cad2495b80320a9c5e540ef803e252400c822501de019c686406f80de4984a2440f38032010405a80f2917b188c45e94ed21c9252600c8137003d) (ReplayFast.packedGroup 6 0xac40a587c91df109e68388249215a153c85583bf0b620b5413e881f0fd61fd491a8759210627ec56295330ad6030495d821726ea03a212ac0a5166d09261fa90ab04924292127d4992a1e124ca244249a0e2420c7bc881f0fea1e6c85f8ecb0fda215c3ac87eb24be48d41df85a319e654cc4f494a10ad61c6414482491bfe093c80083f12852429ca669094849f09ec3d7424987a61faa101c43b0221007e053801e83ff10b415941fda096443414091de83eb029c64041a9833204840d489b283c30d141a58bd482570b1c945801d095a39f2053c1ff2a46029c70081e102560fd4712412b840635cc0f0825516b234a4a658db929ee387c2ae8d2f04761bfc0fe854507e60f849218e0f098e005c1b5807b0b0a4dec9f786151c29049603d858527dd029e05381ff2a46078412a8b590aba490c5118d5b29fa348c69b80151a3a152c166824f0f321d840928d1d03c209545ac8d23069e0d4c13884050d4234ca092c015069e0d4c28f82710249029e0f081ff0aba09541a783532486288c00a80a70a3e09c40928dad29ce2852092c27b1a22539c73d40a784aa07840ff855d1446548c5ac834f03ea07f41a68405039e029c19c8dce814f07842ae82551446029c85f87990ec2152c018834f06a6049474b8d81034235e42d48e6129aa3a42092d0bf0f22205c0f0812507c207842ae82551446368492180170dfe07f46ca84c726f620ac6cd412581f60b3485f87990eee152c0188d2f009e148c2578f0b034204aa053c0311a5e078412a8b5904760d3c1a98de91d3a369c16680fb04921e443cc87770ec2101479a81a11af204940538e7729aa3c42103c0310782343a0ffc27903fe081c2fd8f51040636cc1a881e103220fcc79f435183c20f8478e420783fe1c2c13c82071ab600c42fd8f45174e100c1a8824c88070d3c1a9828104fa369ca4d8e7686a31c2c3ca886503c216e435683f31e69081e0ff827903c20d3c1a98203040e34742018d23088e1e643ca876110ca0d4401b81e11c5e34cc1ff827b0d4335e40d08d54880700dca578d3729821e54432825503c20d3c1a9964d06a30fcc6b08d550322545c6a594d51a65081e0ff80311a5e013c2b3870b06a20d346a483c10cea160442e83050eae49f2101c3f703c107fe70f8d2903fe0f0412a81e10806389471486ff0dee1004368853b1c3107fe6b98e291c3e151c697856704f2078411d82030dfe081c37b834d0bf6389420286d11c321ab435085eb07c2383c1b5858503fe38547228e010c1649c46c7875d29291a860f086a107c2383a350c58506d6387c2a38d2f0ace08ec0ff86ad1c2a16cc7228861274e38022fdc2552c9a078213cc5fb04f21fe413c85fb03c20114021802b0d411c2e2a594b48d430784697823b0c0236b46b08def1ea2013c223879107c23c5c1b5807b0e7203ec07e8ea11c8a3cb213cc2790bf5147e0f08043002a0d3c1a9828104fa09c46be42798b460a9c2f581e1008a010c00a86ff069e1bdc0fe8353087a10ac1f983e10da2131c28f86a10b0616142c382791cd91a8637b86ff0b461b440fa81fd039e222468e8da1123e536228fc1e1008607d402281fd039e35cc874851f1c3117ee2fd843f292917ee0f0804504aa080c0fa81731a922c122dac5fb152e2fdc54a44af87c20782202c3f303c1095621c843b2929083e1079583143507860f08255080a16d44928d291a4612bc3508d60895f080c0fa8353095e539c6998d6704f6371a0f0c255013610142da820303ea0d4ca578d291a6e1c2c6b084af293a539c69986a71ace09ec0f0470b880a34a412a89250d4341142d84255880a09543508d1c8e1315249f44405924a00cc6978351069a53c4384870b1422101412a86a11b4e36cc6c083bf059e27cca45960e8e1334bc4928351069a1c2447580df0032522403648eb924a16d438488eb06a60202475cd2f006617ac67947f98c023892384ce1f0e12037ca4a87f90bd63d145d388888e13341c69745b591d638bc69e8d2f124a1c24103834d1b0e283c6d28e1f0c0220ec06f85b49b4b23ac7178d87141e34f44928e051a5e0efc2b3804f069a0852507c09b141d01b602780330a92159c1df806c9b1f0a0470248eb91d6361e12a86a11b0d284650886a104a9344650a8ec69a0f0ef4a5042198432471a682cfef0782482a1f4c02f02d20fa2681c1a11fdd33e61e0890499e70efc9434cd3880e109cacb4c9388ce55b2037c3b900a201ba03fc36900fd2b160278da48433086487f439b87360f12438cdf30b5e1c4c43848ad8aca0ed42c047978a8222b42c886d689d313a4afe44ada752490416343af875e12b231bc79710da1e6401d82d30c124b7431b47058e021c1229ec5370a791bd635086f4921b52bc486423f86da08fa0c8c551032127263508ac48d37036c4e4453f8a7e1a6a59dc8cb26bd1f663948c928d671c0459d4667866637e21a0c6670fb1094612885070681090615382408173010405c81b90d421aca655c2210a0e554400c914a932b0d7c68247cd8a0e36c2160c53f058112feb5284be8d1f1f3434749778aba26522cdc6b50b351c1638289768a7b14fc29e41a784fa069a089c4e5022532963508e928d3714cc34d4ca38d42381a64fc36f2cb9324e34b95fa990316dc13a4c57a4c2241261bc0452461083e10782110426)) (q (ReplayFast.packedGroup 6 0x2ca627e84f7086e2c7e2138cba96131fec40383e52d0a3b62559ce692d3a3b62525ca4b07ea0ff41bd8ab30aa6200c6d4814389f613dc33a83bb093a208c0a14ab389f613dc6c6968510122094559849d1dd22bd61e08d44956719d47744a4b87ea0f941fe837b1b2e3b6401c8f13102313ec27b881092d713e427b9682929713e427b8d4d2d42355a401d6851006496a408c3bb102225aa31bc5550c6d0dee6b4837b1ea60ff41fa83e51b6a3bd478f968524be1fac40f8f4c86f70dec71548319062135a232c0390a9e0dfa1bdc37b1b6a292c77a85b11ad2292c1de8ef486f70dec3c8925f2d12252a1bdcf4d14963bd46b483bf108a42fc13e8e811d9e03d4045846503560b341bd817f0eaa3cc2525ca4b07ee36d2525c3f307c23d040c88f1e948313f4a8196971019252e1f38f1e928f200cb44448783aa486497d848689734b3c9fe822f0e5e12e4a8348db85621a0c9fd4489892e122457a48518026006c4b14839a95a56ec6f646c590720eec362483990720edc1da8fde9073393c8f0474b8606191226dc005074910c62778644882308443c141839bf623b20bec41102fa0bfc5ea417d958a29045848ab3042e0d5c3f2876b02fa060c5ef806924e610a45f24183886e05f65e68b0915662fac24b8bdf02fa168c2138be52322060a0becb091566292c5628a4116122acc10b83570fca125c5ef938116ea204c3b587dd02fa109c20884cb0e4613dc1a28ac514822c24559821717ca030ca2a927312a2026c0b38b1f0e9610c4594807517d20e242558e6a88632b14520872317ca030c4a88b1f161207c45c58851030710e45f6417d958a29045848ab3042e0d5c3f2849717be4e042658b7509ee204c3b587810fc21efc3ee834506aa251c4a58bd311b606642188be501865154939809b013e028c03081670e9605f40c1801117d220e459484db1d364862218cbdf158a0d5421882a896533d542088ac514820194751807525064c1c1c48be5080e0f1c73548db97a60d545848ab308222b145208065163e04dc246812111b62ddc5f3834d17d2132c32f833d0d2e1c94b2e82e30c5a18f431f88c91c86175c5f28bd117da37b41c48efa96130c0c20849b387ee0f12208c411087226ca208c411158a0aa2208c2fd161210445f54b09886e26ce58489b317de2f7c24a8bea93672b145208b2917ca030c4d982a517da1734119852d16ea2fc49fa8b1e93672ca45ef843d158a26ca594cbef17be12542148bea963b0f1c9a249f995f25ac45a7485197e227e45f24459805211644284ac5853e2b1458e843b17bd2c7600c849715652c265598bef09362f7a562c43f17d52a9e60f943f19d5269e2d79328933f2d0c80648538626234a2b9d3bf0ae6029a012c43d09d61ca497e8853133e10fc00084ef09d608cc394850f086e0fd40f781f103e6009435c89a70c7a25d439a49a7804a0ce44d392cd1421269e1828339134e0aa2012c6d70d2a1a6434980251423000415488bf1075277650886d890a7267c21f800109d608cc394843d086e0fd436c86d110a60aa49218015282634244ee4a97921609fc140906c9487432c83c8281200d286e4ee82a8942b0b340bf4a119cde1b42507ca4317f6303449a8c0293e73e0c6818f6c93bb179414d430fa51a0c3c0bc8b4c93672f545f68be518d229024cfc5c309d61ca42ae86d10d321b6427782330671264e11987290da21a642778338931f291460f8bfd126a30424bdc12106991e5e83c803d2229029e0538796910b029c442447d814e11f24bcc0a71a8103be05380ee9277029c49d4977814e2c2223dc0a708f516de05385b68f8b029c3e24485814e12124b3c0a716510e6605383989167029c45948d3814e234a081c0a7020524ae05389928647029c1914927814e35da0aec0a702b914be053852e924b029c4ee431f814e0c7a48fc0a71ca5246e0539138862f029c18b4917814e39720abc0a702ad23de0538d42881b029c20644b7814e12da0dec0a7037923ae0538f3291b3029c4bc441f814e107a2c6c0a70b1906d605381b49187029c75b48ab814e25da0c9c0a7032522060538dc8836f029c0db485d814e263a377c0a70ddd17e605385f89057029c6a3481b814e344a3fcc0a711ed1fb605389668f93029c5534641814e19023d7c0a712551dde053897a8ebb029c4614747814e249a39ac0a7122d12e605384b88e17029c39a46ff814e22aa33bc0a70ced08160538204800b029c0024639814e18e2258c0a70961189605386248c27029c3094591814e16422fbc0a70bed15a605385688a23029c2884505814e1412281c0a70a0513fe05384fe8def029c40d44a7814e129a20ac0a70829019e053806685c7029c171420b814e082a350c2bd15f2124466a45fb82f61d1a291ca5f173a029459c451fa6720a0a0d3d10f12da23640d388e0895f029c5b680211d1106c66e181b0895b28fc0528b1c880b085c9c3440393124c2a1f8c01524a90fb605394e501ba35021e9c297123509ce053827704e6267c00a802101a60fb21a9c0a528a90d461b0834c83b7152c0ed434fa46e3cf4a27434da0e209e48528249215a0fdc1f083f32002429c0c890a8856719d40d5427984f23de20a5c56d00b200fc11d854f06ce33844fd87092c2e2bb43f585a704fa1fdc91a884911020e5ca8e825d2762) (q (ReplayFast.packedGroup 6 0x4da1a7c4fd09ee0d3c65d4393814a2eb21a7c143069e0f5ca3f434f882e0f8c1a784f909ee11fc24086f903f2131466e434f89f213ec27b8cc507ae33c213dd5910c3e48dc1a7944f066a1d2a0f5c61d158105961bd816503d60f841fa827b02860eb45ac83931bba37c45208dba87270fcc4a583dd0726386c4088e1087bb3cec4088f18872713e427b8a4116da3c343cc81a1106e135a13dcf131e8e290471041eb9dd22bd40b2c27b084e10bc1bd8165072609ec1ee8dd509fa13e40ef81eb0dc613dc664818b09b229b427394b3039e2bbc1138c6f1c7a1f943b5816901d513660b2839309ee10bc27e8dd500322bbc0b48d44885f10dc13d43dd9baa10dc27e84f7084e2d240a181a109fa13dc7718eab0d9a33341fc843908763bbc4108bac84f713f427d84f704f632842148c8a879f138c0c583a18452073a13dc165072637541bd83a1079e3b8c0d0827a879f13f427c83cf0852137c64643cf89ee325a1d0d6950726050c27e84f909ee0f3c1ee8ca7191e26d4b57818b082e0e842c9840687bb059427e84f907b90f3e0b284fd09f20f3c1eec229039e062c2a943cf87263b4c0b28ec306f6050c27e84f909ee329c64789b52d5e062c1a085591dde3ba470583cf24f50d061a083dc872705940a184fd09f213ec27b855d0726136426583e1085e14846538c8f194226d4b57818b07ba231c0e783a1196914862658ec302860f0c2908427198914862ae8520885f0e4c76184fd09f213ec11481cf03161b541e1842f28b651bc66146d589fa13e42a9c4291919148624080752b4113660b283f3072606641bd8de51c3600d41fa83e11e763c34140849dad0a486ca40439386f60f841f9849d0a4209ec0d08f0d2d0a2014925839309b23bf213dc4fd09ee09ec21b84271691148624e83e11bba5a14402924b0726376426cc3c30ec5127669283f307c2252a13dc4fd09ee2cdc2148b3e82cb13640a1837b093a12d427e84f702ca3bbc705828104f505960a1849d096a13f427b8e0b02ca09ee5d18429173505960a1827b02c913660a1837b093a12d45ba8d4509b214847058b6d04f63bbc0b2ceab02ca39a2290c143096a35145ba90bf1c1513660a184b51c16050c25a879124be5a1476c841709fa13dc21b83e51dde0a045d644b587862d6224ec14309fa13e427b849d1da62d641f083f3086e109c6648cc5268a3becac88c4d187e3a3c1568c14893b1274774839110021e6c25a8eef1a8a2db470544b5893a3ba45848390893b0fd41f083d510021fec3cd88072d0a3c4c6a68f1916da38421eac391072635721bdc14306f635bc24e8d8d07ea2d646d783e1075a0f0c6cb8d911b520f54b44449d8a4212d46ce855306f635bc0a184f909f613dc6d48d1f103e1fac3f88817104a54c424e8d830cde090c3d18645026e1bf4a72924109de264225ac14306f635bc2a984f909f613dca488137005606646ba8d1f0aae0ef41bf87eb0fe2497c4128835096a12746d1866f09b21a9c322455382c213ec27b8521093e20943f88ce11ae914861dd8da8896b0dec6b781430c3a12d46cb968907f236ba22ac615020a11521c0c3bb0a920dfa1bdc4fb09ee0dec6c6803d1b5215241dd837f0fe2209424f81691a3d0dee68f85211b220f0c3b183c11b51050e0a183811496154c6d7837b07e60f846d1967d1b2d154e1fb81428a4313ec27b8169076e1ff41c9c4fd09f60e4a0a1c1430e861484433803310b61b542a9852110ce050c019885b1496220c79d455386f6292c2a989c91d911b562908867028600cc1bd86d514960dec6f285531be1219e1bd8a4b1dde1484771967d1db20e041f38d8c828714841c08a4b06f6050c6c68eef1dc659f41f38ed88287219c2908a4b02863cec70d803f110715341f38f0c8287292c6b1837b0aa6050c01f8e208e871d0c07a88678702347a3a1c5210702219c44145538aa61d0a433c03310cd220e07a8d8c90cf03d442dc37b0aa60e045258daf1b461d0e3a196928fb302340458ab28dab13ec27b8f0302d20ef4999454d96065a22290c38114960fec1f18daf1b1a365cb44925f0fd630c46ba43d5ad3e20121c0c37b07aa1534290803925e20e0440187f1106a5a4c36a8f0707c63c8a36ac52106f60f5436a83e30a9a200c0a18f128ec713f427b8c970852322236ac0390a9a0e043f888352d261fd43cd87eb24b2386c93782cf1d763a649348755060e4b7c739452186f60f543b187d907e60f847869693106e220c41a88670d5a3c4c70882810a421b523ecc7631db20f54525837b09fa216c77186ad2d2620d443395171cd22a0441987d907ae3302540c69f07ae5a8a42dc76310b521d63aa8e8a8ec70dec1ea84fd2a06202441a96930ec63b8c27e84f910ea137c449c429197121d627e84f909ee32ec66e842b09ca339467485af17651d8e1f984fd2a06202441a96930e8a5a447918e1b09fa540c406879b0ec600dc1408875290237940cc8c3690b70f8c76c48218b5e0294540481180f613f427c967f12d50f5652588111dde0f8478c8d63149620447778b2907aa0f047a343d580f6292c1bd84fd09f213ec27b8b770a863d1c33a849d1042209492f885b11260f525bbca4b09f613dcb548df102d2127c410925f2d092046525837b007220447a348ad8fee21544564b7587863ba25b6c281217d) (ReplayFast.packedGroup 6 0x35443fa879b0a9201f4a698df5059a0ff469f8d391ac61d5413e8d3481730224001803d09f613dc1dd9333070102be1fe8f468007000c03e80b9015e351405780cb1dd1033e1169398819702bc70580af01120f04b458edf00fa033c06583fd1ddd033e057808902d21e643ab856b1c81032e06588451cd20b3443a8eaa819709f485f40af80fa032c0a14089800601f40a180af011237546ec80cb8aba02361e18a22811302bc044807d0372033c0a181710195022605780cf00fa03e400c8001011202340d680051189023605780f90032000403e804101122254652408980fa050c043808d0112054437b87a3279a04b420087d91dbe12e4745412d89fa13e427d84f70986330c2148cf081f3033c0a180f9019712d403e80412922032c76f8e8b0972077a07cc0cf00fa01040a184fd09ee071c4bc841d08fe32ea067c00300fa02e61fb8ed2815f000c03e814301f21874096804125ee02e406780af0ad2054c23c8eaf038a57d2057c07d0082050c30e92f7015e000408684c50051033e11782292be902e603e810d019e02e40dc9212819f01f40a1861d25ee02bc000810d00820354b5140b980fa050c30e92f7015e033c0fc80890171033e03e81430c3a4bdc0208003041611ec37b8479097e071475740af821a010400c95f51aa606b40dc80af019e056c105412d825a10dc09684272d4504b669283bd09fa32240018dd900fa105c6ee83fd1be2251c4e940f982ca37ac0b28d251bc2050c27c84fb103e1fac91a8817089e115407c8dcb2be20b6c096416584920cfc1de816103d6059403e84f909f63ca467087eb102e079219fc1651ab909260f58249077a00fc03e83e707fa35342a68d62849307ac27d84f7266633820f5ce2102cb0eec03e84f909f613dc0b28d511a5633843f587f1102e2094227849f01f2058468641658776152427d84f700660dfc3f88825093e05840b241e5889e03e468641658a9200cc1bf87f1106a1fac40b807d09f213ec27b8165089e03e494795a9293e066426b8eba82cb01f40948eb4800705941c486c507aa07ac03e81e507ce000a0f5c1651dd20ed41c887fb100e077a001c7f70fd607ac3fd880709fa13e40018513079907ae78c854f06f107961fe807c83bf01f41fe83e71dde5a2476c416587ee01f2096d4831b8101f609683e3049207946eb81df02ca1bac27e8429087a01f41e78763168e31ac19f8cbc80fb079421e8429049207ac6eb812d02ca1bac27e84f9106632346368ccb00fa0cfe1dd8ad680fb05941bd8f2f0fe220d427c84f709ae01f47394249886e07920f5c1eb07ca04b20f5c37b02ca00e427c84f71e763d1c1a096b5070104b61bd81eb025a5a144048835049104b60f581df02ca0dec27c84f71e1a37740d084d7106a1fc40968f12849305941bd88030a92077c79b896b1bd507ae0f284df03ca13f427c889283cb13dc27c81e503d62d6c1bd84fd199210b453f80a5178107960a181e509ca0f8c26581eb06f6059401c862d0dd61ba437184f72d4633a4216842b0f6e33943a486b1113621cc708854d100615242f841e583ca0a9c0f5837b09fa13dc2158b49072629b20f2c1eb02ca0ddc0a1834f2d464d1c21383d7085a101c00085590dde1c5c1ed84c103f6162430e88c7084a10bc0f2847718be2174398833f0491079637481e509f613dc62c8a7d19ea1a6c9f88bf2885f156435f85bf0c7215021a7c34f09fa13dc2168bac869f05941bb814309f613dc1a7842f08860f5c203855917761bbc26082490c3a1b2ca0b85c50cbe1cc42c8424983be0dec758824910223aea217c4fd09ee109c5d6434f82ca0ddc37584fd09ee2eb45e18b9514760f5c20385a324910d060ef837b1be2068479d41eb83be050cb51842b03d60fe40ea83411eaa14721a0c14303d6077c1fc81d50d96168cb51842b0c5a1bac37484f90dc613dc67e8d010d5e226c4398df3178107ae27c84f703d6139c66e41ebad46109c0b2837709f213dc203841707ae1b1465341df89b210bc1a7811b02ca0ddc0a1862d0dd207940ef86e309ee138c30e92f70aa6164c216800103d60d0420384cb093a4c6c96189c1083612dc39885210d62227444f87810fce06941ae8b348a43079437184f716c62a143c38c82893b1364271834f02ca0ddc1a084070b26050c30e92f7099610bc216800103d610ac2a984f70a422d8c5af837b02ca00e437586e91d6221c424e43418286138c2a993dc83d71874273818b080e15640f592190681164e27b842f09fa32ea2a9c14309c6187497b84d9069e05941bb8697071a13940fc84070ab207ac35f85bf018a28142a089172ce5138e1a7842f09b2138c2a984c109861be40fc84828aa7136421784f709ce2d3c290c4d909ca132c217811b06f6050c31686e909fa07940ef86e309ee06943c0889d0d6233342168a85014a2f1a271c4fb09ee335226cc42f0d3d12e69228454885f050c27e84f909f610bc1178429097251fc6619053133a191225cc437028610bc11784d90c3a4bdc25c873d0c8913661a7842f0852137c26084d90df24b3a25cc65f097110be27e84f9085210bc26f8cb8885f050c69d842e89b313f427d8cb6869f0d3c1f181431a76136497e813689b3050c1f1834f1a76516a262d2510a5a539223fcd3b07ba1914a83842fa8b604da1eec4ef25fe)))) (q (q (ReplayFast.packedGroup 6 0x3c42198005230e082a0cbc2430d9a1b0c365812b138e061409e861f28464be40cb861f058e008406882c5078904ae30f86c3027a06140f586b90d9618fc6df8313058e007494592f92062090c1e286390a8204ac90e85a083d718fc0f54185827a1b2c21d818483d7187c17c8646827b07ac17c825303d618fc36686b90d96187c1638017248636fc361801d25164be481881030626508cb1e813d04620af437f89d4827b1ae436581eb2516187c97c90311b7e094c31f82c7002e490c3d1963d0d8600740818313005604f44ea893114be2ce456f80a502d2242a129c1eb0c7e1b3435c86cb0c3e0b1c00b92431b7e1b0c00e928b25f240c4081833306260344015801925fa04f4129892d13aa1e241d788d514be23cc59c4253962a2ec45c88bb3099e4e020f5c61f0c8e07ac6df861f058e008419986cd01a24a2c97c86c30d9614a42ae82d704a604f216bc30525fa020c24082c5a63e101a0f5c6cd0d8607ac04192fd2bcd094e118869c83d71b3436186cb0d72187c121866b24823bec117811724d218e44e38463268a10840f582a7053e17a20f5c66b045e3bec92092690d9a187c08b8463268a108435c86c30e8e006c36581eb24a20124323855d0a8655bc3aa813d18520bdcad58a47125a115c498881f02a623e43768169152d065e37f813c830b1b0c30f8185058a1ae42ae81970a02191a0cbc1970c3e0614162855d0d86037412188bf118e12bc32382f505f6009411a41978c3e0614164801704a506160c28017032e094e2ae84392485065e189855d0d72090c0cb822f03ae0f842d041978c3e0ccc2ae824312e90616199855d0c3e090c0c289750c3e0b1c189855d048608bc1f0898a830b187c163855d0d9a1b0c35c82430bae14044e38970827b04f419981510552187c06e8eb3058e2adc18986cd0d860f9c9a295fd030a10dc18b82f722de08d449341859c261b0c35c84430e8e3a9436186b90ba21b34121850f05ee07cc2f0836f2bcd05460a885fd045d054606e8eb30c3e0b1c046866b087a10e4041413d8c3e037475982c881bb054419a861f0d9a04f4164802101ba22a436186b911a503760a8861f066a0b241628155003a008436686c30d720cdc17588d30732037441585fd2a96284206ec29901ba45ba0abc29504e10546277802b02a249a430f82c51e42187c0a882c9030a564411187ba81bb176c06e4151832e14a430f93850d3206240ab815104a5055e113829d05e2055a129c253005613bcb08427982a60dfa129c25300560c1415f861f08c613a434c8b0b09de0aac31695c909de09444ca87e10f7e551427783e718fa046c16b898084a700ac9208304844b17f4171415184464c540a88d2c832f00aca12405780ae1b2c36483fd03aa48640cb86cb018a156435a86bf0d92187497b89172ce6029a0cbc0570d961b241fe81970056486427784830105065e36486cb07fa485c0ea81970d6a1afc02b82e30962156421d825300ca187c11242538552089c03394330221089635a86bf00ae0b8c365855909620f4c36483fd242e48640cb802b0ca20a7418241978d6a1afc02b82e30962050c2f383f5003213bc08895768287006430340578c321564323802b8c7e00ac35a86cb018a015c2de88dd0961015e01586cb018a1ad43928057016b10d4171405780561b2c35a86c90c7a18fc3928065032e1c0406289170b1e13bc00c8225016a22f4a369069031610ec022848702c900ae31e863f09de015c19a86cd06f20dec13c80650606050c1c0819700ba037c1128f2706ee178c5e28e9f128a4f34a488467087600ac12995a487030a9c00085d68287015c19a837b04f21ae431e863f0286176422d414380ae0de436684070c7e18f41bd806500ae065c112954506f203c4383814303ca40c4181833504f213bcb2282cb08760af21bdc0570d721cd21bcc0570d7218f431f837900ca1cd21bcc0570d721cd402b83370c7a18fc07a80010bae0aa2032c28900ca22fa1bbc0151cbd09e614b95c080af1c9402b84f11405059636282bc80af0bfc1bb805702ca17e46e14165811a03d40b241c193ee0864006827882cb19ec062863d0c7e1c941548a11117e05940e0405786ee023404d82ff060619ec3929291018a18f431f862d09de046ca7286fd28fe015c68681ad008206e43108903127615cc9d481070cee158437f80bb04a20aa41448785075a59144fb955b12c24d043f087e50f7e1dac0748a1d0ea20b6402782451a290dde17f83030cf61c94062863d0c7e13c448186d703aa485c2b986fd0c420a6c25a81ff0b3507360fd81cd0d9a073a1a7c16f0af9000e00188da8683000c931433f80064f2a191c0030f1507b600181ec8493000c427422f8d861ae417141eb89d254ac93441e5977e1b3476141df844616dc2ff41658d6e0b8a0a9c04f0ace26120a1c43b16b104b64a881e32b9903e664b8a0d1939032e1a182a7019610ac824809b1db5032e5dc963e811b0a9c31f80010c7a175c396867b082a0c0c27a89df0e6a1ae421e82a70002175c30085610cba023433784392b4a08644fb88a113da476a05cc16f02e21bd2057c2f90f71022619182d080fb06cc4bb400381720224001803d00fa13ec27b80cb077a05a424f88250fe20dfc2a780ae8197357405cc089017205a4001803d07021fac69588172d02) (ReplayFast.packedGroup 6 0x640b8816f194906b600c8001016202dc4b141a78a5a31d2043c0491711019e0248b82808301245c2400781ea071c0038dd705fe0a7404381b9009201041fb81390092019c582889707d9001e0e381b90082001ca32850f0de206ba003c0f507fa01041f381c5018a071c0d681b9009206f41548289034e384c221813101620fdc1d6800526ee22bc0149491020e024c182866f2752591400384e2837b0124020808d060a524479041af80920e420d3c04107ce022c13d82951bc6001421281319366110a003c7510432159c0038708825f07741824111a38a45247e380d78ace085206ac0190002214205cc0dd0c89012609781310a5a00640b0830302de0bf402480b9293e06f415c80d501ae39341ff8111201e00e453486272c8657a415484b30bd615fa06bc049025e035400c813102de02e40de82b9293e0bf4181852d0552412421c8a6881ab04bc098816f017206f415c82230b6e232c0d340b9835e050c06a81af05fa05bc09781310446006400082b9069e035c27480b90896006c0c581d3064230942c48a1083a7088c09781310572112c296801903a60a6c7098e9f0ee2101a0e9c12f0262077c97284070a5211ca06ac1af00920bf40b7812f026200640a180d505720c842df805722ea077c41d41af88720124181812f026214b41118019000206bc0e980b107ce221404141af8c0210e40d68049060614b411182a1116631520d3c04902de0bdc09781310446077c2fb85370312053419540d5809205bc181812f02621b64481814327c2077c38640498a5e006400081af0446012400288c5012204c4097816f01aa07140e4852d034e0f0c0888406834f000446184430a4e18044be40498032000409781310a5e035415c82fd060614b424280490c8a178c56483e10886157c30185fd0676025c1f786f90a15012600c80010a5e121404888c5009204bc09882b9038a0c0c29681430572025c35381610c022b241f081a726ee29a449888f91259121609781310a5e0ae40d781c902de0c0c2968143087217f424280828bc718040a145e187e60f122eec02d0ab5176e20b84068afb339465d8bbd18e9035e00c800101ae15f22ecc09720b5175e09b88a5069916f607d8c6089f31c9427c44d989b24f8224fc09b093d07360f981cc82b7056c718453d806633ca03fc23b00fd0b0629b82c08a43198c29e4021802a00820abc3350a41023e047815681bb015c06e4197807e065a2c5c55d2b4114fe0fd858a863f07ec18f452b8a5614fa25cc2a7097116ee40d8540842b013c10a4571984e15c22c9c11b1ecd16461b48c008ab709fc2ad458f86aa2652160c52b058114be0b8852e8b1707bc492431f83de0c7a2b9c0c319790c3666c932e851b0a34a0781e3061a20fa2a9c64f0491153603180bf26a515263958cfb27be1b4a290d427054e03744e1451d814a0a1a16bc2d70cfd142e35984548a03022caeb44fd9ebe3e341408fd280430084045870c89f74afc1c944f98c7e40ba27bd5d511b113a60b78171041500e601c8e591f1e00b480940b58e4a02d2271cc7f23a9136609b802b1d7913564ee8342898b005400d86fd11f513060468b04897f5ae404144b98bba176cabf44b586d60492258c71d0e322e5a114c22909da0742257c1792805127e08d84cb03422f2224ed1db208e47348ea8191221109ee0629301011606b40dc88af0052234414a80668383070413d44878d5a128c26a44838c3e04ac324448187821c0a092c02d0a8a049223dc03f1119013673f881e8097012c026833e86470c8c3da829088c7170c2df80010d6a1afc21383e508521cfc23188c70a821fb432e814315c1118e2e185bf000218f430e89670105055635a815488b707c410092190c2511561b08f08889f32ac4e28b34888f46640d09038886706bc0dd820a885f337c0bd95cc884300fc82e4415807a00ec9ed43dbaae60f5609b834c87a728940ea4209962232cc0348a8680b301641db82091209045608a959e879f0d9439b43cd8dde1afc282842e875f43ecb0843938c720f121c8c68f06090e2e75985bb0e190dee06080eb26464ed21bcc7b30dd90dde255924e82ab1afc17140178626370c04589b70a6e055c16494231102005c0aa86ff07150dbe456858a85eb19ec117863d0c7e22fa01cc039006600fc7ac42c78d6e1b0417141eb845e361439a41c1808a187c91b84f11de50596604893702f62c8a065d6bf0c3a55a2046c165011a0a9421c81c107ee1b1430082a10bfa1cd44f883030cf610f41538001019602dc05895a3057905960e083f7087a10e4181969b02c9021e04380b90df9070621c872d06060bd4163808d054217f439a89f10c9218041fb842b08724ddc21e852703d60e9c70b94e52b4a066403e81c085eb10e421589d085d70bac1de83bb1fe50bae8fa83c11fc1038e07188ba85af1be432f8102858f141430e85db2c31094e48a9057076e3daa121c9cb060908c65f0927f14c507d62a884470d5a353a0f5c1f903e210ac102419780624ef20c2c92b1a5904f615180f5027a187c2858019027a0a7c0c2830505d24f8407b81f4830b04f40959049003210fc46f413d8256187c33d872505f20b1c4c4802111ed04ae365861f284604f40c2812b024e065c0f580dd06c20bac19c822f0bfa45bc49382f7086e08d20f5c3c501ee)) (q (ReplayFast.packedGroup 6 0x132c94987e502e60d5c63b41a981762ed45a88c1f15f60f6c09f81b50e5e0f3453b80a5042227ac02b82ff18ee0d0c0d4835709961f9426a876b05ea103a0dac13f01762d441e68a77176a02941088ce502e631dc3918e3d0fca1e04181897f0346078ca3b417385fe04fe05d8b51176a04fc67587110d4e0f3453b80a5042205cc0da8c77154e1e0c45a8cde836b04fc0b980bb16a20f3453b8bb5014a084447687e50ed610a42b980e882e702ec5a88bb5079a29dc1468ce4827f33b405d81b519ca07440b980bb027e2d420e8cbb501762d4467583cd14ee02941088c771bfa12543f28c990ed609ca0dacbb5017633ac394823318ee1c740da92ff15f6124c1ed8057060a335c4ee812b03b906d605d8b51079a29dc26584e1085d05ce09b897f06a102ee05d8afb0a5a0b0205dc0bb1932125c6728535093633aa05dc1d115f614b467281b5079a29dc0e88afb0a5a339410f81730996012438a850d107a20fc42087cf10f61da41168c77176a139c05d8cdf0d12314ca38935b04fe09cea2a8272845b0f3453b81d115f614b4672821f02e6132c38a850d108e1f9c1ad41d183a210dc67241d183a2141c0b082ff288507461e68a77084e32f4061850702c231dc3918499270251dc67584cb0136556ca2c8317078a015c1c489ad080d06d61958cec817714b467283dd19da1c540b984cb079a29dc4f5809b1d4e06d405d906282e705cc17e8c7682e714b4672872300920f3453b83dd02e6074466f8cbd2966030c04d947683a30f742968ce50e46012411183cd14ee27ac0b98cdf031652cc0e8809b1d4e20ac93f80db02f905ce67683cd14ee087ca2e88470fce4ae209fc23319ca05cc222813e82e7326424a830319d504fe1e68a7707ca08b42408c53079a29dc2138cbd018605e41a3823319ca084419f912d027e1d9c3be81a3023605ca240c0570ccd11165da823319ca0f3453b80a509ca337c6af877f0ed208449ce81d2881f48940be43e5814a2ed21eec4ef05830b0467243cd80322bec21d8c99087e125c672431786062bec10d83cd0aba0c5c67684cd19be3a8c32443cd85fe31dc18b8ced06b61f944098843003e29dc632945d19be109cac38cbd078e030c68d840e8657141c16094432ab60c5e01588cc8583012418196b919d6122c66b4273884e32f2120c1790426050415686e506ba1b7436f87d3095d015e300805684070c5c48641cbacda06aa0b2c04f03b505760249236826b4d149a88338822724740248c3680af149c02b40ff8cea120205ac00702de328a02bc13500ae0bfc17e8b0480af015c09a80b5088603fc67f40b5826a015c22183e50a5e02d439f81fe816b04d402b84430a5e33fc09a8057088610740e5852f07ca0fd41fe811302ba02d417b804909d214fc48395e90a4648540b240b580ae04d4221841b02ba02d42978001060a080c4c387f8840705744d1815d026a015c221852f083602d418285c30582243c5038ae0816b16fc00084d3016a1a64139415d80ae04d422181cb0a5e107420d85bf0b860ff41fc8001088a075410182350f920c140ae8ae08407000418182f7137e020c168928b11d5072e02b8001079a1f1202bc01f04821f143658057087604d400c83fd018a16fc1f283f5039613e4271963b026e1b14023904d0579072e3e2813d08760a8c09a80190485015e02b842d2ca2007c14f85590dde30bc2e281558e6a54a202bc057003d04d621f842907fa072c01284eb0b7e08cc27781350ab200041ee81d702aa26e410186cb0b46187c19585b70d750cae1a68593202d072e3e2813587ea25bc0e584eb07ba10a409a82030b461aec2db832b0712137c945894e8657072c27585a3040610a435d83dd026a0cac15580d10bc50cae21481cb0b46080c35d85b7026a395426f842909d61ca4101832b25fa233418244df8b46080c0e584ef09d610a41f283fd026a550426f83890d76178c2db82ab1225178e21484ef0002168c53990170bc629ac52a8ab514ed178e21482110bc631ac63b8b91018637b4052939e8bc70844214872906ae1f943ee876b0f9e4a342f18bb5197a02949eb45e384220d5c3f188730fc21f1c2df85c30b4631a49b185f3187a312c2e3857b27f21a643f680b5198d16de60f8bfd148a16266348c1089bf00e435386bb202e25b4770910f12460b4c0d087c3175d0d262b387088397080c0e583030a5a0d0caf483488397594409a82030b460c1429a81cb068610a41d188c10d750d26b3691c923ba0d247ea9153006609e209ac5892482077493495fd09be04d22c4c2f705f2080caf3452f85fa0bfc1198b048a4f0fd4101450b86c608d227cc6ef0e69138e35a84f889a700040dc44b9805618042788c6524f1118e02496b8879b118c20d83cc87670ecc8588fc087670ecc1df91aa89670d8490a447388e61892146c4d30519099610984cf04c9121632d862a88e70b0c25c891a889705c411a443580925ada205c04f1bb6095a1ffc0fd094a102c41843ef8b3a17ba170c23705020b821d2c5670aca45821a7c5512c610cbe1c28521260d0cae1d183a50a665a3a190ca751a3228b213dc10b2866012409d41df96222c4c55641d3853a05f20e3c049044607420dec8910f4e0a420dcc02b0e4a13c433f8435261106be00c8001071a362c3d8404380861404467832e82df) (q (ReplayFast.packedGroup 6 0x33c88083b7167210e40a18a90819f14c41e1826b0fd20e9c23b842903fe0b8c06787310b6909ae29494fe830b4d1459d89f527ed00f602b91db007a0c7c8e2403d807a0f841f9809b00ae127201ed04707ce0fb488483d300ae476c01e81851e96442201ec3fb007a021605a834c807b47548bd805723b6473475f803d111a1fac3f7925f10ca5334a4284ab095227b492c80850a9e1614aaa925704d6221c2e686ab019a48f41a0887710de204c95087cf26e60a4ca30860f00fd007e2a787f5101a21ac23283ad003d0fe603d80fd0e8254521f6c3f723890c7eaf4831e87d305a41a6431fa212585c576818513d9096e823811b2212476c6cf825b07c24714af485b084b749ec3ca88650f321d843c8925f0aa200dc8e6819100f61614a9d94812a0649b42dc9679042205ec2e681a525ae48f20c2d61d016a5874884834d1ad60b4c18f91dd0c3e061498b86fe830b453c16991dd07ee47141f4818506c6168c1fd91d508f61fac91a881707da0a241f391cd1fa2013c12d82570a360b6c693928b23a10fb66f3808b13e209d41548735161654a21f4c61f262a14a42fc864687cb155c00643d387ee1d248e2437ba1f240fc14091b8869f401c14090ca857b1a8424482bc86470f1c1bd42a3800e4c0214fc55d284909ee24d8ce08487011413d41ed801e294a0dac34b064504f606086e10baa316c4a88b3681ef10a464840f58dfa0fb2078c211043a2cc2077c5650ace455206fc21d11da4cec93940738182030c5ee406f8aaa0d3a036c3fb268901ae0bc81ec803f003ca8194fb24d9006668b834c801f01ac151843f003210ec007801f005604f4121400f803e10ec03582a3087e006409e8243087e01ac037843b00e64e0400787250cf601b4171822f0d2e57a446a406d803210fc21d806b2b4a18f431f866f00ca01cc03793810996015c00780df01ea101c04b806c80e710b421d806b0546015c007843f003203c40778305027a077403940f1887601ac007843f003e18f433d802b036a325c362843b085a01ac151800f01e203dc10595e9067208bc0ca9620836b19ec39281f903e2325c362870b0d7257a2039c9cf0d8a2b8c6508493195d01be151843f18ea006456a8497054610ec62e406b887601cc216843b01ea0a8c02b800f087e0064153806b080e01bc0da8cad191e17346318cb10b5e54320dac0f500ae003c14f8097148d01be151843b003201bc054c1b518b901be03782a7085a10ec054849701760d7c3f188730b5e488464440a980de10b421d8019054e02a45508ae523222b72054c057001e0a9c05d85af05d501ae265843b015201ac151843f054e2b1405d8c750b5e40ca054c43b087e00649c08e6500322b54153821b017616bc054406d86f224b422b806d12610c66136839885eb0ef40b494a710461282054c2a7017640f45624035806a3df40169004806b00bc01a8f62801f10fc21d83f507ee003c0548015003e24fc00c82a3063219f433d80450026512c1f983e1085a56941e986b905ea08bc09a87472b9e032c38782bc86330064ad28f890bf24f8a054c43b2726007a039c43f105101be21d806b887e0064732400f801e19bc49f400f803e10ec1fa8b5907ee0064007900920ca3db40b483c115bd003e1fb843b16b20fd490883f307c2037c0078ff31f3227cc7c18fed245e01ec7d880a901e203dc3b081850f32533c7e1400f87ee10ec5ac83f524220a8c1f983e101be003c865907b0a9601bc85e83f508762d6406f922f21320fcc1fb842d069a0f4c07b829f0d860c62007c06b0016003c03d9201240606841f4406b8032037c0b4806b0ea61d7c05481a11a0a2b7a035c06b00e6013c1e0916487bb0d340b484fc87a70f4c1a143db8e4212c45cc43798dda0de43d441c1808a07021b9c5850aca0da42a2884900a20da492f873908920dccb3c415d82ba513a1e6c3610216560418981bb011e24ac1614375808a14e21adca8d15950d46356855a842b159c1e08214867f38fc9d482c28657180c39b431785c6017426342c1852e103213fc5370c36187c96542338ca608ca139c73325f908ce33c888f1bf9078e10e82131461068e06185cd25364d3a0b6c41520e504767bd82cd1f6d028e05184d30345028e67480a30346307408e8c5105fe29d463a81e300920874a3d96b919a9028e57c8c1d05fe31d46748a7501762ecc0b680a2845b232411741e385f6310a0b6c5af26ce2c7a08ec2ff05520be408e816d03c6109c05d82ff18ea1c8453a816106121f94409866f0afa32ec9b388e91bda15141ba41e3823a310c05d82ff18ea1c840b08c1d06121f8c43987df10f61eac3f287810fc21f1c3ee865927f2078c5a7812117662d3c53a821d12a21edc98c41e38556307463a8721068a509c674822d19ba078c351422d8d0e09242e68cbb1c26078e12f8bb30dce16bc167828483472d3c0b680bb05fe31d43908a75176625440618b1e82db02ec17f8c7517663074051811d86062be2051ca75043a4d043f188730fbe21ec3f2876b0fc21dec64b872113c6279c03484050a9a2a740f380bd0f6e028c0b684d3023a33a400886e7030637cc2a3862f0aee17243c740e181c2068a0e8c497180906d624b8ad48353109c608417387f21a4209fc437167102ee0da813f01762d441e68a77176a029410881a92a0e) (ReplayFast.packedGroup 6 0x8d60078234888b003c5104441801e2912014c001005110fe0078a388877003c51a442f801e293a216c0010a81103e0078a3c881b003c53743fd801e2a0a1fac00f14bd0fb60078a3687a7003c53043c9801e298a1dcc00f14d50ede0078a2c8767003c53d43a7801e29321bbc00f14f10d1e0078a548683003c5284335801e299a193c00f14e90c7e0078a268623003c54442e1801e28a2153c00f14650a4e0078a2e851f003c5434285801e287a141c00f14ad09560078a58846f003c52d4231801e2922000c00f00010716330868e8367370c2cc89de80d70d1c035415188da31e49c08ce6807f05447e3803f07ea3f4a01fc1511f8e0f847e5803f1ebe06cc7e781911f1906ce0a883f31f8d05467c6803f02a2015c27e4151807e00f40a887990fe64ac47af403f816a003c0d98eb307ee3f1c01e8f8d0a9600fc0e2837f0fd648d411b8117069a0b4c1668fd51f6a00bc11841b3816a3e3411b81b3001e0d3416982cd1faa02e47da424b8b5e055a11bc3f71f8e57a431d411788720eb41fe8fd3007a3e342a5800f07f60f9c1fb8fcf1f963f1c67087eb0fe248d441a863b016a0d3416982cd1faa3ed411881171d663f340cc89e1094a206424684d6846300f400795f11f3e0b6c2b3825905120bc415441b39f1a015c0078231069a0a8c4fb81b284633e34337803d00763e7c1fb856710fe3f1a0d9c1b3038b0fdcaf441b387ee585c7e34157805e02ea0a8c54b217e20bc7af4149846e0b84237409587f610e41fb8095027b57a401740ab843227dc1df803c812b18041fb8727054e0004055855f0b8202543008727054202ac153842b054a277405881bf0366016c37b84da815718042fe83f7005e1c9c21582a10d4e0a9c0a886b90156055c05881c5037e06cc138813d0a06016c23e413d8c0217ac88788e101f2248c74382cd049502ae35c82a70e4e2adc3a380aa81f30ecc8d291a107723eda055c6c5005d025621c843d098100be150843d02fa0a9c055829306821f9401787dd2542204c0398ae108ce10ac1e4835526424dcc18282db0e7501ce02484be805f0a9c055829306aa10f438d802f2702298c59f812d174500be017843d054e02ac149835506821f9442186010996180c1a1833909aa04ac0a4807317462c541328ba080e70a9c14980ab06aa00bc1a087e5108610f419c84cb0686180430184d50256052403985fd09ea193438d842b0fba0d1404a80f9095a029409e8b3d09520922039ca2b00e6298a07cc35501f10256017860105260d5411886030996135404a840716b218b405582a706821f8444583390bfa0d0c27a864d087a04ac0a483110cf210ac3f2881304aa0a1430088990bd6484414188b11ec9095625693b504aa2972141d02921b20a048b14095805e180414983550c06132c26a80ab06720d0c09581490856025c19395f3012908c604d82a701560a4c1aa802f06821f9442183fb06720f9c215843d268a03e638d8231050a28ac039c26514c100be19a80ab05260d5430085eb007a03e403980b513ee0d343a8802f063e03962a58545221501ce15380ab05260d043ef87ab0fba4a8407c803d066a026c12f8287050615140398a3f276210ac52e407384be0a9c055829306aa0d043ee92a10fca1dac01e809b0bd6087403980c101ca0e9c1474073813601cc14980ab18662f8a039c42b00e50d0657f8357043a299a07cc335013602ac14982a7146e2e9407c8b70866b17ac01e83410a960edc01b833524f614641bb43b7807a152c1498355015617ac7af9025074f00c418f43778bd622221a0c03d0bd6014401c90ff250e435219ac601007a0a4c1aa80ab0bd63f4c8a8831f8afe27fc0b0909c850b087403980e9042f1da43f1835681f31c7493f40f1843e085c0788c630a5a2b42055c43d052603e405541ffab1604d200cc137003103e614280f9063e0a9c152830304a20be41498285085607fc1ab87e51eb6204c6478ca718722b8c9da814106ed0c7e0468f550606132c1498285085607fc3008c9706be1f9415e88132d3611046c588ff1912562c2034293854a3172142c2a518ba12e459c82a714be0a9425c8285063e0cd41498ba2866b02942fd8c96863f329c149d5e527010a1630082a10e5a098434b84e50c7e2c2c2418149067107fe150817c838308e411e8284835f509c19a80dd0db1033e30686110491031611d84b480a301441fa910a80a301447c680c5069a2d6401e83c107e644342d180cf220d031602880c5221a046c1f983f7220e0754773831e818b03142ae8a232022046c7c684cb0342075414940cf8db214ea062c3f3220d01461f98f8d07ee0f0c8808051220e168c0628045159210dc88180cf221a3e2c36c86ad19de0c0c22d81fe819f404403d8f8d005a07048798113071e4412062cf8d220201441b4910707ee40441c1802d018a0d340ea8ee7019e05a456489111522440c964858507f2441418f910d0c3a15040d7931108b90c7e2d1862d0d5a1b645aa41ff80ea174a067c34d2022441c06780572092127a067c34d220e14dc2c18ee703aa4044016859d0b2a167c881840706d6435411d804f07f24414067828903fe44041e18293967209ae1e0803c83ff0edc6498972819f160c808802d220e075477385950b3e101c86a804f069a440c1b5823b07f244140b4859d0b32))))) (q (q (q (ReplayFast.packedGroup 6 0x5f42e38001005618b4353819701461c7c01180a906ba0a2c23a83b70fca1f742a280c128f21dac95080eb0bba0a42054c71f09964d0c3f2881301520c840ff83b881534d0c3ee92a10fca1dac3f087bf15ae0304a3c8951105a22440d0821505b1008e31e863f070202ec05180c909960bfc032817d0892015c01586a7068e59046358023266a37b41e383891426270406580a881930bfc31e863f00ca0e0405d817d0892171c015866f0d4e0604067819701464e04266802301922e4c994929f18d64cd46f685450b0a51249be85b8819f060417f863d0c7e01941c080bb02fa1124067834718d60844060812501d2338c3b2817902f6203c6228c73266a138458e41258c7a18fc17f80cf068e11246358181042201940be80570136253456a84eb086e009462e840700d20c8a067c1810c7a18fc0328381017605f4224802b04264d0c3f287dd0f024a8406783b92762097c4a6813709060d340d2930f025605d4b328340819f060431e863f070202ec17f806526861f940be81e10892171c000862d019e4a4c0528ba8819f4d0c3ee92a1257608f444880c104261f943c0817710261dac3f3872126ce24d493993351bda2b5c0968587014202741b581250b2206f432a868d056a033c30b418185fe18f431f83810176112401583b716662d1c8d68c69027e2d3a000c2ff17fa00ac59382130882039c31e863f0e4a1a9c1168057183a099405d91ad2686132c26787e50fba1f8c36b8c1b10264a8443982ab05c600042e380651822137c997818102fa4cd40528545033a4aea155c65f07b2116a132c22d183a10e429d422d887a0bfc21b84290a5d039e17f802b0d6e1ae434c86b50d2e08b4593844117f2306c5fe8265183a541c21e8137157e02ec1a6872109ee1f943b587db0556068421b8c0500d2039a155c1791b8a4d5c04d83c7004a101a132c2ff045a2ff40158b270d2e306c22084cf235908b617f802b0556065c13287cf0fba1f5c3c08697045a0d5c63a8c731ae22cca116c2ff0056099415587d70f021a5c116834718ea31cc5998dd1172108b617f802b0d7209943e787dd0556111c4fc835f04590aae13287cf0fba1ae435b82ff0056541c21e820f045a4d0405d42658c7e1a5434b86990d721adc34082ff00561c94132853f2a0e04dc1a6854d095e0c3c15582fb0a1e07c426b42fbab7e2b32132c6b900560bec132822d826e08b2132c02b05f604dc65585070d2e1a6435c86810e460d342a684af061e0d7415587e51086153c132897b15ed153e0158b4b03ba2cb22a6cacf02422cba17dc6970d321a040158447188a12bc17d8c348a7f33746288b4f280a310c17d813712f62be2223c35500561adca8381970d2e1a6434082fb088e02ec051871f26821f943ee88430f9e14fc2a0cb271e86306a29fc355032e1c7c286871f0a7e12bc62084cf165914fe5978f43189d12be25794051699111e34c82fb1b7e1adca8386970d7200ac31680950a7e310c60e8cdd18a22d3c1568447128514fe35b95070d2e1ae40159381007a10e446a83c1007d14ee602849706062afa27bd5b7164d0ec641581b7080d07ce0f984f682970ec40a54539927a0a0a293c0490eb912ae45b845c804f12ac01343db8bd60f6a101c2030b1913ee02b8b8682e705cc67d404380863af2078c21d01e105be024816e89f3012447a447380ae27f20d7c057035d107e02b83370e564a42092c23b024907ae33d81ea8007195c001431b88e6107a0a7c3030872019c278852d0e6e019c273804926aa5ae42788435177e053c1f983c525b618e427d831b0a4d01ce18183ad0a5a01ca07cc42b01f2012401783f3086a5ae476a86c488fb05f49b98c6a844b180c11240f9809203e404a8b8281f303e4020444f981641e207cc0570092088c152833b0312073c17b85eb02ae2e0441585690332058421583f726ee180c2fe82a109f2016c3dc8923221e03e416685bc832f11f46558197089d14c699f8b668a5f301405d8441182231a45fe44c7984602ec5938c1d26de110222ec05121fd108609b897a830b025c0c240ef8c362d4a01ac86910c61fcc42b85810aca03bc01a837e8197197c03a845d03f2597426380ca823304640144197843a0a4a0b6c421032e05b2116ce470699010e01593e0801f003c02141af801e06ba000c0010459149e0078a1a8547003c15140f5801e03d20f1c00f03c502e600780b88a4700044b4405b801e016a225c00f0895028e00780a28a17003c2854131801e04c228dc00f0bad0cbe000832e8643003c1904519800216ea281c00f0a4506e600081b889ef003c27b4501801e1402227c00f089d13e6007957e89eb003c77f438b801e0e2a104c00f0411037600780dc89c7003c50744598002116226fc00f131d083e007820e814f000405344db8002327a26bc0011349134e0078c28899b003c5b44081801e0202260c001202912fe00089908613003c18444b9801e20ea25ac00f19fd0946007825081b3003c06c44b180023b02256c00111d512ae0008a048953003c75944a180023b5a0c9c0010325127e0078ab6893b00044b84489800226820c7c001031d120e00788a48903003c49c447d801e271223dc001173d11be007945088db0004472445d8002238a22dc00111b9112600088c683af00040eb42a9801e0aa2221c00f0885) (ReplayFast.packedGroup 6 0x32c746409584a60f041da82811fcd01fe21e8327006a01fca2b8846811b0004067407f80fe00d411087230a1a141c21c802f092a02b404a808d01b20a9a056c035087200bc00f83c1015201fc11087230a1a132c28382a10c0224c40c2832080ff01fc21c80f9088901fe2f5849701e500d61528439087a00bc01a828300fe18040548439005e055415082a5006a103c0bb883d019a10f4141801f076a03ec12f80f905c2503c1658095046d00d60aa80a9087200bc21e82a1054a1804061803517ae02b40b081a702ee04fc0cb876501cd02b6128853924461d94950880f27624dcc12f83891d0e0fdc498403582aa10e401782a1054a007c01a80ad092e2ac201ac0a9087200bc15082a5030203e458d828d17b6125401a8bd88303055421c802f015a007a0bbd2a1101e4ec49b9825f07123a1c1fb870e82ab10ac1528c6a827f2b640d38b3481f717549b99649052102a62f580a901e710e40ab40a9887e007c1e0842b01520874150821716e502a621582a1054a007c5c78b6f087610f45ca821f078202a45b940ad843e02a41e0927281531d9440783b526e501fe24b828480db0f9c036407b802a184a031d023059a3fea01bcf6f1fee0a047cd402d868600fa00fc01f07ee03cc00f86010bd600b405480ad085610e40ab87d52416018c0bb8d9f054a0a8430185fd22ca3fcc09f82e3009e214c1bd80370b0609d400d874711f900de03d836b006e08e407d806f241e530430587910f361e3c03f823f0ac247ec9048477074503ee1b58b5903d6432c2c583f92411018e07986010bd600b405480ad0faa482c21c807b006e007c031851300de2d6486581a1290221343ad82cd24be46e401e95150256229c904406381e618042f5802d015202b43ea920b0872055c03d8037003e20542d481a1007a432c0898ff32412018c1c791b90c0617f410140ad805a02a407d803701e6007c30085eb02aa47fc9018439125e49ec44492050f32160c2c38b590ec2463c15090c104ea0684056415587c2007a07dc60102ee0a047319202815302a482d82a10302025c0bb40a9805a3dac01880f320c21804832801f0bd61614a6c843902ee367c15086030bfa04fc429837b01522d64089906720be0b3c41340a98bd600b430090650b0a03cc21c9061200e07d40549066805b406c7cb802d01e6007c30085eb225e44a41f0912306d601ec2c2815501f619cc89886ad0b66218492f8bab2a2a128c89386030bfa4374288823b1d521ce20aac04f21b903ee21c80a881e70fcc00f408b800a00a200fc5eb0872055c30080f3011603ec3a4801f016a022c07d87970bd6549473885830d1643ba045c0fb0c02007c9bb809501160a947cb803d016a055483c408b803e09f401e80b5033a425c150808a833b007c01e80fb0c024ddc04a82a101160a9448c815586860664006408b803e0b7404580b501f6025458b95cf04e20c4c0aa8e511e9503ee00f80950c0247d488a81ad04fa00f48c282a11bce0a8c16e949b1fbe2c5c85a83070626469407d819d02aa47da0d6c01f222a18049bb81ad10d61e6ca6980b5216906b630091f526ee17aca93926d230a398c8f3401f8c0217ac0d6801f23ea41448f385851112445200fc5eb0c0206b421c8157087a06dc0de80e32a6a1e6c079801f077a3faa0dec1b70bd6180421c81570197032c07141b78bd610e47468156835b10e4150809702ee06b40de860126ee17ac0ab80e30bd6055c30082eb2a6a1e54432926b036d06f630085eb23ea461471b9114836f0ef47d741ad854206020cecbb7059e099a0c0c6010bd641947b5901b29b2161c2c285d9206905ee7cb82811ed505de3008456827f367c4c18456827b06ec07a412d8cea114a048d5d10535016e048805a824b177c2d040e98af608ca073c0a501d1033e02b839e8193012411181ac815302a40648001024e4f8439385fd0a0a23fc09e40c980024b0c393812727c202542f581570c0217f428288ff01c63a3406480cb85020baa064d5ab04e629a2054c6030bfa141415285eb02ae18043228ebd1b16023418188ff2bd219146c585051d7a23fc05486c50e6a0d0c0f5831d148e032498d81c307c6011c1028777096210740db40c9a8b65692054c33b2bd1019605d80a915a900d6181806500ae00d40008d7f2612132c57c938115a90196181803515aa10f403240a998d22baa032c0bb18d210a4575405d80021c944ee4035806a125c1d6805d0852028a02ec7250002015c01193090cfd00d630080011afe4c2421583ad13a20fcc362402b80021992012c12b12a9008e27584428003039c39a82ff0c7a18fc392844900ca05f406484cb0046541c000834715aa03040128765101e11f41c4802b18ba12448688c70805710dc011402585fe0d1c202843718b9000617f802b0192132c0119507041e18fc31e844900ae039c39286d7025601941c080bb02fa1c04000872106ba1f749508025076e0ee422293b104be143c0f781f12cca0bbc1a08241074d009617f802b0192132c0119507041e04dc31f863d00ae0e0403280a902fa02ec390835d0fba4a8495d80c1099619bc3538025051611d4a3c89510a8a026c0d08779080e017449180348153008c31f863d08920e0405d802b168e31a409f40238c7e18f4224805701ce1c9406484cb0dae0bfc03283810176)) (q (ReplayFast.packedGroup 6 0xa74199827f05e2100c9f08b16813b0d5404d81ff088a2a6c0508aab013a024438c8aaf017a2c540208631082201b455440bd83120cc400382288143111406081ff0b9e087c9168e2300ae1d943b484cb0cce4a844208aaf05225174a07825f1552280458a409d953e0bfc556406181221912020c0bb008210dc0308bfd05fe30842208c05013a028456a409d808201845fe82ff1842043c38884410a5a0a745938b7f02fa084404e40a19242074a04ec5af014a4e82030c041086e027461080410a6a018405d8721088202f4050806918d22c947728b7c814302746108303017a018405d844118d22af2030c061017a300a030c0410122303c05d844100c2060c5bd406181422aec4a9895700820244607809d0176110447680c30b9a1c8410e83450fca1f743f1876b102621cc939841325b201842b285ab0b4a4e942c0868310aa09243fb8655072d02860208091181e02746108441017608740b0852d2a0e2c8c2658f4f061a1f942d5876b10264a4c21480a11806173406192730826228c56b409d888202ec10e8355008202f409f818b12a6300c2e680c3034205842968b231e9e2b5c9b381c30fca028404e876b0fb6204c939934f082653ac3a7925f06e613445d541a1888202f40c58c03017617344a98957027e1c8410e8345157652b447489a910724cbc3ee85790aea1694249949924961a142a9884a831702f405d8589088104fe05e8441017601040488c9d18d2305a087c0410122308a05ec42900832dfc05d8041027e02f40158980808302f408784270081043e09f810e8083307402084410e3e2c9c60880c312a2062a020c13f017a13c4020418b85fa2ff205ec0bd1845043e01589be817b1104353813f041202f411180491d0a07e421a40bd817a16bc0878bfd26ce06a2087c0bd0412109c60e933f021e26ac17f8c20821f132c60e821f027e2af4a478671013616b205ecc1d017a132c99f40bd8316082460e813f017a0754024933f183a043caf540bd831605542048209183a015c04d83f707ce02f4af5849700e6523a05ec5af0e3e087c4d38d592402418c4ec91f10b9202f4b13881e8317082460e813f0316139c0e381a0827f0d8409f41798986044c203413f983a2ff4391835f0fca210c3b58179067206c409f8b271e8608c41a98c12827f30745fe938109960d7c3f28813268a0f1c09f8441014a06f209fc31f027e4cd459241b1983a2ff40bc938109960d7c3f2884306724d1c60e8bfd0e4615020bccc1d17fa4e040d88c21060605e40d0c1d1157d05e660e8bfd06be05dc9c081b118420c0c2658057012a0be43f188730fbe21ec14483ad02f208340d0835b0b5e114c50c8df30a8e172c2c081f710aa182c91a8fc32a664512106c2f90996015c04a8179067605dc106826d1b0a0a5c14a81eb12be056c70493450a56116498183850abd08362658057012a0cec3518e088363132c33789810192019a0bcc4cb01a23822069c7a32ae22432053d533009e2562048c4eb00ae0244adc829d041a1b6439486d70d264efc0158127014e1574af993b9120610a42cd81b101a606da048c729041a13bcadc829d0db21b5c34993bf0056049c053855d0a86240c9dc81790952484c21b842905920d34048809b007e23044f280190386058447c89da841b015c1068001132508961b084d4841b10dc10642178e020a5cad7420da5fe0d84182872909de277409588f0830f083485a409387ce085c109809303f6061c0c588a9036d024e10b817700ae024c38086f30df60f8c20c85970bca1b4426d80dd039e089437e83df025e13ea112cec31585073e02489288127024c024822309e2073a049c225042e084c9c2822d29ca1bf498d81771c260a6c10083e1011a0c141e2801f0126502c944422d842e05dc109829b07c62f2a112c21300ae08b411284f9005613bc02b8948845b0f8c4814225842e07ec10981b6842f089c19b841f07c611cc34a83e7084e4e6a109c4f1035e4b92107c04b07c9067e282866c833703244db82f32b0105e69df93b9036501c61258c9c80970df43fa87590242067c0cd94a3009601c2066c6ad019a064489383c11f25038629a8304813f027c05e947680d71e040bc80e100d5008e29a86448037006c01142098036131a032c01b00c9078e00d81e2840b006c18b40bb803602ea051c01b014504c600d81308407006c28c41df8036077a0ffc01b176907d600d83ce83e3006c27a41e1803608220a1c01b0285070e00d84e2837b006c26f4081803602020dbc01b097106b600d84b4834f006c2c741a180362b1a0cec01b1335061600d955a8303006c586417780360aa20aac01b088504fe00d8b2a81f7006c66740f980363212079c01b051d03ae00d8b6481cf006c68540d98e9604da067c04f19f103363048585094a5454404886d0e8a20d431a844d09165a32063c3c10ace013c62b858081532354063409580020e7a03fc29500fb2424274402f817e03aa00fcaa52481006e21c801b0152007c300802f091e1b141fb8094806b1414b59401b806a01fc10e80a9003e180421c802f00360d5c3f2876b07822d74165401b885610e401782a10c06006c4f883f7044a1d1c31c876d093e01f4af4401b88560a8421c802f0152180c00f86010196260c3a38013003609d429492430159032e1e084fc815b) (q (ReplayFast.packedGroup 6 0x30c01782cb0082032c16982cf069e0f341bd40cb800612540bd8057077a3664061802f008218cc165912f20360f8489180cb0ee605ccac040cb808239441f98113019a0d62061c0030cde015c9618b59053e162c02090c701ce0dec166901b17fe449c1f083ff17e902fe00480030af602ea058c12b0ee501961fb800900ae0bac071827d00ca060c1de887c80cb027c05a8009053a000c24a806500e60bdc0cd80410686217c048862d032e02ec62180e918e901960048003093619bc05880650889027e00495e900120fdc065406b80ae428c83782811ffd00be02b8d6d2261002614e8c5d02ae0fd4a56800900d6327404887df0f560554709825f0a3a00bc0618213167e23548d6402f80d632740488157000619bc1fa94ad0fbe1eac00481551c26097c14381410136027c38c87e310e617d42e38057080e00bc8e792070d8622aa017c05700d632740488157000619bc1fa94ad0fca1f7c3d5800902aa384c12f82870282026c203809f0fc621cc2f985790e3217d42b185c903821dac9b380f105120daca82880d10161d343c68605005e4f0c8b4402faa6600bc72d409f82ae000c1fa94ad0fc621cc00486750be501ae004815700062bfc3f188730fbe21ec09685f28013055c038809102aa384c12f800909e21eb40d7806b079207b41e9842f0442027a035c071035e02440ab80f100d6318c6538c49013f30ac9a0406b80e206bc00180f10cde2d5c0ab93410fba1f3c0704009967201c41fa8091032e062c64b800302ae1c6494f84cb2bca31744d889af01864d149a08a9d1866027c24c8c470fca079c05f800911de01ac08f8c04831701c4281809b02e713c40338091000619bc582414189e2140a070cc9526b6311a016c05709fa4844053802c816f02dca9992350f222114716845c816f015c016cb4321a9000e05b80e1000602441a180030a6a00b2094c31904de116a001c003060600b207dd0270502457207cc057200642dc140907281e7015c8d3903b050243d2073c0571485000e00180e102ee02dc01680e7015b0a5c0f5400381c202dc016800300ae010407380f310be0dc409480ad02ee0a5402b8045263613cc04a8343067606ec253826d011503ce07080b7005a1dcc0dc958081cf01a4070c361016d02f62ed8154816f000c02b80bd07ee02da05ed5e9000501a60b98176805b02f40bb8003005a02440b9806900e6037c48481551e92054206fc26b007d036e8ce8281207100b603480bd000601cc016834304d501a606d80e101b601a405e818b0006037c02b88d681bf03ec0a080f301f2037c07341418b5e321c634831081f703ec2d78cd080d302f403440db817a05dc0c580030bce036c21283e10d8901a60f08003028201a456d8c6901622bc20a0c255088a125c1fe809102824d842e68429081906a60df850a83430f34097418b960a02f41c48429031302ec63c8377107232fa0bdc05702f63fca0c1c0571232038c17583bb131905062d781df00d20c4207bc09116090386048815481a7015c22e90430502471a05ec2fd017a000c1b080cb80ae02de0658d9e80bb0274344400380ba0244038805700063fcc7d18f990ace27a442a9235016e05dc144825905b600b429680e0816f0d8401f4003816e034c1b0805d137a26ec0ab8091193a1c4c0388057053a0bc417e803d22a23b14885804117c630ec57380e50ace27a42e7814110ae000c425858304c645f432282750dfa51d2069c33500ba0244038815718ce4d9c07b40b780ba024403882ff02ee0a2402080b706760624123818301a602d40c582cf0341060e17f8041048e02441a182f900ae0b341698183027e008c8b4418980ba0bfc0488177051202dc1a1807100ae437c897813f004619ca02ec057193601740dc807105fe05dc14481891f32437c897804f027e54cc33993770f422d643ab88b88313326c02e81b905fe05dc14480b7067601040388057048e062406980b5031618b416781a112621dcc1e541a180ae06343b9837b027e45120c5c17700ae062c0c6829703d6483c09f9168831b015c22b813f06f1062e02b8ff7126219f433d83188313326c020824700ba0bfc0dc8177051202dc17c830300e2015c16682d30306062c09f8ff703123f0a0c5c05722d245140c4c61f1b7a0af20c1c33b02ee015c8dc920f0ee602ccaf884570e6a06fc14c818c81a7015c7c190cb027e424202ec05d19360bfc18182f902ee010414480b706861b3406981371ca25604709801a81a7326c0bb8289016e0d0c36680570cd2034c09b8d17030604fc835828107f63fea0c1c04102ee3ddcac081739c260552069c05706861b3433487250082034c09f8f9907963fdcac082d3126202d47c140d38082015c86f916905a60b3c84880d3228904fe0bb82890ace33da02ecc9b00ae0bfc0bb8289016e01741a140b780ae00ac01e803f00e2442c8a889e90db654ca058c429160900a605b80b10051043e8fc827d231103ae048834281130d941b180890081030e1eb815480b7108c02d40a18056028205ed5ff160902761b0809d000e06241138e84813b0a74aff82f106160bf425495a900820bfc050809d017a111405d8a9301862a5499f8a988187111494f8b0f12ba2c1a05ec97b017a0a4c24c82a6817b25ec87b832d16c214c4075409d962a25ec04e40a182e6) (ReplayFast.packedGroup 6 0xbdc059804d013600241d6810f078a0e2412883fb0176191406e89030a3600846fb8427168d01360698d9f09fa01345a1410f8082091402b9377021e02d40098d9f09fa054c5a1410f8ade00fc1a6803d009a0b4c8a940b3800a57a4b0b8110810347dc7f1821522bd0056040801500ae001401e817705e202d43d180b301a607f45a1867513dd02ce01f96172392452433a8206810305dc17e8005007e0d340b48afc802b0014af4401383fa13f478180d2800b001408586b3016a015c059864b28024a2c299853706260204709815d0026005408781c91ed20f7c203410f86c204dc96783ab078a1b1408f8b9c81db0a6427440b3800a015c9bb80b506c20bdc17c80b3075a0f141c480ed079a384c09b80b90156040e0d781fe81db001405983c505ee0ba40ae813708de10ca059c2f905ee0d84058c11f2b5500ee3cc87f30f2249641758e8d1e5e02c2002c005025600ec32240b185d63a3496f88e6807700141b080b10c3e142433782f90cfa57c46df928b016636f400e83070e6a39f408f81030d8a585c01d809b035a055a01dc16d26ee09343c892590d8a034401d92df2302460c7d4836f230903468288f6101ae409a00bc3a106850016091805701360d8400b81ad0abe03b40878157078a10dc1fd83e7000a009c064935500530d0c6d581b6804f02ec56a8aeb126a1112002c3610176005c0d6809b017e0e2402b8161043606a40709381093212340c482f918ca55c404a95d301a216841a18cdb000a009c014410f875a047c3a440ed8082015c4cc80ed02b604c40c380d700f6043a0abc157023e0fb45cd89351719048e0b783ad06c2048c02b89992c2e02ac3b9831312b6024417b801f05f258420b7c361023e1d24091415b81da0f040c3412386c2048c1d6804101da05b40c3813101ae03e40bb81690512029a091c361023e048a098d15f05a64212091c041030e05b4076813105a6048c8af41318082061c076908502da048e02781db05120202076cf7b05a63f8a066c2cf2339030e2c58001114d02961698a14814305fc33a91a4807742dc8fa915d0076343a047d1a520762d0489e40898316047c321406d80da0d32042c9db069901b6166913a80970d5c58081e2806b027477b400380da000c09883890096029410880bb1bee33041468cba800702940258003033200d40d181610332030a01ac3ad00ae05dc1448899010a0d0c4cf904909fa367ca998297027e1e8433787f30656207c01a9042810b015c1d68343010901b6213800280970224036804b00060eb40528199011e02840468057113202ac02095812d7603340768b21027e4032076c04102ee0a2412280ed205a029c0b08121825e5842076c675059e04fc81140cd805e406c167837a8143023c044806d02ee0a240258003075a029402b81990d7a1b1c44c84270bc202ac14a829710a61ebc020890901da028410540ab9262052422b867503190286b5d823502e205849c6921110f2029c031408f8096015c01083fb1b550086001819900da05dc010838b070a029410883c507f60f9c2138389011a02ec0508df7071a4b24314408980da012c00183ad014a015c36c83fb0109008601087bc810b07f427e899f1132367c03dc675027d01b61b0804b00ae33ec395819915160fac1b1806d00f6021482480b501124d5457e40858e561b4c1f58cfb0a92023c1f7808909d2216203dc05719f60fac0b08169010a41242a4808f00f60222036c4fd036627da025c00100060eb402b819900961b0c09586b900da0d840408289067202ac0b082f7022e0f141c98039019a04661b08909063209b414a86190f3e08ac33684e902b6011c08c411782561b0c2ae80e52cca0c6413781d681cb07bc0fd891f259102ae1b0833901021ae409586c30002142c182812f0ba2085c117850505da02ac9e183c4815702041b0893303e22424105400f893e0d840408305025e0ce42e8800f25b501b60cc804b0d7204ac00183610672003c1e2842700da0e24050c0a5042202ec0708df7017e17ec65c404b8006029402b80a10156010401e80e502c206641d68117028605bc144834d0246029c71c87510a0245241fd804b229902ae05080ab016a25ec02040b787d227da055c0bb0142000c21380a5042204c41c48df715d5028600180a500ae02840b0899f1b3e0eb480881b1051213f401880a68143015c00180a5133e367c1d68199014205dc14490110156091427e83d50242029a055c1770512367c05b84fc8143066406181a28007029402b8211001205f4001939d0eca4a840ce80a12092097c95d80ba8143047c004817d06960284a4d80b5069a0fec1fb841513ee02aca7a93770432012c020419d80120202001c003033a00240be80a504224e740de876b10ee513405d41bd801205f40ab8071274106c60d18176835f10fc5c888391751068e17e8afc8337012402e418b8cde000cad24183a1ce444c88b8351202505ee037824c82e7015c112414191ee2f3a096c0bb18f60ecc66087210345047e004817681e305dc0048a6881d33fdc7c182d31f31039e02b80bc81c701042928f7681c302ec1a38df718d5033622b8931014e0de2065c05706c2442a061c3610842010205fc32718ea24d465d409f814e454a032cddf15e50026032809f053a002405f8003092a05ec02b83bd1b32)))) (q (q (ReplayFast.packedGroup 6 0x10400280130076008c0308067003e49ec034cf57059a3d7200fc7910fee0b9c1e1801e80cf00147bf82cd1f79018600294e2807700147ce8f72802700bc004855d00820014011803b002605dc12380610cde000433e818d02520cea030c12f00c25842009c0c300ce0f0c0098177052e07ac03080688027015c0208005180e01cc16681692366450c07e801280e7484400290a1200e4314865908f217601e430a81050aa22732034c0050241019e90880410a960854a9f87910f321e4c3fb875710ae093c1e18005210e0b3489f403b80124b241f981cf006f0d0c0bb81170671008e01780090aba047c01d817700460a5cb1f81eb0996190c0338036807700240118089000a4b241f981cf12a900be00483ad023e00bc01d8177004602b4321403b80120eb40118068805f010400483ad16b200bc037855d06060bdc03980eb006e00ea037c005070d00ee02083ad16b20ed401d801e806f047c01b403b8aba015c0aa83e1083600ec0fa864080771ae4361822f024a064c31c819e805f00241d6811f005e5694011c09100460d0a017c009075a2d6408f80c30aba0c0c1f9807301d600bc01bc34302ee0ce435c86c304de064c3ba402fa4220eb402b8041000a0f0460390c702aa0f842048bf5299a20343cd824d0a2a154444c90cb0f4a482200fc0051efa0b347dc401ba11e0b348a14013a422015c0208005009e035c2b58a17180e1d3c28b81631131002602b8041000a00241b0803f05a200f426480b50966037c00d8b41002619d4089846b2391006e00281fd05020332009c0df006200f4037800502f62d0450b87910cea124c40b817f2926474a004c009002602d402b806f00820014052816d1eee39440d58b6b12260b3c13c908080270024020805700de001472c801f0036096c01f84c92bd2035c0a980128037002400d811f075a396402b806f008200ec017803700f60dfc3fa81530f3645a493d902c80f747e414090548077396400282cf01e60dec1bf86750fea0d243cd914524f6408a010c04900f9006e004801b0082015c00f8e5902f61e6441b803b26360084b0b807a80430bac55c8005080e265c01088330a0e121a00dc1770082015c004801f009201fc00d407b8082001403d403b8082001401d961700f7020416780a1011d00ee02b8041003e4c6c020805715720b3c74682eb1cb205ec3cc87f30f2a21940028997111a545c8b6401b8606010402b801f0092058472c817b00f6020c00d833d060e00ea00dc04900821b1c35e92510035020e02b806f008200141929617142e1dbc040401b8122157c00283ad06e2006c0418ca907c612dc09284ac80f7396402b817b0f2a21943cc87f30082001403d899715720bac44686ad059e11a48b6407b9cb2015c0bd879510ca01040378005064a585c50b9137204e02046bd951722b9008600283ad01ce0dc200fc005014a11c40d58b6b12260b3c2d88ffe80130fdc020805700de0014004801f04b600fc26483c101ae01ec0fe401f800a002400b8021008a4c6c00f81bb02ee02cc6328f09052a25e2059c33b001206ec98d8045000a04bc1828ae900d71bc437987ff09810086022931b00ae02549848390803f015c0998343020e02549848ac2802f05dc022800502e201241a1833905be0394b324009808200140528f771ca206ac167908100d6217c06b400580120fdc0024009802e0024020800500ae090c01f803d28ea0d34352927b05a61e648a98757019d00261b08009002f187c0028ef300024f0a004c009000a090c02b8041069a1a9401f803d28ea0b4c06f828101ae454a004c057000a05dc004804502160dd41e682b90e1a1bccab88dab09aa0cec02481bb124e0c12004c1770512015c037804100120eb400b82db003e114401082d3005e30b48b34021a00e423c1a7840b105d007e0bb82890012005c17b82f905b6015c00280210166007c0a440b3875a484402b806f02f61e443cc87930fee48d43ab88570786048c1d282591f4900860bb82890012005c17b82f905b60eb402b806f00820084055801f86261dcc00f80af81225842010c2d3075a484402b800502f61e443c99259246a215c05980ff04d219d40578d0f0eaa41fa00bc3ad2422001402b806f00824a2c09880ab02f61e443cc92590eae005c06e82d3200e432c1349096802f484402b83ad00de02ac0bd879310ae1e643ab8791246a1fdc92c8041021e005c1e18123222209a4010401781d254cc8b4400982ee002400b82f905ee56aa00bc0052ba604c40d6815501220fcc00b410f8f26215c3c8923524b2015c02082d301fe043c1349539222104c6189895a8247035c127916081bb06ac228814722cd02be1d6921102f61e443fb82d307860374862908f05ce42ea00ed571015e007416b40ff85a603a407f9090821f41fc10a8020816702cc88840dd9a1e34c42b290868167520c7fd409f87861782010cfb31eea18dc7d6401587d200fa002c0150512001414e8057004202cc00483ad013e187c3d195f125f2043c182867d0cf60b0406e410f82c210d4254802d1b3d037610c8751016e07644fb409f8082091402b80dd016a00fc1a6803d05a605a404f40dd81a6367c27e8e2d168502ce00a829d0165013621b88de8043001416d8015053a0be40598009075a043c030800500ae0b6c00a829d05f2) (ReplayFast.packedGroup 6 0x3e00783ad002a00160bb82890009003e0018023078a0e249bb8041004a026c1a183fb01220f9c213808d0672065c9a2869900421b0c095800f2592255412f80bb01c206bc28f804a804305dc1d68021017605440138499017d009601183c5006e0d0c000812b004a0c140ee8001015d009635c86c3072604ac00082f7004a05dc08c8338804b4b2401240378046011c1e29377075a157c1a1803702ee0ce434c804d0d8e00ec14b826f02521274182403b8996024401d404d867205dc048850b011a36ac9848173060a1ffc18a806b057e022a01bc00306861a9c011816d075a01040b08037099605dc144804d2b0239445b58f77014e013e19490e0809b02449bb803b8156362201bc02326ee0eb4020802102ed00ce1e2805b080d00c60018f9521b641dc89280592235008e001805107e6008c1a18091012a00be1d78304805b000c1d440238006008c01b80508047050c1d6809f000619cc02080510043000c144935502c205cc1a183390de61a9c18381b70ffe56042698e511eee029c83590d30f3a4382002c00308ba00fc0198004803f0244321401b800606ac3569076802f000c6b24013a0920132008c0030956000c028803d08ba43547c580390691002e00183ad02ee0a240b4907b20d615142b395330f4248d43f988550b02124c1be956d20e60f0c83a400980060ea40b4800920d6389c0d5400980060ea40b482b2800b000c01e803f014e4352001c00900060a741b08365007e002c01e805726ee00c40be800504720f0400980b5002e034c5a1904906ce013c12f801b0a7a23e4a798ce10b9e05ac0b380c10fea06d40ba810125c601dc008401b800a036a00bd3770082005cb0b9148802f00c41268791246a4964002846b2906465c15782ad0562410c8e380c525be470404b91728027015c0208005010a005c027846b00360274a4d801280370104002808500ae0f7447c400b85fa0bfc02b8041000a006c0058c18803722ac322813709e2240a005c2fd05fe015c0208005002e002c200809d1bae526c46f8013869a0b344a0400b8782015c00583dd0345002e027854b002a1b3a001c0130042000c01f8041000a002c05a8d6a8017015c9bb83c1016a00c40208005010a01cc00b40038042015c00993770082001411c80b502da05dc144800300de00ec030802d0ace052c1b383e70776585c670834913f61fac3f985a70bda48d492f878d1cb60964158864f001601540298fbb05ca0f44a8c87ca8007008405a80130012010400280031632007cb0b8ce10fd61fd491a8759003602d40bb828900ae013c2b58257120a058416d90cb060a113c6f381ea803f007c0204003804205dc1448013016a05b404d805726ee002402080230006585c40f811f02a60f141f383fb005e0b34848908d211209f4733907f21160b746f38295026a299423b8479045e20ac1a1402f800a4204719820f2281000e0208013004202d40bb8289004605b402b9377000a25945bc804f01ae04fca9992eb292e029c08f87a10b5e10dc3ab883707f6000c482849909ba42ca011c16d000a0eb41df811f02ca2de2010c013004200fc01e8e5900ae4ddc1e0802301a601cc5a1402387820b5408840218026002402b802300c6019c01080692c2e00bc7ef406980ae05dc08f807d126100be02b802300ce39649bb8041000a08e412696170f2203447db8fe11f423f745a08567032219bc7ec806d1fae105c0178fdb28fe4f3425e84bb0c8a077423b86c3060a08bc0768204805f205c1b686152a62275c25195971f51008602b80090026008c031800500d200bc0bb811f08ae0a5c14a81eb004204bc03d402f80ae008c0338e5926ee01040028239049a0b543c880d1234a456c8f791f5009e285c0c8816123ce01b48f0802f00f251fc9e69491097604dc0ee8479060a10cc39a829908dd01e68f5836d020a058c03c918480db48d43fb83692a3a0e5412e856d2c960ac4a68406980260024011806300ae019c72c937700d205dc08f806d00e60de403ec297052a07ac01081a100f74f342038079951e1f42039c1770512054c09f827b014d01b60bb8e5900ae0014079892d052e0a540f5802103424f3403680fb02ee0a24a99813f014e1e84249881d292501b68f68281209d01a600980571cb24ddc12687990fe6207c02b801326ee0024011806300ce035c0f480d100ae45740319159032245548ab84170205019e1d6802f0d89018e0e486cd01b100be23f80bc8047015c020800500460184016802f0b6201a2017c041005a0eec037402d800a0472011c05726ee0104002801f004600bc016837b059a0d3a017c00500c60a046c9402d82ee0a2472c80a7027e054c0b4827b01f1008e02080050046085416a8b188047001416a8b78803f00141de83c11631004e1fb800900ae004c00f802d09fa008a016c0090026007c5ac83ad008a030c02b80410062008c0bb8d9f048e41245a1813f05120a5c33780a711564f0c0b08d3b0d520aea011cb59004650cc26c86fd020e10dc1979644804701145ac8303009219149e183f101221484538401f80ae01040028c19007e0f0400b80d702ee0a241ee802c802f0014036401380121574002801316b201140778017286604dc26c81070376129c0eb801f0e6a2b0a00fc427053203d200bc017002700bc00480c300ae)) (q (ReplayFast.packedGroup 5 0x539401181b9001e362c96d867d0c5a0f1421392950dfa046c21b82510712004481880150996005e05d80a3256a4e04010883c802b000c1008251080e2f1490c839905b20a6c3e087bf02fa204c3f0937306ae31aa008cebd00724ddc00283ad08f21874086947f08f6045474a8179097600bc00a400f8006157c21b814f26ee00e401181b9001e0e6c2508427075a19bc0cc80110392101c66983c7004a009c00b834921be43843568028802f000c89780170259009e00181832231003e63294e5075a4b6c29992f7004e028a006c003075a006c0078039000a008c3379377001a119c01882f51f2e0d247c3403180063e3c88a80c721ad00be39a8181052e1152006c041000a006c011800d037218b40a78437030a25842e9872106121f7c43d84532c8900361d6800f008e00e401181b926ee109c0a78437078a06642af8c65001a028c2b886f1005e0e6c1ce84a108da57f4920848920620cfc1008ec3177e0c4c1f18098805f1184013c9612702132c3e68d21002900367bb800d16d5008e0a783050046539401381270172077496d4027a9ca1bf418284370abe3c8425f839b03ba1284afe4023804619140e688bd012607941d84023829e0c142138437078a0e242af818902be3c8415d95fd0736128200dc3c30006001421b814f005e06e41c183851592109c00d944f0272008c6c58ebd0cfa192410185050532129c02840238006044cb5f81c521d655c46328485085a168402894e50a4e0a5409e401b884e17845648005086e053c01781b907060e140ea8ec31796017c236801b1b163af4061867d0cf655ec077820305c6148c14b8098803717840028ec30082053c5e5805f086e00bc03a9211159206e43378383070a43ac0c7801b006236c4051401b800619cc0ac80e31ca2395423888a30ba605a400d4015800600f4011845c801f000c9bb92111ee241ac83d90791ff241cc0a98464800b00141b082fd034604dc00a4005801e02d4007813702c200140078343004e042c3598243078a00cc3d784e524a204dcafe92cf1cf900ce09595810122112c6d5813702161acc17b814d251614cc96781f0804f003c01381368053000c02790dc804f009c9bb800f068602440cb811b075a0c0c01484cb00c600cc0ba8909015607fc58a83db034a0adc3be8b950fbe069a019c4e9112e00dc0f940298606009c1e2800f07e200cc01493e1058a065419c4029806624240fd80288067009c00784e9006600de14a8954804f0d0c00780450122112c09d84ff004e0a540bb4027801e04244aa4025800644a488989ef21b500161d68004804700fc13c90d48043203c1a38ded18d5) (q (ReplayFast.packedGroup 4 0x2617e8000800f000400282ff05fa04dc0488d170015000600280070112000429a8007000a02c2003c3030002001429682230092047c9cc877480030014004800101be0062000c009026e0014020800d000e0d0c39280010006188c00e885e801b0014006834301221c940008261015100360028009023e345c00f800b8c8a072a004c00901be0c0c002800901e2024418180030c8a59b488640098606001e07580f1000b0014004836106c6002c003800f001a0044009829d05fe0174a4d81a3016e237a009c46305e60c0496480d5038e282c73e8705058d00461e189b2801f0014005800700120d941b1836100820b4414e82f100ba0c6a005c00906c200140438363098a002c17f80b9001a010c0438645284e09dc4a4400d85fe10c2005c00906c20014043804106c613141b2800b001a042c35982f102810036002800906c20d8c04384c5053a0bfc480801280171a24a2382d105e20b0a004c005075a003404d8007001e10dc0bb825105120fdc1e2842707ce0fec1c480110cde06e4004862d0016111405d8df715462bbc0328ad28017000c1d6816d005a002c7c383491f1d00261288c650176028c00b80e126a21204504800915390046182815f223e3c82007c00501920036002801b00460034007845f00360104002814f001a) (ReplayFast.packedGroup 2 0x2b800300020d8406f4003800a00041b0800305fa00ac07b400380020bfc0028001000e0d840018009001613b45a2400b800a00040038361000600d4178814480130bcc180819b0289000e00180712215001e003800106c20014004800b00562c12005c00105fe000c00080050012001c5a280710195)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35051 : (runProg 6 (evenMask 217) (s35051,get4 s35051 0) p35051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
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
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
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
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6241 := (m.poolC false [18, 24] [30] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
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
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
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
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h42 h44 h84 h86 h88 h90 h92 h102 h104 h106
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35051 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R Z6890 u30 30),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z4704,Z7813,(R u79 Z751 79)⟩,⟨(R u102 Z1968 102),(R Z5539 u90 90),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6182 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u1 Z211 1),Z3847,(R Z7055 u83 83),(R u1 Z211 1)⟩,⟨Z1095,Z4898,Z1095,Z1095⟩,⟨(R Z2237 u108 108),Z5747,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3124,Z6347,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z423 1),Z4120,(R (R Z7239 u30 30) u82 82),(R u1 Z423 1)⟩,⟨(R u92 Z1439 92),Z5043,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5865,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6592 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4494,Z7444,(R u15 Z632 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5336 u86 86) u90 90),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2671 u20 20),Z6050,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3456,(R (R Z6745 u68 68) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R Z6917 u83 83),(R u65 Z28 65)⟩,⟨(R u15 Z768 15),(R (R Z4744 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2015,(R (R (R Z5570 u42 42) u90 90) u106 106),Z2015,Z2015⟩,⟨(R u113 Z2952 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z258,Z3880,(R Z7104 u116 116),Z258⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4942 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u44 (R Z2266 u42 42) 44),Z5775,(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨(R u127 Z3165 127),Z6442,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z471,Z4186,(R Z7264 u82 82),Z471⟩,⟨Z1491,(R Z5104 u90 90),Z1491,Z1491⟩,⟨(R u49 Z2518 49),(R Z5956 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),Z6628,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z689,Z4544,Z7588,Z689⟩,⟨Z1808,(R Z5377 u86 86),Z1808,Z1808⟩,⟨Z2750,Z6086,Z2750,Z2750⟩,⟨Z3505,(R (R Z6769 u68 68) u83 83),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,Z6970,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4806 u42 42) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2076 104),(R (R Z5633 u42 42) u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z3012 u106 106),(R Z6255 u83 83),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4002,(R Z7149 u116 116),(R u15 Z308 15)⟩,⟨Z1274,(R Z4973 u90 90),Z1274,Z1274⟩,⟨Z2342,(R (R Z5822 u42 42) u106 106),Z2342,Z2342⟩,⟨Z3215,(R (R Z6522 u30 30) u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z518 15),(R Z4306 u86 86),(R Z7328 u83 83),(R u15 Z518 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5154,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2540 113),(R (R Z5988 u30 30) u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,Z6699,Z3321,Z3321⟩⟩,⟨⟨Z712,Z4586,(R Z7689 u30 30),Z712⟩,⟨(R u44 Z1838 44),(R Z5408 u86 86),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u102 Z2793 102),(R Z6107 u83 83),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3569,(R (R Z6815 u68 68) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z146,Z3810,(R Z7031 u116 116),Z146⟩,⟨Z1025,Z4863,Z1025,Z1025⟩,⟨(R Z2133 u106 106),Z5712,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),Z6298,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z354,(R Z4066 u90 90),(R (R Z7187 u82 82) u83 83),Z354⟩,⟨Z1361,Z5015,Z1361,Z1361⟩,⟨Z2377,(R (R Z5845 u42 42) u106 106),Z2377,Z2377⟩,⟨(R u63 Z3234 63),Z6548,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z565,(R Z4410 u90 90),(R Z7369 u83 83),Z565⟩,⟨(R u92 (R u88 Z1643 88) 92),Z5188,(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨Z2594,(R Z6022 u68 68),Z2594,Z2594⟩,⟨Z3378,(R Z6721 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4656 u42 42) u106 106),(R Z7738 u116 116),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5469,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2847 127),Z6147,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3616,(R Z6846 u68 68),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3666,Z6899,(R u1 Z7 1)⟩,⟨(R u79 Z755 79),Z4714,(R Z7840 u116 116),(R u79 Z755 79)⟩,⟨Z1977,(R Z5546 u90 90),Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R Z6194 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R Z7060 u83 83),(R u65 Z225 65)⟩,⟨Z1129,Z4903,Z1129,Z1129⟩,⟨(R u44 Z2247 44),(R (R Z5761 u42 42) u106 106),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u63 Z3128 63),Z6410,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4146,(R (R (R Z7245 u30 30) u82 82) u116 116),(R u65 Z437 65)⟩,⟨Z1464,Z5050,Z1464,Z1464⟩,⟨(R u44 Z2466 44),Z5871,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u127 Z3261 127),Z6608,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4510,Z7452,(R u79 Z647 79)⟩,⟨Z1765,(R Z5353 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2712 49),(R Z6060 u30 30),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3463,(R (R Z6749 u68 68) u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R Z6924 u83 83),(R u65 Z34 65)⟩,⟨(R u79 Z788 79),Z4757,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5576 u90 90),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2958 113),(R Z6230 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3886,(R Z7124 u30 30),(R Z269 u38 38)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4947 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2303,Z5780,Z2303,Z2303⟩,⟨Z3185,(R Z6494 u30 30),Z3185,Z3185⟩⟩,⟨⟨(R Z483 u42 42),(R Z4263 u86 86),(R (R Z7287 u82 82) u116 116),(R Z483 u42 42)⟩,⟨Z1495,(R Z5111 u90 90),Z1495,Z1495⟩,⟨(R u113 Z2526 113),(R (R Z5962 u68 68) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),(R Z6663 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4552,Z7596,(R Z696 u30 30)⟩,⟨Z1815,(R (R (R Z5390 u42 42) u86 86) u106 106),Z1815,Z1815⟩,⟨Z2762,(R Z6091 u116 116),Z2762,Z2762⟩,⟨Z3527,(R Z6783 u68 68),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3765,(R Z6990 u30 30),Z88⟩,⟨(R Z885 u20 20),(R Z4821 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2099,Z5668,Z2099,Z2099⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6262 u83 83),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z317 15),Z4012,Z7169,(R u15 Z317 15)⟩,⟨(R Z1286 u90 90),(R Z4977 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2347,Z5828,Z2347,Z2347⟩,⟨Z3220,(R Z6527 u30 30),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4342 u42 42) u106 106),(R (R Z7343 u30 30) u83 83),(R u15 Z530 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5168,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R Z5996 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,(R Z6704 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z716,Z4630,(R Z7696 u30 30),Z716⟩,⟨Z1885,(R Z5420 u90 90),Z1885,Z1885⟩,⟨(R u63 Z2808 63),Z6118,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3577,(R (R Z6830 u30 30) u68 68),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z159,Z3816,Z7036,Z159⟩,⟨Z1046,Z4867,Z1046,Z1046⟩,⟨(R u44 Z2191 44),Z5716,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3062 127),Z6311,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4082,(R Z7193 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨(R u92 Z1370 92),Z5020,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2384,(R (R Z5849 u42 42) u106 106),Z2384,Z2384⟩,⟨(R u63 Z3239 63),(R Z6559 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4442 u42 42) u106 106),(R Z7397 u83 83),(R u44 Z580 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5313 u86 86) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2608 49),(R Z6027 u68 68),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3395,(R Z6727 u68 68),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4660 u42 42) u106 106),Z7755,(R u15 Z737 15)⟩,⟨(R u102 Z1956 102),(R (R Z5489 u42 42) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2855,(R Z6158 u116 116),Z2855,Z2855⟩,⟨Z3620,(R Z6855 u68 68),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R (R Z6906 u30 30) u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z4722,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2001 u40 40),(R (R (R Z5559 u42 42) u90 90) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2929 49),(R Z6203 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R Z7066 u83 83),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R (R Z4914 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2251 44),Z5766,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u63 Z3140 63),Z6418,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4161 u42 42) u106 106),(R Z7249 u82 82),(R u65 Z447 65)⟩,⟨(R Z1471 u30 30),Z5054,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2509 49),Z5902,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R Z6618 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4524,Z7485,(R u79 Z658 79)⟩,⟨Z1786,(R (R (R Z5366 u42 42) u86 86) u106 106),Z1786,Z1786⟩,⟨(R u113 Z2731 113),Z6067,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3488,(R (R Z6755 u68 68) u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3742,Z6936,(R u1 Z38 1)⟩,⟨(R u79 Z793 79),Z4765,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2062 104),(R (R Z5591 u42 42) u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2978,(R Z6236 u83 83),Z2978,Z2978⟩⟩,⟨⟨(R u102 Z282 102),Z3943,Z7128,(R u102 Z282 102)⟩,⟨Z1239,Z4955,Z1239,Z1239⟩,⟨Z2318,Z5785,Z2318,Z2318⟩,⟨(R Z3200 u30 30),(R Z6503 u30 30),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z496,(R Z4272 u86 86),(R (R Z7291 u82 82) u116 116),Z496⟩,⟨Z1529,Z5138,Z1529,Z1529⟩,⟨(R u113 Z2530 113),(R (R Z5968 u68 68) u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),Z6671,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z704,(R (R Z4563 u42 42) u106 106),Z7611,Z704⟩,⟨Z1821,(R (R (R Z5398 u42 42) u86 86) u106 106),Z1821,Z1821⟩,⟨Z2771,Z6096,Z2771,Z2771⟩,⟨Z3538,(R Z6791 u68 68),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R Z6998 u116 116),(R u1 Z92 1)⟩,⟨Z889,(R (R Z4842 u42 42) u106 106),Z889,Z889⟩,⟨(R Z2107 u42 42),(R (R Z5689 u42 42) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6278 u83 83),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4030,(R (R Z7173 u82 82) u83 83),(R u79 Z331 79)⟩,⟨Z1298,Z5002,Z1298,Z1298⟩,⟨Z2358,Z5837,Z2358,Z2358⟩,⟨Z3224,(R Z6532 u30 30),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z544 79),(R Z4374 u90 90),(R (R Z7351 u30 30) u83 83),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5175 u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6007 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,Z6710,Z3352,Z3352⟩⟩,⟨⟨Z720,Z4642,(R (R Z7720 u30 30) u116 116),Z720⟩,⟨(R Z1894 u38 38),(R (R Z5436 u42 42) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2821 63),(R Z6128 u30 30),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3591,(R (R (R Z6836 u30 30) u68 68) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3827,(R (R Z7042 u30 30) u82 82),(R Z165 u20 20)⟩,⟨(R Z1070 u86 86),(R (R Z4883 u42 42) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 Z2198 44),(R (R Z5732 u42 42) u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u44 Z3079 44),Z6328,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4096 u42 42) u106 106),(R Z7201 u82 82),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5034,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u102 Z2394 102),Z5853,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3249 127),Z6564,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u92 Z603 92),Z4454,(R Z7420 u116 116),(R u92 Z603 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5317 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6032,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3413,(R (R Z6731 u68 68) u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4668 u42 42) u106 106),Z7764,(R u79 Z743 79)⟩,⟨(R u102 Z1960 102),(R (R Z5493 u42 42) u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2880 u40 40),Z6163,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3637,(R Z6880 u68 68),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3701,(R Z6913 u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z764 15),Z4732,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2006 104),(R (R (R Z5566 u42 42) u90 90) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2940 113),(R Z6218 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z244,Z3875,Z7080,Z244⟩,⟨(R u88 Z1165 88),Z4920,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u44 Z2261 44),(R (R Z5771 u42 42) u106 106),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3154 127),Z6435,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,Z4174,(R Z7256 u82 82),Z455⟩,⟨Z1481,(R Z5088 u90 90),Z1481,Z1481⟩,⟨(R u49 Z2514 49),(R Z5942 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),Z6623,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,Z4534,(R Z7584 u30 30),Z671⟩,⟨Z1796,(R Z5371 u86 86),Z1796,Z1796⟩,⟨(R u113 Z2739 113),Z6072,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3495,(R (R Z6762 u68 68) u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3749,(R Z6960 u30 30),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4792 u42 42) u86 86) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5613,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R Z2990 u42 42),(R (R Z6249 u30 30) u83 83),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z294 u86 86),Z3978,Z7136,(R Z294 u86 86)⟩,⟨Z1248,(R Z4968 u90 90),Z1248,Z1248⟩,⟨Z2328,(R (R Z5818 u42 42) u106 106),Z2328,Z2328⟩,⟨Z3210,(R Z6518 u30 30),Z3210,Z3210⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R (R Z4286 u42 42) u86 86) u106 106),(R Z7305 u83 83),(R (R Z509 u90 90) u106 106)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5150 u42 42) u106 106),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2535 113),(R Z5979 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R Z6692 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z708,Z4578,(R Z7630 u116 116),Z708⟩,⟨Z1828,(R (R (R Z5402 u42 42) u86 86) u106 106),Z1828,Z1828⟩,⟨(R Z2778 u38 38),(R Z6102 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3543,(R Z6809 u68 68),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3795,Z7007,(R u1 Z104 1)⟩,⟨(R Z939 u20 20),Z4857,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2122,Z5694,Z2122,Z2122⟩,⟨(R u63 Z3037 63),(R Z6286 u83 83),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4046,(R (R Z7180 u82 82) u83 83),(R u79 Z344 79)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5008,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2371 u42 42),(R (R Z5841 u42 42) u106 106),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3228,Z6539,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z555 79),(R Z4390 u90 90),(R Z7358 u83 83),(R u79 Z555 79)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),Z5181,(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2572 113),(R Z6016 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3359,(R (R Z6714 u68 68) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4650 u42 42) u106 106),(R Z7729 u30 30),(R u15 Z726 15)⟩,⟨(R u102 Z1905 102),Z5462,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2837 127),Z6135,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3596,(R Z6840 u68 68),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3832,(R (R Z7050 u82 82) u116 116),(R u1 Z200 1)⟩,⟨Z1075,(R (R Z4887 u42 42) u106 106),Z1075,Z1075⟩,⟨Z2230,(R (R Z5736 u42 42) u106 106),Z2230,Z2230⟩,⟨(R Z3093 u28 28),(R Z6340 u116 116),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z406,Z4112,(R (R Z7224 u82 82) u116 116),Z406⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5038 u42 42) u106 106),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5859,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),Z6572,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4474,(R Z7440 u30 30),(R u15 Z621 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5328 u86 86) u90 90),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2658,(R Z6038 u83 83),Z2658,Z2658⟩,⟨Z3420,(R (R Z6737 u30 30) u68 68),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z747 79),Z4678,Z7768,(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R (R Z5525 u42 42) u90 90) u106 106),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6170 u82 82) u83 83),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3644,(R Z6884 u82 82),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,Z6891,(R u1 Z4 1)⟩,⟨(R u79 Z752 79),Z4706,(R Z7815 u116 116),(R u79 Z752 79)⟩,⟨(R u102 Z1969 102),(R Z5543 u90 90),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6184 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z212 1),Z3848,(R (R Z7057 u30 30) u83 83),(R u1 Z212 1)⟩,⟨(R (R Z1097 u24 24) u30 30),Z4899,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R Z2238 u108 108),Z5749,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3125 63),(R Z6406 u30 30),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4126 u86 86),(R (R Z7240 u30 30) u82 82),(R u1 Z424 1)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5044,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5868,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),Z6596,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4498,Z7447,(R u15 Z634 15)⟩,⟨(R u102 Z1750 102),(R Z5340 u86 86),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2700,Z6051,Z2700,Z2700⟩,⟨Z3458,(R Z6746 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,(R Z6919 u83 83),(R u65 Z29 65)⟩,⟨(R u79 Z785 79),Z4745,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2016,(R (R (R Z5571 u42 42) u90 90) u106 106),Z2016,Z2016⟩,⟨(R u113 Z2953 113),(R (R Z6224 u82 82) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z259,Z3881,Z7105,Z259⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4944 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2295,Z5777,Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z6444,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z476,(R (R Z4258 u86 86) u90 90),(R (R Z7269 u82 82) u116 116),Z476⟩,⟨Z1492,(R Z5105 u90 90),Z1492,Z1492⟩,⟨(R u49 Z2522 49),(R Z5958 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3274 63),Z6659,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4546,Z7593,(R Z692 u30 30)⟩,⟨Z1812,(R Z5378 u86 86),Z1812,Z1812⟩,⟨Z2753,Z6087,Z2753,Z2753⟩,⟨Z3506,(R (R Z6777 u68 68) u83 83),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z6982 u30 30),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4816 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2081 104),(R (R Z5634 u42 42) u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z3013 u90 90),(R Z6256 u83 83),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z309 15),Z4006,Z7151,(R u15 Z309 15)⟩,⟨(R Z1282 u90 90),(R Z4974 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2343,Z5823,Z2343,Z2343⟩,⟨Z3216,(R (R Z6524 u30 30) u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z519 15),(R Z4308 u86 86),(R (R Z7329 u83 83) u116 116),(R u15 Z519 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5155,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2541,(R Z5990 u68 68),Z2541,Z2541⟩,⟨Z3323,Z6700,Z3323,Z3323⟩⟩,⟨⟨Z713,(R (R Z4622 u42 42) u106 106),(R Z7691 u30 30),Z713⟩,⟨(R u104 Z1845 104),(R Z5412 u86 86),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u102 Z2796 102),(R Z6108 u83 83),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3572,(R Z6816 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z148,Z3811,Z7033,Z148⟩,⟨Z1027,Z4864,Z1027,Z1027⟩,⟨(R Z2134 u106 106),Z5713,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),(R Z6306 u30 30),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z364,Z4074,(R Z7189 u82 82),Z364⟩,⟨(R Z1363 u28 28),Z5017,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2378,(R (R Z5846 u42 42) u106 106),Z2378,Z2378⟩,⟨(R u63 Z3235 63),Z6555,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z567,(R Z4418 u90 90),(R Z7375 u83 83),Z567⟩,⟨(R u92 (R u88 Z1649 88) 92),Z5189,(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u49 Z2595 49),(R Z6023 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,(R Z6722 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4657 u42 42) u106 106),Z7739,(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5471,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2849 127),Z6148,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3617,(R Z6847 u68 68),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3668,Z6900,(R u1 Z8 1)⟩,⟨(R u79 Z757 79),Z4716,(R Z7849 u116 116),(R u79 Z757 79)⟩,⟨Z1989,(R Z5547 u90 90),Z1989,Z1989⟩,⟨(R u49 Z2921 49),(R Z6195 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3860,(R Z7062 u83 83),(R u65 Z226 65)⟩,⟨Z1141,(R Z4907 u90 90),Z1141,Z1141⟩,⟨(R u44 Z2248 44),Z5762,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3136 63),Z6411,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4148,(R (R Z7246 u30 30) u82 82),(R u65 Z440 65)⟩,⟨Z1465,Z5051,Z1465,Z1465⟩,⟨(R u44 Z2467 44),Z5872,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u127 Z3262 127),Z6614,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4514,(R Z7458 u116 116),(R u79 Z648 79)⟩,⟨Z1770,(R (R (R Z5356 u42 42) u86 86) u106 106),Z1770,Z1770⟩,⟨(R u49 Z2717 49),Z6062,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3464,(R (R Z6751 u68 68) u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3737,(R Z6930 u83 83),Z35⟩,⟨(R u79 Z789 79),Z4758,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5577 u90 90),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2961,(R Z6231 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R Z270 u38 38),Z3895,(R (R Z7125 u30 30) u116 116),(R Z270 u38 38)⟩,⟨Z1235,(R Z4948 u86 86),Z1235,Z1235⟩,⟨Z2304,Z5781,Z2304,Z2304⟩,⟨Z3191,(R Z6495 u30 30),Z3191,Z3191⟩⟩,⟨⟨(R Z484 u42 42),(R Z4266 u86 86),(R Z7288 u82 82),(R Z484 u42 42)⟩,⟨Z1496,(R Z5112 u90 90),Z1496,Z1496⟩,⟨(R u113 Z2527 113),(R (R Z5963 u68 68) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),(R Z6664 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4558,(R Z7602 u116 116),(R Z697 u30 30)⟩,⟨Z1817,(R Z5391 u86 86),Z1817,Z1817⟩,⟨Z2764,(R Z6092 u116 116),Z2764,Z2764⟩,⟨Z3528,(R Z6784 u68 68),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,(R Z6991 u30 30),(R u1 Z89 1)⟩,⟨(R Z886 u20 20),(R Z4822 u90 90),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2102,(R (R Z5680 u42 42) u106 106),Z2102,Z2102⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6264 u83 83),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z318 15),Z4018,(R Z7170 u116 116),(R u15 Z318 15)⟩,⟨Z1287,(R Z4978 u90 90),Z1287,Z1287⟩,⟨Z2348,Z5829,Z2348,Z2348⟩,⟨Z3221,(R Z6528 u30 30),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4343 u42 42) u106 106),(R (R Z7344 u30 30) u83 83),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5172 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),(R Z5998 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,(R Z6706 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z717,Z4634,(R (R Z7702 u30 30) u116 116),Z717⟩,⟨Z1886,(R Z5421 u90 90),Z1886,Z1886⟩,⟨(R u63 Z2811 63),Z6119,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3578,(R (R Z6831 u30 30) u68 68),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3817,(R (R Z7037 u82 82) u83 83),(R Z162 u20 20)⟩,⟨Z1048,(R (R Z4876 u42 42) u106 106),Z1048,Z1048⟩,⟨(R u44 Z2192 44),(R (R Z5725 u42 42) u106 106),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3063 127),Z6312,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4084,(R Z7196 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨(R u92 Z1371 92),(R (R Z5029 u42 42) u106 106),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u102 Z2388 102),(R (R Z5850 u42 42) u106 106),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3244 63),(R Z6560 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4444 u42 42) u106 106),(R Z7412 u30 30),(R u44 Z583 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5314 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2609 49),(R Z6028 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,(R (R Z6728 u68 68) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4662 u42 42) u106 106),(R Z7756 u116 116),(R u15 Z739 15)⟩,⟨(R u102 Z1957 102),(R (R Z5490 u42 42) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2859,(R Z6159 u116 116),Z2859,Z2859⟩,⟨Z3632,(R (R Z6860 u68 68) u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R Z6907 u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),Z4724,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2002 u40 40),(R Z5561 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2930 49),(R Z6204 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R Z7067 u83 83),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),Z4916,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2252 44),(R (R Z5768 u42 42) u106 106),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3151 127),Z6420,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4162 u42 42) u106 106),(R Z7253 u82 82),(R u65 Z449 65)⟩,⟨Z1478,Z5056,Z1478,Z1478⟩,⟨(R u49 Z2510 49),Z5918,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R Z6619 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4526 u42 42) u106 106),(R Z7486 u116 116),(R u79 Z659 79)⟩,⟨Z1787,(R Z5367 u86 86),Z1787,Z1787⟩,⟨(R u113 Z2732 113),Z6068,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3489,(R (R Z6758 u68 68) u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3745,Z6937,(R u1 Z39 1)⟩,⟨(R u79 Z794 79),Z4766,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2063 104),Z5598,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2980,(R Z6241 u83 83),Z2980,Z2980⟩⟩,⟨⟨Z284,Z3959,Z7133,Z284⟩,⟨Z1241,(R (R Z4959 u42 42) u106 106),Z1241,Z1241⟩,⟨Z2319,Z5786,Z2319,Z2319⟩,⟨(R Z3201 u30 30),(R Z6504 u30 30),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4274 u86 86),(R Z7292 u82 82),(R Z506 u90 90)⟩,⟨Z1530,(R (R Z5141 u42 42) u106 106),Z1530,Z1530⟩,⟨(R u113 Z2531 113),(R Z5970 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),Z6672,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z705,(R (R Z4564 u42 42) u106 106),(R Z7620 u116 116),Z705⟩,⟨Z1822,(R (R (R Z5399 u42 42) u86 86) u106 106),Z1822,Z1822⟩,⟨(R Z2774 u38 38),Z6098,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3539,(R Z6792 u68 68),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,Z6999,(R u1 Z100 1)⟩,⟨Z934,Z4849,Z934,Z934⟩,⟨(R Z2108 u42 42),(R (R Z5690 u42 42) u106 106),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3025 63),(R Z6280 u83 83),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4034,(R (R Z7175 u82 82) u83 83),(R u79 Z340 79)⟩,⟨Z1308,Z5004,Z1308,Z1308⟩,⟨Z2364,(R (R Z5838 u42 42) u106 106),Z2364,Z2364⟩,⟨Z3225,Z6535,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z545 79),(R Z4381 u90 90),(R (R Z7352 u30 30) u83 83),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5176 u42 42) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6008 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3353,Z6711,Z3353,Z3353⟩⟩,⟨⟨Z721,Z4644,(R Z7722 u30 30),Z721⟩,⟨(R Z1896 u38 38),(R (R Z5447 u42 42) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2824 63),Z6130,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3593,(R (R Z6837 u30 30) u68 68),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3829,(R Z7043 u82 82),(R Z166 u20 20)⟩,⟨(R Z1071 u86 86),(R (R Z4884 u42 42) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2203,(R (R Z5733 u42 42) u106 106),Z2203,Z2203⟩,⟨Z3082,Z6335,Z3082,Z3082⟩⟩,⟨⟨(R u88 Z393 88),Z4104,(R (R Z7216 u30 30) u82 82),(R u88 Z393 88)⟩,⟨(R u92 Z1426 92),Z5035,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2397 u106 106),Z5855,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3250 127),Z6566,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4458,(R Z7434 u30 30),(R (R Z613 u68 68) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5319 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6034 u82 82),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3415,(R (R Z6732 u68 68) u83 83),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4669 u42 42) u106 106),Z7765,(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5495,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6164,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3639,(R (R Z6881 u68 68) u116 116),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,(R (R Z6914 u82 82) u116 116),(R u65 Z24 65)⟩,⟨(R u15 Z765 15),Z4733,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2009 104),(R (R (R Z5567 u42 42) u90 90) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2943 113),(R Z6219 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z247,Z3877,(R Z7096 u30 30),Z247⟩,⟨(R Z1181 u83 83),(R Z4937 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u44 Z2262 44),(R (R Z5772 u42 42) u106 106),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u127 Z3162 127),Z6436,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,Z4178,(R Z7261 u82 82),Z459⟩,⟨Z1482,Z5091,Z1482,Z1482⟩,⟨(R u49 Z2515 49),Z5950,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),Z6624,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z678,Z4538,(R (R Z7585 u30 30) u116 116),Z678⟩,⟨Z1799,(R Z5374 u86 86),Z1799,Z1799⟩,⟨(R u113 Z2743 113),Z6078,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3496,(R (R Z6763 u68 68) u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,Z6961,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4795 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5615,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R Z2991 u42 42),(R (R Z6250 u30 30) u83 83),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z300,(R Z3986 u86 86),(R Z7142 u116 116),Z300⟩,⟨Z1259,(R Z4969 u90 90),Z1259,Z1259⟩,⟨Z2338,(R (R Z5819 u42 42) u106 106),Z2338,Z2338⟩,⟨Z3212,(R Z6519 u30 30),Z3212,Z3212⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4294 u86 86),(R (R Z7321 u30 30) u83 83),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5151,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2536 113),(R Z5980 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,Z6695,Z3318,Z3318⟩⟩,⟨⟨Z709,Z4581,(R Z7631 u116 116),Z709⟩,⟨(R u44 Z1832 44),(R Z5404 u86 86),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2779 u38 38),(R Z6103 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3553,(R Z6810 u68 68),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3797,(R Z7013 u116 116),(R u65 Z127 65)⟩,⟨(R Z940 u20 20),Z4858,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2125,Z5709,Z2125,Z2125⟩,⟨(R u127 Z3045 127),(R Z6288 u83 83),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4052,(R (R Z7184 u82 82) u83 83),(R u79 Z346 79)⟩,⟨Z1341,Z5010,Z1341,Z1341⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z5842 u42 42) u106 106),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3229,Z6540,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4394 u42 42) u90 90) u106 106),(R (R Z7359 u83 83) u116 116),(R u79 Z556 79)⟩,⟨(R (R Z1629 u28 28) u30 30),Z5183,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u113 Z2573 113),(R (R Z6018 u68 68) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3372,(R Z6716 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4652 u42 42) u106 106),(R (R Z7730 u30 30) u116 116),(R u15 Z727 15)⟩,⟨(R u102 Z1906 102),Z5463,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2840 127),Z6138,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3613,(R Z6842 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3841,(R Z7051 u82 82),(R u1 Z201 1)⟩,⟨Z1082,(R (R Z4888 u42 42) u106 106),Z1082,Z1082⟩,⟨Z2231,(R (R Z5737 u42 42) u106 106),Z2231,Z2231⟩,⟨(R u92 Z3101 92),Z6342,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u1 Z414 1),Z4114,(R Z7225 u82 82),(R u1 Z414 1)⟩,⟨(R u92 Z1430 92),(R (R Z5039 u42 42) u106 106),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5862,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),Z6580,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4482,(R (R Z7441 u30 30) u116 116),(R u15 Z622 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5330 u86 86) u90 90),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2664,(R Z6040 u83 83),Z2664,Z2664⟩,⟨Z3434,(R Z6738 u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z748 79),Z4694,(R Z7794 u116 116),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5532 u90 90),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u88 Z2889 88),(R (R Z6172 u82 82) u83 83),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3645,(R Z6885 u83 83),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z6892,(R u1 Z5 1)⟩,⟨(R u79 Z753 79),Z4710,(R Z7816 u116 116),(R u79 Z753 79)⟩,⟨(R u102 Z1970 102),(R (R (R Z5544 u42 42) u90 90) u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2912,(R (R Z6190 u30 30) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z213 1),Z3849,(R Z7058 u83 83),(R u1 Z213 1)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4900,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R Z2240 u108 108),Z5750,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3126 63),(R Z6407 u30 30),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4134 u90 90),(R (R Z7242 u30 30) u82 82),(R u1 Z426 1)⟩,⟨(R u92 (R Z1443 u90 90) 92),Z5045,(R u92 (R Z1443 u90 90) 92),(R u92 (R Z1443 u90 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5869,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),Z6600,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4502,(R Z7450 u116 116),(R u79 Z645 79)⟩,⟨(R u102 Z1751 102),(R Z5342 u86 86),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2706 49),Z6052,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3460,(R Z6747 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R (R Z6921 u30 30) u83 83),(R u65 Z30 65)⟩,⟨(R u79 Z786 79),Z4747,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2029,(R Z5573 u90 90),Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R Z6226 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z261,Z3884,(R Z7118 u30 30),Z261⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z4945 u42 42) u86 86) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2300,Z5778,Z2300,Z2300⟩,⟨Z3175,Z6446,Z3175,Z3175⟩⟩,⟨⟨Z480,(R (R Z4259 u86 86) u90 90),(R Z7279 u82 82),Z480⟩,⟨Z1493,(R Z5107 u90 90),Z1493,Z1493⟩,⟨(R u49 Z2524 49),(R Z5959 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),Z6660,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4548,(R Z7594 u116 116),(R Z694 u30 30)⟩,⟨Z1813,(R Z5380 u86 86),Z1813,Z1813⟩,⟨Z2755,Z6088,Z2755,Z2755⟩,⟨Z3517,(R (R Z6778 u68 68) u83 83),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R Z6988 u30 30),(R u65 Z70 65)⟩,⟨Z881,(R (R (R Z4819 u42 42) u90 90) u106 106),Z881,Z881⟩,⟨Z2083,(R (R Z5656 u42 42) u106 106),Z2083,Z2083⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6258 u83 83),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z314 15),Z4008,(R Z7160 u116 116),(R u15 Z314 15)⟩,⟨(R Z1283 u90 90),(R Z4975 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2344,Z5824,Z2344,Z2344⟩,⟨Z3218,(R Z6525 u30 30),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z524 15),(R Z4310 u86 86),(R Z7330 u83 83),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5156,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),(R Z5991 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R Z6702 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z714,(R (R Z4624 u42 42) u106 106),(R (R Z7694 u30 30) u116 116),Z714⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z5413 u86 86),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R Z2801 u86 86),Z6110,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3574,(R Z6817 u68 68),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z152,Z3813,(R Z7034 u116 116),Z152⟩,⟨Z1037,Z4865,Z1037,Z1037⟩,⟨Z2135,Z5714,Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R Z6308 u30 30),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4078,(R (R Z7191 u30 30) u82 82),(R Z374 u24 24)⟩,⟨(R Z1364 u28 28),Z5018,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u102 Z2382 102),(R (R Z5847 u42 42) u106 106),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3237 63),Z6556,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u44 Z569 44),Z4422,(R (R Z7395 u83 83) u116 116),(R u44 Z569 44)⟩,⟨(R u92 (R u88 Z1650 88) 92),Z5190,(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u49 Z2597 49),(R Z6024 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3392,(R Z6723 u68 68),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4658 u42 42) u106 106),Z7740,(R u15 Z734 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5481 u42 42) u106 106),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2850 127),Z6155,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3618,(R (R Z6853 u68 68) u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R (R Z6901 u82 82) u83 83),(R u1 Z9 1)⟩,⟨Z758,Z4718,(R Z7850 u116 116),Z758⟩,⟨Z1990,(R Z5548 u90 90),Z1990,Z1990⟩,⟨(R u49 Z2926 49),(R Z6196 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R Z7064 u83 83),(R u65 Z227 65)⟩,⟨Z1142,Z4910,Z1142,Z1142⟩,⟨(R u44 Z2249 44),Z5763,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3137 63),Z6412,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4150,(R (R Z7247 u30 30) u82 82),(R u65 Z441 65)⟩,⟨(R Z1469 u30 30),Z5052,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2478 u40 40),Z5882,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3263 127),Z6615,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4516,Z7459,(R u79 Z656 79)⟩,⟨Z1782,(R Z5363 u86 86),Z1782,Z1782⟩,⟨(R u49 Z2719 49),Z6063,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3465,(R (R (R Z6753 u30 30) u68 68) u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R Z6931 u83 83),(R u1 Z36 1)⟩,⟨(R u79 Z790 79),(R (R Z4761 u42 42) u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5581 u90 90),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2965,(R Z6232 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R Z272 u38 38),Z3903,(R Z7126 u30 30),(R Z272 u38 38)⟩,⟨Z1236,(R Z4950 u86 86),Z1236,Z1236⟩,⟨Z2312,Z5783,Z2312,Z2312⟩,⟨Z3194,(R Z6496 u30 30),Z3194,Z3194⟩⟩,⟨⟨(R Z485 u42 42),(R Z4267 u86 86),(R Z7289 u82 82),(R Z485 u42 42)⟩,⟨Z1497,(R (R Z5120 u42 42) u106 106),Z1497,Z1497⟩,⟨(R u113 Z2528 113),(R (R Z5964 u68 68) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),Z6666,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z702,Z4560,Z7604,Z702⟩,⟨Z1818,(R Z5393 u86 86),Z1818,Z1818⟩,⟨Z2766,Z6094,Z2766,Z2766⟩,⟨Z3531,(R Z6787 u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3769,Z6992,(R u1 Z90 1)⟩,⟨(R Z887 u20 20),(R (R Z4831 u42 42) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2104 u42 42),Z5683,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3018,(R Z6270 u83 83),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4022 u42 42) u106 106),(R Z7171 u116 116),(R u15 Z320 15)⟩,⟨Z1296,(R (R Z4984 u42 42) u106 106),Z1296,Z1296⟩,⟨Z2351,Z5834,Z2351,Z2351⟩,⟨Z3222,(R Z6530 u30 30),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z539 79),Z4356,(R (R Z7349 u30 30) u83 83),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5173 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),(R Z5999 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,(R Z6707 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z718,Z4636,(R (R Z7709 u30 30) u116 116),Z718⟩,⟨(R Z1892 u38 38),(R (R (R Z5424 u42 42) u90 90) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2814 63),Z6120,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3579,(R (R Z6833 u30 30) u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z163,Z3823,(R Z7038 u82 82),Z163⟩,⟨Z1063,Z4879,Z1063,Z1063⟩,⟨(R u44 Z2193 44),Z5727,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3068,Z6318,Z3068,Z3068⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4090,(R Z7198 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨(R u92 Z1377 92),Z5030,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u102 Z2389 102),(R (R Z5851 u42 42) u106 106),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3247 63),Z6562,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z586 u28 28),Z4446,Z7413,(R Z586 u28 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5315 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6030,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,(R Z6729 u68 68),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4664 u42 42) u106 106),Z7757,(R u15 Z741 15)⟩,⟨(R u102 Z1958 102),(R (R Z5491 u42 42) u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2860,(R Z6160 u116 116),Z2860,Z2860⟩,⟨Z3633,(R Z6861 u68 68),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R Z6908 u82 82),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),Z4726,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2003,(R Z5562 u90 90),Z2003,Z2003⟩,⟨(R u49 Z2932 49),(R Z6210 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3873,(R Z7071 u30 30),(R u65 Z238 65)⟩,⟨(R u88 Z1158 88),Z4917,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2259 44),(R (R Z5769 u42 42) u106 106),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u127 Z3152 127),Z6428,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4164 u42 42) u106 106),(R (R Z7254 u82 82) u116 116),(R u65 Z450 65)⟩,⟨Z1479,(R (R (R Z5081 u42 42) u86 86) u106 106),Z1479,Z1479⟩,⟨(R u49 Z2511 49),Z5922,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R Z6620 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4530,Z7488,(R u79 Z660 79)⟩,⟨Z1788,(R Z5369 u86 86),Z1788,Z1788⟩,⟨(R u113 Z2733 113),Z6070,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3491,(R (R Z6760 u68 68) u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,(R Z6943 u116 116),(R u1 Z40 1)⟩,⟨Z810,(R Z4788 u86 86),Z810,Z810⟩,⟨(R u104 Z2066 104),(R (R Z5601 u42 42) u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2986 u42 42),(R Z6242 u83 83),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u102 Z288 102),Z3963,(R Z7134 u116 116),(R u102 Z288 102)⟩,⟨Z1242,Z4960,Z1242,Z1242⟩,⟨Z2326,Z5788,Z2326,Z2326⟩,⟨Z3208,(R Z6511 u30 30),Z3208,Z3208⟩⟩,⟨⟨(R Z507 u106 106),(R Z4276 u86 86),(R (R Z7296 u30 30) u83 83),(R Z507 u106 106)⟩,⟨Z1536,Z5144,Z1536,Z1536⟩,⟨(R u113 Z2533 113),(R Z5971 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3300 127),(R Z6690 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z706,Z4574,(R Z7627 u116 116),Z706⟩,⟨(R u44 Z1826 44),(R (R (R Z5400 u42 42) u86 86) u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2776 u38 38),Z6099,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3540,(R (R Z6807 u30 30) u68 68),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,Z7000,(R u1 Z102 1)⟩,⟨Z935,(R (R Z4852 u42 42) u106 106),Z935,Z935⟩,⟨Z2109,(R (R Z5691 u42 42) u106 106),Z2109,Z2109⟩,⟨(R u63 Z3030 63),(R (R Z6282 u83 83) u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4038,(R (R (R Z7177 u30 30) u82 82) u83 83),(R u79 Z341 79)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5005 u42 42) u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z5839 u42 42) u106 106),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3226,Z6536,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z550 79),(R Z4382 u90 90),(R Z7353 u83 83),(R u79 Z550 79)⟩,⟨Z1606,(R (R Z5177 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2550 49),(R Z6014 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3355,Z6712,Z3355,Z3355⟩⟩,⟨⟨Z722,Z4646,(R (R Z7727 u30 30) u116 116),Z722⟩,⟨Z1897,(R (R Z5457 u42 42) u106 106),Z1897,Z1897⟩,⟨(R u63 Z2826 63),Z6131,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3594,(R (R Z6838 u30 30) u68 68),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3830,(R Z7044 u82 82),(R Z167 u20 20)⟩,⟨(R Z1072 u86 86),(R (R Z4885 u42 42) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2204,(R (R Z5734 u42 42) u106 106),Z2204,Z2204⟩,⟨(R u44 Z3085 44),Z6336,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4108,(R Z7217 u82 82),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u92 Z1427 92),(R (R Z5036 u42 42) u106 106),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2401,Z5857,Z2401,Z2401⟩,⟨(R u127 Z3251 127),Z6567,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z618,Z4466,(R Z7435 u30 30),Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5320 u42 42) u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,(R Z6035 u82 82),Z2652,Z2652⟩,⟨Z3417,(R Z6733 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4670 u42 42) u106 106),(R Z7766 u116 116),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5509 u90 90),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6166,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3641,(R (R Z6882 u68 68) u116 116),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3704,(R Z6915 u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z766 15),(R Z4737 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2010 104),(R (R (R Z5568 u42 42) u90 90) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2946 113),(R Z6220 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z249,Z3878,Z7097,Z249⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z4938 u86 86) u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u44 (R Z2263 u42 42) 44),(R (R Z5773 u42 42) u106 106),(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R u127 Z3163 127),(R Z6438 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z462,Z4182,(R (R Z7262 u82 82) u116 116),Z462⟩,⟨Z1483,Z5092,Z1483,Z1483⟩,⟨(R u49 Z2516 49),(R Z5954 u68 68),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3271 63),Z6626,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z680,Z4540,(R Z7586 u30 30),Z680⟩,⟨Z1800,(R (R (R Z5375 u42 42) u86 86) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2744 113),Z6079,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3498,(R (R Z6766 u68 68) u83 83),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,Z6967,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4802,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5625 u42 42) u106 106),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2992,(R (R Z6252 u30 30) u83 83),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z302 15),(R Z3994 u90 90),Z7143,(R u15 Z302 15)⟩,⟨Z1260,(R Z4971 u90 90),Z1260,Z1260⟩,⟨Z2339,(R (R Z5820 u42 42) u106 106),Z2339,Z2339⟩,⟨Z3213,(R Z6520 u30 30),Z3213,Z3213⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4298 u86 86),(R Z7322 u83 83),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1549 u90 90),Z5152,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2537 113),(R (R Z5986 u30 30) u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,Z6696,Z3319,Z3319⟩⟩,⟨⟨Z710,Z4583,Z7632,Z710⟩,⟨(R u44 Z1833 44),(R Z5405 u86 86),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2781,(R Z6104 u82 82),Z2781,Z2781⟩,⟨Z3563,(R Z6812 u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,Z7023,(R u65 Z129 65)⟩,⟨(R Z941 u20 20),Z4860,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2130 u106 106),(R (R Z5710 u42 42) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),(R Z6290 u83 83),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z349,(R Z4058 u86 86),(R (R (R Z7185 u82 82) u83 83) u116 116),Z349⟩,⟨Z1355,Z5013,Z1355,Z1355⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z5843 u42 42) u106 106),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3232 63),Z6546,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4402 u90 90),(R Z7360 u83 83),(R u79 Z557 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5185,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2575 113),(R (R Z6019 u68 68) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3373,(R Z6718 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4653 u42 42) u106 106),(R (R Z7731 u30 30) u116 116),(R u15 Z728 15)⟩,⟨Z1911,Z5465,Z1911,Z1911⟩,⟨(R u127 Z2841 127),Z6139,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3614,(R Z6844 u68 68),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3842,(R Z7052 u82 82),(R u1 Z206 1)⟩,⟨Z1083,Z4890,Z1083,Z1083⟩,⟨Z2235,Z5739,Z2235,Z2235⟩,⟨(R u92 Z3110 92),Z6344,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u1 Z415 1),Z4116,(R Z7226 u82 82),(R u1 Z415 1)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5040 u42 42) u106 106),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5863,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),Z6587,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4486 u42 42) u106 106),(R Z7442 u30 30),(R u15 Z630 15)⟩,⟨(R Z1735 u38 38),(R (R Z5332 u86 86) u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2668,Z6042,Z2668,Z2668⟩,⟨Z3452,(R Z6739 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z749 79),Z4696,(R Z7795 u116 116),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R (R Z5535 u42 42) u90 90) u106 106),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6174 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3647,Z6886,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R Z6898 u116 116),(R u1 Z6 1)⟩,⟨(R u79 Z754 79),Z4712,Z7817,(R u79 Z754 79)⟩,⟨(R u102 Z1975 102),(R Z5545 u90 90),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2914 49),(R (R Z6192 u30 30) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R Z7059 u83 83),(R u65 Z221 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4901,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2241,Z5752,Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R Z6408 u30 30),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4142,(R (R Z7244 u30 30) u82 82),(R u65 Z434 65)⟩,⟨Z1447,Z5047,Z1447,Z1447⟩,⟨Z2454,Z5870,Z2454,Z2454⟩,⟨(R u127 Z3260 127),Z6607,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4506,Z7451,(R u79 Z646 79)⟩,⟨(R Z1762 u106 106),(R (R (R Z5345 u42 42) u86 86) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2707 49),(R Z6058 u30 30),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3462,(R (R (R Z6748 u68 68) u82 82) u83 83),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R Z6922 u83 83),(R u65 Z31 65)⟩,⟨(R u79 Z787 79),(R Z4754 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5574 u90 90),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u113 Z2956 113),(R Z6228 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z268,Z3885,(R Z7120 u30 30),Z268⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4946 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2302,Z5779,Z2302,Z2302⟩,⟨Z3177,Z6448,Z3177,Z3177⟩⟩,⟨⟨(R Z481 u42 42),(R Z4262 u86 86),(R (R Z7280 u82 82) u116 116),(R Z481 u42 42)⟩,⟨Z1494,(R (R (R Z5108 u42 42) u90 90) u106 106),Z1494,Z1494⟩,⟨(R u113 Z2525 113),(R Z5960 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R Z6662 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4550,Z7595,(R Z695 u30 30)⟩,⟨Z1814,(R Z5381 u86 86),Z1814,Z1814⟩,⟨Z2757,(R Z6090 u116 116),Z2757,Z2757⟩,⟨Z3524,(R (R Z6782 u30 30) u68 68),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3764,(R (R Z6989 u30 30) u116 116),(R (R Z87 u68 68) u82 82)⟩,⟨Z882,(R Z4820 u90 90),Z882,Z882⟩,⟨Z2096,(R (R Z5665 u42 42) u106 106),Z2096,Z2096⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6260 u83 83),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z315 15),Z4010,(R Z7167 u116 116),(R u15 Z315 15)⟩,⟨(R Z1285 u90 90),(R Z4976 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2345,Z5826,Z2345,Z2345⟩,⟨Z3219,(R Z6526 u30 30),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4341 u42 42) u106 106),(R Z7331 u83 83),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5165 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R Z5992 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,(R Z6703 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z715,Z4628,(R Z7695 u30 30),Z715⟩,⟨Z1871,(R Z5414 u86 86),Z1871,Z1871⟩,⟨Z2806,Z6112,Z2806,Z2806⟩,⟨Z3575,(R (R Z6829 u30 30) u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z154,Z3814,(R Z7035 u116 116),Z154⟩,⟨Z1038,Z4866,Z1038,Z1038⟩,⟨Z2189,Z5715,Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z6310,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4080,(R Z7192 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1366 u28 28),Z5019,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u102 Z2383 102),(R (R Z5848 u42 42) u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3238 63),(R Z6558 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u44 Z574 44),Z4426,(R (R Z7396 u83 83) u116 116),(R u44 Z574 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5192,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6026 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3393,(R Z6725 u68 68),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4659 u42 42) u106 106),(R Z7745 u116 116),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5488 u42 42) u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2852 127),Z6156,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3619,(R Z6854 u68 68),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3680,(R Z6904 u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),Z4720,(R Z7852 u116 116),(R u15 Z759 15)⟩,⟨(R Z1999 u40 40),(R Z5550 u90 90),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2927 49),(R Z6202 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3864,(R (R Z7065 u83 83) u116 116),(R u65 Z232 65)⟩,⟨(R Z1150 u24 24),Z4911,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u44 Z2250 44),Z5764,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u63 Z3139 63),Z6415,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4158,(R Z7248 u82 82),(R u65 Z446 65)⟩,⟨(R Z1470 u30 30),Z5053,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2503 u108 108),(R Z5890 u83 83),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3264,Z6616,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z657 79),Z4522,(R Z7465 u116 116),(R u79 Z657 79)⟩,⟨Z1783,(R Z5365 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2727 113),Z6064,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3467,(R (R Z6754 u68 68) u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,(R Z6935 u30 30),(R u1 Z37 1)⟩,⟨(R u79 Z791 79),Z4764,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2061 104),(R Z5583 u90 90),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2972,(R Z6234 u83 83),Z2972,Z2972⟩⟩,⟨⟨Z275,Z3935,(R Z7127 u30 30),Z275⟩,⟨Z1238,(R Z4951 u86 86),Z1238,Z1238⟩,⟨Z2313,Z5784,Z2313,Z2313⟩,⟨(R Z3199 u30 30),(R Z6499 u30 30),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z486,(R Z4270 u86 86),(R (R Z7290 u82 82) u116 116),Z486⟩,⟨Z1499,(R (R Z5131 u42 42) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2529 113),(R (R Z5966 u68 68) u83 83),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3296 127),Z6668,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z703,(R (R Z4561 u42 42) u106 106),(R Z7609 u116 116),Z703⟩,⟨(R u44 Z1820 44),(R (R (R Z5397 u42 42) u86 86) u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2768,Z6095,Z2768,Z2768⟩,⟨Z3536,(R (R Z6790 u68 68) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,Z6995,(R u1 Z91 1)⟩,⟨(R Z888 u20 20),Z4839,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2105 u42 42),(R (R Z5688 u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3019 63),(R Z6272 u83 83),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4024 u42 42) u106 106),Z7172,(R u79 Z328 79)⟩,⟨Z1297,(R (R Z4995 u42 42) u106 106),Z1297,Z1297⟩,⟨Z2352,Z5835,Z2352,Z2352⟩,⟨Z3223,(R Z6531 u30 30),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z543 79),Z4364,(R (R (R Z7350 u30 30) u83 83) u116 116),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5174 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6000 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R Z6708 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z719,Z4638,(R Z7710 u30 30),Z719⟩,⟨(R Z1893 u38 38),(R Z5427 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2815 63),(R Z6126 u30 30),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3589,(R (R Z6835 u30 30) u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3826,(R Z7040 u82 82),(R Z164 u20 20)⟩,⟨Z1064,Z4881,Z1064,Z1064⟩,⟨(R u44 Z2197 44),Z5728,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3071,Z6320,Z3071,Z3071⟩⟩,⟨⟨(R u88 Z382 88),Z4092,(R (R Z7199 u82 82) u116 116),(R u88 Z382 88)⟩,⟨(R Z1393 u83 83),Z5032,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2390,(R (R Z5852 u42 42) u106 106),Z2390,Z2390⟩,⟨(R u127 Z3248 127),Z6563,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u92 Z594 92),Z4450,Z7419,(R u92 Z594 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5316 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z6031,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,(R Z6730 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4665 u42 42) u106 106),(R Z7763 u116 116),(R u79 Z742 79)⟩,⟨(R u102 Z1959 102),(R (R Z5492 u42 42) u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2870,Z6162,Z2870,Z2870⟩,⟨Z3635,(R Z6879 u68 68),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R Z6909 u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),Z4730,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2004 104),(R Z5565 u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2935,(R Z6212 u82 82),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R Z7079 u116 116),(R u65 Z239 65)⟩,⟨(R u88 Z1159 88),Z4919,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2260 44),(R (R Z5770 u42 42) u106 106),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u127 Z3153 127),Z6434,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4170,(R Z7255 u82 82),(R u65 Z452 65)⟩,⟨Z1480,(R Z5083 u86 86),Z1480,Z1480⟩,⟨(R u49 Z2512 49),Z5938,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3268 63),Z6622,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z669,Z4532,(R Z7578 u30 30),Z669⟩,⟨Z1789,(R Z5370 u86 86),Z1789,Z1789⟩,⟨(R u113 Z2738 113),Z6071,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3493,(R (R (R Z6761 u68 68) u82 82) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3747,Z6945,(R u1 Z41 1)⟩,⟨Z811,(R Z4789 u86 86),Z811,Z811⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R Z5610 u42 42) u106 106),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R Z2989 u42 42),(R Z6244 u83 83),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u102 Z291 102),Z3974,Z7135,(R u102 Z291 102)⟩,⟨Z1247,(R Z4967 u90 90),Z1247,Z1247⟩,⟨Z2327,(R (R Z5817 u42 42) u106 106),Z2327,Z2327⟩,⟨Z3209,(R Z6512 u30 30),Z3209,Z3209⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4282 u86 86),(R Z7297 u83 83),(R (R Z508 u90 90) u106 106)⟩,⟨Z1542,Z5149,Z1542,Z1542⟩,⟨(R u113 Z2534 113),(R Z5978 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3316,(R Z6691 u116 116),Z3316,Z3316⟩⟩,⟨⟨Z707,Z4576,Z7629,Z707⟩,⟨(R u44 Z1827 44),(R (R (R Z5401 u42 42) u86 86) u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2777 u38 38),Z6100,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3542,(R Z6808 u68 68),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R Z7006 u116 116),(R u1 Z103 1)⟩,⟨(R Z938 u20 20),Z4855,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2121,(R (R Z5692 u42 42) u106 106),Z2121,Z2121⟩,⟨(R u63 Z3031 63),(R (R Z6284 u83 83) u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4042,(R (R Z7178 u82 82) u83 83),(R u79 Z343 79)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5006,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z5840 u42 42) u106 106),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3227,Z6538,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z551 79),(R Z4383 u90 90),(R Z7354 u83 83),(R u79 Z551 79)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z5179,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2551 49),(R Z6015 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,(R Z6713 u68 68),Z3357,Z3357⟩⟩,⟨⟨Z723,(R (R Z4649 u42 42) u106 106),(R Z7728 u30 30),Z723⟩,⟨(R u102 Z1899 102),Z5460,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2834 127),Z6132,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3595,(R Z6839 u68 68),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z194,Z3831,(R Z7049 u82 82),Z194⟩,⟨(R Z1074 u86 86),(R (R Z4886 u42 42) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2229,(R (R Z5735 u42 42) u106 106),Z2229,Z2229⟩,⟨(R u44 Z3088 44),(R Z6338 u116 116),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4110,(R Z7218 u82 82),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5037 u42 42) u106 106),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5858,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),Z6568,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4470,(R Z7436 u30 30),(R u15 Z619 15)⟩,⟨Z1712,(R (R Z5327 u86 86) u90 90),Z1712,Z1712⟩,⟨Z2653,(R Z6036 u82 82),Z2653,Z2653⟩,⟨Z3418,(R Z6735 u68 68),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4672 u42 42) u106 106),(R Z7767 u116 116),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R (R Z5514 u42 42) u90 90) u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6168,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3642,(R Z6883 u68 68),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3706,(R Z6916 u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z767 15),Z4740,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2013 104),(R (R (R Z5569 u42 42) u90 90) u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2947 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z250,Z3879,Z7098,Z250⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4941 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 (R Z2264 u42 42) 44),Z5774,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨(R u127 Z3164 127),(R Z6440 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z465,Z4184,(R Z7263 u82 82),Z465⟩,⟨Z1490,(R (R Z5095 u42 42) u106 106),Z1490,Z1490⟩,⟨(R u49 Z2517 49),(R Z5955 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3272 63),Z6627,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z684,Z4542,(R Z7587 u30 30),Z684⟩,⟨Z1801,(R Z5376 u86 86),Z1801,Z1801⟩,⟨(R u113 Z2745 113),Z6080,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3500,(R (R (R Z6768 u30 30) u68 68) u83 83),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R Z6968 u116 116),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4803,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5628,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z3002,(R Z6254 u83 83),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z305 15),Z3998,Z7144,(R u15 Z305 15)⟩,⟨Z1273,(R (R (R Z4972 u42 42) u90 90) u106 106),Z1273,Z1273⟩,⟨Z2340,(R (R Z5821 u42 42) u106 106),Z2340,Z2340⟩,⟨Z3214,(R (R Z6521 u30 30) u116 116),Z3214,Z3214⟩⟩,⟨⟨Z512,(R Z4302 u86 86),(R Z7323 u83 83),Z512⟩,⟨(R Z1550 u86 86),Z5153,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2538 113),(R (R Z5987 u30 30) u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,Z6698,Z3320,Z3320⟩⟩,⟨⟨Z711,Z4584,(R Z7688 u30 30),Z711⟩,⟨Z1834,(R Z5406 u86 86),Z1834,Z1834⟩,⟨(R u102 Z2787 102),(R Z6106 u83 83),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3566,(R Z6814 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3800,(R Z7024 u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨Z1023,(R (R Z4861 u42 42) u106 106),Z1023,Z1023⟩,⟨(R Z2131 u106 106),Z5711,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3050 127),(R Z6292 u83 83),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z353,(R Z4060 u86 86),(R (R Z7186 u82 82) u83 83),Z353⟩,⟨Z1356,(R (R Z5014 u42 42) u106 106),Z1356,Z1356⟩,⟨(R u102 Z2376 102),(R (R Z5844 u42 42) u106 106),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3233 63),Z6547,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z562,(R Z4406 u90 90),(R Z7361 u83 83),Z562⟩,⟨(R (R Z1631 u24 24) u28 28),Z5187,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6020 u68 68) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3375,(R (R Z6720 u30 30) u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4654 u42 42) u106 106),(R Z7732 u30 30),(R u15 Z730 15)⟩,⟨Z1923,(R (R Z5466 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6140,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3615,(R (R Z6845 u68 68) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3843,(R Z7053 u83 83),(R u1 Z207 1)⟩,⟨Z1086,Z4894,Z1086,Z1086⟩,⟨(R Z2236 u108 108),Z5743,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6346,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z421 1),Z4118,(R (R Z7238 u30 30) u82 82),(R u1 Z421 1)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5041 u42 42) u106 106),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5864,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),Z6588,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4490,(R Z7443 u30 30),(R u15 Z631 15)⟩,⟨(R Z1736 u42 42),(R (R (R (R Z5333 u42 42) u86 86) u90 90) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2670 u20 20),Z6044,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3455,(R Z6742 u68 68),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z750 79),Z4698,(R Z7812 u116 116),(R u79 Z750 79)⟩,⟨(R u102 Z1967 102),(R Z5538 u90 90),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u88 Z2900 88),(R Z6176 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3649,Z6888,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35051 ok35051)
