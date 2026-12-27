import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s34692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023663) (lf 57349) (lf 57349)) (node (lf 4362346525) (lf 138551552344116) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231119008) (lf 8043645202929371578414) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257863) (lf 114358605185036) (lf 15638257863) (lf 15638257863))) (node (node (lf 11342520453) (lf 3506473) (lf 11342520453) (lf 11342520453)) (node (lf 90068884532266470469812234) (lf 7084333429808762830864) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058124478159274122) (lf 8043708263219759530048) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726061) (lf 115460130095146) (lf 15906726061) (lf 15906726061))) (node (node (lf 88520417976457) (lf 3473751) (lf 88520417976457) (lf 88520417976457)) (node (lf 33538930286613) (lf 1080949679992504348) (lf 33538930286613) (lf 33538930286613)) (node (lf 12470512453668972421186) (lf 1004413778987139114) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16309182643) (lf 129755928952906) (lf 16309182643) (lf 16309182643))) (node (node (lf 3959660571) (lf 878304191582781456) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 8855301938875533361192) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 1004423676470984774) (lf 1810525) (lf 1810525)) (node (lf 8389615731) (lf 8117504244514963456060) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1597579) (lf 1056833) (lf 1597579) (lf 1597579)) (node (lf 15369314437) (lf 1135014320964337722) (lf 15369314437) (lf 15369314437)) (node (lf 98531217821735768159698950) (lf 927841584031383604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121098345) (lf 8117504218126684389388) (lf 8121098345) (lf 8121098345))) (node (node (lf 1155085) (lf 3424567) (lf 1155085) (lf 1155085)) (node (lf 59927477723179) (lf 7600923328666862616592) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906513037) (lf 9150566962934502342742) (lf 15906513037) (lf 15906513037)) (node (lf 7584210991) (lf 115460666966066) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 3309923) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 8855301932278463594524) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443400389) (lf 14966882372) (lf 16443400389) (lf 16443400389)) (node (lf 16980582645) (lf 16375513176) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129505521685) (lf 864776894657355804) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570860061) (lf 9150368781461153497132) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 134155384815704) (lf 1827023) (lf 1827023)) (node (lf 68727732084829) (lf 8560226106682844512324) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 1135020368882270286) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436399625) (lf 1135012667535654964) (lf 5436399625) (lf 5436399625)) (node (lf 1117024664621465768) (lf 6936777493816350752788) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 11611021453) (lf 3506497) (lf 11611021453) (lf 11611021453)) (node (lf 11142328850567594852366) (lf 6715371533333206204444) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920481182758551566) (lf 122604674023432) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 111225898279995991999184976) (lf 134152767569976) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1286293) (lf 3539313) (lf 1286293) (lf 1286293)) (node (lf 66524816023605) (lf 7084324435803647606824) (lf 66524816023605) (lf 66524816023605)) (node (lf 48934106488855) (lf 15839256684) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 9002947954557074407474) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572181645) (lf 1116985074618228776) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100906021037) (lf 8855274919476792344620) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990887) (lf 120955406614536) (lf 1990887) (lf 1990887)) (node (lf 139105067049149) (lf 9003074085033454960744) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13355901063) (lf 3293461) (lf 13355901063) (lf 13355901063)) (node (lf 1333122668064743432) (lf 8043483056850111528976) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 12101532530699875680264) (lf 9298023804341949300790) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 15772246187) (lf 108862791794726) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 3260747) (lf 11745222795) (lf 11745222795)) (node (lf 92487031319405306755432466) (lf 9297933718055750565916) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436465169) (lf 1004411578487455764) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011597586640) (lf 120959433146436) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10134659209) (lf 3416479) (lf 10134659209) (lf 10134659209)) (node (lf 1531963) (lf 864783491727261736) (lf 1531963) (lf 1531963)) (node (lf 991321) (lf 1044940129527726140) (lf 991321) (lf 991321)) (node (lf 113643749955258445950812216) (lf 9003002001051137835064) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319063) (lf 107214597963828) (lf 1319063) (lf 1319063)) (node (lf 516143) (lf 981880382318608430) (lf 516143) (lf 516143)) (node (lf 1908965) (lf 8560172030501967134728) (lf 1908965) (lf 1908965)) (lf 1056891)))) (node (node (node (node (lf 155655) (lf 1958079) (lf 155655) (lf 155655)) (node (lf 532513) (lf 927848737836482614) (lf 532513) (lf 532513)) (node (lf 614467) (lf 9150512897748741242926) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 129751768203276) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 3309867) (lf 5033271307) (lf 5033271307)) (node (lf 102815948431499) (lf 9297942718657935556624) (lf 102815948431499) (lf 102815948431499)) (node (lf 14027415693) (lf 8855401031261475225664) (lf 14027415693) (lf 14027415693)) (node (lf 16980517101) (lf 129753781469226) (lf 16980517101) (lf 16980517101))) (node (node (lf 936836693155233932) (lf 3490139) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11363716799950966136882) (lf 7896026204447548293148) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698602707) (lf 122606955724842) (lf 14698602707) (lf 14698602707)) (node (lf 66528306159669) (lf 120960238452816) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10537361547) (lf 927848735286345744) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 9150512894450206359592) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369885) (lf 122609103208522) (lf 8389369885) (lf 8389369885)) (node (lf 8255135803) (lf 1062952873400926268) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1409359877) (lf 17249018097) (lf 1409359877) (lf 1409359877)) (node (lf 15302197380) (lf 981890277923381312) (lf 15302197380) (lf 15302197380)) (node (lf 127008023044231) (lf 1135007169977434164) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807751488355205487820840) (lf 97866467393556) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9887652990688889487364) (lf 3326265) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12684992683) (lf 9150449830861283524624) (lf 12684992683) (lf 12684992683)) (node (lf 15906611341) (lf 9298276025712291807322) (lf 15906611341) (lf 15906611341)) (node (lf 16175194347) (lf 129754318340146) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 3195245) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 8855401011470265925660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832672917) (lf 14966931530) (lf 14832672917) (lf 14832672917)) (node (lf 2023543) (lf 129757942218856) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569869) (lf 963877533110681628) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 864785690750517292) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585337443753328672) (lf 6936642379230459625480) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 68727329366077) (lf 9003056050843736145988) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1006706695) (lf 3195149) (lf 1006706695) (lf 1006706695)) (node (lf 819750800968704134) (lf 1135024766928781398) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5973352517) (lf 1117010363385823284) (lf 5973352517) (lf 5973352517)) (node (lf 8255283307) (lf 9002839851673342902292) (lf 8255283307) (lf 8255283307))) (node (node (lf 11611119757) (lf 3195205) (lf 11611119757) (lf 11611119757)) (node (lf 131403384938639) (lf 9150341751067296202780) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858300559) (lf 14966423564) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132188991568) (lf 114361826410556) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3691175955) (lf 3277173) (lf 3691175955) (lf 3691175955)) (node (lf 11511308769138242388008) (lf 9150359772062875484200) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 12618104419557713690646) (lf 882810542271004722) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16577781943) (lf 8560136028093227171896) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117414157133615939732) (lf 878304193461829676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472861) (lf 9150449846254446313516) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990851) (lf 6936804508817045258248) (lf 1990851) (lf 1990851)) (lf 141304224653501))) (node (node (node (lf 22541129293831) (lf 3473693) (lf 22541129293831) (lf 22541129293831)) (node (lf 101716168335497) (lf 756683905725431824) (lf 101716168335497) (lf 101716168335497)) (node (lf 58829979639883) (lf 9298122883533751631926) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930661) (lf 127554489745446) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13892968591) (lf 3408207) (lf 13892968591) (lf 13892968591)) (node (lf 133603213598867) (lf 7600842270470639566876) (lf 133603213598867) (lf 133603213598867)) (node (lf 925777) (lf 12819152934) (lf 925777) (lf 925777)) (node (lf 7986896979) (lf 111063962566726) (lf 7986896979) (lf 7986896979))) (node (node (lf 12416458901) (lf 3359103) (lf 12416458901) (lf 12416458901)) (node (lf 67623924949035) (lf 1116985074618105896) (lf 67623924949035) (lf 67623924949035)) (node (lf 12765561280206010400794) (lf 1004418178778546244) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 136905775554793) (lf 882808886963765308) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269911) (lf 107215269134388) (lf 1269911) (lf 1269911)) (node (lf 1564847) (lf 7084369475098456277038) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 8560181037701221892104) (lf 16443547845) (lf 16443547845)) (lf 1007727)))) (node (node (node (node (lf 1106053) (lf 8658067569) (lf 1106053) (lf 1106053)) (node (lf 1319057) (lf 1116999922186387510) (lf 1319057) (lf 1319057)) (node (lf 1663171) (lf 8855419035764380090414) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 7748461250260765179916) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3506479) (lf 11476770955) (lf 11476770955)) (node (lf 129205167055019) (lf 981863889644191760) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906611403) (lf 9150566950839874437184) (lf 15906611403) (lf 15906611403)) (node (lf 139104127590573) (lf 7453331375972059414570) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3422724115) (lf 3440993) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508519) (lf 7600896313666168111132) (lf 65424767508519) (lf 65424767508519)) (node (lf 14698569875) (lf 12819251250) (lf 14698569875) (lf 14698569875)) (node (lf 13724936103172250681444) (lf 14093582418) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14698111123) (lf 1116999919636250640) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026797) (lf 9150566937645734903848) (lf 35738222026797) (lf 35738222026797)) (node (lf 16980353243) (lf 1062972121565462608) (lf 16980353243) (lf 16980353243)) (node (lf 16980598971) (lf 8707908141265799938108) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630683653) (lf 3162371) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 1080971125838446656) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 1080966172666970164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803301) (lf 111060607123476) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 86321394720907) (lf 3506491) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812884139) (lf 9298086833846011674640) (lf 130304812884139) (lf 130304812884139)) (node (lf 1062970472298791052) (lf 9127321608) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16040943823) (lf 108863999754296) (lf 16040943823) (lf 16040943823))) (node (node (lf 1243022086335799314) (lf 3342701) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1515577) (lf 9150566931048665137180) (lf 1515577) (lf 1515577)) (node (lf 120960373522580) (lf 14094426194) (lf 120960373522580) (lf 120960373522580)) (node (lf 8121147447) (lf 8560118010396182773810) (lf 8121147447) (lf 8121147447))) (node (node (lf 86322065875085) (lf 1135014318951071772) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570810925) (lf 1080958476085526572) (lf 68723570810925) (lf 68723570810925)) (node (lf 876647) (lf 101164197019656) (lf 876647) (lf 876647)) (node (lf 114852675792889672658419772) (lf 7748569368537659473990) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4765048839) (lf 3326221) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652230) (lf 1135026965952036954) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5973254153) (lf 1135026961187029044) (lf 5973254153) (lf 5973254153)) (node (lf 16040960235) (lf 8560199058696801173524) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973575) (lf 3342661) (lf 1140973575) (lf 1140973575)) (node (lf 1071961176664227982) (lf 6715389547731715719196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092566125297862) (lf 1004417075508805644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057856721) (lf 127555966140476) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 12416639145) (lf 7084333443002902364200) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553951430) (lf 1004423675128807474) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440295481) (lf 8560172056890246201400) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 270363) (lf 981891932693938220) (lf 270363) (lf 270363)) (node (lf 1135012671898730652) (lf 8855419034664868462636) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852597349) (lf 7231970428395444469768) (lf 7852597349) (lf 7852597349)) (lf 139104664395965))) (node (node (node (lf 2751537157) (lf 3473695) (lf 2751537157) (lf 2751537157)) (node (lf 15637881001) (lf 9150341744470226436112) (lf 15637881001) (lf 15637881001)) (node (lf 12175328519691862294538) (lf 7896071256936496496698) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314407980) (lf 8117414160427787976742) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 18143082815497) (lf 3539279) (lf 18143082815497) (lf 18143082815497)) (node (lf 133053390676114) (lf 9150368772665060474908) (lf 133053390676114) (lf 133053390676114)) (node (lf 16174948559) (lf 1004423674323501094) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 120959567364166) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970997764232) (lf 3506559) (lf 87970997764232) (lf 87970997764232)) (node (lf 94905178124557991190806554) (lf 9150404808059149271080) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 138003542139083) (lf 1062957277017636932) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956185273) (lf 8117459208518689669180) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237135) (lf 131948911951907) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705601568) (lf 9297978763947629002798) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449944167) (lf 1044909887320686600) (lf 7449944167) (lf 7449944167)) (lf 2105591)))) (node (node (node (node (lf 1138823) (lf 1056889) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 963877535123947578) (lf 352291) (lf 352291)) (node (lf 1876165) (lf 9298239972726016966702) (lf 1876165) (lf 1876165)) (node (lf 7047274537) (lf 846753701665669132) (lf 7047274537) (lf 7047274537))) (node (node (lf 11476885643) (lf 3227955) (lf 11476885643) (lf 11476885643)) (node (lf 1053944578930204810) (lf 7084369458605781860368) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 15906513093) (lf 9298276011418640646208) (lf 15906513093) (lf 15906513093)) (node (lf 1957999) (lf 103366038880306) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 3539297) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 9297996768450533867548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929206034056095482002) (lf 12819333180) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 134154512400466) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8043618171440365453450) (lf 774704902311346204) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 783720896652492844) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353181) (lf 1099000918718709842) (lf 16980353181) (lf 16980353181)) (node (lf 16846250171) (lf 8117459212916736180292) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 100617059377319) (lf 1135014321366990912) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047012421) (lf 963875879145439284) (lf 7047012421) (lf 7047012421)) (node (lf 1117024664621465828) (lf 127553281785876) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11610988683) (lf 3375425) (lf 11610988683) (lf 11610988683)) (node (lf 15906218125) (lf 9298239956233342550032) (lf 15906218125) (lf 15906218125)) (node (lf 44535523139655) (lf 1004410478170505224) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 12348751928) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537312403) (lf 3441009) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558569) (lf 6420241649148895789096) (lf 35737953558569) (lf 35737953558569)) (node (lf 134155184144532) (lf 14765514844) (lf 134155184144532) (lf 134155184144532)) (node (lf 7986667575) (lf 8560136024794692288562) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914654638229) (lf 864783491727163427) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557187757) (lf 7084369473998944649260) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925349) (lf 111059801817096) (lf 1925349) (lf 1925349)) (node (lf 139105067245805) (lf 8117504252211544850506) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13355786375) (lf 3490065) (lf 13355786375) (lf 13355786375)) (node (lf 1333096278779019272) (lf 6420169578360718196752) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 7047094281) (lf 7084387493895012302902) (lf 7047094281) (lf 7047094281)) (node (lf 16040943819) (lf 93469628776486) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 3539273) (lf 9731956875) (lf 9731956875)) (node (lf 30240126951443) (lf 7895981168451274506268) (lf 30240126951443) (lf 30240126951443)) (node (lf 8781650092016033906830) (lf 1099000914021089292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731837160) (lf 111063828348996) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429642899) (lf 3187075) (lf 14429642899) (lf 14429642899)) (node (lf 136902151184553) (lf 9150368779262130241576) (lf 136902151184553) (lf 136902151184553)) (node (lf 9076798001593970114710) (lf 122607895248952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305946681) (lf 8707773031077955321912) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 221199) (lf 878307492130979886) (lf 221199) (lf 221199)) (node (lf 1564735) (lf 9298276000423524368428) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 8560136001704948105224) (lf 7852564549) (lf 7852564549)) (lf 9445872513900345000124))) (node (node (node (lf 92918464454791) (lf 3211559) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 7600833256674315042832) (lf 1400875) (lf 1400875)) (node (lf 15772377291) (lf 9298023806540972556346) (lf 15772377291) (lf 15772377291)) (node (lf 16175177963) (lf 103365502009386) (lf 16175177963) (lf 16175177963))) (node (node (lf 10035389081661512728588) (lf 3293523) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325255864371) (lf 864776894657495068) (lf 64325255864371) (lf 64325255864371)) (node (lf 131955422773392) (lf 860290894329774122) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880275) (lf 114362765934666) (lf 16577880275) (lf 16577880275))) (node (node (lf 101165808386184) (lf 878294295977984016) (lf 101165808386184) (lf 101165808386184)) (node (lf 103916399583387) (lf 9150422822457658785832) (lf 103916399583387) (lf 103916399583387)) (node (lf 8191345281055680184474) (lf 1004413780866187334) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1121531563521933496) (lf 8117477222917199183932) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1826959) (lf 136347495456820) (lf 1826959) (lf 1826959)) (node (lf 869299194305118368) (lf 8855274920576303972398) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986798631) (lf 101164465455116) (lf 7986798631) (lf 7986798631)) (lf 2056439))))) (node (node (node (node (node (lf 90117) (lf 2023647) (lf 90117) (lf 90117)) (node (lf 270365) (lf 878304194132918326) (lf 270365) (lf 270365)) (node (lf 1597507) (lf 8855301942174068244526) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 9395961868) (lf 15638257831) (lf 15638257831))) (node (node (lf 11342585993) (lf 3162411) (lf 11342585993) (lf 11342585993)) (node (lf 102816082665643) (lf 8043564121643404345360) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027415749) (lf 8855365002464456196160) (lf 14027415749) (lf 14027415749)) (node (lf 139104396091621) (lf 11409227818) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 114909770817673) (lf 3539287) (lf 114909770817673) (lf 114909770817673)) (node (lf 64325524332597) (lf 1116978477548339228) (lf 64325524332597) (lf 64325524332597)) (node (lf 12470404365078690807826) (lf 1004417077522071594) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9224480056519836713138) (lf 134153975529546) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6107144219) (lf 864770297587589136) (lf 6107144219) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 9150449844055423057960) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369947) (lf 1062972120894373958) (lf 8389369947) (lf 8389369947)) (node (lf 8389615707) (lf 8707800054874742849596) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1597587) (lf 17249050873) (lf 1597587) (lf 1597587)) (node (lf 11544100996) (lf 927848738507571264) (lf 11544100996) (lf 11544100996)) (node (lf 127008023109831) (lf 981884780365135924) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 9002956940865608237068) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 15944059559947) (lf 3506487) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403964941) (lf 7896071233846752313360) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906611397) (lf 9298140915524447191126) (lf 15906611397) (lf 15906611397)) (node (lf 7449927759) (lf 11946098738) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013756563) (lf 3342691) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 9150449837458353291292) (lf 101717107859607) (lf 101717107859607)) (node (lf 14161584277) (lf 13289119814) (lf 14161584277) (lf 14161584277)) (node (lf 16712114405) (lf 127558113624156) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537050976269) (lf 864776894858919964) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977645) (lf 9297942734051098345516) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241853521) (lf 1099008064269221996) (lf 6241853521) (lf 6241853521)) (node (lf 70926889558109) (lf 8117513256112264724548) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 13221666949) (lf 3211529) (lf 13221666949) (lf 13221666949)) (node (lf 127004935774343) (lf 981902379597906006) (lf 127004935774343) (lf 127004935774343)) (node (lf 7047159879) (lf 981897974504865844) (lf 7047159879) (lf 7047159879)) (node (lf 1117024664621449384) (lf 7674647256766074994708) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 95118293049477) (lf 3522881) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142328850567594819598) (lf 6862945485923151052828) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920481182758518798) (lf 1099000913752653832) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13577312605488510992464) (lf 107764756545596) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220741) (lf 3178869) (lf 1220741) (lf 1220741)) (node (lf 66524279119913) (lf 7600833269868454576168) (lf 66524279119913) (lf 66524279119913)) (node (lf 65426781003799) (lf 15839518828) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880279) (lf 7231970454783723536440) (lf 16577880279) (lf 16577880279))) (node (node (lf 121508719730829) (lf 94561490010147) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021021) (lf 9297996777246626889772) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 127552476479496) (lf 1892547) (lf 1892547)) (lf 141304224719085))) (node (node (node (lf 13356032135) (lf 3326229) (lf 13356032135) (lf 13356032135)) (node (lf 12416524455) (lf 9150287701274697891856) (lf 12416524455) (lf 12416524455)) (node (lf 12101532535098593296392) (lf 8043708257722201391158) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 9224444023324234301610) (lf 114360350015526) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 3293515) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 783712100559470620) (lf 102816619585683) (lf 102816619585683)) (node (lf 7583965263) (lf 1004417076045676564) (lf 7583965263) (lf 7583965263)) (node (lf 1990771) (lf 127556503011396) (lf 1990771) (lf 1990771))) (node (node (lf 12416376981) (lf 3441021) (lf 12416376981) (lf 12416376981)) (node (lf 33539064487979) (lf 963862685005807656) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278219) (lf 1004411581708681284) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643491687329514818043960) (lf 8707908139066776682552) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1319055) (lf 107214866432052) (lf 1319055) (lf 1319055)) (node (lf 1581247) (lf 1080959575597154350) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 7674737322161552801800) (lf 16443613413) (lf 16443613413)) (lf 1056887)))) (node (node (node (node (lf 155659) (lf 9445859000902036996286) (lf 155659) (lf 155659)) (node (lf 1319069) (lf 963877534855512118) (lf 1319069) (lf 1319069)) (node (lf 680003) (lf 9298086850338686091310) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 134149814779916) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 3326251) (lf 5033517067) (lf 5033517067)) (node (lf 129205167038635) (lf 819734300642934800) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832722117) (lf 9150548936441364922432) (lf 14832722117) (lf 14832722117)) (node (lf 139104396091565) (lf 134151828045866) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 936836693155233928) (lf 3318163) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1499191) (lf 9150404801462079504412) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 1004423674591936554) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867109) (lf 127557308317776) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12550643867) (lf 963877532305375248) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 8855401018067335692328) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810651) (lf 1004423676739420234) (lf 1810651) (lf 1810651)) (node (lf 16980599027) (lf 1098981670956761148) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630585349) (lf 17249018049) (lf 4630585349) (lf 4630585349)) (node (lf 15302230148) (lf 981891934036115520) (lf 15302230148) (lf 15302230148)) (node (lf 1035945575865442498) (lf 864793387331960884) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905372803303) (lf 101165002326036) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887652997286160605194) (lf 3359035) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11611234445) (lf 9298023783451228373008) (lf 11611234445) (lf 11611234445)) (node (lf 1062970472298791108) (lf 14965997631) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16175194343) (lf 134152364916786) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 3244397) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 9150548916650155622428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443482261) (lf 13959299135) (lf 16443482261) (lf 16443482261)) (node (lf 8121147507) (lf 134155988795496) (lf 8121147507) (lf 8121147507))) (node (node (lf 85837127663781805736280084) (lf 981891931620196380) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311917) (lf 927836086473228332) (lf 68723839311917) (lf 68723839311917)) (node (lf 1585337443753263136) (lf 91268592222216) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 68727329235005) (lf 9003074065242245660740) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1543577607) (lf 3244301) (lf 1543577607) (lf 1543577607)) (node (lf 1035927981531660455) (lf 1080983770423492698) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7047094341) (lf 1135024762163740724) (lf 7047094341) (lf 7047094341)) (node (lf 7315742795) (lf 7674692292762348781588) (lf 7315742795) (lf 7315742795))) (node (node (lf 6346382602072256233604) (lf 3227973) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 855780147877691534) (lf 9297915703657241051164) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131405666967751) (lf 860288693293219852) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192107241) (lf 115461338054716) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838659603) (lf 3309941) (lf 5838659603) (lf 5838659603)) (node (lf 106115288719529) (lf 9297933724652820332584) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116164807) (lf 1004410480989077554) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 8707709980683172020280) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414157133615939724) (lf 878307491996762156) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100905906333) (lf 9298023798844391161900) (lf 139100905906333) (lf 139100905906333)) (node (lf 1089999768121016514) (lf 7231952413996934955016) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 141304224522429))) (node (node (node (lf 1140924423) (lf 3490077) (lf 1140924423) (lf 1140924423)) (node (lf 128105521160359) (lf 7084306408210998558736) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033081278475) (lf 9150566945342316298294) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930605) (lf 129753513033766) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7600842263877932630150) (lf 3440975) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102266796662930) (lf 7895990175650529263644) (lf 102266796662930) (lf 102266796662930)) (node (lf 663569) (lf 14966636582) (lf 663569) (lf 663569)) (node (lf 7986896947) (lf 114362497499206) (lf 7986896947) (lf 7986896947))) (node (node (lf 12416360585) (lf 3383707) (lf 12416360585) (lf 12416360585)) (node (lf 94902964506261946789871642) (lf 1134999473396023336) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12765696388745191374874) (lf 122608700555332) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136905775456441) (lf 8560172059089269456956) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269903) (lf 113262784528436) (lf 1269903) (lf 1269903)) (node (lf 1581121) (lf 7896026214343152943150) (lf 1581121) (lf 1581121)) (node (lf 2007269) (lf 7748569334452799012872) (lf 2007269) (lf 2007269)) (lf 974959)))) (node (node (node (node (lf 1138821) (lf 1056893) (lf 1138821) (lf 1138821)) (node (lf 1581217) (lf 1135014320695902262) (lf 1581217) (lf 1581217)) (node (lf 1728707) (lf 9150566940944269787182) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 8707691942095406694412) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 3522863) (lf 13624254603) (lf 13624254603)) (node (lf 837765199746654346) (lf 1080943082922737680) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14832722061) (lf 9298140903429819285568) (lf 14832722061) (lf 14832722061)) (node (lf 15906676909) (lf 882798991359115306) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570207763) (lf 3473761) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508503) (lf 7896044218846057807900) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309182611) (lf 14966734898) (lf 16309182611) (lf 16309182611)) (node (lf 112434676557187077582389300) (lf 120960372670546) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12550627467) (lf 1135014318145765392) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026781) (lf 9150666016837537234984) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832853149) (lf 1099000918584492112) (lf 14832853149) (lf 14832853149)) (node (lf 16846315739) (lf 9003056046445689634876) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 9463472261) (lf 3195139) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 1116999922857476160) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489704943750) (lf 1116994970222805044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388457) (lf 114359142055956) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731940491) (lf 3522875) (lf 9731940491) (lf 9731940491)) (node (lf 130303739125901) (lf 8043744265628499492880) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970471896088716) (lf 12818907144) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943791) (lf 111063023042616) (lf 16040943791) (lf 16040943791))) (node (node (lf 1243022085866012676) (lf 3285391) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 35737953558581) (lf 9150666010240467468316) (lf 35737953558581) (lf 35737953558581)) (node (lf 134155184259220) (lf 14966997074) (lf 134155184259220) (lf 134155184259220)) (node (lf 7986896951) (lf 8707691962986127622194) (lf 7986896951) (lf 7986896951))) (node (node (lf 103914386186389) (lf 878296496611885096) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570810909) (lf 1116987273641361452) (lf 68723570810909) (lf 68723570810909)) (node (lf 942187) (lf 103363220307976) (lf 942187) (lf 942187)) (node (lf 114852675792889672658288700) (lf 8117504250012521594950) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9597689991) (lf 3375377) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 1135039060579942512) (lf 1384489) (lf 1384489)) (node (lf 7046995977) (lf 1117024657037197364) (lf 7046995977) (lf 7046995977)) (node (lf 16846266603) (lf 8117504222524730900500) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154255887) (lf 3211591) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 6862963500321660567580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191291231262545068174) (lf 122604942458892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419347153) (lf 129754989428796) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1499287) (lf 3424633) (lf 1499287) (lf 1499287)) (node (lf 136901614297257) (lf 7600842277067709333544) (lf 136901614297257) (lf 136901614297257)) (node (lf 999917328870719638) (lf 1099000916571226162) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528440164409) (lf 7674737348549831868472) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 270359) (lf 1080971124496269356) (lf 270359) (lf 270359)) (node (lf 9298023808194401632412) (lf 9298140892434703007788) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7047258181) (lf 7305757404690416893960) (lf 7047258181) (lf 7047258181)) (lf 139104127525053))) (node (node (node (lf 2751602697) (lf 3490079) (lf 2751602697) (lf 2751602697)) (node (lf 15637749897) (lf 6420241635954756255760) (lf 15637749897) (lf 15637749897)) (node (lf 14698537163) (lf 8043645209526441345082) (lf 14698537163) (lf 14698537163)) (node (lf 13429788191944845590572) (lf 8560136018197622521894) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 44531361882121) (lf 3162451) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089973376620322962) (lf 9297942725255005323292) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14027448465) (lf 12819185706) (lf 14027448465) (lf 14027448465)) (node (lf 16846332147) (lf 127556637229126) (lf 16846332147) (lf 16846332147))) (node (node (lf 101165808402580) (lf 3539327) (lf 101165808402580) (lf 101165808402580)) (node (lf 103916399648939) (lf 7084387486198430908456) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407855819) (lf 1062972120760156228) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315284712) (lf 8560181066288524214332) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1564823) (lf 131948912074804) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705568800) (lf 7084387489496965791790) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986815079) (lf 81373255860236) (lf 7986815079) (lf 7986815079)) (lf 2105583)))) (node (node (node (node (lf 1204359) (lf 8658034753) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 981891933633462330) (lf 417827) (lf 417827)) (node (lf 1613957) (lf 9298276001523035996206) (lf 1613957) (lf 1613957)) (node (lf 62129454227497) (lf 8117414146134136815628) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624369291) (lf 3309875) (lf 13624369291) (lf 13624369291)) (node (lf 1053944579064422538) (lf 9150404794865009737744) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14027366541) (lf 9150566958536455831630) (lf 14027366541) (lf 14027366541)) (node (lf 7584211051) (lf 107764085456946) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013707411) (lf 3162467) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 7600923335263932383260) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832787653) (lf 14966816828) (lf 14832787653) (lf 14832787653)) (node (lf 16712114419) (lf 14764703832) (lf 16712114419) (lf 16712114419))) (node (node (lf 1286173) (lf 107212853116956) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 6862972516317008347180) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353181) (lf 122610311200856) (lf 16980353181) (lf 16980353181)) (node (lf 16846119099) (lf 8560181070686570725444) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 10000375941) (lf 3293443) (lf 10000375941) (lf 10000375941)) (node (lf 96218610196615) (lf 963883583041880142) (lf 96218610196615) (lf 96218610196615)) (node (lf 4765294601) (lf 981890277923356724) (lf 4765294601) (lf 4765294601)) (node (lf 9150666052579048063144) (lf 129752305074196) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 86321394720901) (lf 3408193) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062952877763674252) (lf 6346436651858344083484) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197556295) (lf 1004413776705437704) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 120958627840056) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1220755) (lf 3457393) (lf 1220755) (lf 1220755)) (node (lf 66524816023607) (lf 774711498374479912) (lf 66524816023607) (lf 66524816023607)) (node (lf 1761367) (lf 14967079004) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 9002857882564526833714) (lf 16712130803) (lf 16712130803))) (node (node (lf 103914654638221) (lf 864783491928686632) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557187741) (lf 8855256905078282829868) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990885) (lf 114358336749576) (lf 1990885) (lf 1990885)) (node (lf 139105067245789) (lf 8560280153176907939914) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11208351879) (lf 3522833) (lf 11208351879) (lf 11208351879)) (node (lf 1333122667058085896) (lf 702640710196887568) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 7047159817) (lf 8043645207327418089526) (lf 7047159817) (lf 7047159817)) (node (lf 16040943787) (lf 101166210285606) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 3162443) (lf 9731956871) (lf 9731956871)) (node (lf 32439150206995) (lf 8043555121041219354652) (lf 32439150206995) (lf 32439150206995)) (node (lf 1712209) (lf 12819005460) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 114362363281476) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12282159239) (lf 3219847) (lf 12282159239) (lf 12282159239)) (node (lf 16711688377) (lf 9297942731852075089960) (lf 16711688377) (lf 16711688377)) (node (lf 729175) (lf 1099000916973879352) (lf 729175) (lf 729175)) (node (lf 66527500640313) (lf 8117504242315940200504) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 188431) (lf 1080959575597105187) (lf 188431) (lf 188431)) (node (lf 532543) (lf 819750793317351470) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 7305793433487435923464) (lf 15906709733) (lf 15906709733)) (lf 9445872513899808129212))) (node (node (node (lf 11342520455) (lf 3227943) (lf 11342520455) (lf 11342520455)) (node (lf 32438747504683) (lf 8855211853688846254096) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698504331) (lf 8043708259921224646714) (lf 14698504331) (lf 14698504331)) (node (lf 132507057873069) (lf 107763548586026) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10035389081661512728584) (lf 3342675) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 33538661834773) (lf 927827290380206108) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 882810541734133802) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 13556711498) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 79169333919760) (lf 1269787) (lf 1269787)) (node (lf 138001394393259) (lf 7600923341861002149928) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 1004417079401119814) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315186360) (lf 8560199080687033729084) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8191210140627507527822) (lf 136352529055796) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1153027620231151800) (lf 9150422825756193669166) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 103363488743436) (lf 6912794663) (lf 6912794663)) (lf 2056431))))) (node (node (node (node (node (lf 155653) (lf 2023615) (lf 155653) (lf 155653)) (node (lf 4362346513) (lf 864791188510081078) (lf 4362346513) (lf 4362346513)) (node (lf 565315) (lf 9150449847353957941294) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 120955675049996) (lf 16040911047) (lf 16040911047))) (node (node (lf 756683911430455428) (lf 3195179) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96218878664843) (lf 8855220860888101011472) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832771275) (lf 9298086860234290741312) (lf 14832771275) (lf 14832771275)) (node (lf 16175177957) (lf 120957688315946) (lf 16175177957) (lf 16175177957))) (node (node (lf 720655664502898824) (lf 3359067) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325255864341) (lf 1134992876326256668) (lf 64325255864341) (lf 64325255864341)) (node (lf 12470512451469747699730) (lf 945860936517435434) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2007157) (lf 115462680232016) (lf 2007157) (lf 2007157))) (node (node (lf 6107389979) (lf 864770297789153296) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 9298023796645367906344) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869853) (lf 1099000917913403462) (lf 6241869853) (lf 6241869853)) (node (lf 8389615675) (lf 9002947960054632546364) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 873778601320824964) (lf 17249050865) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 15302230184) (lf 963877535526600768) (lf 15302230184) (lf 15302230184)) (node (lf 118211393151111) (lf 1080963973643681844) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584161833) (lf 990868890010189836) (lf 7584161833) (lf 7584161833))) (node (node (lf 15944059559941) (lf 3178809) (lf 15944059559941) (lf 15944059559941)) (node (lf 59927477723149) (lf 8043645186436697161744) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832672909) (lf 9298276023513268551766) (lf 14832672909) (lf 14832672909)) (node (lf 7449927727) (lf 120958225186866) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 3211625) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 9298023790048298139676) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443400341) (lf 14966898758) (lf 16443400341) (lf 16443400341)) (node (lf 16980549861) (lf 129757136912476) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237020685) (lf 878307490923020316) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977629) (lf 819749693805723692) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585337443753328720) (lf 76974940848136) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 70926889492573) (lf 1044942872669519940) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1613957) (lf 3227913) (lf 1613957) (lf 1613957)) (node (lf 100617059360903) (lf 1080981571400237142) (lf 100617059360903) (lf 100617059360903)) (node (lf 5973270537) (lf 1117005965339246644) (lf 5973270537) (lf 5973270537)) (node (lf 1925227) (lf 8560090972305744085012) (lf 1925227) (lf 1925227))) (node (node (lf 10537246853) (lf 3547567) (lf 10537246853) (lf 10537246853)) (node (lf 96218744414351) (lf 7084306414808068325404) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858300615) (lf 9395757068) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323242064) (lf 108864268189756) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10537312389) (lf 3195253) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023593) (lf 7895981175048344272936) (lf 66524816023593) (lf 66524816023593)) (node (lf 12617969311018801217558) (lf 16376127604) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16577880247) (lf 7453331383668640809016) (lf 16577880247) (lf 16577880247))) (node (node (lf 6936696433977169445004) (lf 94562496708652) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557073053) (lf 8043645201829859950636) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990891) (lf 129751499767816) (lf 1990891) (lf 1990891)) (lf 141304224719069))) (node (node (node (lf 7305658333200028598407) (lf 3375389) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342766217) (lf 9297861653864642740240) (lf 11342766217) (lf 11342766217)) (node (lf 12101532535098593280008) (lf 8043744286519220420662) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1941613) (lf 11140792358) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3342667) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 6862972507520915324956) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465169) (lf 122605479329812) (lf 5436465169) (lf 5436465169)) (node (lf 7852679251) (lf 129755526299716) (lf 7852679251) (lf 7852679251))) (node (node (lf 12416376969) (lf 3506557) (lf 12416376969) (lf 12416376969)) (node (lf 33539064422427) (lf 981877083783725096) (lf 33539064422427) (lf 33539064422427)) (node (lf 67626072694859) (lf 1004413780731969604) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445145505848) (lf 7305793462074738245692) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1564833) (lf 105557411659811) (lf 1564833) (lf 1564833)) (node (lf 1564859) (lf 1116988373152989230) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 891787498916200456) (lf 15906676933) (lf 15906676933)) (lf 1056879)))) (node (node (node (node (lf 286739) (lf 2105473) (lf 286739) (lf 286739)) (node (lf 10805813393) (lf 981891933365026870) (lf 10805813393) (lf 10805813393)) (node (lf 1614019) (lf 9150548926545760272430) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 6936804511016068513804) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3457325) (lf 9597722763) (lf 9597722763)) (node (lf 129204227498123) (lf 837748699420852240) (lf 129204227498123) (lf 129204227498123)) (node (lf 15906463941) (lf 9298122889031309770816) (lf 15906463941) (lf 15906463941)) (node (lf 16175177901) (lf 6936804527508742930474) (lf 16175177901) (lf 16175177901))) (node (node (lf 936836693155217544) (lf 3375457) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 31339772796967) (lf 9297978754052024352796) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134419) (lf 1062972119015325738) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867061) (lf 129756331606096) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14698127515) (lf 981891930814890000) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 9150548923247225389096) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 1004418179583852624) (lf 16980353243) (lf 16980353243)) (node (lf 16980599019) (lf 8560280145480326545468) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409392645) (lf 17248952513) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 1080969471201902627) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 927843783054671924) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132506789404841) (lf 103364025614356) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887652997285959254020) (lf 3391803) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15906218155) (lf 8855364976076177129488) (lf 15906218155) (lf 15906218155)) (node (lf 990906280788394124) (lf 860264503768612872) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16175194319) (lf 103366441533496) (lf 16175194319) (lf 16175194319))) (node (node (lf 29139004465171) (lf 3260781) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 9298122869240100470812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443285653) (lf 13960208464) (lf 16443285653) (lf 16443285653)) (node (lf 8121147495) (lf 134156257230956) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736280076) (lf 1080971123422527516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311901) (lf 963864884029063212) (lf 68723839311901) (lf 68723839311901)) (node (lf 1585337443484827680) (lf 93467615510536) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 68726792364093) (lf 7674755370644922777670) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2617319431) (lf 3260685) (lf 2617319431) (lf 2617319431)) (node (lf 1035923583082487942) (lf 1117012562409111587) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436383241) (lf 1080983764853276724) (lf 5436383241) (lf 5436383241)) (node (lf 7315742763) (lf 8560136008302017871892) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 3260741) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 6420241642551826022428) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912858267791) (lf 882810539720867852) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192107217) (lf 12617187388) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5838921751) (lf 3342709) (lf 5838921751) (lf 5838921751)) (node (lf 12953526455) (lf 783718697629237288) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 1004413779524010034) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 9002857885863061717048) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8117414155484147122316) (lf 927848737165393964) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864795044787617948) (lf 8855364991469339918380) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1876069) (lf 7305739390291907379208) (lf 1876069) (lf 1876069)) (lf 139104664527069))) (node (node (node (lf 2751537159) (lf 3522845) (lf 2751537159) (lf 2751537159)) (node (lf 128104447402121) (lf 7600815242275805528080) (lf 128104447402121) (lf 128104447402121)) (node (lf 12175328519692063694914) (lf 9150666024534118629430) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314408036) (lf 134151559610406) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1187857) (lf 3457359) (lf 1187857) (lf 1187857)) (node (lf 133053390700723) (lf 8043564128240474112028) (lf 133053390700723) (lf 133053390700723)) (node (lf 7583965201) (lf 1004410480183771174) (lf 7583965201) (lf 7583965201)) (node (lf 8255332435) (lf 115462009143366) (lf 8255332435) (lf 8255332435))) (node (node (lf 12416458889) (lf 3408255) (lf 12416458889) (lf 12416458889)) (node (lf 94905178124558541550665754) (lf 7084369471799921393704) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696388745191309338) (lf 990899676335603775) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141303956283625) (lf 7453376421863937851452) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1564827) (lf 117660831105076) (lf 1564827) (lf 1564827)) (node (lf 11806208975238779568160) (lf 8043600166933097791534) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876165) (lf 8117504215927661133832) (lf 1876165) (lf 1876165)) (lf 14093889000144529899582)))) (node (node (node (node (lf 1204357) (lf 8658067521) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 878307492936286266) (lf 12953329809) (lf 12953329809)) (node (lf 1613893) (lf 9298140893534214635566) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 9002839847275296391180) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476787339) (lf 3162419) (lf 11476787339) (lf 11476787339)) (node (lf 1053944579064430763) (lf 1116971880478572560) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 15906463885) (lf 9150666030031676768320) (lf 15906463885) (lf 15906463885)) (node (lf 16980484269) (lf 990885382684606506) (lf 16980484269) (lf 16980484269))) (node (node (lf 5570453523) (lf 3490145) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258023) (lf 8855274910680699322396) (lf 65424633258023) (lf 65424633258023)) (node (lf 133605092909203) (lf 12819300408) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724918087124272316468) (lf 127557442535506) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14698111115) (lf 878294296783290396) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311931) (lf 9298239969427482083368) (lf 68723839311931) (lf 68723839311931)) (node (lf 2072797) (lf 122609640079442) (lf 2072797) (lf 2072797)) (node (lf 16846315707) (lf 7674737355146901635140) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1135012667535654947) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436399685) (lf 1135009369000722484) (lf 5436399685) (lf 5436399685)) (node (lf 136904835899561) (lf 9932832788) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 95118293049483) (lf 3326269) (lf 95118293049483) (lf 95118293049483)) (node (lf 12684992653) (lf 9298140877041540218896) (lf 12684992653) (lf 12684992653)) (node (lf 1062970472298741900) (lf 14966390792) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16040911055) (lf 114361557975096) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836931262867980292) (lf 3375473) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772813353) (lf 9298239962830412316700) (lf 31339772813353) (lf 31339772813353)) (node (lf 134154513055892) (lf 1564760) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986798679) (lf 9002839868166017318962) (lf 7986798679) (lf 7986798679))) (node (node (lf 103914386186381) (lf 783718697226534947) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570745373) (lf 1135001672419278892) (lf 68723570745373) (lf 68723570745373)) (node (lf 106994141370981130044981282) (lf 107761266884616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852675792889672121417788) (lf 8560226107782356140102) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10134560903) (lf 3408145) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999399) (lf 1135043458626453624) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047159889) (lf 1135039055815114804) (lf 7047159889) (lf 7047159889)) (node (lf 15906726091) (lf 8560226080294565445652) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301739535) (lf 3424585) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 7084324429206577840156) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 1044940126306500620) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419314385) (lf 134153036005436) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1761431) (lf 3449251) (lf 1761431) (lf 1761431)) (node (lf 16711622839) (lf 8043564134837543878696) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553951382) (lf 860290895269298232) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306077785) (lf 8560181064089500958776) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 270351) (lf 1135014320024813612) (lf 270351) (lf 270351)) (node (lf 1135011022429847708) (lf 9150666019036560490540) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852630117) (lf 7674692286165279014920) (lf 7852630117) (lf 7852630117)) (lf 9445872513900345131228))) (node (node (node (lf 9740061023700435124228) (lf 3522847) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128105521160329) (lf 774698304234946576) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772278987) (lf 8855301948771138011194) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314358828) (lf 97867943788586) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 82209907356971112272592904) (lf 3227987) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 33538930286643) (lf 819740897712701468) (lf 33538930286643) (lf 33538930286643)) (node (lf 132505178595473) (lf 14966669354) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443662547) (lf 129755660517446) (lf 16443662547) (lf 16443662547))) (node (node (lf 101165137297544) (lf 107213926793251) (lf 101165137297544) (lf 101165137297544)) (node (lf 103916399648923) (lf 8043618178033072422952) (lf 103916399648923) (lf 103916399648923)) (node (lf 120410684874907) (lf 1098986074036666436) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812360888) (lf 7674755365147364638780) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1826967) (lf 131954482479156) (lf 1826967) (lf 1826967)) (node (lf 106115557171361) (lf 7896044228741662457902) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274567) (lf 7674512144379207122956) (lf 7047274567) (lf 7047274567)) (lf 2105567)))) (node (node (node (node (lf 1597575) (lf 1056881) (lf 1597575) (lf 1597575)) (node (lf 11611218053) (lf 1080971125435793466) (lf 11611218053) (lf 11611218053)) (node (lf 1630279) (lf 837769590141796404) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 8560136003903971360780) (lf 8121032805) (lf 8121032805))) (node (node (lf 13624500363) (lf 3375413) (lf 13624500363) (lf 13624500363)) (node (lf 1417261) (lf 7084387473004291375120) (lf 1417261) (lf 1417261)) (node (lf 15906611409) (lf 9150666037728258162766) (lf 15906611409) (lf 15906611409)) (node (lf 7584211047) (lf 111062620389426) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 3228003) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 7896071240443822080028) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443482323) (lf 13153894463) (lf 16443482323) (lf 16443482323)) (node (lf 16980549875) (lf 15570108504) (lf 16980549875) (lf 16980549875))) (node (node (lf 51129237069845) (lf 878301993364799516) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064438813) (lf 7084333445201925619756) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827035) (lf 127558314950744) (lf 1827035) (lf 1827035)) (node (lf 9298289549712696230074) (lf 8117477227315245695044) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 127005338443943) (lf 1080977173353726030) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973352519) (lf 1080969471201902644) (lf 5973352519) (lf 5973352519)) (node (lf 1080992019110461608) (lf 134150351650836) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 95118293082253) (lf 3440961) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 6420223628153316507676) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 1004417075240370184) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 127555697705016) (lf 1974385) (lf 1974385))) (node (node (lf 10537312403) (lf 3482023) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136297) (lf 6715389554328785485864) (lf 66524279136297) (lf 66524279136297)) (node (lf 48934106587207) (lf 15570821224) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130791) (lf 8117459203021131530290) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506840682637) (lf 878307491728326696) (lf 121506840682637) (lf 121506840682637)) (node (lf 139101174472891) (lf 9150404810258172526636) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876163) (lf 115457848393736) (lf 1876163) (lf 1876163)) (node (lf 139105067245757) (lf 990906273405534288) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13355835527) (lf 3178773) (lf 13355835527) (lf 13355835527)) (node (lf 10920940896786378440712) (lf 6862891436130552741904) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12101532535098593296452) (lf 8855301946572114755638) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16846250187) (lf 103365233573926) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745239183) (lf 3195211) (lf 11745239183) (lf 11745239183)) (node (lf 63225878470707) (lf 8855211860285916020764) (lf 63225878470707) (lf 63225878470707)) (node (lf 663631) (lf 14966489108) (lf 663631) (lf 663631)) (node (lf 1153054011731837136) (lf 115461874925636) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14429642887) (lf 3375485) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 819747494782468136) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 1004417078730031164) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950943320) (lf 1062950674377670712) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10551816850932691550222) (lf 1080959575597277230) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 516155) (lf 837765192095268910) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 7674728314962298044424) (lf 16443580645) (lf 16443580645)) (lf 9335178535360133824700))) (node (node (node (lf 9731907717) (lf 3326247) (lf 9731907717) (lf 9731907717)) (node (lf 90067113590792198824411146) (lf 783705503489703952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772246155) (lf 9298239979323086733370) (lf 15772246155) (lf 15772246155)) (node (lf 16980484331) (lf 111062083518506) (lf 16980484331) (lf 16980484331))) (node (node (lf 10035389081661512712200) (lf 3359063) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 64325524299827) (lf 963856087936040988) (lf 64325524299827) (lf 64325524299827)) (node (lf 63228026216531) (lf 1004410480452206634) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 120959835799626) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946378259) (lf 107212047810576) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393243) (lf 7896071247040891846696) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029609626) (lf 1004418178912763974) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410180968632) (lf 7748569363040101335100) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1318945) (lf 138546787024931) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 9297996778346138517550) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040927463) (lf 107761535320076) (lf 16040927463) (lf 16040927463)) (lf 2056415))))) (node (node (node (node (node (lf 286725) (lf 1958111) (lf 286725) (lf 286725)) (node (lf 270353) (lf 878307492667850806) (lf 270353) (lf 270353)) (node (lf 581699) (lf 9298023799943902789678) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 127552744914956) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3244331) (lf 2885787659) (lf 2885787659)) (node (lf 129204361732267) (lf 9150368766067990708240) (lf 129204361732267) (lf 129204361732267)) (node (lf 15906513099) (lf 8043744292016778559552) (lf 15906513099) (lf 15906513099)) (node (lf 132507057823917) (lf 127554758180906) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 936828446616682632) (lf 3391835) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325524299797) (lf 7084369465202851627036) (lf 64325524299797) (lf 64325524299797)) (node (lf 12470512453668770955282) (lf 1004418177033715754) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867123) (lf 13959364688) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537361555) (lf 878307490117713936) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 8855364989270316662824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605853) (lf 1004418179181199434) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255332411) (lf 1044938474623008828) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 872488965) (lf 17249050817) (lf 872488965) (lf 872488965)) (node (lf 125355869667460) (lf 981890277923356707) (lf 125355869667460) (lf 125355869667460)) (node (lf 127007486173319) (lf 1116992771199516724) (lf 127007486173319) (lf 127007486173319)) (node (lf 8121032745) (lf 93468420816916) (lf 8121032745) (lf 8121032745))) (node (node (lf 24740957921293) (lf 3211577) (lf 24740957921293) (lf 24740957921293)) (node (lf 1351139265865949196) (lf 8855301925681393827856) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 15906414733) (lf 9298239996915272777818) (lf 15906414733) (lf 15906414733)) (node (lf 7449731119) (lf 127555295051826) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 3178861) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 8043744272225569259548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443482309) (lf 13557555274) (lf 16443482309) (lf 16443482309)) (node (lf 1135043461982863588) (lf 134155183489116) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 51131384569877) (lf 927848736091652124) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311925) (lf 837764092583641132) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585317652275527712) (lf 81372987424776) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 68727329366109) (lf 8707908145663846449220) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1105927) (lf 3178765) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 1117010368419266646) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047012361) (lf 1135020364117164084) (lf 7047012361) (lf 7047012361)) (node (lf 7449976939) (lf 6936804515414115024916) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988677) (lf 3178821) (lf 11610988677) (lf 11610988677)) (node (lf 131403384971431) (lf 8855193845887406506012) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405666967755) (lf 12818939916) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577380161132323209296) (lf 111063291478076) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1237015) (lf 3228021) (lf 1237015) (lf 1237015)) (node (lf 11511308765289750364200) (lf 8855211866882985787432) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12618104419557713788950) (lf 16376389748) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577781975) (lf 846777890921480248) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117288054694580748428) (lf 878301994438541356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139101174472877) (lf 8855301941074556616748) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925315) (lf 134149546344456) (lf 1925315) (lf 1925315)) (lf 141304224719037))) (node (node (node (lf 1122313) (lf 3391773) (lf 1122313) (lf 1122313)) (node (lf 15637749927) (lf 6420223621556246741008) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 9150548930943806783542) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 120957419880486) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892706439) (lf 3359055) (lf 13892706439) (lf 13892706439)) (node (lf 133602945163411) (lf 7084333436405832597532) (lf 133602945163411) (lf 133602945163411)) (node (lf 62127843434513) (lf 1099000914557960212) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 134153572876356) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805747849) (lf 3539325) (lf 10805747849) (lf 10805747849)) (node (lf 67624059232299) (lf 1080956277062271016) (lf 67624059232299) (lf 67624059232299)) (node (lf 12765696388745191374922) (lf 1004417079266902084) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 113643749955257345633878072) (lf 7674728343549600366652) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1826977) (lf 105557613084724) (lf 1826977) (lf 1826977)) (node (lf 1564855) (lf 1135002771930906670) (lf 1564855) (lf 1564855)) (node (lf 1941733) (lf 8117459179931387346952) (lf 1941733) (lf 1941733)) (lf 1007735)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067577) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 1080971125167358006) (lf 12953329821) (lf 12953329821)) (node (lf 1630403) (lf 9298122879135705120814) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 7453313345080875483148) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403029131) (lf 3359023) (lf 10403029131) (lf 10403029131)) (node (lf 102816082649227) (lf 864770297587728400) (lf 102816082649227) (lf 102816082649227)) (node (lf 13624713357) (lf 8855419045659984740416) (lf 13624713357) (lf 13624713357)) (node (lf 16980484325) (lf 7453313361573549899818) (lf 16980484325) (lf 16980484325))) (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 7084387479601361141788) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309248211) (lf 1099000916034355242) (lf 16309248211) (lf 16309248211)) (node (lf 66528306044981) (lf 134154378182736) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12550627475) (lf 1080971122617221136) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026805) (lf 8855419032465845207080) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853149) (lf 122609505861712) (lf 14832853149) (lf 14832853149)) (node (lf 16980599003) (lf 8707854098070271393852) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630618117) (lf 1157563659344281792) (lf 4630618117) (lf 4630618117)) (node (lf 30239724216359) (lf 1080969471201927232) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035941177349128326) (lf 981886979388424244) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835915945) (lf 107762072190996) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887652997286160605188) (lf 3440955) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103915460059277) (lf 9150512881256066826256) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062963874826322060) (lf 1004384089891045384) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16175194287) (lf 107764488110136) (lf 16175194287) (lf 16175194287))) (node (node (lf 1243008891726479364) (lf 3309933) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653868811560468630) (lf 8855419025868775440412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134155184259268) (lf 14966980688) (lf 134155184259268) (lf 134155184259268)) (node (lf 8121147479) (lf 6936804531906789441586) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736230924) (lf 1116999920441557020) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33538661785629) (lf 981879282806980652) (lf 33538661785629) (lf 33538661785629)) (node (lf 876645) (lf 97865662087176) (lf 876645) (lf 876645)) (node (lf 114852675792889672658419804) (lf 8117477228414757322822) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4764803079) (lf 3293453) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981128999046) (lf 1117012567442522202) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7047159877) (lf 1117012562409111604) (lf 7047159877) (lf 7047159877)) (node (lf 7181262891) (lf 9002857866071852417044) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973579) (lf 3293509) (lf 1140973579) (lf 1140973579)) (node (lf 1071961176664260750) (lf 774704901304713244) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131405532717255) (lf 1004411577950584844) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192074449) (lf 120958896275516) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237139) (lf 3252619) (lf 1237139) (lf 1237139)) (node (lf 136902151184567) (lf 6862972514117985091624) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116066455) (lf 122607492595762) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 7305793459875714990136) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615890572) (lf 963877534184423468) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1135012671898730668) (lf 8855401020266358947884) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7315726437) (lf 8560117987306438590472) (lf 7315726437) (lf 7315726437)) (lf 139104664527037))) (node (node (node (lf 1140924421) (lf 3359007) (lf 1140924421) (lf 1140924421)) (node (lf 12416524425) (lf 8855193839290336739344) (lf 12416524425) (lf 12416524425)) (node (lf 12175328513094792527882) (lf 9298276005921082507318) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429734148749317144620) (lf 6936804525309719674918) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9346855575561) (lf 3490127) (lf 9346855575561) (lf 9346855575561)) (node (lf 133053122240658) (lf 8855220867485170778140) (lf 133053122240658) (lf 133053122240658)) (node (lf 7583965201) (lf 122606687289382) (lf 7583965201) (lf 7583965201)) (node (lf 7718199347) (lf 13288276038) (lf 7718199347) (lf 7718199347))) (node (node (lf 828750302433935496) (lf 3441023) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 94905178124558541550600218) (lf 8855256902879259574312) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439131) (lf 1004423676336767044) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238713) (lf 7674737350748855124028) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1826971) (lf 119859854393396) (lf 1826971) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 9150404811357684154414) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 8560226073697495678984) (lf 1892455) (lf 1892455)) (lf 2105595)))) (node (node (node (node (lf 1597573) (lf 8658034801) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 927848738104918074) (lf 319523) (lf 319523)) (node (lf 1459221259480481796) (lf 9150666020136072118318) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8121032807) (lf 7674692288364302270476) (lf 8121032807) (lf 8121032807))) (node (node (lf 13624270987) (lf 3195187) (lf 13624270987) (lf 13624270987)) (node (lf 1053937981860438154) (lf 1134986279256490000) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14832771269) (lf 9298239982621621616704) (lf 14832771269) (lf 14832771269)) (node (lf 9298240007368016167084) (lf 101167015591986) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 9150422815860589019164) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 133605361344659) (lf 14966784056) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936101522781798452) (lf 129756465823826) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14698373275) (lf 774704900767768604) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 9298275998224501112872) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810589) (lf 1004423677276291154) (lf 1810589) (lf 1810589)) (node (lf 16846250203) (lf 891820484265033796) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1122437) (lf 3227907) (lf 1122437) (lf 1122437)) (node (lf 88859811120682653817520134) (lf 1135012667535679552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973270597) (lf 927847081589604404) (lf 5973270597) (lf 5973270597)) (node (lf 136905372803241) (lf 120956211920916) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10537246859) (lf 3350935) (lf 10537246859) (lf 10537246859)) (node (lf 15906349229) (lf 9150666003643397701648) (lf 15906349229) (lf 15906349229)) (node (lf 1695823) (lf 860290892048072712) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 115461069619256) (lf 16040911023) (lf 16040911023))) (node (node (lf 1243022086335799300) (lf 3408241) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 66524279136309) (lf 9298275991627431346204) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098999269451923604) (lf 1826904) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986798647) (lf 8117414167024857743410) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223348365) (lf 783718698635870248) (lf 88521223348365) (lf 88521223348365)) (node (lf 95509714816837451367415836) (lf 6863008545114027376684) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892581) (lf 108860778528776) (lf 1892581) (lf 1892581)) (node (lf 114852675792886373586534460) (lf 1044943972181147718) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11208302727) (lf 3457297) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 6346382602065745772560) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973352457) (lf 1135043453861691444) (lf 5973352457) (lf 5973352457)) (node (lf 15906726059) (lf 9002947938064399990804) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301985295) (lf 3457353) (lf 5301985295) (lf 5301985295)) (node (lf 32439284441139) (lf 7600833263271384809500) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092566125265038) (lf 1098983321835044876) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107210014928) (lf 108864805060676) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12282159251) (lf 3539321) (lf 12282159251) (lf 12282159251)) (node (lf 12953526441) (lf 8855220874082240544808) (lf 12953526441) (lf 12953526441)) (node (lf 1108007568553853078) (lf 1004410481391730744) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528306077753) (lf 8117477220718175928376) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 221207) (lf 864786790463569966) (lf 221207) (lf 221207)) (node (lf 1135012671898615964) (lf 9298239971626505338924) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7315693637) (lf 846751502642413576) (lf 7315693637) (lf 7315693637)) (lf 9445872513900345131196))) (node (node (node (lf 9731907719) (lf 3162407) (lf 9731907719) (lf 9731907719)) (node (lf 1044936279962468488) (lf 7084324422609508073488) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13893197963) (lf 9150449853951027707962) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091627) (lf 101166478721066) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10035389073414974177288) (lf 3277139) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638579221) (lf 837755296490618908) (lf 31339638579221) (lf 31339638579221)) (node (lf 16174948497) (lf 1004400584847409194) (lf 16174948497) (lf 16174948497)) (node (lf 16443662515) (lf 134153707094086) (lf 16443662515) (lf 16443662515))) (node (node (lf 101165808402568) (lf 878287698908119056) (lf 101165808402568) (lf 101165808402568)) (node (lf 138001394393267) (lf 8855274917277769089064) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675210) (lf 1099000917779185732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284664) (lf 909830484728037436) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1564815) (lf 136347495333923) (lf 1564815) (lf 1564815)) (node (lf 141300197728441) (lf 8043618181331607306286) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 93467883945996) (lf 7047274535) (lf 7047274535)) (lf 2105535)))) (node (node (node (node (lf 1204363) (lf 8657969217) (lf 1204363) (lf 1204363)) (node (lf 15369347241) (lf 1116999922454822970) (lf 15369347241) (lf 15369347241)) (node (lf 5839118407) (lf 864791188308672564) (lf 5839118407) (lf 5839118407)) (node (lf 7047258153) (lf 9002920912068589207564) (lf 7047258153) (lf 7047258153))) (node (node (lf 7453250302387237781643) (lf 3359031) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 9297996761853464100880) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832771213) (lf 9298239990318203011150) (lf 14832771213) (lf 14832771213)) (node (lf 7584211023) (lf 114361155321906) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 3260771) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 8043645193033766928412) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832787605) (lf 13154902084) (lf 14832787605) (lf 14832787605)) (node (lf 139104933028069) (lf 15838576728) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 18143888187405) (lf 878304192388087836) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860077) (lf 8855220876281263800364) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827031) (lf 129757338239064) (lf 1827031) (lf 1827031)) (node (lf 2072701) (lf 7748569367438147846212) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221601413) (lf 3326211) (lf 13221601413) (lf 13221601413)) (node (lf 100616656707719) (lf 1117005970372755534) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047094343) (lf 1116998268757737524) (lf 7047094343) (lf 7047094343)) (node (lf 1117020816129425576) (lf 6789203541226405904404) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10537279629) (lf 3473729) (lf 10537279629) (lf 10537279629)) (node (lf 61026049810471) (lf 756690502795198492) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920481182758551622) (lf 1004418174752014344) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129722695761) (lf 129754720993336) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537312389) (lf 3506545) (lf 10537312389) (lf 10537312389)) (node (lf 35737953542185) (lf 6862963506918730334248) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426915254355) (lf 15571083368) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130775) (lf 8117477217419641045042) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914386137229) (lf 1116985074618007587) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399599773) (lf 7084387488397454164012) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925351) (lf 9127526408) (lf 1925351) (lf 1925351)) (node (lf 139105067180221) (lf 1044949469739286608) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11208417415) (lf 3277077) (lf 11208417415) (lf 11208417415)) (node (lf 10920940896786378440712) (lf 7084252365015470014480) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12101460473105837752328) (lf 9150449851752004452406) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 16846250155) (lf 107763280150566) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 3244363) (lf 13892722831) (lf 13892722831)) (node (lf 92487031301390908245950482) (lf 9150359765465805717532) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7583965263) (lf 1004410478975811604) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731804368) (lf 13154058308) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14429905047) (lf 3391869) (lf 14429905047) (lf 14429905047)) (node (lf 1116998273120780456) (lf 837761893560385576) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8120901719) (lf 122608163684412) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950943288) (lf 8707854095871248138296) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319067) (lf 100060054863924) (lf 1319067) (lf 1319067)) (node (lf 516151) (lf 864786790262145070) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 882780299661443080) (lf 15638241477) (lf 15638241477)) (lf 9445872510601273245884))) (node (node (node (lf 92918464454789) (lf 3424553) (lf 92918464454789) (lf 92918464454789)) (node (lf 90068884478223274941366282) (lf 6862972500923845558288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509461643) (lf 9298276008120105762874) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104127639725) (lf 114360618450986) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697059465) (lf 3424599) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412501) (lf 981870486713958428) (lf 64324987412501) (lf 64324987412501)) (node (lf 50033618214931) (lf 1004411579963850794) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 127556905664586) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946378251) (lf 878301992559493136) (lf 1946378251) (lf 1946378251)) (node (lf 102816351084699) (lf 8043645199630836695080) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 122608834773062) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 936852082492309564) (lf 2056315) (lf 2056315))) (node (node (lf 2214830097) (lf 138546787147828) (lf 2214830097) (lf 2214830097)) (node (lf 1153027620231151776) (lf 7896071250339426730030) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577798375) (lf 111060070252556) (lf 16577798375) (lf 16577798375)) (lf 2056383))))))
set_option maxRecDepth 524288 in
private def p34692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44d6031860d086544ce07280e1004944c600b85bd044d44be2e1801d049944b61f3874102a60caa895c8210b5144a671b8ecf034638127e9c1931fa5449e1f480dd205144960c081aaa247080c48c81ab10db2314436510984124422890c7910709447e301863ea23b1aac35485caa2370f9c0a98326a2331d7488bc91112a725544a95115817a0732859c5ed2165444e3f887f90fa94446209840d0a69443e0c480b503894436412868b0fad442e2cf8fe921f21d1c2ab5109904216a48368fe2a20f104433085caa20b170c00e824e870f0f941c3510383be07a40b751018c9a021c2da827f1246222e45b888aa1ff43d487ec20b03d2072287dc7f30ca21f6a87cc057049d43de305860710150b7e10d82dea1eb082c0b750f38f220e1a878c64d04320a848285063904a418a877c82707f943b61088176a1d7054c19650e9881e180421750738c06092a80bc0d307be1a8440e84ef20e61b1c447d017111d17e606982c2862b17e437583150b6a08dc4208922a1cf08341e1859b21c50e261f28388a1cb0f943c88388a1c7062c0e550e18cc2027414c50df901e1c343d950dd841a02f408442d187d20b4286dc3e3041e0fe286cc5eb0455434e8698fa4a1af37dc6fd82a11c1143561668fb78d6e1acc2e54fa58432021c1404f979f6e3e942238f9691070a8c4414fb788a610ec7db50d3a026211a868c7f90fde1dea867c8110f6543360aa8554a013102432790092189432e01790bea193077c0f48170a18f0f9437986f70709431610c808b0501430e15a90b4a1831bd429850bf8bae105a441c5d70c9a101410c8087005e0a044418416919f242c46750bd83be07a40bb50bb8bda011411450b98bd61c9a430c90b10c142de01e8222a16b00f41154863916e218a859c045044d42c62df85c10f393fa63068fe8910f180c8414857904e1f6a0a4c4ef040e207435083e101a60d84486891312d624f4437888f12d2215c49d90af058603e407d86c50d8e09e42fb804d010e009c32685cf05022224443890b129e20ec48e887b001e16d411b81490e6607743f6817b0efe0e22857c6a107c2034c16050ad81ba0422855c3c92153209c1ff43f190260f6c10483ab07e1429e350866b0d89429640a83eea147207427785aaa14308541ff5057810e415a808c5d52021427e84188231015427620785a10b3e10ca84dc76b0ee2202a44ac08b04fd04364ac8894820f04340f1810682f30104114417582ea07840bc5099824e146218cc3df0631425e2f08226a0d30f6c83442e7804a3fc4173832aa12b00f41135093917242464b5888ea11f243c846c96110cd422e109908982aa05da843c81d0d3e130c842c6c7202e239a841c78d0f16172a840c6590d7510061f1882b069e100283fc3e3080141f62ee876f0c7541ee0ec80f8a0f308540865077830615b283ac6a10d8d41ce350822f058513562d080e909a941c6104906920df16ac836c8c1122b245c48a506b87be0ce4834c20907e5419e3c4818506d941961f2879920c71aa440550618b3a0f943cd880aa0bf1c0409382ee839f037410a8104839b07340ef81cea0a316d48288672a0bb02642e185bf0536063c012484392b6210a3bec6af0db91de63be87f10ef1416e41287d4a0b31e9c3395057804e03cc05450558b7a16dc21750538b6a414649389591235413e325866ea09b1934151866ea097084c0b9485f841605ca41cc8cd1072217c09750498ce6411e465892b929e24aa820c7a90e2d220e8208882a08b20e44a48716a0871d2c0af832aa0832564463503f82ce05840fd503d8bb200c420b503b8dfe1e6c1785039822604d281bc74b02be155281ac20303ba16a4437896b121940ce499885e91b7236c4ac8846a0631da43b6880aa05f13c4816c6ad0db940ae0f181e105a2200419650298d5e0b42813c78f0af540962f08224a047024406550218c0609ac80fc3230ceb017c12746718cea16bc33846e182d2058c0fd46db8db61fcc370501d8c9619ca08bc119022e07ea80dc89512b2250a26ac6b909a90b3e1f482ce8fbf168435c84d88fbb1f743f787de90fb168426a4841908221f2800d001110540663f686c712d2405e4b58934a02b250c003c95911b5000600380010bee08d2809c9591105402e326900aa0231ea4339492582aa07ea454c841115123de41c88f6906b20d449248d3906a234a807c5ed0455403646f894f11e9402e4938672a01311bc803c83d11114016339900391b640064ac89269fff126c7864ffd9d86126c764487992b621e2471cdfb056e3822165c3e9059520f641e88e2910b21e44ad888490ef256443b4ffb90ee256445248999132253c4434ff981fa3fde4898ff5927a215a7f9c15902ba00927f8c15b02ae00927f7c151029e00921ffc3e307fd3fb606980fa9fd71b742ed86de9fd3018c1274fe78b3a13c423984d49fcb0eec10783fe9fc70f6c1f84fe182360bba7efc7f70fe60a141674b719fbe0d04199833f16e13f7e7ef8c5f066a2e0a7efc33706862db27eec11b1fb71bdc1774fd983c207a40e54fd78ba21d5c3884fd583c607ac0e54de58872114c2278de49fa71fdc3f7828907113f463fb87ef03160e1a7e7ced30d7e3b427e6c7f70fea3f2e02d805f03f53f263fa87ef032e15ea7e3c35102a605d27e2c2a5054237da7e1c20907dd) (ReplayFast.packedGroup 6 0x8241f891091182156c48a8c490b56167c0aa84dd03f6037c6224317902a0e341048316a32707641b7514998ae204c03683bb18661e141058b69071a41fc198834d184e464c54a84eb00e6081c2d58911121e21fc4a4825904c21ed411786110c4a19948a48be4a32701b4105907f069a0eec1e291931cb2465603e8222a3270f1485b4e59984e30cc5d98b69039e04145f280db01b209ec1178249052639628c8d165010901b662b8b030b122c0c62b806d187e0f5c40a8201071a0c5e18b8fe2a31f3114312918d8d3e1b1a036c06d22c1454e2d590a7922a24fa440c8e710a5186635782ce8b9b1ae4167406d9606315c0368c3f07ae16241c682010662315c40a83ef062f230448a825d8b56136c8a9406d9606315c2c48b0318ae462c85d820310260d3461383f506622da41c6806d062e00dc11482230b6e17342f385e107720aa487c8c3304ba1b6c62984e90c4a3c2a12ecb691026080c18b84db04ba16ac042891100a621fc16590a704b10c5e6da8dbf0892113c2d5888104c101b6101806700e601b40388a95039e041c5f284db045e0c5c2d5425d8f0a0604101881313f227dc26d80ff0b560b2c488890d121e2f9443f88ab211a2524117825d06da0dbc0d581ad0f6a186408882dd0c9a00b443ac13310c621d28a9c4e909ba314c622868d2059226e2ef86010c7d0c5e1ef89f913ee244448788a1211a454c0b8812b0356075c0c0817d02fe0c5c18d883b0e66226c170518b856a42da8c4c0fb10b61b1a8c3c1ad01fa46167fa8868a3071e0c2b55181989e119c83b517f83e205da8bec5a922f71ed48bcc949121d45de85191759fee03ea8b9c0d5188943ae3568fe721d621f28b8c8cf10e545be4458874a2db01048b5c5e1045145a609d8172a2cf0634627516580a601540fd5163907621ca8b0c21320fd3fe62778ff92145455e0ee8922a28b03e4362885b90b62502880c0b7004943ae62784670f0641da86ac0d501f542fe01b8222a14f08bc5f250a5902616242d450879c0e3ca41518e86a0e31a343be506b8d5e0b32831c8b31231416613c836ea0af049c38082f091032454440502b8f6617543da414987ca0522164c3e90591402610c910085cf0f9c1734fc387ce43aa18ac217062925ce1f490d492e32044853496f8baa41621edc3db20e125b6271908692d7083c8ab496187ca45124afc78d20c5256e04590088bf30f842fc495987b642924aac405217d22563278894929f0a8c82b493d905a1b7248bc1e52055242e410906a87e70f6c1f942c187c20b02140c219050109fe10c827e921308147f6431b87be0c6a11bc217046d08d610b82348467085c11942c387c20b0a237c40908dd0c761ef831c862f0f7c18b427d843209f2170c21b05c123161ed8fc287df0f6c1f743ed87b60fb220bc405082d141620585048843101c210450188161402281c40b0a0521be462886e9187231446148b3918a22ca449c8c51125216e462885a83bb245c0ee486b922e21aa477c91711dd22de48b890890b3245c42c400f916e003a45ac8b71169214645b88509077242c41d484f9216213a47cc90b11f124ee49e893a91db24f447648d7927a235a446c93d111923fe4aa88fe91ab255446a494992c2257a483c961120d22b64b088ac923f25ac48f483f92d620fa482c96b120923f64b588fc91cf25ac47348ab92d622aa44fc96b113d24ce499894891bf253c46f484b929e212a453c95b114d246e4ac891a9063256441848f392b223ca3f6c9730fd925a64b687ec924725c43f6492192de1fb248fc9690fd916d648f85b4923b24742da491b923616d243ac9230b6921ce49085b483bb21cc0ee487190e20772437c87503b920fe43781dc801f20fc007483b9076003a41bc837001d20ce419800e906320c40074867840616ac487896110ce06040d5895f0f0a1ecc486896b11560bfc1b6515f898a12d21b8c3dd06e10dae1ee836a86db0f741b6436f87ba0dba238c40908e111b6204846c8a0f102c283512b841244aa890c3e52241409e2ce9026a1df0f8c87750fb8ff643ea866c59f219943ce1f290f2a1cf02fc87350a3840e428a834c82120d1431632790c4a15b085485650998e02426281ec4052079415602c9054a0cf0f74833502987d240a2166c3e905990b4e1f482d289b3168426c45778b3a15da240c4110901134e2d084d289a3168426844d78b42135a194c3e706510cb61f3832c865f0f9c197438b87ca0e2a1c2c3e507090e0e1f283828a33104c28c4431881e10c22acc59f0ab1155e2cf85568aab167c2aa432787ce0c9a195c3e706553f7e0708fde9fcb0f947f24433881e10ca217c40f085d10ae207842a885b103c21645518b3e15422a9c59f0aa50fee1f183fa87fb0f8c1fe43f987c60fe27f3c6ad1fcd15fe2ce857e8af716742bd45798b3a15e22bec59d0af944d62079134a25b0d54896515d8bd605e2855c20f215540de2cf9036a0870f9c821515b8bba1c9a8acc6af0dbd455e05f90aca2ab042c02d824ca2a7051c0a98155184e312439c831aa2a307e4405514f8bba18ec8a6c5c10e4d21fe4aa887e91432554450514b80b607ea8a4cc53228f1abc36c514585060e0a8a1c211021545060c581c4a27f083c1ff513d84260ffa89dc861129544e630586030ee944de33b86830b950b2640582c903f5)) (q (ReplayFast.packedGroup 6 0x27e44fb882d077230cc352825ca42b1a3436d46a58f0a06041ee85891026080c486890f115642344a4836f06da06ac0d687b50f6640ac043864d0dce044433789272026043448d827f05be1cdc352891e86932c0c62b858904060d24274838d235e30fa909cbe524230374906c08320f3084408248a589de46ba1a4c06d077230cc1a488a5152a03040419078914b0ee4619878503020f742c4881304060e344fc89f72146243448788ab211a25241b7836d03561ed4867902b0c9a1b9c088920d12861c521a4c78503020f741f585891026080c0368253071a27e44fb84db0b56243448788ab211a25241b7836d03561ed4867902b0c9a1b9c0888357241a2294463903d06923aec24b8eaea41f054c195520d821a246c16f87370d3a247a8d6c69f2359482e2dd82eea413034c903cfe3235203e2901c7952405481606d810aa407063c174838aa4030a0c16751ff88e647f60cb857ca3f30d5c83f486d8f6a12fe436896684b706143c4836e80db12fc12d882500d947462c091bf8e3a1f5212dd1f904b646fc61f820918ae12fc5b4838d13f622348d788c10b02160c42c8c4f0b3a06348e88a9523f634b41058141038e028406280b701f23fbc06681faa3f713c4622807321a9474605f820d23a147e612d91bf187e082462b838d160647de2c491aea3eb06142b6425b84b647a426d820d017e042406f91e6a3e70b8c19351f181ba437212dd1bf07ae096c8f451ef83c607c40b8425b871a30fc1048b69111a22f443f84db097e1a3406086db020e1844033806d0fe2096a8f6c2110211309e06680df05821a9c622425b84b60984116833106723f0c61351eb80ae09328f4c4eb1529479e26e8c44a3af1ab406f902f0212125443e51cba2f616aa8dfc4bf105a01b283dd07b035946ee301824c926f180426844bf96d20e34629806d101a475c25f8c3f105e08247f183c30796230445c88bf18662ecc42c88ab127624dc8df8a94926f12fc03691d7105e0f0c61983cb017e08348dd44bfa3ae01b43f7880d18a62da41c68827078a0eec62b8bb3186619ac3c291cb0c4a1b0c49f893711de25243da85810b06313c0c6857b0afa142423384731892311420f869f097d47962f38224a3af01b43f7880d18a62da41c68b030406475c61f882f23821f2c46088bf122a24ec31284e90d8e46bc2d6869f0b0a156c6228c4f23c7312423991e18a1215da8efc69f0981475e581820300da1fcc4068c5316d2209c62b85890c4a13a42d5891323ae3fd449d866b20ea2ecc5f282a9059e033406e8a9523bb01cc07d51db8306161c8ecc7830ad9475e1c691bca3ab11cc2be4869840621a28ced19d0192474e10591d18282071a8cecc5710222ecc1e7866b0f361b142be869f2339473e23b809ea39b11cc26a51938f0a25c4350827b126a424445591930581472e10784db09de138c54a8c4501be02fc08451c988e6471e0cb91c58f3615f2364c0c102111b0e36487e50d85470e10185aaa383080415351bd921e244c4a4893b0f6a1fa436242a7903e3f8a036cb69071a01b415383c9187e166c41082091fc6230442c91bd152a470434484eb00e603f407d89090142033406a8be5188a1abc27884d70dae226c25a51c1a37a2a5403682a7079230fc1c68b6907962ecc10488211fc622fc49d88b91156230442c83c31866314c8dfc4ef00e6189407e80fb0d8e1b2415181d90fd20dba8dec06d054e0f241e5859b078630cc10680bf23761a2427b90bb096946ee61f838d04122da45d988211fc622fc49d88b92122314c8dd8109231f136c279918ea377033406e8be50d4209ec16051a990b223028d3c0dd059d22364108fe2854f2da4036888d152a0a9c2c08b030b0a313c3c7919f0b3a27ec8d386890faa1c7488e86d90c7e01cc2ff880b234a32ca8d3cb6900da223454a82a70b022c0c2c28c4f0f1e467c629864300e618946e191a5806e08a28cfc68f0e4a1f52446c06d16060a9c2c28c4f0f1e1604446868909ee1b748d286da911b223403682a70b022c0c2c28c4f0f1e080c5b48c530c4a467c8d390251e15469e312881d0f1e13cc8d38c450ab61a7c62486c702aa142449f85770aa623bc233841d097d467e2c0869501821f5439286431c0e457472cc1a51c71223658182a70b0a46a462742a7960601b472c82a7152921a6851908f03590a9e101838d236e46bc61f83c7077a2ecc61980a7030206b4434908d1fea223448780f9054e428c06a8665233d46de27284ef236d39660368b030422080c1c691b9235e30fc1e383bd20fe0cc41a68e5918a61a2427b90250db539666198181040646bc61f8b690c4a20742d58911121e21fc8468261035a019c0508e58a37313a426e91b798a631148dac689205d46ce2d58915112146c606e8618a35f20848378fe2a35b035426051ab81aa45d28d4c4e909ba314c62280df1fcd469e26d84f709e6314c6228625103a1a7c18b86c6a34b1aac3ea85dd0c7d468e49d86c6a34306040d6519f98a640bc622519d88e631128cdc78f0af9466634f841f0985465e8b980f8a293230c4a043f1806e45aa18bd0a70b5901b618b858100da315c2c18c4f031a082c0a081c7019242da18bcc57229230fc40a838d062e2a541028fe31182245427585aa862f315c8a48c3f102a01b4105838d062e2ecc1e783e50316) (q (ReplayFast.packedGroup 6 0x22e407d906900ce0cc4927c20b02ed4936284857b0ff215524b8c81d2156315c4b880a1249219ac0648bb292e342ac62b820f103a01b48b390a31226492c49d89711765459e03685810b06459c0e5524b8d4224344899091127642bc36282790cca0aea924c0d30d4245128ffc181072606b28f1c3ad102a3f8a352c3a10d49441e06980f887932c0c1e48a9503fe01b488391e31fea244c8fd8c57104a1a2492285ab1042491c61f51fb8b1247a640985aaa3c747ec5b4510796060f245b48a9503fe01b4629881d23d2315c9238c3f23c60ea41c98bb3186648fc3c88be501a61a8491090a30b0206a42c280f9189e214c0cb91ff0afa239c8838c44a48f209c89e51e9903a2da40ff806d0b1247dc2d58c3f121a424445591e91d9e0ed41d08bb3186648845f29243a27a490614187ef0fe60e240f59200a443244c49d8ff5121a424406986a120ea17e412b80faa3ef0eb491043c9952a0f2461f882104a607fc03691f718ae49044128689248a16ac9218c330f2216543ed524580da16042c287db0f1e313a921c39303fe2464461888ca4832a540ff806d13f227dc62991e307520e4c5d98c33247e2f940698149214606a42c280f9189e214c0cb909121ca09e4857523f8f221a5414190e5057607ac24f92010fe61f6a8f1ca9518a620840ff88a5054e16042c288c1189e24548f185aca3ef07fc1d691f68793084c1e4523d8506480490dc7fb071147a6036849f093a47a41da83a1176630cc15d828304f242bc5f251e980da489c5d982bb04f242bc5f28283186606048cec78506dd0f26036835707f101e632b829480db0f2403c919d00da02fc90d43c9879213dc8ce49258b3e24928ced1e9233948ee4a488baa46b235c4895207827e04e4012519d952a081c03c838d246a30fc8d78581240e315c91d81bb2339481e91a8c3f1042081c1c691af0b02481c1e491b5904a46d291dd235187e2084103838d235e16041e4807913f6160c627818d2372481c91ccfe708e6039c07185790a220092903cc45233a03540509206a46b0f24912806c924324848b9c8ff0a910f2662984e900f245cc1e48c3f04120e348d78581246a02fc8ce5235952a0e34629807909d245cc1e48c3f04120f2c5d982a7117222ac4608859235e16041e18c332476028491a80f917ca03340ec80d5188a48e435c8c4f059e1e2482c523b98a613a403c9173079230fc104838d235e16048ce52398f1e484e0c691d4a33b01e403689fb0282474c0c381892192020403d8024a2e7315c629917300f202fc8ce9213245716042c18c4f243b06348e95213987e0824915519d80f20f145d983bb186601b405f838d2326484a18bc3170d8945ce62b8c5300f20e3454a820722e630fc45285810b060a9c62788bf031a24ec8ce51e3a3c6156c3fc8c4923a31424866517380f201b41c689fb078a0eec1078bb3186619ac3c2919317ca45cc2c08583189e06348dc91f90fde1fcc2be857b21c2144489982cea37303140a281c6a2e720748bd90a2a20f119c260425d814e48d203cc25d00f2441c62988252371441e274807984ba01e490e83cd0f2230fc8838c53104a2c0c101917300da0e344fd868909ee1b6c36e8633223a47448d7521d84ba441c629917300f20ef4619882517661a2427b86dd0efa1aa45f2829504f639fa8f0c2cb05a21acc14c51b78f1e4782883cb03040601e412e838d236e30fc1e691af0f2216042c29107189d46de91c8b03040609741c687cb104e30fc8d78585243a313a8b9ca9504ba45cc6298825236e2a5412e917318a62094344902f188a035412e917318a6209458180791766029c0ff806d071a03e47fa88bf111a47e461f5173960601e45d980a703fe09741c684ef069220742c08585189e1e3c91d8c3f079a481c8ff9172a4772c0c1c6807917660d242c28c4f0b0213bc90e9239a3f201b291bcff70b5948d6069827b01f242bc919d09110a5487612e878f160601e41c68827187e0f34883d1ff246501e68838a95243a01e2916c08304224834914c1f102dd441e12e8079104a46dc12e83c7187e208403c868b104a2c0c100838d111a46bc46085810b0a245442c88ef189e40bc2d68c4501aa03ec222910709861a9c5f2407f9fe20cb203ccc5309d248a412e83c7160601b44fd922d0b0216146278695018248d408384b100f201fc23d8025032214448135235a4522c0c12e83c718a648b42c28c4f0b0230fc1c684f324673114918c69f103e08048e088c1117e2454477893b0b5a1b1c883844317ca48be06b84c2a45b30fc100922b871a46ba914c38d18a62c0c12e83c7187e2a548e088c1122a207c10084ef114a16b42c08585189e48a45f291078f1e156c62481550a12409c2bb855503d61fc440087430e8e467c88382cea3c7156c8f184f8a453470445f893b1182216440f86a11212116c36352278b120d22910c2010b12229212ecc57160601b412e8bb307ae48846299225905a47e2911c79b0afd47e610991f8a44313a41c691bd8b1219ac4098203237a16aa0bec17d03550d2610184ef014e428c434891303b23fd407c425d8692314c12e921d89ee487290fc6870b95487603680c12437020c083425d86922c0c62b858904062a5412e8c3f071a13ac8d752198ab6107c90bc739029a152212ecc53053a16244098203071a) (ReplayFast.packedGroup 6 0x428c486891311ce24147fa893b2462311434f80d5247f130c363844701f548c626a86b901d2119c2399201189e30cc3c49076a41301b440e820706e2034c90480a101f249247fa86651226428c8fd8c572423209c92252099d922074700924b0352428a4b6c20d00fa00940c3813903890dc61b884f712d946761718024a31f178431f5115905a4282624c18b21c61e440fd8387039202c405d926d0fb127e60c089f8911f223c3624b69830e062401249f7831e07ea4b6cc5313ee07540fe820304122c0c61f837109e6311403690db07fe0d5c3f88b690c4a25b420e841f18923f260aa855693f30e848ce49f786e213cc6228c5313f2033406b8be513ee2c0c1b880bf041a01b47e48c3f222a2ecc92b927b18ae07348718c3324ce0e446fd5115987e0dc405f806d24b2315c2cd86950fba4454908915c9f930dc405f820d020a207403690db21560ffc62b87f322ce0b442d5826912262da449d918e93ef0dc42798c4513f2035c5f280cd18a63f2461f89f717660ea48d785810b1216149188c5693ef314c4fc80cd06e213cc62280d717ca3f2461f806d018227dc9428c570d2a48fc3ee8c330bd648441c9864316d2189476849f786e203040368581093a46bc15d839313ed3f261b8881d00da085494383f907fe315c3f991fb05a2244c49d918f04c62da24fccc531f920dc405f820d09e63114941881d00da497c61f888d13f22ecc93d920893f30dc405f820d00da27ec4fc91151faa072c0828187031200d4944c077004927e61b880bf09e6311403685810b3612742d58c57057624344fc8279212225045f2525f86e202fc106881d00da436c8558c5722ce497c2d552838d3e207446088bf122a23bc49d85ad2503130c22186c69f93314c9408b0306e213cc622806d1f922ecc9418c57250e30fc1d491af0b0a48c69188c4ea50f085485452838b120ed47674fc998a64a04581837100da03049418c3f250a315c34a87dd250e37ec70283930b0a49140d38c33189e37cc2928fc8a50f01b41b880c10d2a17ac15d8279187e13cc6228c53103a4a1c4a08be5247e30cc1c99211235e2da48ae8643034a189472652879122424448a88b90b5606a444652858b120eb4767528386e22c0c40e806d2142085441383f918ae47ec92fc9131276463c92f528186e213cc622869f103a160424b85ab121a244c473893b09861b1c8c78439088e2da40418db4a4ff06340e548719fea21c2474c90711d149f63128073231149e60c590e4a4db3fc47ee5265830e04f40e4522b903a081c93290a30cd648ac0509248a4cb1a84069890d122642447fa893b215e499407c52618fe21fe43ed49618ce6221e4288930879348f40f1818b12c248f40e2811b008244ca1b8ca9507920dc44439261176649f40369273187e2084103849b24da0e441d59278a4fb01b49398c3f040e37ec92b839124f3315c6198791104a01b493d86890fb549861e480c924c1221e03683c906e249cc61f8a95040e27ec0509279176649ec7ea925718ae209434487dd0fb61fec3c687910db230cc2ee839124fa221c814527d98662ecc0368be5052a09ec73c527b8b02166c8d783ab18ad49e60509260a4ef1d0c40552758f2a0e1c938c6fb101549869309270a4e7083c8e2527180da496c1e4526180da0dc434682bb04f22a542788c4501aa081c1e485810b36315c40985ab121a4244105894117ca27e461f91c5905a0ffa4a0c6a705810dc6629837112822ecc1e4806d238a315c2cd9261018a1284937d0d90fb949b6103806d111a3b0c460891510b216b422880fca4c30f245d991c518ae42ac61f859b00da37ec1c88c330416438a8e2c06d0cd6498424f848909423c947698583073e313c619818d238949860368dfb1c120eac1cf849d187e30cc92ec20f21c525064a08c57079201b4064925c92830dc454a820712820f240649259187e083c8b385971c090dc61e4806d01420dc49308c570b360734935868f028a08aa935c7dd24d3010486c52679766207403683610722223446088bf122a24ec2d6926721c249a476986c30932113c7615269814219943ee84b30bd6010c1155267859e39e434c926585461b12931c041045549861b88bb301422a5410383c924c230fc92bc3ab24ad49861b88bb318a619ac54a80a1079201b410790db22ce428c489893b0d86189492fc35716d10dc60508a95040e25041e4806d06e230fc92c8c5724bb166c92dc1410399496603689f91faa48f4619839524af48ac8d75253918224542d6523d831648f24fcc06d0b0212748d782bb072a27de1418c3286e30284629881d152a081c4a083c900da27e44fb820f21b642ac1ff8c570fe649048b38c3321461e14486890f122622ac48289491276165c0e581cd1faa05ec0c682cf05a2313c13c856b0ada0dc4377808924a61b143d786c30d361a7c34e85d108de495641e8872a4a73b3c3d4826322ba3c9a928c02f015925064a08be4a413438c1c88c32a127197c14d49718f320e224a0cc53152a034c1e4881d12e230fc49a80f9249248244299091215e0a845d980c924a124d64b88c3f103a1a8405092511766424c36289351282424446190af053e2232849c2a50546223484990aea4a325c461f881d01a601b492590a30b023f649158c5724a242bc13c869505754946448909110b2)))) (q (q (ReplayFast.packedGroup 6 0x3540ff84e5255b47ec955cff701f1492e40e820724954aa6072824505a14a9e09d8143004921c643880f8a54b14242aa52a3809a08da950c5110a6149ee35c927aa53f07c4197529d8cbe0a6294dc7830f69459e8b381aaa53323b448950e381920efc871529785ae419a94ac2d706d94a4e08d82eaa523057c2ab528f8b524a368bc87b2a51705040e451cb9026472a79bc2d71e6d4a1689982d0a4df49bc28487f90af54a0e20984110af14a062cb83c524b7032492d527b81d20b42880c59703d205440a791d32372440293ac739063149be28485790aaa11ec7f9526d89aa43842e6524588f606542be5169a2d205dc0ba81431fdd45a603d80811fde45a401251738d3e214c42c88e7127e4a02475d17311d5490e0a6873922ad47fe2be81eb10f931161a5907f0fe21fcc62251b3897e06b28d7c58b2391459e43588b090db06043c2886d0359458e02685f722c5437601d80ca90cf16244334c57850a0b3a629c8b71161313e0f5857c9893472427c4c3f84720b341658801187d08f62c587f30fde03a423982d109b215dc11e823b1529311611c82d1187f07c41964c3390c222225d9c509206d2c0e306806308612a56284843093f70ee4921496b8506173607485cc926b2144468417d90762222096c12d02f9232646f883686e320d446440b180ce08b4308827680db02c426d806d13f625ac5818c53126a0dc454a820d222a46bc61f8c450b42037c86e8bb307560e4462b8c33104a0f94624493d8d1a24f249ac0b109b625ac5818c5300da24d46278c57017e1a248d94c4f926a46bc62280df0162136c62986ad10fa119c4b58b0300da445461f8209111a230445b820d017e3f9c0e59167189e05ec8ec51af89ba02c2629d1af18a546063cc828b071145961f29274a1d700d48b280249607165c4b5496da2f216a24b5d26d18ae43ac49a8b0312da30fc100806d12d602840608bb307522234460886b235e314c41286890fb649143c891ff186525ae9368c5712da30fc8758b03016201b48c083a907262ecc61986950f221f6c412896aa30349b462b90eb160625b461f82010162136c036888d118222dc8d78c53104a1a243ed84b1248a1dfc3c79180a4db25b461f90eb160601b4942525983d6042a8f3c3a924b143ae2ca90eaa3ab182421850eb960625b461f820118ae478c46088b70b0224d405891af18a6479c05884db01be43aa8d7c4e90161465e3c791d492db02c449a806d222a25ae2748c52926b2a541b8c4eb01610a460a98172817708248d740b1852224d4106837100da27ec6978d2d1d92465c5d9896b187e0eac1c88c571866062c3c8838721ca25b405880bb24560a5c06e810b03f6459408f802492db062c10681070212459406c896c92d7465c5d9806d06e23b241488935041a4a1c88a83ff18ae314c3f7839f0cd630cc786818b0712195c05f896b052e0364084519780da24d414880bd06e243744fd80db01b225b40834935a32e24d45d952678bd608928fec297052619848fe519d8446089400985b9052d24d649a8b0305220dc403692871d920ea461f5197926a0a440609196926b24d462b4c278512467249acb0306e201b4613893503d6077c1b886c9052142b601b8be58bce08aa49acb03040624d4148837100da03046134935960647ec148837100da243448c90911186478c61f90ad17ca24d4613cbb3076a3b2249ac291042a0dc403686c921423b2461387ef074209e449a525f91fe2442483c907121d49667f19257835a11a643588c08793035407c4291952a0dc403689fb052230fc1e48bb31a5e34b476483a907560e445818c571866062c3c890e521e611a4048922b052e495c35788250efa1b7c40586fb0bfe44da92bc3c9052230fc54a8c5300da2ecc1b88ec907522c0c1c88c3303160eac62b90e508d20244915829701422084103927b018a49bc332849509aa3114925c69f01aa4512915c5b9216911a61b88bb300da3b241d48b030756315c1038e01054a3c3493d868f24c607321e4c291152a0f242344935871230ca1e4c0c906e201b47648c3f13f624d45f283c918660e5462b837100da1a542cd91b3839a12d429687dc926b30fc41083711c02081c03680d3126a314c91588250d161b7415d86990ff609e43ed82c10b0246ca915c3711c02081c49a8c5300da3b2462b868d1e1a1eb4925446996060a741488c3f152a081c1b8806d1d920eb41c98c571866465c050922b17ca0a0c73f90e503d6065c0c982cf189e1a6435786b30d72314c2408c45103e3be406a8469218a03e48a2901310b2249c49f86730b9e1b1a915ca9516060a4461f806d06e23b241d68c57232e028410391071fea244c03683711d920e4c61983ad18ae20842d585810b0a069c6278e330d2a065c81385250fb9465e03683711d922c0c70081a90b2a3c22148ca9506e201b48cb820f215649cc1ff8c5718a61fbc92b8bb3245619ac7648be51e1a0e7c619818b07120a442f38696a4af083c85580c918ae459c1b8924b8b2e3c228cbd19700da314c918c82d227948262f0827102f1465e581806d152a0dc48cb8bb31d920ed4904521183c60ffa904d24718ad465e581920917ca48c49048be5232e162462b86952421465e050820706e2428c784891309263fd426a9196a46301b41b88ec9103a2c0c1038e010352) (ReplayFast.packedGroup 6 0x4ebe01b822aa75b0a8c989893512a94eae2cd81c8a0731b9489d9038906f20dc46f9040a753445c3b248f58c9623d447b88df119a11c40018954a74f0ad49cc446d8c96158c23653a58b3e16849be5045a08a23329d1c2b704554d461519350a74316742d0809d0cc212029cfc6f705e120e60168113081620e4865539d8032032a9cdd3812632071a9ccc5eb21694e5e2cf859d270d4e562cf859d0b4210ac21685bf0032120289dd13b0e2d250606b8940a7271a2427c5391865a0bb29c7c203271b334c2d551a38d121b62660ccc107e5367640e84ef2146334e85386c6915b1e2445692969983468c45f4841841220843c18583074e4bdc91d87b28c3b15842cf859d0b42367466086170c3a116422984471b1e35ac6bf9135085a10ac67780470032006c2df85c1042e120428c8d891b2a125c24c849b0812366c6cf8cd30ac6192c013808908e2239441e8841001e21cc9b08113022a1b941858ce51a9e3f746d0538b823a14629c4c5e702f14e1e2099098a70b179c8d25383856e47929c0c2b726ff179c931537d80b210b29bdc79b032e0e229bcc64b26b7175c9ad537784260d6c83f5375a22e1d829b9c8290ef54dc61a8832ca6df16cc28346ed8dda1bbc1b6536da06621329b5c8010dad4cc68299330a6d31e3c2bb5367811202a29b2c18d0afd4106044894b8c9611ba430c3072082068c4a5886120713e9632682a31f494d8e18f824ea6c317dc951535f90f220ca47dc31f05dd218e43188faa5931d2c96450058112192c802846ea6770a240c98382a60b15840364da382e209d40b94d71904216aa6b0c1150dde141a682c30d068d33ee00582e099f319343394cd7872a2ea266ac3f312af230c4ab492d926624b2666c3ad178532de17f8cb6999704d481988cd082d32de2ec8031196e234420b4cb78222218e4318132995b0f941f383e3183a307c1c98af4919f158c2834713919e24bc3394231a6b235141f283e705da16ec11890c3198d08c69aa935919ae0f9c1f282ed0b8a0fa4175801f053632b466d86e3021e199466693270ffe1fdc3eb823119f634146b88cf884630c1432682310f523462118cce9042e0f9c1f483e317ce310461489ff04620cec48d89430e2532b69aa8cdb07ca0f9c17582ed0b76043c9828cd726b233349938d1f195a430c65b8d30995b332c1378271195a114c66a4cb78cca1ffc3fb87d71ae235541378271196e114c6b04d7180620f941f183070f52410461a8c4112960e4c99d4cd799ae35026a4c2ab2619335e98c8cc6999b335c2ec85d5199a4c646b84cd787ca0f9c6a485d72636335c98c8da2a6bb1934337535b882e411c33748cf919e40f29acc3e507ce4c6a820c6e520814d5e2a4841d09ad352616a8d48a6ab0f941f39292a6a71d5c38a53518c9a25ba9a3c0890ac611c299ac0ad0b0e407297dc08908dd348e68f84a71a8133a69a38d3d19d24bec99a8d23088e32ca9a7c88720394d36444884f26254d2e0898132a69307cc0f28176a68f0f9c67483e904ce41ca9a2c64f22de4312991c2ad26454bee13292faa6871d5c0364d758b8a1c9a6a4c3e507ce35d498d8d48a683021c054533f8cc2027414d533d8c9a246a99dc86102694ce6327846ea66f098c0bc53298ba20bfc3739328a66b0f9c1f493338c1a018c128446988d206aa998c6bf0cdd4cbe02c8430a65b022c3278470a657022405653298eaa1c52993c3e507ce049c38082f2a64b1b7c25086d8a61b0f941f4930ca6470f941f48078a64304cc89d8714a63f13dc084531d83e607940b7531b8dee0bb298cc5e7057242d298bc39318694c5644380aca627021c056531183e607940b8530f95f22bdc1ca8b04a61b0244149530b8cde16c43145309867630aa983c79f03360f42982c3e507ce0bb417585bb2607005411453018dce1c5297fc03725fb17ac11452fb87ce0fa402b8248a5f31a8436252f7874e256297ac3dd0f0a247a979c5c1085e14542ac52f1905218dc36c52718dfe49c23dac7850f69315e012913318ad4bbe38e87251f6d4bb6397855f0eb94bae35084ed0d8d4a360aa817092031fc440086d891fb160c3c18813040647ec1d9928c91db02fc10681ca8fcb035448088fd11da243426187e525ad4ba610983f8a5cf065c3cd857aa5cb208c3908776a51f204c94752e381b2036c01241878312061c944c07d251146a68d483f2a5c306043c2836ca5bf0f0487252dd8e920cba96dc8130b0616aa96cc82125ad3f363f98fcd05a10f2610384e507914b5e10384eb0b594b5639c814d06354b4e1ac92cea5a30b448f087f31fc925a62c481ac915b22b44b447b7a2f21eda967c82b20fd21b61d0886ca59b2444489895312761d943f586c097a74b2c5e9858515c14b2e2c1858915b54636311918c994b15842ad8ca10b063292964c15f0ab14b1e1d091caa58b1e0c8e552c38e5e1d82090c125024207ea960c62508c54afe3f9907ea57b0f940c581faa577062c1c452b9831a11e42be52b78b2e031420d84b4993b05040b84aaf955e2adc2728c9c955f13bc2718aaea56b1ae407484d6a56706248e7c0e3239d49d60a69274a56306e408b5279878649e2446c209111947d63c491f4a3fb13ac26e8aaea0f7062c8794a9b86662a6a321d245032e47f41c446418c8216dc321486b83fe2164435907aa55f)) (q (ReplayFast.packedGroup 6 0x1b2627980df042a1b226c4c20f07f9361e34f8d9c9b03060c6b74d7d840606aa6b9c20709ca4b6a6b7c203035935ae40c92c29ad3246446190689acf1b9c16f48cf8226233a677c6110be233bc67f8d609acb0d340b94d638dea14626b0c12b1a15357e37b87269abb0aa41674d5b84ca02126acc29d0455355e2b1936f268d353e325800c99df33bc2218cea9a970a0c96f4d2f8b7608a2678c30719e134961ae90ba99d7167c2d08d25226a33aa685c1f503ce05c2684c3c30fb1340e182934299ff099497f4cf799ee17c267ec01b05dd33de0958170955f17d42f78aae99e3069c3d5903899db098c85d4cbb8e420f5a557cd250b3e168421547a384d243e236bc091052d187618f82ec8be31e8c0a5c14b0be212a469f814b0be218742e785d3094a35ca30ec5f10a3e34fc294861d1ad2113c6ca461d8be2052c24f85291a7e33b430e8d7b0896358a30ec40b100e1fd424f86d7100614ac3b981f90b3e079c2d0842b085a16dc2f7805902f2430c93182530556042c30e8aaf1b22364c6ae8cbb1a0533b62f885291a7e110c21c8d6a8297052c6644ce1840e3fe259ac2190b9e4cf22f8c14b0ffa1fd42f88b350faa1f6c2f590c319912cd666e85f102962cd46648ce10fea0ad40df918b23f20f5a670cd431a361eb469d4ca78236482c9314ca185de0e2a59accdd0be2052c69f88070fea1b64650829d0b3a33246a18d3b056a0aac2e78d1b19ea329c694848901922cd46974ca78c9a407404589272026001c862847106c6158c68993971a6532863fa80411a7e200c2ce90d919421dd469d8d471a2e1d5c654858502822cda650c04124c6088c2f6826f1a42114c65a4b358d7e24866538b348be3052c98c8cc88297052c2f8848d090e34fc6508d208be3337469f8d430b9e052c9d0892119c2147c67885f11a7e350c0a5892119c2113c6764cf199da113c6784ced8a3e33b46ca86e50a563682678c51f1ad21b942958d7699db147c2e793a119da17c667e85f11ad20864151864d08164cc42428d6699db4e8468484050b9e086432690cb118e246c2fb85f51b0d338649093a119c233f49d08d3f08724e5467f4ce58f4e1c42670c9211a7e33943718d6119c2351c67686e31ac2113c6ca86ef1a9e341c1b0888299cb248469f8ce519db4e546764ce599ca17dc2fa844f1b0d33962e78ce499db362c6b54ce5880a193410c8cec99c3193410c85cf19ca10146708cf11b2e1b94676d1712195339632682a30432173c6b485f11ade102c3d386e520a133862029351208e432a490c52d1a8e14a49d089211a16342424185a31a05248629685290bda148c0508d3f19c21d544908d9499c3200c29687f50ee6201c36c848303f2079c2d08109155e34ba490c6e50816193415182190b9e1d544908d9b266e1e9c67785f720a1329e2c28ca6997f127436f4935882e24d4056414b9a7e052c66e85291a42113c69b4cbd800e410265dc6e50f5243c2655c657053132862298439089635ec9d28cbc993703b4527c6bd09f1052e0a587a39a7e339422d8443195e4e94670414b99ee34ec52787a31976148c69f87f510061dcc0a585231936158c22d8443197e4e946be4c9b8b3e1674526c55b1941052e2ce85a1195636846ca8563193629340a5864b09ba367c24c8d8e997734ec67b8a4f0f46148c69f8cbb0ba21d546ca86e51a7e185c313800d0c3a192c9d28d9f1afe126421f8d8e997715846d0492192421d5c3aa8d58924336843ad8d5a8f4734fc6c4845b088632ec9d28d788f43139406a82070be748dc07d400d8ac610249a388e1107a23dc439800d0a0d17c62cf85a10bee17d467691351ac5052e2b186e50ba210249a388e1107a24cc47b88730e22140428385f10be617d43d087a302962482527cd3b19ee34fc3fa859f100616843b98d5f1aca35dc6b587551b02427452785631ad2110c6b08d630b8210aa527cced03ea167c401859d149e14bc84c8d4b065e05ac635830d1aad42766b5859f0b4244d46c5c4431ac5360669f8d6b08b632e26afccf71a7634fc6c08d5f0eaa34da6c3c59f0b4233bc89a8d7e9b03360469f4d5f9abe36062278da09ac3167c2ce938a9abf00bc2e98417119a24cc29785d30b3e167408e85190dc616ec38887a70f56498c2278d5f056e367a678c59f0b4217dc2fa8cf1226a36026a8c6570d2d353685386c499ef33dc66e4d0d8ac6358267bc52d276e34fc2968525276a33dc04382191a1a366c6cb8d8b1ade102c32785d3005e105c46388d111e64cd46838d51022a1bbc282800f123614f402385ef213a3602686cd3f0a5a14949da8cf7010e08640f787fd1a1a361c6c48d650ba600bc20b88c711a223cc9dc85b3277a4eec6a653bd8a4a361c2058d890b3e168408a8505001e14f4023842d1af14ee6479840b010e086499a8d071a9a04543778505001e246c29e80470bde42746bc53358ffa07bc9dc4d0d8ffa07bc3278d0d1ad2158c9a388e111ee35849dd8d4a9a1b193c2e9802f082e231c00393471a65341e37b8d0182360bc267bc7fd03de33f46808d071a16174c0178563082e231c46888cb000e23cc428892b1ac24cd467b8d0d27771bdc08d82f127734e041c453b58a5a02849da84b2a66b02243258471266a0a74934533581124cd29dbc0a109654ed61569268a76709bc8d253b18bd6) (q (ReplayFast.packedGroup 6 0x8041d2925728bd522657183ad17cd521ea438b01072630c2a43c3a5071e2c52a42c3a5074e2bcaa3bc8090ff6201c3f99476a9070e2c1e854818dee42e2a3fc08f011a07ea536c4dd14d90dd6091837505d551f602e842e9f2f1cbc20f8f970a9151ee16b9274a8f3156c5c65477a1ee09420d7c203035d51d626e8a22a8e70bc419754718ac21d8292cc1df24b151be29885390dea1c9aa36c9170a6951ae2c58576a8a70784a2950358b0a060c81a54698b164b9aa10c589284225a2a33c03d20454b5611792d4a8c7137420f94630b5951962fe863ca8c74a649174a7989d629e2a30c8010ece311488e48eb81ae1374475545f84020e941f7545d840e13942d6512b868244aaa2dc5c10b8a1aeaa2cc59b28b1425684a8227006e041aa2cc6891b29515ea2b8acf07262e9aa2bc3a5071e2b4a9ebc7fb0fe64f5aa2ac1f10215514e0f88108a7af1a249eb54518a161552a27c1df07fd51360a385588ec3203c3b0544b83d2409a3b0c2030ec1512628784730aed511e3288696a88b165c0e654438cb61b5aa20c5950fb11d861d985890e1a1d842d4543f8bfa18ea8b3d2e1074206048b3543d8bfa18e27fcc6b51ff150ee56e83ad17ad50e662285caa86f0ecc56a415d8aaa15440ae842e988b104c2078550922f104c38085ca86970d2c6228239122d50d619d80aaa8671e240c2856aa86318843138b468fc73fcc2ab47678a1643323b1c7670fc61d8a8f5c68523d550ae3868819285550be1018a5ea85b1cc405582d727a625440e9889f26854f9640c93e4a8571d842d24a7989ba29e23b0c911121e254c4a487610fce437aa0ed41d0b4d50a604a8296a3d713dc36d48eb829a23aa25fc78303061ecc25f81aa92db25b43da47b192a6252438687b091d7107c39c88eaa2ab47ac8aa5427903216b2a12c01f003603aa0d7c3b3035d1ede40c870d0f6d151e0a685468f6f16248fd83b30f6d22b61ef88aca247448c2d5542389de138c53c5421a11e16a2a0fc819172550768478d6ea83702249af47b18f621f9c3b0541980b2134a475c8eb09854686101839d234141be410906f1189505e40e85aca82b20742d24f9783b6130a6efcf971bbd504e26e93dc8d83207436085aca2570e94895541182be0cb2a07cff701e950361ad93daa817227c18d53f582464fd2a04c59723a546ce0c191b32535501e6c58ade835f16248fd908f035d219e4098866a80b10bc07282caa8072a6419b8a8ea7db023c9f654019b2e0eec81153ffa0ae0cba9fec18903260f529fdc26f217d4fe640c93d2a7ef16443ea537580c609326f8c70d26ea16b26efcdf11bca377a9fac37505e14fce2c585090a5d4fc616b9342a7df203c3868760a73b00449ce53e78936042a5ded3e7177a0ccc5e453ed836a032a9eec20927b94fa69f48b42a46b48d42d653eb86f20a629f4c41f16894f9e19b834117714f9610193d2a7c7070c29c53e1877a0bc29efc1f1020944ae895906d11894f76410925311894f6e10a907ea7b3007c06553d78b2a1f529eac1210a314f4e2b0887ba75216b23b2c23926e102be425887a81571cc43b24003815e000c05553d180b243a29e7c4e51799445e88b85aca79b037416553bda77a2d2a360c91312761b025e1d3cd074e0e3c5e153cd977e0e6c5e553bfa77e2d1a9e5c1df03d604129e4c11f05dd4f1e10681c4a78b016421753c382460bba9e0c4cb1bd14efe3108b48a77b0e9c59d53bb8082088a67ec1111acd0c7e18f8cfd26c544d62769134a68b10249a2517389be45ca804c2a320110b9e2e482e6a6a717449a94ce58baa33929dcc031082d21862ea8860a58b160c96247e589c21f92925c4e7249525a610189688c871e6c321510183c244028c9c39f23254ede27b91d690cf0e6c4335171840645c26d0c2071b4136062c28d80a76b00bc20b53618bae40727e6c0e51f9948f61df923ca373165c8dc519f8b2a467a883c205220d489e1da9226a333137c8cc48a5840e229213fc2a304fd3786416907e82b7056c6f0425784ae4d829b8c15326e14b861d092e0a573164c95c51e38402478a8fdc20323f5465e2c89196a427164c90950cb880a432a44ac2191129231641088c4a12f00dc84b414b8256052a9cac1df03d604229c5c3cf07ae062c1c553778bda430a13fc0870c9a09fa948c74b25214dbe2fe85ff101548fe2c7923ea6871cc418c533d8bc209da99ac28326f54cc6048808d059d4bce2d59299098548fe284923ea12f09cc84b523f831a15ea64ec20b19393ed62e185bd0c713e86030842c9f3707a40f081c69f2b006c0ac92f29bdf19642404aad89d613a426e8aac9bd318142174de380ba07ea6f0c23f065937767838dbf01e6380a6edcddb1bba37bc2238de89bbb376c6f18ddd087e37826edcddb1bde3e546f44ddb9bc6376a7cacdef08b23e526f4cde91f4137be226845308763ed26f4c45908823e6a6f1cde91bde10e46f14de9889610d46f443f184e60fc291bd27105e1479e2d080df03f545c62c285a89ad715746b551358d3e035446088bf10b223bc49d923ea1e342dc138909da6321b6a84cc3c7250d3fe635885ca9b43034c2778d9fa556428a6cdc2031042479a1edc82107b5293e06a84e70d3e130a337d0410c9612dc527866e9b2f024414c4d958fe61fec3ea4d9190461dca6c5c82b26ed) (ReplayFast.packedGroup 6 0x51263c99448ab231e441c5558f840a3f8e1d58fe2828b04f40a29132ab1b1cf439d85ca8d2313b440f890910b64baa33fc67f0d21562e41491370e761c643ba4c3f855a30fa8d4c2052351462610280d5103e1a7c2739188ab130d547e155878e7e1dcaac2d36711b641028d4d1a901f556063a087649ad72074ac04cd590320d0466a8d6aab07208c3ea475d902e13bcac089111226254c49d875d0fd61b1aac0c20709de16b2abfc671110e000aabec7d3038d55ee39f85568a2f145c2bf55798d42034c93e5577aa1236fc78e84531dbd5426a84845b089e36d2abac655090155ce215949f2ae31824405556fa6de18e2ab6d26926fe1f52ab5c0f31c1555a613790baaacf3c8417e8ea2927343240e3400d8dca00322afc55f1271559658182d10d72527a0c4c13f02720fa489981fb0312481aab1c0252266015c1685561882210342594d638a72358c298555f840a3f8a89ac205103e44d47f154ff902e53fa7cbc697096524e634f88170c421b1c49c893f11fe3e5aaaed1a901f1556e0a9816e9f2f23bc7cb5559aaa61342a3ec5c128f9555e2db85bf0d2d5556042805300b2135aa72c14f02a65392aa9c43100ba21f266bcbc3174e335c5da555180b20212aa7c3cb2a9b1a543ee51b3878a428218cc1ff076a029c8d941d7917a22e445088ab03ae0c62923c3c7248d552e3fd87ef0db154062ca87dca7ff205c274950082bf057c948903726ea4ffaaa4c0c90399551e7e78ec8a4a7206c10490690ac2494aaa2c6310c56420aaa1c153065d5506477889099df18b43199082826f33bc69f413190521b7a002c137000a04c2a9fc6010c794e3e40e938eaa7b06940d48e2c9cb339647035533881e54caa9dc81d1026325aa9ccec31da210e476255378c4a1b0a430c02d10c151463a19450a45f1a9c9174f958e863e523b3c7430ecd50463a59410a6eb18349ba52b98f2e4ae283dc3c320f549be941926ea4fb13b493e5239a50648e2a9acebd1d5e10e47585505aa0a505aa99c6050b9554c6a7c87590eb63caaa0ac037282954be2fe85df0c7954b602c8de8aa5718943604575813615d40cc54158bce089a6a6c81d1a9a5052125c607049545be327916f1129454e40e91530d8952962fe85e10c7950fe2f0943e8d77181426586ba9ed73daca52552984224f7c0b854fba9f60a9aa93c20904062b12a92cebd1d5e114c6d854fba29253ea99cc08b2671548e0159378aa4312943ea551f8dca1c5aa86d50d1db6547c6da550daa1a547c21a8db6aa1b54346dd551f8882113476b551d9dde3b7c21d8dbeaa37546c22b84491b69546e6dd951988a23b6a840d0811e0d545e7778dbf088e3c72a8ac2032839544ea898dbb1e16114c76d5513aa26112c22c8db4aa27370c2268ee2aa23515492c810b23ce51f29c6c81d271951e62b09478a10336fc2268ede899f133c840550f9fde05da4b0c64d0546021c4b080a8aa1b10ec775550baa16543477984371dc55436221844f1dad542e7778edf08723c726f2cddf1bca54266e184511dc5379622d8de51b6910fea84843f1dc610d477955099db63bac21c8f0a9f8b39e41518ed2853f0a7c7e28e88aa0f17548025505903a334aa81c81b29be0fcaa80d4170c42334aa7fc6210d8d240e400860502ba527a459c8b3120535f60c185851af953f640f83f2a9f7207c362443f887e112c76b50a7a14e1b0aa7cceb91e3a1d5c7904317903a0c5aa7bc209104216b4a7ad06d111953ce8a482a6a9e3030425754ef824e14d2a76c7830306161c2b554eb823a1c0a831d1fb20c627e2a74d4e9072a0eb458b54e9966e0e4c63f53c387124f0c1c254398ece50e26f8c8191be1445e40c855d222e35aaa73d4d91555539617785c91fdd538e0f481f1013e3fba9a1d34303af075c1b654e1a2f2437aa6fc9570ec54fbe4ab93eea9bb2aac1d98a8ea9a30e9ca6854cf87961fec3f9859b299d5366a6c8a5f07422a72a6dc39907362c92a6cc395075a2972a6bcc41066e3182a6ac583163d534e10485aca99b0f1ca6654d1873631d2348c6910b95533e34a87daa95b127c3ed514b9012201ca56914b04a1533634a8856a81f0f1c34a859510ad500ea0785aa90f72064397855d10f52fbe1a0833b17b52aa61998bee95372a6ca018aa895372a6c1a0833b15152a6e54d806ca997204c97954c9840e206427593d2a98f531c1d383ad14b5531e53283a5152d531626e8ab0a987192c82854c18b1652fe28c8534a97b047429754bba0fe078419651bf8ff61fcc8df54b98dea42e2343c6330d0e1b6a4b6c58912d952de144809ea96b09bc132832c86d70dbc1b587e705f21d7291ad23508c50fbe40d83eea967037c26954b1a90e30f463a8399164152be2c28c90a95b017ca3b54ab8a1a1552a54caff0b062c127b5cf6b089e116c6e84f6b9ed611446ec54a787663262a52cf871ed2114c6eb54a38bbe50f2082c20d017a0412a50c01f05e1527e302842aa7bf07849ef4f3585f63cd2723cf4d1c8e0bfc797549d8ff61fcc38e87d6988b2c942c28c9285cf056c17347e3988a1f8aa4dc9e914661c3451c5499871e0e941d38b18a8ab0784a2a546d8dee51b2a4ac5612929525e06081069657156c59554958ab6291aa49c2bb070e0a6aa48c55b1915523e62a83ad160152363928d94a9170e941d38b36a4af))))) (q (q (q (ReplayFast.packedGroup 6 0x46acb495695882615842ad8a332b622892b49d1fb2d23165451c568f942a065c51589e9293623f2b45c9a52cfe288c4c3917309ca081c01080171396032c053968b25e228cc40c85ab2d1b244c7fa83c8ad17261c00e8017137a02140398da4ad134da4515568794664ffe2b093fea2e728c4b3f8a23130e1034207841322e6019c27c91991bb62894ad88fb4a2e728c440e8987146259fc51184e701aa081c07d8ff5122645cc6b547b587421ed2b42ca2b2b8b104420995c4ad07164cb3b567f8d7259fab40ca150f06065c5155219945659dc4d247e5883e48642ad87e4acff103c20880e909b159f620995b0acf709cc8ae56798d5a1342b3bc18d250559d627884d0a4670f2491989408fbf03a43ef4fd19fa244fab39d39f20ae048c81356718b6e1704315935ea2e3060410188190aba45c4488890d121e254c455908d20ce06ac17b92c385fe4b0ab37c355052159b67f4927aacd72d045a48341167559a610592bca9330eb49875317a61e526498b5667842620b4b32c34d20fd598e27895a2acc31a348a3565f89f212b2b2ec2150801596e27596598ac20d049ee5141877e45022d7c5af08dd595e304874b265d02ae39880aaa96f064ca5b5655903a18842b09234aca7080c2c29122aca31584313923489eb037c27a8108a397162410191caac9f182439f932e8ae715cc29b564d8d5a54b2937c211276d194e2c5926e8ca31944329880aac5b58b41ff4cab8d5e58aa4fbc6930d02172a162c2c513ee32aab25c3a914c959263f8907eac8f1d0497253cf90461dea6bad3cf14f50fde2dc8d7486f70dec1fb880aac8b049c81b56438a1a14c2b20c1592c4952ae39f94aa8e3f20043f9877a88ff038c23f47198e321c7c2e550db878a436ab1fc4ef10cd58f623a887cac7711d43314189841606240b95639876631e2b1bc3d105754f8e9d393e2ac6b0aa486c563385524feab18c26f25fd58be2ca8538ac5b078c168562b904a1b7aa60d4c10a7156e637a95b8a00f0aac36b4cfb8fe2200436f428186c633ec140447f88fe21f244ad339200e2252b14d0572085589e06f86ad09ea21f2b12c73f0aa9588e3c196218306241a8ccc0d50ab6466494c8d6aac3f080c2c285aa8567195c1598d96ac3b0cf460f52c189d2505c48888d509d24b02a13c207284d586e1ef8731124558660a98674853f0e3414f90d6a69b4d347d256179e5a382c1518e8aac2b084caad542d8c4250b2b09c28b0f320e2ab08c4c51f41583e26295a2ac1b17042dd8638ac171d04ac45609a00611c2b03c35725d147061c991c0a0030a843399001218906b60c083a103595816356842509ad573641595cc920f080c2c295a9120e15aa860d0c10e4d4c3e987949929b62c3aabec3e503ca07b41f182b7079a55f41e74cad861a0bd465652778b3e49dab01c63f228d58062e085bb0c7d57fe06e931f841a02fc98f54698a1251a2ae9d27105e51cde1d2806c8e6722ac2c48785030227e41d092f50f6a40ac4b487330e6e4022ad9c20f2ba54c863728113264114460c885110af14e8e73b8e9706c63ab20eac5e3274503f601a95b281ef03dc0ea80fca85b158440e84e928591c2e38586690f5d57f62d589070ad957ee35684f10dbd57e641683faabef13948fd55f58f22215aaf9c3c72b5d43c68788106abe320b49ed50a789de429c85155ef87360c226c4c82b1b1157b61a29068abd71fec40387f326de41f2669c6a1103a35ac2778cd284bb07fc12e42df822a0b7aaf4c62f0c6a172aabac4ad2aea12d27e0c5d70ba617647e055e78b7e16e431d55e5a5224dd4a0855e38c6e20a41a9877aa8171d047e153d396d207129afd11d0db108d69af823492a30bd460e41d3805a068c05640ab8ac22064313833d045e02ac9e9895103a6502aaf0d53d1be6069c6fd55df83f2079c2d0810915595776443931292b308640438830913f129c36e47b1902a0d044ac88bd0f6222ea44ec7211b21141e372850686130cdc16b87850e1a227c44e8308a0970d5c8255343905a1b6244fc89f11564d0a947c58904064a3a836cd6b20da53f2aedc7230e36172aaecd11d0dbd575e300842aabab164492255c9832a5722adac0332b69574e1e291c4aba3082c0b8523b8a3e43321f7c7b324760fbaae7c47323fd36261a78d88ab9b0d6c1fd495792ae1d7aae5c6b50846135aadcc4110bc656e2ae4c191004951ae23c946aab8f11cc43e551183d615fa911c2112a21313e26884d30ff6313a0cbc197244557162c69368ab871e4c3cb85caab831ab443e55bfa87a18e430084d6ab7b17fc3a185caab770a7480755b98caa172a9a9c30526a556de4149586ab6b024c01255b3823a0092ad8c73f21990b7e37782deaa9f166caa755af904e0fea876c07721d911c63258470a01f011480755ada04a425c2f092632b5709c40ba525fa82e497c2a455a9903a16aa8b7c21922dd41be104906e9ab700dc02b8d5aab4f0f9c3a0880aa43f1ca4400831b045a0b4233dc67b243d568e03195a2ab4b18c431585ca9f973f2c1285039834a40e2ad1c60d085d4a763a3855686f70dec94e559b8d5e40a4acd82ccab4316fc2dc863eab3f10dc6db559d8032038412790288dfb1bf437c880aab37038414c559984e24092acbc603049d1bc637986f110155656135911eab2707fc1da80a70359) (ReplayFast.packedGroup 6 0x47ec4898ff523b91a9689892250802029c0cd8021002e032c0ff85812cfe16f42e386970d4a38243358a4101aa139c6cf46a5814e28f49578a528c2b45cc25d86a50802066c16488272cfe47e4413913d0f3e16041c683bd0b225a8430a89d3149628f405383c9230a360230ac1ff080620741a490a312ea27344e889c91366243406a869f1b0e060c3c483dd123e454c30d861511d2241c37494c28e67209c8b042c98042171c1648de12bf2078c1de82990c310b2641385c9004600842e382c906960bbca01829912d218643e992108593209c01085c70822104c39983ff077a1f0414c82c92a221862399c6af07d2078c0f396932052202c19291048d4b491c8b944018b0200742e1840f082610044bb82030d4a263c416897913f62604399897f1312451c308897d132657cc1e38331238a078c814826b049e4b241a7898b10f626424bec82d12fe27ec4c0886712f9262610186650d164b1c4c9497f89b641c24bcc0170b7a08aa352c6a51b162642399c41108261dfc3c287891326263441383c7289e15fa352c6a513020f7440e8581080225dc101967f1312138c2d5890f1292423448a890d0d3e0af4201899f12f20d2c4bf87330e62264c49185910f122632352c81d0b0210044bb82032cfe262427185ab122a1a7c352899f12f20d2cb0d897e933f188c9c746a5882610440cb898d0f0616544c94401acfe26242c08411082610044bf83df0d4a264440c8731133e263c34f84e313de243448f877f26ca26343c1859b132527be40c85610b49267e41690ab1fca44fc4f78992915b56cc7f2959a8d4b083c969969c8803083c352840113211a964be840f08264b244c5872f0aba20641a589792cfe26241a19667131e138c31193a90b4912ee8b986a5133e599c4bf89f51b162644398899f103259fc4c485c90046103c20890ab2d1e25dc4c6858524620e349f083bd12fa260416b88ad1e7a12ec79f49f5933e20b489e89931b1626442de801713de27ec11549ef871a25fc4c0830912f9267eb3f899f13223ed44c786211312137c27c85611f7d267e4c7967f1312137c2078411082659f44c5841f133e25dc27c8fb31f5a3ec42b18589131a4da44c9499facfe00742de840d0b86005c207820f25a613e4042863d1bb51a968b986a5215627bc1ab899e935716f42e3840d08220f144d549ef933e59dc1f485c9003a00842e385c313de1abc41695b31fca0a643ce959b059e093c192915093df59fc898840d08220324b2f499f841e0fe41078de10b9216f42e3840d0822104c1e2899f0e4e14dc4d5c1bf1f2d267e10792ce92d3451c135959a8d4b45cc4fa8021002e032c528967f133e1a94050840d082225a44f789ab2d321a5427c84aa93df45cc4fa8021002e032c4cf86a52cfe5a8c4d584f91e1126ae6c589ee92d359fcb5189fb135625a2528d69b055e5a7a4f7c5bd0b8620b4346960292d307fc4b481ad255e285a4b4d08d121e47ea352c9fb014259fcb5186a512d2491c5104969a3f6243c84691ab12d23604b4646a5acfe5a8c1a581ff03021a944f7839914a216146c0886910ca4234455890f252e16ac50788190d5e1a349788a1094a31044209924714a247e43f7857693df35bc2c28a012d1e27ba6b7cd6f23570e34b034d6f830207fc6b7908d121e16ac40691f88d4b060414e840323560e848fd906310ce21a410c86a4ad47103420884db09561a34b50c4e509de28f24cfc021002e27d406596a113f60d2c4ce899f2d46362c4d756a3a48e26c4af7899aad4359fc4d38021002e27d406585bd081a170c20896a1095613e441691471b1618fab50c0a10cca1a3492589ac93eb27d4b4e569f8822104c941857703d61fec167569d8b7a005c114569b8822104c941857703be1fbc1ff56998b0a2942b49c0210b8e1fec3c88299059d0b26011801d0042171c2e1959b05320664127861903c607e40f8907f064a0b22b47c41108264da2b46ca1b02f64a0a4fac40d082212cc4fa92250b7a171cb4649f5ad1e103420889fb2d265584256868d09b626b450e8a5310ce27d2b4bd1fb10ce1a92b49c6952ac15a3eb3f86bd081a1044b2f568d8d2e5a2641391f8a807209c1de944f21e546ae4fd91aa935716242c189aaa3570d2c2c4899b133e26742c195ef135626bc94181df25a545ce8d586af22e523a68ef88e920ed4a6e0aa8552a433103c20987310e5e281c9648a24a39709e483151aba2e6261cb3f8a2301aa10342088413040e13948d591cb09660284b4689cb0192269494d8a39102648642c49403121e01cc84689bd035a4bc4b47529bad2a1044209929b0b0a5a22b46d173082210348d589872cfe288c27291cb0966008400b829d01965a2e2068413028214c294dc4e5040e5a342d351cb840e19943468689139628e44099219121e25248e589a52cee28ac2c1929aa39716248e55219a3f64b6c90c549bacee28aa8d5d67f1446261c8b984e5040e16048d586650d1a1a244e58a39102616ac4878949239626942c98a2b25374a6c1d889e8a397081c40985ab121e42342088413076a564c18c91cb02f628ac3bf857ea357165c8b985812d162694b3f8a23130e1394206840f2356019c03989bd1bca4bc42ca8a39293609e413382cca93717242de879f20c62854141872729363a2a8d5c987040e59fc51184e5134a)) (q (ReplayFast.packedGroup 6 0x165c0e18665102600744ec95610142073c4c380d303a3081c95585aa839f02f405f89a48387204c05e89a5039e00744ec83e1038612e425d96771456160c2a19219146659f451285c30f5e259448a88b70b5616940e8853f0ad5170e25d80bd134a10342098705028214da2a1c813081a104c48f895d0f5e1c1429744b9897228c426d9475097b103c2089678897312e425dc0bd0b2e269225cc6bd017a2694b3b8a2b0b0612e425d879f017a2694b3b8a2b0b06083440981cf0b7a171c2068411017e12cc34b90e32d2a28544f485a5073645ea25dc40f0822136c27194b3144512e600e89d90d42261c200c20709de454a164c15511d1073e20884130f0a5a0205ec1c3017a28cc4079219003a27641f084110826080c2c496950b52243448a892325ea5a020e1c01d13b2103c20886990d421a9c5189675144502f60e188130b1202f451587832d2a060cb3e8a25040600744ec83e10b5240d4486814d120a281c2b587412b12150c897891f2bc61a8451841c3803a2764207841101a6035c4c38a2309e652ca05ec40f0822104c0cb858b0aee4a0c3fd81eb09b2288c50a83a10b12066c3cf840f082227a41e888671ee212e47bc401d8592070c00e89e903860b2400e967f1446137416480bd038600744d284130822073c0cb8a2b030628e440983b30406161c89188fd02561c1488841cf859202f40e1801d142a28e44d2967f144600842e3840d0822219c26d84e3146246c414c868d29e100762e4802312f227ec17880dd003a16f420685c30826362c18487270802093c9e682d10fe642849ed82af039e05ac29a440181ba47e4b03920d0fe60abc8d341c3817a0b240e195c5250e0ef401085c721320a648d3880701ba478441393db042a0fa401185c3033207ec8fc901e83875a1405e89a50406070c332967f14460b2406e840109ba5a543448a310d3e54ac4de84a92419100605e89a5038659fc51182c9030616141018665081a103c20984dd2d2a169c4868913123224ec25d868914621a7c40e86c1080218547d18d6d1f32159425e841f123e21bc5128729289918562c2840f08a610e40418de68977161410196950b4e24344828665081a103c2088f9d1f5e3ee483b84390fd23eec36086d11461070e0e189cb017a2694101840d08221654ab0968f0956028451584db0b0a060cb4a941d075e27a2200ca31137a189436341c38592103420880c1020b165425940bd859202f416e80bd0d2a070a05ec2c9020a070c8f884db2cfe288c51c840114621a7cb418a2b017a19942c196951a9902f616481c3017a165cab04401abfe0b2216ec40d082202fc2cd84b2838744c416480dd017e4832082c20d01ba172401185bd0042171c20684132156070c08292d105ba0bbc882840125a60a6439391b1234e1fcc25d913e85bb04140e190ab0b9216f401085c7081a104c1a5965d0e4e0b741dd8299236212ee4d5853685bb0374010810525a2083400e85c70b860ffc1fc87f326c6469c2008298820b170c86d834d0209070e2de80170d4603742e480230042171c2e182ef020a4b442008299234e1fcc9ed913f0f46070c0e7410581ba46cc08290db0fe61e8c16842c9a2e612ec16e86150b2e0b22200c3bb1fa10b26b4e835708020b244d6967f134e139c4cd85810b7a005c35289b12be608aa352c413042641fc96983f90fe226bc1c683372856157486689a885930c2c16486a5244a2652352c82d0d5e171c10795b31fca3784acd910504d632fc4b442c9905a00742e385c304a6093c456801d0b86094c1279029080259fc4d3899b09ca078c8e2838d1bc20cc40f885811b1626bc352942b1362491c16446a5881e104c2ae85531351185616e9173097610042c085bd002e185435286e90fa60f1411548a3864a093a3e9c5bd002e08ac10785c9004627ec1ff82f10fa620acad988a3069a283a451d0a3121e25241a68a13140628443c2839b21bd1f4e18489e08dd3436c4bc46a58b7a005c4ce86a3869608a230ac8272156267410996648807083c96942dda2e612ec30a86a513f61004b3f82dd01aa290450b8d8b080627acaf78a3e85bb59fc35289fb0802160416e84038b0217240118d8b05e20c245048a1114262784501880f0e1a1e141d087b312ca24542c58d7314190c26109834d02a6592419542ddacfe27ec00e85c30822104c18583df05ba05ec0c181811436288450b857f1b161dfc3f787fb13c6287c8fc913d0766203c39890df066e1c34127896312ba0b344a9891f05621d7c34f8611228e287216ec9fb03fe59fc37489191b160b740a3814d08060c243e9969c8613362c1d086a3061257dc4f546a3abee28fa201c40f0826154c50c42dd8b9216f439383df107e077443288a311620b7451089e3076606ac095911085bb0b745008a55066e4fc216ec96707be59fc15e84030f0a0e840d689f925c20b5c16e89eb00da203c39887b520561fb435190088dd30f7c4fd81ff2cfe21bc0a3814d0dd25a72474c40f0826154a374c6e90fa7103c2098a4911d247e2374c40f082648948fc96a10fe215644f6886714311a9620081ff2cfe103c20986a5139a275406a86e90696271c1ef84e523f624343e9883f028e05348fc89cf11d31fc42ac47d38822104c0c1818113a2065c4e446e988021a944ea89b32cfe273406a81ff09ca) (q (ReplayFast.packedGroup 6 0x170e35085c2897f1cc425f43fb87d60fea4e9d3192af9274640495ea939f1e3c9fb49cd841241b23d7c55b0f5d272e41094d29393039cb0249c7869a58524dec15121d9145e10294fc8323064428b49b3904254ea358c58b289111fe358847e9363005c89949af8406448a4b6c81312d926b62e0946c9357162c91c49a9866254c2173c74505cd06f62ad81bc934f0abca0049a584324d124cfc38f29b5181e303914a9037206ca1a499d8b064762336c5d70cd9266e06f887c9093207442449958b0a41da4c9c18d0b1e474a4c8c20b2515263e017931286b30d640e1498d841e49fa4c5c2d71d4926260aa957a930f161405d4981ab220f324bfc8152b1d25f606a91a892f3162405d49778c4a21ba4bac3450c4621ba4b4c3952abd259e275925292cb20848d445bd8b7a4b62136c60304da43e24b1c3870706197c36b495d8d9a1b4c3784907960623b6b2b8fc291d720043f9877291d31cf430748c58072021245bc0170f2a1e64ad248ad915a111422b8fb2915b37b421e8de6914f578489448998742310244bce171f020694725488f8a1256c2437c81f1981212610384ef2491210e2238f4e907f0d64af947d3905259823d7c6a711d51e8e414940c883f208420f46ef9b9a10e46e746e98876114c7aa46c18da23792352c4d909f11a8e41486370ee9185600393388b9353d496c45c78ff61f622decff7121115963a0832c8ab3084c1a68827077a0ff2099cc330265150e10581c48a7f0e9c03644c1868a494a25fc627067a532220fcd6929a5104e1cc858522e1104641393da881b0e9c1a088c487df081c8ba42c98d424ffa0dec6a728c5035e31284e920e9008e1d09124802f035c1648016803b0cd496a40178ab6007400b840d0822104c4d4852f0a621c1409589ed040652543908a490b12204c1d984bf1486065c50c8d0722ce44b416b8a0a803b5a2c00bc2c90ab6005c00e8d8b2929005e00b80a10b0227b44108023148e0d040de89a907de495c30a8a48837b17242de81c10b32150a011c9ed002e16042e48023037a12f41778a0b083e0e3c1d28a1920f626a225ec3552c8d06f64f685810b92008c208841314920e9c25e8a3b083e282c89682f1032e290c0de84c1135106f60e081bd2cdd107e25e8a3b0666137483743ef874e1c341a0881b0822104c100925707de05ec0c1877f0afe290a08ac6ef0229103e10581c5004307a40b94017802e0b242ad8558802f0b2420794950b92008c17785bd002e08a401083530e825394b0594b504ce05d42958778881f0b24352840f0d465734896801d0ab615944f6440f8592525420f85bd002e08ac16486a50b8e103c2ad8a48881f1a942de80170456107c2e3853f0766103a29fca010a7e103a2e3c8230e4244843c882ad0fad103e2de801704520d74207441f8d4a1a8c2de8017045257341ae801d081e0e9420f440f881a103c2e38f428d4b16f400b822b05520adc114838d0b92008c20684130d460d746c586a50a6a1de40a083f104ce42f4a0582ef017a0e2c2ca83d08d4b362c00e85bd002e08a41ae8581081e1044295922d02ea0fc438f92f10176136c2688aac8d470b24a4a46158306163452145c7889e10dc2288f7307e2374a29fc38d075a14fa2e1c81f0d8d15961998a0a8ab3165c4d445438e4e444225ec40f082212f44c594b309b602ea25ec8a50176291426d84bc88d311a4aaf44c189ba0eb441082030306448c2d5812b121e44444a48705098114feae6801c89871d043bb44c18f0620543d944bb83de202a25cc897114e0d1a194c74106510b863bc806c822b04541b182e11132431206bc5bd002e08a406b8273081a103ca85441f8726278a1fdd499262d0c5e81d857685bb0524277922084f721244218074839f204ca1041c390560fea0c2c5350fa214c20a3c52b0965035e206840f2a3902f63fc87ef0eed02ae3fc87d6803b02f451c9685003a27640e78a2301ae1a9c0c289a5040602ac26d969503860f842078413030616142d3890d11ce48bc41f841f028e289427b855914621cfcb4341cf815613cc0e141858156070c0c284f31445061605e8a39038606148738a14830b00744ec80d70d4e02f451c80ab09b6070c27b82dd1462199434a881d139609ec44782c08157103c0e184112966288c26e801d13b2035c3539695017a28e41f0840d082657140c281cf145626942c282030b4e2434473883f098613040a3841f144a4b242ac8a070e521cfc51988190156247c4de8565010637ac21d8f9e839f5714010840d0b3602fcaba4185817a28e4ae28a2b038605ec0c18185134a28542cd83c311d9070e05e8a39062e5a3c51581cf014200740e18a3113b2261c06980210b8e081c25d8da101f2161442989a5212203248578297139609ec25c4317839e02840e18a31130e00744ec85811b41073e0e78316897349e450a4317930e12ec103801d13b2070c51886a12ac21994b4a8316839f02f4b4841c3817a28e43448825130e103420885952d1e55842558a2b0142136c278820714465a540e189a503061614a0e838d0fb61e4450a839913d1070e0508987017a28e400e89d90042171c0648297139649e4919827b142902f60e184b9017a26942c085832935070e0e18665081a104426d84bb130e073c25744bb89b613bc2728a31097a288a25cc0bd134a) (ReplayFast.packedGroup 6 0x46424f7c04f2b4d263e027903e92bf013c9b74879809e49c2431c04f256120ce02792bc8243013c090480b809e280a403c04f22c9200e027895e8ffb013c87b47f5809e426a370c04f13dd1a1e02790308c77013c832461d809e1b8208bc04f022d174e027880a83f7013c0fd45a184163e6c0b9459f809e1bf49ea453d94421dda0e9c04f0b0e10ba027c04f03a635842cf85a1086a11249be8d7e8a0b0a7484b41d39a6e074c2828d3f089e013a282c04f1ac233dc69d85a127a235ec2e98ccf090a12746bc8d830112432c02785d7005e35842d088d1119621444959097053a02a464d904e83f30eb483741d3886e013e67b8d3b1a42128c69081f9100e1fd436e8cf71a76348402784a503f2577a027cd2103f2363c027861d1b19013e0e98d2103f2364c3728cf71a7612946688d61274a35ec29e852919c6044c016804f0a09187667b851b1a7517c62e085bb0c79174e67b849f1a75013e089804f10c516760c19652861716ec31d42b18aba01b20fac6e7061a33f480d935283df0aac91586d683cf19e436e414b84e242ea027c14b009e3fcc66e81ef203e167c2ce8d471a264e1c699840b0dca079c65a826f07e258cc85d93831a7e0ac46a141e782963fcc0fa81e700ce05c2158c2b1155e2cd467a42b1918e174c69041f999ee125c69d41ef99ee34ec2958d0b0295074e6908cf70a4e34ea09bc5e30561013e80f8cf71a76345c027851d272e354a027d01f1a26345c0a58ff30ffa07bc68d81370712074c1f882710bc242ec8128229195e0a740088015007a40ec9cf8d8519ce366466c8d0f198635dc203804f0226068c4ac8847131d074e68b814b20ee1ff40f781370712345c67b8d3b03a6403c25284a30575074e69f81d31986114c6bb41d38296200c37b85eb0c3904de68d8d1702963fcc0fc90031a8e1bdcb1885eb026e401c664814b2c62094c65a81371a7e2abc2f893a10d0e34a40448409005a085c37b8d33022620cc4188879108e4a8c18582ef002a436414e81d2a00f085c2f88d3f274242ec1148caf002a0bbc1858cb51a663324694868704ae102c089941aa007052c7f990348c3b4e7c30e82ed002a4dc411441f9807a052c40381f9055608ac85b85b904c60b448034d17a0060c1c68d414b8296345a685d6311a15407e801907b203d420e13b90baa03f04ac80f507ba0060bfc6b09077ac62351a6b0cd61200540d61f88d0aa00733740a58ff31a2d052e0a583f1066207d40f3817682970cc40fa814b200533de81a814b19ee407a838c30500d9355e00388f31aad337e2c4858315fd32e62f0826702f132be65c8031005632ba65cccdf005232e2836c3f102dd411618682dea077167c2d08601086540d60f38cf703ea0fc40bb501f83ea400e0f38172913f126c44f4ff98c0618f27f9d20902953fc613585e1223d0ac632b87cf05621a5a7f7cbaf0b062ed2283c4710016141a7f2c64d20a12986532858314c133de0fa8fe504de079c1388cf68ba7174c9dc4fe59fca48242f085810b3e167485d8229002a358a7f2c14b0b02167c2ce90bb0a72358c2f593029fa31dbc320472f81aa1a7c3359144831308242ae872f031133ae00c808494a70d6c9724a39841253ea343c04d009e33aa2b9c5950e42444a2b8c5710ae519ee34389f514721b74316867a8a8f1ce42a349ab831a26ac20d8a529f7f19e434285ca8e2f19f43478a2085031b9c2ea87a90c9a1c5c4a19013021a0a02073c0e301ce282a7ddc5d90f4e41144aa4fb98bba1dbc6af4fb7a0be065a79fc8bf1276204435084ef1e7e1b1a7dac0a725593ece0c68fac9f63362c0364faf8e7e1dda7d6c0c928113e8e19b942c9f3f082c8e9814100413e7610380f89f3320743634f9781a635327aaccf920064cb279fc20701a6230448a88591ad6116c07d4f3da11a564a725c9e902e1378e2ed86968b0f01846f143198b0e0c626f6c81d238537ae1a0820510dd083610680bf0b2e28c40e34297813a198414b4de78416440c0e24d9f81ce00926b9c58f031a26426b7c0bf278d35b628492a50b1a512a6b4c183040657f26a6c4ef040e45da677c06500490df61be83d091f323e44974cc18db232fe40087f30ee9315e1e581cc98671bdc2f5939f05da005411c8228984f0aa48074b698c0a55c252ac5130dee04a2529c597031a26ac23980c5095906261a093ef25ed005e00b81888e33005c38c49f7802e27da33fc0170cfd294600b96709497005c94240fd802e03f2524c0172bd1291e00b95da948b005cada4a43802e570a520c0172b7928fe00b935e947b005cae44a3b802e4f4a51cc0172bb128ce00b9562828b005c0a24a31802e2da2515c01719dd289600b95449447005cac54a21802e563203fc01700fd287e00b95a48cf7005c33d4a1d802e543a50dc01729c5286600b8c26942f005c7fc4a15802e4bba509c0172511061e00b81869423005c62b4a0f802e4b8a506c017240d282e00b92a69413005c7db4a07802e4402501c01721d5280600b916893f3005c89b49f5802e44724b9c01712e527be00b909e93db005c84149eb802e3fc24f4c0171fdd278e00b8ff2804b005c01245cb802e172a4f0c62125d9276600b90310cbe576a496c6e526a224b467249d58ff61b7a25dc1ed097525b6101896c935b16ec4d641cf8406073a4b4c81512d1)))) (q (q (ReplayFast.packedGroup 6 0x520479c52abab0e1484b1252a7947a15e24f5c1e9013e27aa94fd27115f20eac582529d87220ea457b517d902645f2947c45b1b6d4a2e2b0855b18ce0ce464552898e8e183a5b8c3e503f5161e5b8858680c301840aa8432a50f1fc49b54117822e048429a52859a264552080c033020149f64f48025022e05ca58cc52909612c3e93e8b19161e0e7c59252839d8611446d9527790521dcc40288290ee656dc3fc8c9a8b0f161c03683452c39435e2298dc49f8b37e475f82a51d590a7e14f8fc521ad488e2ff874ca1bf567414a4b1987220eac58c42b385664a0c25384f724ee437ca8992232a194a0e27b82b3053a1b6c93fc63321690ace27b829d020e09cc159527d87520ed41ce8c78a44718b4911527789ee0a7484b82b3a15a1b6a048c2b3012149c61d183af07622c92730cf1d08963b7a2f7c5ef0bee17d42178e60a4af39dc75f82a31bf13fae2f390b49e8311547714e578656495c3f888011fd5390e72b82f9060a390a72bce5705ee3d0292bc745065537861098de0a4931d149075239ab32425c98e523783e24084168522da45a0d7a919c09927d50dee1f4837b0026006400f9597149548b694f9028a453498c0ba432f8e8a0cba88cc81922324b5a90dc18b079d48661078de0a423198c2e55207940e43d28f8cd2920f147ae2e59203141d41f64af907ca3bb284c5079142a38b17743de8cb4a3870e2c3ca90f8a36717743788726a357178493151a7a67a430a8c8cb2315f20cdc58351858de21bf429a4921924216242c18b2ea2f720043f98776a2ef1e543cc8a48a2e717848615171ac8a410a88ec601253918ee31d911ca2d3198c520514b8ff2452a8b3ca210ee51d0e41287430ba545962789055045545862c494d4a2a3194434b5139a2721dd43a08250a297198c3a251458ca21e72894c8250db127e60dc91288e872da4218874313f144fe23b887c998320a466049d58fde275289ec293052a004c2dc822aa253498c0d99128a27758a481b5137a4d205d2899c04f086144c63fc8377065d093e02d824e94670064519512f81ca282c0b851298b6e074a892c0331405448e35783e9105228842e9512183c607ac9cd511d8f2a172a519c0111465444693b87470b9537c639883371be144162e28298a203469c3f993daa1f31e642e550f79046273a1e9c49b28a90de61bc81b507a51d163a487450b9543b61f4828f06f227a40fd4f659486374e51e857c9ba3291c475465d8cba174a21dc3e90f9219f434786fd0b9510d621d8f651ba610d46e84f65888211347b24f4794561f6a2a7c0610a9d37266e48f4308a23d1a86fc1e503ee042a7c5d0df1f163e4c3ac8f869f171d5c3ad8f8aa1d71fdc40486d8826b44ec09a4ddb894e1254250899b1bb5439e51087749bb7568c6ed50df9e9a3d243aa8f46a1a7023c0654f6d880e10247b64cbf997e4bc26a8c5e71aa1228e30588a29bab0c0c03642c59baa0b12557c22d19d207ec4f58aaea143208c3eb4a33803628ca84dc4dd15413dbe0f581e303913d9e3fc87ef0ee937561d5964a858b297c1da8aaa85671abc998803314660fa415982c5031e27ac08f826d070e1fbc36f495d8d0620944ae87b92135040606e810121f228cc0c78d2085d30ba42e5443b9ede375421d8f668dc32884370509f93d2333a806c7c30de1258e8068d0c8daf05940fd40918066015c36b80910b7e258c149509b8ffa172a84cd3730ef2178c5104963804a09440c782e312c5425651881faa0f7046c012507789ee42542f091eaa0cb1e9c3d68ed4a08b014ca0c503fa1a64d0281dc9ed0fa9217e4f4885e977b2ef45d28ba9206b0cec0365031947a15ea80fc28b0cc5406e5218576a00f1fc440086dca0070d8482b4eb1834e1eb458248f3829e04a2281c927209d11c680a93468017001c47984710016140a72dc8050fee1dda0aec73f02b924767588e5b1d7e085c2fd891ca003291c29e491d9d82247475d40978136025c4c74ff39e361e9c7904fcba6e21fc43a281e70b95237e7778e650bf6237a0f3c6a903cd25669a08959108d366643c82ee9b2719742404d8f8f5a19c269fcd3f14e9363632690009b0b13aca6240058112069401680ad26da001245bc3e5116e174a48eceb30a0e3ada46fcf1f1e223bec7328f1b1e42085c28345b5a0ae471c9c345078baa192c20485630dca24742da88df11ee141a059ca0f004a14640598a3d08f6027a6c1c3e3105a257a6bfc5d30faa35ee1f283d0841b05041064d7988f615e26bbc1931ac3063c0124d538ab630e26a3c6ad28c929b62758a6c8a9f153c8ea4d43887e54b4a894d3f897e2e9269dc6a129fd34de27489ca9a6713ac20f4d2983c648a2690c3e702a607ea68dc0e301b213e268bc819040e01ccb284d13842203740fd4d0f8a1251aa685c28f0326486c1674cfd8bb654fa67bc15502e533d64d882d299cf0be4822405f80be016c0fd43258f220ef43ec432387c60c94191837b19c702640fd4cdd8f0a0e849474cd981aa1a7c93e4cd186ba05d22c3cb7116ba01b419d8b60809f013c2c34b69809e2da24aec04f12b9276602789d8858b013c1624651809e1942667c04f2cd10dee027837a802f013c00b4cc9809e574a661c04f246d32d6027956e995f013ca3f46fd809e1bf2378c04f0de1326e0279572955f013c7e54a03809e) (ReplayFast.packedGroup 6 0x1d047f546278c4e429464a51d7a14a2e028d8c8230fb138867c08e210346394a8d6d66d256943862e690e10fbd46363d681a92afd45be2df85b90c79449e22a9126a2b301649e051558ff21fbc3b9470390021fec3818a16a287479c06c8a2286171704185450f8a1e406a89cc84b128d449e21e8ef2a22b208c99851118b761a5a4d4c9a929f23af43aa8ec0a21b146429750f1942e135a875ca0905a137f66fe802d1c5d439e3fc87fb0c1d4296312862117054206279899aa0ef1d1403f50219d9a3c841838e349fd70d3ca5d4f5383c2071245bc829116d07d618281f49ad316146b449ab89e226aa7a7c15328e5395e17e82809bb706fc9f14d6f9ade515a6bcd271259d35be1d1929c9a7713b469d4d1789d6345a4f0c81713c1157e26f855e9aa300bc9d649ad8b8a26b2451c04111450dde37f83769a870aaca334d0f840642923cbc7971a1d34be1568d50832b06546bc4d0b81c2342a0abc15723e50c96413832493a7139c8d64793a702274a0acc159295506463c981909a270dcc2dd82a90b72528414c446983fe11a211ac2170469340640b92cc99d7205c8c64cd589d2595265fc2a326991c2e40b870a995710248b7415f8e96057a650c20919a924e610589389793546c8404b4ba086091c48b4b4597b22f22174c18f05d12d0e105910f10bd2cfe7668f1f1d463c841408e8294a3025404c898e91073c7c76f8e831106380a2dec4eb0b79288e257848113c7162c25a499f802633aa27bc4f7074a0ecc2b08c9892bb2ffc43d8c0491e3529c59148a39a5e340244cc3c120ae0612407c4451e9d1ff637e85548f630aa4a4143238c6e1a2c19142e985d20e22047c12303f5017e02f83f1011d1ebe00f819319411e8e407870d0ebd0ba614582e9070d1b5e44c8c2a8c0f267cb1c44f78ac2522c59144f58b8a197c91185d28567278c2aa42758a1215e210ac9f52421079e512876f221904864128a510db21aa438c88ea820f14c40908d6280bf13dc02f408f89ee023a02fd49700bd023e90a805f80be13dc047821120ee020caad81532286041c06c803b23ba046c10a8e5680bf13dc04790770106079c10895f105662ef4414863700be09da0f3c4f7011e079c041914301b2036c5058d28842b19e4803920e83cf13dc0f382b3011e4c5c108827509ea2d0a0f3c2b3262e2d2c0f38b49011e57c45a082150c2243c459d4215842a020c27b86db1fd6041a10ac4f7262e0acc10a8b43011e13d626e8eb4842b1b6c1089627092a13d20f3c4f705664c5c10a863710520844047926f1686079c26e898927d23d4a10ac8290422023c10a808304ee181cac0823f2ab649a489c4607811e085404182771052084427b805fa2b21b7c02f9476842b13dc10a437b8e7e4f3a10ac2b3011e57c498b8b41042a4ef46a143799456174a134c637042a0c8c1348186864720948758322842b209436f82150db50c8e4808a51197e200c38c4269845a33a441286830cee257487342158d56288a0f3d0e927a24812081c10301fe07ea0c3d0ad04ed023e27b808e820344442e940dd944a1fd2048c82914a1023e0c38211011e09a413583512286041c92c86db01ba181c6ed408f830e084402f822d19d2024430190212b2e46ec689928506aa46c43579395011e56840808d968123061c108805f0122209465587a28123061c10a86db042208b4674931705662d2c0f391b101ba450c8f6809106f21b5a0f3c2b3262e061c10a86db0cca2d04108805f04920d545a481e7167508560c3821500be098c191405f845a33a402b925900bd0c8e10a9115105a061c3d188a323621abc06e915906460dea3d1c22d19d245548dd89d50ff9061e0c387af09ee0acc91293170f462d2410882751686158426e8f068f5f13dc6b787af0422061c13a8331262e0acc5a08b431692137492947af8422061c13a912706624c5c159835506ba2cf459c8b41104208245a187af09ba2d144c4841d245e23c446183f284eb20948eb4187a62e0acc0c3922516960acc9129317222a2cec3d18b49069a2cf4af78b3f07762aec1989470830f13dc3d8818704ea450ca2a80d901b608445058da2830f061c3d8861106624c5c1598b3b16962d045a490f18e1a1584a6f840c8f631ec46b7c08321e11ec636d8665030e4c5c1598b3b16962d045a481e7841215843d8418784220cc498b82b310520d7459d8b4b1682082497b88c1122a061c9db8abb168613748fd418790520cc41ae82b3262e2d2c5a08b3b074e13dc6a1863103ce18ac89380bf263e50a4083807d02d6061c6b791eb079d350e159931710521b7c3568b4328264aac6a152d9976a4b645d44c5398a6419a967d2cf286e2f2a4b6c3a112d91ec61d387b0a6a7288444e4d13ac32084402f8d1304994a161168ce90422496494253518b2a4d1641287daa66328848b387b90ba54c761a192e317910dde1bb82eca62f094c83b530386ee330a8a2c18d22894bbe1eb8eac977f0e845df52e3867e0d140364bd995be0eb45ec4ccd8726333296cc3ad159d4b563c785d2a5a31fec3ed514583da12ec0c59144a59f0e9c1d28ae0a557156c5a2815525553dfe6eb8f8708b23dfa8b4c7f922d14b260c78a12a58f34849fa911a930326041eb52bd9a42026c50952ada91a4ab2958c2b117594ab68df89f485670a7415990769e73)) (q (ReplayFast.packedGroup 6 0x188c3614f3b8c4641d276fc18d0af11a9624386a49d231fe440081009c9f081c9104575824a15d233fc71d0f722da433f4dd78ff22004402810096e32dc41774dcba63a59aa6e4ca0d21e935ee5af8abf07262d82645c39529ed228e0a093ef1bcd10de645868d086e09dc4514c8b991610de6bd868d086e18dc9de4d7b886e18dc4514c91a9ae3262629c9011f8510de21b82771bc232443468c52992310dc645c277277931de555858914bd31ae1038fb498a724047e18587086e5492585c64d0c963a4227ac2f5022910de21b814109e9196617a83031d5513d6903843797921b3c6f095ad086e0f9c0ba911b02361b54661941d0c663f0c3a2828b0da21fe4331848905760f046bd9411221910de5e48de1086e13d40ba95ad283a4d2485e8b0b0cb231ac1c6805f153618b431986d10d9e1b5426d861102aa1ff42e28fe123860f4451588030cc61ca4233848520b61c142929119204e01b4a7b8c528cb318b431986cf0daa201c32c8c6b9916547232cd2930da20aec050812b053a1b3c36a84db0d7a055464887fd236645a432c8dd7261e44441fd8b3f035e535a585c6d10d9e1b546e4855b0ac201b4633838d025618b431986d10d9e1b5426d81550ffa17147f091c307a228ac3318467090a2c2c2849026961715840368c5306662084635859d1615314e62f8c7705ae314a6e4c62d0c66201c9358f470a56506221bceb91b922f2464584369b9313d45e4941d2b5a0a746e491a70da21af46e54dc982ea56b45e4941d0c5a18cc75c86d11bc21b3c36a90bd1922201c79d8dc889eb2f246f086d11c9e5074ad682a90c5a18cc36786d5269242f45b184f5100e40a42e5829b0de20064a0c84312a3a13dc9414e4f979237843688e4f00be2a6c9d28155283a56b415482ab02ea18b4319829d0d9e1b5435e9349217a1ff464888070c8a19846eb930f1dbe380c78f80a526b5375e7bb8dd71ed2548c7c453a597925074ad682a902ea18b43198de10da21b3c36a90bd1922201c935d2831e7715848884e4f82aa2f24a0e95ad0c660a7436886cf0daa1af49a487fd0cc249aa648d3c12831314e5918c9118ee161462991f49c83393c18282f91c81393e79d8e4ea2d312248b44f3b85ee3cea403c807101e4e92a10c4cd03a550765e486d11145506e2c584b2a4ff49fc8124da9806200ac6d4541993da1f5a645c4f12bad319e63383331915504e02781fb03a6038c012481b90362b42a06cdfb1d9203cc6d9540b93d20192a01c7451f85500690b8b7ca7ef005417853f581ce34a29f8c4eb1ea14fbe06180b527b327a487a4ce3812a338a9d2c80727493e5600a93d89087031405b89e88ddf046c66141999f2a074c217801903311ba642186e90ddd4fae515905a9af735ec8d953e989d62a3a9d4c73d27514f461c093d0a7c33b5476987a71d9d19b63368954a51738ec71382a31be549ae7578db11d7e548c7594f51a98e537452f4dcb9d5e3afc6fc90471ced210e7a888431b95411e0178e3f8c9a4d6a4f5c1f113d505160f18145038d377e93581cc9b9f0bf41838e3e827b04f40d8804f004919b6823866c9147228c9f489010db64fac9f78b031bbd228e6f08b6302ea373c9f4890126e61b6c9f593bd27c21abc90093ef28f2228c907928a9b9f4fa46e753efacc63f229f5d3e912024dcc6f08fc30b0e4fa4a92511d8e3a1c942e54dcf9b9e3d4422d8dca9b9f113c2288dce8ffb44742e58a410ff913de27b9304a7d345b40ba480f8516172a21bc437101e372a049c093051a198a9f1c03d22d54f862c395e5260a51e41a1833f29214f6e21895d700ba58f29ead5532bad33be04f8a1b19dd4446a749110a7a718945ea53d18cbe1e727d0d5a31f414f1e0a08174a1db43b41ea53c18a56149493090cc8a9f153c26c517f8a5a051a5b1c1e322fd0ac61588b62a77b4eec0ba531da5c64c745d453b985f201b29dbc7af07a926be0ec89aea21b1714242847922194eb64af85ca9f4350442158fa10c120cb29d4c73f08614e964b885ca895f2c6425753a18ba62da43a6539b8cb6197c34353978b16573a9b7c58325b6353448681d9120a460a39dc73d0e7519d6274938e8c172c0c2a8d0371fd215442a9860b0ce9373639f9372886f114421b8dcca6db029c6c0536b8bbe54fa39dc73b1f7d4d96177905f2c814d7e6cc905f023614ca63fc399076631fa9a6ca1709a1298e53184ef16654c7e2778a70a2234c7c63b83a119312ae62e2911095632ae427184ef15614cc623d8106a63f53a45914f5383d23d4a98bcf0b08863baa937c53924de14d22bfca3d0afd4b5635f8e3aa59f20143fb8772836b06ec0da81faa29720048a5514d8b6e453255ccab909ca327a966ce2d1daa0bfc74c52ab9c660c1c787408f823e023a91fc6ab0c1d475e3fc923e8eeb20143fb87748c4f189c8eb52a1883e2d826c9c7bb0f1e364c259529d9c723cac17f8ea6a50b4fd4178837f057549c68e390569fb73f6c37b8b718246047c5b882eca4df15bc28c52599c563b0417f8e969cc34cac718444988923982902c03722d646942f587788cbb209c96a46598cb219724c6c3c5131947ce2c592a0a3db29a42778b66a3d70c1c7954f418b7246926fecdfd006200bc6f9444988923d0476d44498892479e2278f0aa3bb0ed41d48c40a14b046ca774feb9056) (q (ReplayFast.packedGroup 6 0x15bea1893d282bf15cc9724125a8d60594092810b2c62020c10891a507e24e142dc8a3d259e15ba092d46b02d6042cb188535024a284c04c815f010642fc2cfd3850575057ea358083234a16e49c1810b2c620594108815f0b3e1f2c1e88a3d87c615ba3e5c10b02d658ba2cfc15f28d6020c8d285b92706042c0b2821107ca15be0fd81032285057ea358083234a16dc0b5810b2c6214d403b807d147a16ec092851907e207ac0f6815f0ade4fec36493c52a1515be041835f02d6042c29a85390106059410892cf03f615bc2cf87cb25920f422bac5750965167e29a92cf11d6561c2cf546d994a3b3aa35d1692a514f7e3f887f924c214ac3eb52bd948e14ba906c9e90327282c0b9409b85e2026ca5b410b8326042a5ecc4192349026e03b807d20f64af404d929307ca263a1e9d37d278a1d1c866410b97b2084408583d302ed2f66108810b27be05da507cbd907560ea459b410ba41a050c09d821102d651ac507810aa8d7126ca354ef39b861114779546ba41a05ac8b4c13b028645a2a33c3db1879354e1ed8d52a8cb0d5c85d4193810642ea0afc08300fa08442869291141e284c4928193013229040af546382aa32940ca89e8a7cf07a41eb83d107160a244f452c983264b22906d0bb010647bc041821127ce4832526c561149a1614595545ba95e2c8aa2bcee71cf63a6c1508ee4a87307c40948d9ea2c300f41144b2d902616b2593cb2d0b062c9a622d16118890a360f586188127024c14682baa857007c28682b2a53f08e493d51dda3ba4a7a6ccd42b1b314e8e30c824f05994c0e2c28c4ca48b162c92251e78d1a479a4adceb31cee4e8c4ad4951861a2542959cebb1d72168c75a4ec588863b126b0c01f05d20a6a6aac38326763582478c3e711e2161c6aa519d93523dfc0364a5186fe3c22408ca5114151876171861c8e5f20443974e579bae50e262bc59918ad0c8e154919c84d30c8c1344c798fde4c0a150c2a11cad035e40e80d6978731e45e1525d816e4aca7f1c3bb24b919761f1865c902b20547f142dd903a0b7295ec211257947163e391c48e5f139c397524387be490a5a5cb4b28214c0e3fd9302a233158488c491b8d361a7448d54558b0a2e42a11c2e7048227da654cecd03523c6a598cca9166e160c5984d75a84635d252eca5d09de2c520e5ca31039538865da8589159d31e61d18397076231e2654c5890b0a32a227bc4f71c41513e56a8add139a295aa26c3572b5d512e17782ed02464392a17c3512ab5375e3f88dd6a81b081c547535f840e50ba7bfd35f1efd391e0368e419c82391a9c4c6071f1601b29b1cead1d820bf474b535fa6be38f41808ed4a6bf0c0c1828e2c9eff3ab476083071c55023e04782ea94cb539ca6c8a9f072629926eccdd91efd1b5e36b806c9bb3115422b8dd8a6b7337c625528990fa134c35a8430a25f1c040938ecaa2233a144ad8efc9fa7479c692800da3ce003485d405780ae2312531cfe90fbe4442006c2b704de479c00684a32a921a5425384991fa6229c9e08a6327e2503476a870d14c93f4e4538ec92512225c5824ecb9b3e37d650b887c934b188458048979e1e1eac784461d9fa6009227bcdf5112d0dfe6e080f31c0900369c492090019045607384d6801b0adc34a91e7094e126424684a3053a148c006811b26aa05ac1ae8351028220bc7f082eb26be1b8c1b0811528b6039c269861d263a0dfc76584f71da239e476a8ec71cba17dc2e889a49d9737747a88ecc822b05ac141912e801b1a548f384a7091a128c14e866519da0ab408a835d028213dc73c800d0c9e3b1a08ad35b02290b1e11d82c6942308ec50848e3ab46135498e400d91c63b4476a8e5d1d9e3b2c76385f70ba20032128ca1104a104567418ecd1df63a8c08a8f10a61f4c3c1af52cf87ce4b3c1af48fb802a23ec2e0936288733b9c77b84391e5551266cf84d6a86f13a42758a92a8570f94175513f804a367c89f51e7a85647562f393b2889311248f3437d87a20f941be4e918fe23a448ea4d359a3e34d42278d3ca86b181499751e79e0e479c76d542d9b3e2914269467f8f8619faa15cdb52aee50ac1ae8cfc9daf29049994db5aa3a36d4228959e9b6b36d42228ed686fb07ec1be85d2a83314bca0c8518948317345205405aaca0394074842ca55725cc90189b094834aacad185b7280906de5208fc8827b06dc09e4fb79f6e0bb2a15c2710c8137d60d381a91be950763dc87c319695066a5e8538a81700448b553efa81600929e0ca5b09de2c02726c2ad26f531fe0d281a91c9926c64d882ca858f0b1c5084b1798fe2cdc1cd8b16a74b2e5c2c48ac8a6b7559c766531d960640dc9994ac3871e2b0a987c7451f114aae2e695a312e651f41655289a5563b22057c257004e02bc989526b83c6071292dc2cd12e60b2c40087fb1362046ca75520793620b3a897c263225d469ea5b83d09ed343344028f68a2d3283c83c512f8596078c0f880e1225d23c61f183e50c0d1b5ea4588f08c0f1b5c98783fb0c0d44469ba82490496016c26c46d787f61b5c987510d9fba417c298507589d613a453750278b2e496a7dac6a11245367e0718d9e8d77194435d85d298af050462b4f77942e3dda2e3c7f30b8d3e26aa1835e9eef108c944419183220baa37fd2931fc21bfc95d4f6982aa15543f88e909e8f) (ReplayFast.packedGroup 6 0x4dca19ac0f9066a04245e54335815e599c56e40f9815e2b7419a80f92cce2b5207cc33501f22aec20f8345097a2b7a19acad101f22aec03b8a57159e0cd420f8ad51b1612fc56f40f9815e2b749128ad5083e0cc413480f915bd02be1ef8adf00ee1af40578ad5289e03e61a08ace815f03e4b4480ae81f302bc3cf83df15be01dc52b8207282e244c49d8999132e2aec7a386232a0a1d7434d869d0baa41443848ace815f0f7c56f807714ae081ca0b891911862b8439e8ad1159e1c342068ad5015e0d2c55d86230eb902be03b8a57040e505c39e89131fea24348488acd10361a8485780d319a617e405780f88e7b2b841ef8adf00ee295c103855f9be22b3a1efc07714ae081ca0b891911861af45918ad107be2b54a27854786662b3a1efc07714ae081ca0b890d115624644618b2315a2244445084e1042657341c683df077a2b3c569929715b6197439f8ad928f60cd42af43df80ee295c1039417121a24644618b2315a20f7c48888ff15c23fb4394873d0e7e2b642a3921709f610746e8807711ce295c830878315b6065c233847313a62b5a830c81d09c2247c350869f159a2b5c07484d70fbe1214241847525793fb6570882b06b60f8c27085d31ba2418456d8bd321ae1c1405e4dd187aa5732591c81d097a362c03b8a5715aa0424aaf41358dce044409a481b9fda2b322fecfa12521157e9698aba89c317f456f85610abe2b743578acd0d5a2b5c02f8a5709c217f456f86991002206496b87a11222243403989532122239c55d85f9245e4894116844715aa4dc440d455f89c217f456f8699100253fc49f88ef00ee295c882855f2292293a270c4e115ae1ab4591497789da01dc52b45fda1da17f2270c4e109be44022fec07714ae081c8b485810bfa2b7435686a90d5e1aac56b8acd12ee2b8440981bd1ba22b643b38a1e92ef1aac35487fb0fe61c64ac186830d96459a2fec80112ee4b942fe497780ee295c103869906620d6c1ae8ad512ee2aea2fed1690d3201dc52b820717a61c7c8bd86110bfa5414523855b0f2e2b628b4c07714ae1a648b48add1b3a18443128abb06ba1c7a8b4d1691042362c56a516980ee295c3568ad701aa1abc56682070d3220040de92f322932b648a1c41d1f91441656b86ad15ba1a6410393fea1db2c8c27590eca2032b74876c05f14ad435e3c1881300ee573452b838d040e1ecc8bc92daa1432074a0f507985d60bb400f91048b8753cc2e150658b8645244465035a8a24a227e0c7f325a13eae23389d29f533fdc07b4fa7948e1dca042c07701093d361338273086d3d2e2cd81cc9e87005400d808481d7014c0754f2f8846155a2c7c58f21613bce0f594389d1b108c72b4e6fa8022db2113c2271da1396e7738dc708a63caa706c59b0fb9366e91795411281020e25185e50105326640c8c989a43435c7724c99903a2f52636c7eb27f12c8e2748adc941f129ca904605941e32641da8b22899f18142674bcba9ee2b525dfcef308864a3a59ac73f1b2128f6a1d8bc6942714cc24b8534937b1eac8328f2c91e33c943d48f2690f321e49e885d28327064c71747cb977e2f2a11ac05104691ec62b18f548ec7009c0168da68e9b17542e78f2a8df31ec41eb42378bee08da2a5c54b0c121be43a6471384c642da37dc7f30ff61f5a2cfc3e32c624b3a279cb6908611046a2a8ac886fb1e4485042279d0e3cac75382a11e51083631087628217018c01240c1a2122d8205fc33f066a2ee2041c9ed236101f637b944a80ef02fc03e8077041a020a05fd46b017e020a04cc34d22363f0c3f886fb258e0ff2041c099018202640858083216d042e04c80c1021508467e082111f5217547d342118b9e17447d541939c72114c6d341258baa1c4a084cd790211045e3909500821756b4085957682074a0c76640db86660d0463640d9a06a3092059d2092aed026e2c28d9a813302640f8812501b60364505821102e502660598125042226f483c807d0106040c04d83e71a4249f404c859e8137049405992e920f2020c02f810b024a02cc4de8103022e08440aa81730276282c3b3809b270a282c99d92ff240a055488586410b0e064c47886071e9639bc7a18e0d1e5e3d247a690cb10223a342fb84050dce2cd44634193a7be48ec3ee4117a0f2020c9c2810320f2020c09289bd0166042c108920525fe46942c385bb022e0aec68a8810822f05cc0a794c08213477496c4103a0f2020c8ca40b381660adc11380b3024a064c08187cb04220f8c0fd807d021227a4492898f0216045c191c2a91435064e03b821103e2064a081c227010604941088103100a1fdc40487ff03e605cc1be919f02f1040e10881090166089c03e80770f960494085898f124a49f408191a7022f121499841038b2a4cc408240b3844e01dc092821109e6045c113807d024a084407f8411016643b488040b38f96045c1f18227020601f4041821101fe24940a7898f00ee042c9d88323016614d208bc117044e01dc092821109e70424a29819381b2064a08bc22701061f2c092810b0422017c07f84f319761de472d81170be2263c49294c089e7089c07f80830f96042c108805f142613cc492937d0c82542a509c3e50799089e092916923e102ce11385bb016515be2b793be8f974f2c0419395234a16dc1f88077021613cc2b9c42f2a15)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c4137920905560ae415a81f70b9e05040b1816906ba32bc47a860709520d84abb84a5091e126c9f888971df2363473f48f5aa0214b4abb4715913e08c413782b51b664824768845b1d9913d67668ec305cf113c7684231913e00ec118816700f602e49064231846214b415a810305ce0ae415a93df04620aac85e92df1a0e483c29585250e4214b43cf829d11ea13d42448bc889eb1c5427a48f5953e3aa238ac7151df636e42288ed88e2b1c547508e811dba0d8c2eb8d8c8e2b158c38a8e751cf623d468647158ac63d5499685d711c23a6c47b8d0c89eb3aec7528e851dfa13d478942e781720324118889f05560ad4505852d00f642f4081860705ce0e0a254d0b9141614b4863807b0543181c0814231856a12a41188e99056a3b5415c8ed30baa227c1298ed50dce3ab417c8ecd0eb201b438a8779129a32e44548d051cb908c6118811b113e00ec94982a105e112a650782b9056a5404173c11b113e00ec118929305e2181c05a82e68463227c10f82ab056a12a485e8230941f227c15582b50076283c6aa838300f642f2507c2b50572540450741c183821f7254fcebf1d120bd41b1806d26123072059d0bb02d602ca44fc03b22d6227a507c0c90c0d196632c9362913f1e5401d955122d642eca8547d990521dda3cad0bb2aed12a601d807b017241ea150c0b905cd08c61c48cbb0f2a3f820fbca0f0fb202840fb82311a92227c6888d1919e60a842548d40913f33d46a247d9814207dc118889f19ea352450780770fee1ffc3ec83e507d235146888d3919e634643d5836305422a7c63e884917f9283e05081f704620ad466b41f780ee227c67a848f1a8a10543ff880903ee1fdc507849b094a348c696887d1a721e9c558489f90121fdc992889f007645aa44fc8090fee227c2af4cf5a2ba33d413883f1269133d62968d3499af4c340f683e3037e2602665c06d18520cec6204cbb870646041728bd38b962f2e1209402926b00bc49a4bc3834e2c8e0188cca84b3178c12c941c87232f0c5918c41176a0e4461a4b238f3e335c1cf83ab18552b8674d8e2f05fe3b9a56fc20b077e45048878add818627a256dc20b02822b64503817295b3062ca048acd06ba01dc105818b07ca449256bc18b07864eaa56ad04f15a7022498a4a1d9016287237fc18b0dfe0e0a568c64d20a64d7251ccd7721c9206634f84e31471130e85d85e107e22662190c7f1064236621a7c82b069e130a2f9c4eb1032158403985f2863f078c0f8831e95771a3455d900f0abd2aee3468aba959f078c0f88172959b050450395d09577176c112443d887a115c6db4a57803e004c1478cf493d727ac8a5832c9493127415d4a2584ce3fe24ccc641223e10da4cbc0772aa125de03b81391f29259624d86da9217099ca0591ba910f09c48b5481b837650840da47a38f460ecc1d68b608f472afc1d38ac48f171fc44168f888e7b02249b0888724a11cee6e78f351c911b2e06486cb0a5a553a37dc6fb225102ae3f880aa8d970f2c7a546a387960324aa7915d1e951a463e287bb0de24eb22afc2711e99153e512954a8a8f365c2a344e18faa13843c6878b1491151e91981c689c33d9c3ea440da626221c67c433583e2153a18fc03502e50c6e03d8a0c84d316ec2db831e84b320942ee87b90cee1b2c80693ac845f01dc01b82732aa103e61e9929a815f01dc52b826915ba13bc567822f015e2b7c07c833515aa09a456e862106823af2117c0af15be0cd456a826915ba207c03b8a57040a26644cb8611159e0d046f594fd0fd61a6c34e88bd117e254c49d87a30ebe1b0c38485d520a102be1348add066a2b54057807714ae08bc2068abb04b218443488acd2b02151c5684259845e103455d826915ba25dc07c833515aa207c03b8a57040a02bc3bc8acf0e420ccc0848ad12abe56044608859103508be1348add12ee0cd456a881f00ee295c057822f12fa2b5a117c07714ae0cd456a820504d22b74a7e88c110b202bc4bb881b117a21fc1178abb24f608b412c422f80ee295c057833515aa09a456e881f12ee46a40ed820529fa230442c881b117a2284ac08ad1045e184443787eb063612f6116927a845f0cd407c87790e4232ec0848eac81f301dc52b833515aa09a456e8205015e0cc4a7e88bd10fe03e456f835d06aa12f455d8ad10c22462412f8ad7045a08bc93d8acc897b0d54568833500ee09a41ae84bd14ae2b541028add066253f44608859117a228440f80af09c243b44b283db12fa206c06681db15ae0fa4168921f1fd2174c44e90e10f362f4a25ec335015e03e456f882306ba04241eb90bf1b6509a687684bd1576157c07c8adf06ba09a22afc33515aa2084876807714ae08140578ae10abe557c05d88c12596216486a80fb15ae03347f3455f866a042225ec40d066a2b54057807714ae1384410896507b625f4066858115ae03e456f8fe709e22f4cb1587210d12289482d440d866a2b5419f8ace866b03e4a0340af866a2b64876855b015d0cd60aa806700ee295c0398abb159e03e456f835d19a21cfcad8908b25ca4a942928ad51af22f4c35188a515b903e68768561015f0cd456880f915c201dc52b8207015e2b546c5855f15bd02be19a8ad100ee295c10380f915c22cb448c88c3015e2b74270890b083e2aec19d8adf07bf4bc439d835d0c6e) (ReplayFast.packedGroup 6 0xa24115426984c609a41144369805e176c3b687690c5e194438c915086c7286411f8232862b13a453d42f380f605ba16fc2df05e6307c1d68c2885e70ecc1d28c6085bf2c1c57a83a716190a7e14192aa852b1ab45df967885272b1c0538b46850301dc556423385160a2483b41f787c23ed20f9c49f149107b603d80811aed063e1418d0b0712063c10e8025047626c20f2c659095107167858eb51e1e340c71941a381a63e720cfc64f1b6d03c62048089106d02b624184d8805f03c468a87a51a7a067c6a285d1005e403c14e80ad196617b43ff88090fee20141f181a30f26430c1548d41198e33cc01381c51a7235fc3d3819b0819071601785292621068e0cf80f11a2a1e9405687ff07ca1fdc1f18d190346510430341a383e632720cfc0f11a2a1e94056802f0a5a4c42078c0f11a7a0fc4198934881e30f941f3819f1a224c6c308819f1a224d5466d833101e1067e017819f0a5a18441988d450eea1d5c9dc419f86620712017c02f0c2234d2078cd450eea340a056c26f0b3d01e603b84f8805f067c0788d1f19d20f940f281ed07ce0fa469e8d1919e64cfc693802f00f24c3414a82931a82331c2e2801f054a0bcc68880ad061a345490481a2815b0a941f283e707c62edc5dc8393072a1cf2017c3e907ca4cfc6938d191a3e33a414e823303ee331c01780890502066c056884710a2043449893550f4a4c8c6888d151a820c3417a864b20220b7c6a285251a610a0611992091a3208cc6748d1526aa32b468842338f4a07160f981e502e5067e07883e503ca07b41f1819f046634f468c8d4124720ae40e286950c0d08ce078935519d20f941f38d3d1a3234443d2836312a234520cfc27901e219940cf81f705760a7c93493551a7a34646a28d110f4a196414041a3838a02bc0d18cda833f067c3d28d3c833f07cc0f2906d1a7903ce03d8081004903c60788cdb1a7a0e34674822d07ce08cc03b819f062a34443d28d1507e20bdc1868cb3086e2f6c0798a8a862b347c1f283e3264e4d646988d450226176481e88cd12660c5459193072a3d0c5618287a51a29067e1198cdb1a3e1e4c6a0819f062a4c9c41c8d30862b344466d8233033e33a40f983e70f4a345417b830d15ea0fc487a4233a2e6331a078cd3d26aa344403b838d1a3e33a41f383e30bc248240bc83f11a2a157c659830d089a03c460f83d9151503c667481f71a7a331c9c08d410bc205e412993551a22482468a830d24c60aa467983f1196601341198d1f0bae10143268315053a021c226802f071a0be47448d4501e214ac82383691a7108ce119827e9d1340fc16d8958984b01dc54d47a583e6079490483f102e10f661028bda86d333a415f821707ca0f641f383e30b8631641b482db203220c43d2900a97b70f9c1f483e317b6307c2e18c249d031a2437d42b39bae0aca4e8c30713a139d603b808c9c9337146f8c45b1e3d37ae97e8015273d29a603b8a6893a31eac58246918bc209c43b78690851b0a3437c4691a29e2744af386909ba31b5436791b286430c8437b8fb90f8a1eec2e989f520f9373e78f83f11b8a09c485d84511dc936de204808b22c52f0e2eb8bc29b3355ac7874d97a8ae3b0a6c9d5512a71068e0d18d189b1b09c48c742c38d420b0a6c1c3e70e96200a4b9c60312e535e603b94369ab738d420c844f1c5d35268898d90910b01dc6ad4233910a08ca696c6cb201d348e55d90988133084c04c4d21802a50aa287c5c10a1d0c864008320866b200419a4d0d877a57d2682c7471e5d31e63ff8c7899f3082403b935e833317040cc4cf584ce409216ec20705b9335e277936e827b00cca16403b807604f265dc60127b5327e3dc8d9298fb048c942450f8b76143a5dfc60127a92636152918c8acf1e0c2c185668b27164c064898c95971c84ac146df8dbe2aec36e41cb8416072a54fc35d0ef115d6aa588250faa1c7451f45718aea2a7c2b8922521764d0c356949f2a152ac65df95168aeb2a7c2b893430db605542ba8ab122b23272558c571153e24047e44575953e15c49a192250db6240491882130aea0ee47e4915927764a322baca9f0ae24d0c35686ab0db62404912923104260f8c8668fc922b24a34291851f03a6462c2ba479da7ae1b722b8c571248e56646f0457195621b3c91292310bc208941dc90bb105a05e48c58d8b07c646cc54f96012b4218fc6c1879d0ae2506a558d225153e20b436e86ab1b16463a54fd225270648c23d1c7a3170a2dac1d28aca9337285c4cd41018d1e27b408045538aaa154c304842e89bb13742748c9e94e7370c0798f0a90b703ec42d8f9894cb13ac5324a338b2e3dba331d0d10e3e198a512c5e11449283e03b8a7292cb129c4b249bd857a4c7247ac7f52779185625b861491e328cc0424485890a1f7a0cbc55f0db5064682f8fb7032e064244fc7830b0645f2127c1f10656093a38ad1bb086d0c6e38184d882c74f844de88f0811b0c6c0b191ab201e07dc01d90d321ba02344c79576863702dc0b191ab216e403c18d957689533a6476a82f91d5908c6a1587f91002198c6eb4163913e0ad4b03889f046209bc90482b902c6371479484591ffe34820b1c23124120aac5078e870e2a227c13782b9056a07dc0a0816302d20d7465788f50c0e12a41b08f2b0e9a1ea46c69577091e3bfa507c715113e)) (q (ReplayFast.packedGroup 6 0x1ff42e28cb52b5a09c40ba90bd1f423f84b0983d10c0e06560f28ead02c6332a030c0650c6601843569461293d01863168065032a10ac030855f07e22aec80385550a4656aa0cac55f00ca0fc4319862d0c6e065414a8b031976123c2458473194a09c4a0192250c6e017c5288a9b1d75065672b89c908fe11d450591ef2b8101961f886330abe18b431b95ab04ce010c296813b260a09c485e8b6300ca126c36a86cf090633bcad682a903ca201c3774065832a07840324195ab56157c2918271008614a431b817728c622b2032d5ab0abe18dc291929b0a52099c0f180651416065465288ac8d47417c299467b837e357a23ec1e903c207c423e81d28a3f147c25945c79aae211c995459b94c216242c28ab48b3313ac54d4547899203aa23ec4f12b8110ce2ef860126d6226c414917b017a3ebc8008a4b09e232ea1e1c06d0aba2bf2171cd7b05c62b141cc8b7285c70e94561423b803e0b8c14d41bf84761f443e7910d00ee06fa11dc23b0f9e01dc0df83c30782341c44c43c38bd6498c9d78fc6847717ac112915d217622620dfc6f704760bb41e181b308660bc400a85e904560aa40df914a88671bdc11d82ed078606cc3a49057206e151c23e82f1003610cc27c8aad262e3c1a1e1c47d0dee08ec178801f0fa259cc1e1454788fa17a43e387bd0e422c3223ec6f7047617a43e387bd001a27d40d982ed0e9227d44f7847d0db218fc33d84830552085223ec3cd0db2489431f43c38bd24e9c50b8def09f212c2167c1a51c6508ee1e0900e844311f425841bf88ea1d1209fcff71ad5003609f813924ce003209fc139001a04fc3e687cf24d24c640e641b9a1fe43f47b787f683671f1c3de85d2827f003409c93990b36082c09c800d24d217ac6968ddf0f7e08ac9d787c70f7a5664008928d09e6542a09cc69504161b2c1e5859b0192552435194cf21c60aec2598139027e1e4c99f400daa9e166c0068d2d0a71003603b82cf26fe1f740068d2d24c6178427c89f9087d00369bf87dd037206cc1e181bf047600342cc8d2d24c6088489e84b5096616dc92e84c910c62abc405933c859f166441282cf28b2468a167cabb27d50a3e0a087be847708ec105859b0b320f2c10e85c724ca1e4a11dc59b001a16643e48d95051e0b34167823b03e203841328dc8851f1664006859b051e1f243ee820b0282151c91587be851f082c2cd818b24f20f0c14786bb03923f3450647c9a6fe166c006859926321efe10581c71f3607ac3fb91028d771e4468444e19046138218ac4eb062907067cd820b02e2071c0f587f6832f210c0da400d832e0034412859904e20704a2c86d8838301dc2789392832f003469685990d12065a006cd2d0b320034138826f2a250036006859b1a5a1664138826f00ee070425984f9098a37920e0c00d1c1a553c2cc8d2d00ee00f485a93ed0b6e210c138826f0381003603b881b21560034807859904e209bca89859b103601dc855800d201e05042cc826326323d2c1e18be5002644848f087bf0f9219f400885e704e2542c65786ba90370d742cc41c19036379205fcdcb038223d405f8b4106662cf22ccc1410b312b4e569901c974b153c4f745998d46403c2cc853883832ea459d8dcb067223d45d241bf837e070267ac7971bad154e2a9842c99e717844cc415d8c020574aeb4ce984264a32671c5cf2009336e2848ede999b062c1dd81c89993082c8878e4a98c30814aae47f7810201ec3fb4683809e10b233bc6830cee3182663c24725b90db60c0836c9987582433841018d5a11cc27891fe805f00bc0804321805e0c82348c02f0d2132d60178dd0943b00bc50e4259805e096204bc02f012d206e017881a996700bc67144f3805e13ca43cc02f10f1023e017808e902300bc4084caf805e3a4201dc02f007519fe017867e8d7700bc35d46ef805e1bba3fec02f0ff906660178198995b00bca094c9b805e4e824ecc02f13b131b6017939a836b00bc0da40dd805e0372083c02f020d31860179114983f00bc93e4bdb805e47125dcc02f23092ede017913293f300bc4fc4743805e1d0a370c02f0dc1074e01781d2809f00bc0274b69805e2da2328c02f0ca12c8e0178cc8961f00bc6614b0d805e32d2545c02f195d1bf601786fc8de300bc3784a4b805e326a501c02f140524960178924931f00bc4c7495f805e257a431c02f10c5202e017880a8feb00bc3fa4687805e1a1a2e9c02f0ba507ee01781fa949313bca7b409b8306026a508c02f104a1e3c4af4803805e416c401911c8e2b45ac85d80110e2926c6275909a92a3162410191fb211e06b247ac8f506aa1de467a960a91eb0d5489b8723275d23361eb8adb079d1f2e58787ca907311cc3ef47cb815e33343e542fd85f60bf471e4837805e23d231dc7f90c7520260178167101520169ff862109d231b214fc263043e087414f47ff905a1b7a31ac77b0c6a40023fbc02f041642523d2c02f02ea020493e47939422292a00bc153002d07e62c481f88eeb1cfc95243798d162404017868b104a0de436c45fd86ba1dea1a9c3530bf91cf601c89968cb352245ef45d99ab638e21f1c25321760f8a226c0370899167e24f8538895311cc26c43e387c6094c01b8077089b5544a8544059f9249ba1f4c20b14750f9e2b8835e87cb42ec8f391e487c7094c3ca43d9804a) (q (ReplayFast.packedGroup 6 0x2b219ec33d10f50c5e0aa80fd0aad0b860ba840f0066217a167c0e7159d07168ae92ff02e907060e095b10ab62bf20e0c7270ece0f0a0bcc511062d047e0bc90bb0107020c6dd82cf1e16116c783408382f200e40e28f0f0a4e0b3c78585e9010638cc13293b3023e0702167c08307e205d40a58178838b1c147838179008a07146dd82cf110e116c78542cf81061c140bc8175038b020c1f895690ef207120bcc2e107e21122041c6f70bda498c14e817904a6225c31c8e6301063c344268f0f059e36ec0208f071a56148c2948f051e121b943d58ce51286251c43b892b088a3bac22d8f0b2412180475a815912de19c42d886450c92191c951853d0622203480c4897909a3c3c78387590eaa3ad49048f0a8c731bdc2f6884d1e1e020c7868f07266e3ad43ac8cb90ef2498c03683031d92309c15a8e7f1c02148c29486388def0b3c170cdbb2a323c1a167cf0707e23c2c167852d02d63ad41f88f0b01063c347838f0f0eaa0b841818ec90dee309c9bb8e7f1c022c64291848b0c733c144968f0885c33c1c1f88f0b1e1e1d5419882e0810726941f893811d92213478789a524123ad41818abb0bce3c1c6dd8bc9088a128c2918eeb1e12225c2468f050c023be42b186390106406c62849a59e0e21347878f0b0eaa4e0476489a51d6a1de46ea49a58bce3c1c9d9845b1b752136426852d08912136296967b17911f2647789228eb717ac8b046f79db6113c7834565aa1a0ca62f082ed8c0205620e0c26f1d6a09cc78582651cc63a7c1768f09061a0bdc09586f70aca0ca4614858903822bd22b2ceb51d3e0bdc2b246f79d6a3a7c17b87210acb01b43ad8f0685db07d4787411f9e123ad42f5811f1abe00343e481bf1d920c040d389a500d90b3e2278eda823f3c2409586f721b221341808ec9274e07541548e01059e3c3473f802d197e0d8417882ed023e1592426d0d9053a3c24095872113f24e9c0ea82a91c020b3c7868e7f005a35449898edb109a1484819934b1e0927e6784812b06b2552476481a70c0e2c147588cdf1c9a3c323d5c7ab0f4e3b2478682b717c927be246843e8f871a9426b47b98f721f0a4ecc097141524de0a993c891e323c449b8f4905ee3ce249bc2fb0602520479848f19c5638b417a94811c89226e2ed815890f3042497747d986060c0471e47d3907213e2167c2cf1c0107062cb820b140e2b340b987d303824e14ab484b48fa7082c5038173159a03249fd479b8b7e16e40ac46f182aa493233cc8790f362c3a33bc63f29ee3d4432c8cd3291d18fe5478c3d19a62f7a318cf9b21e9154e4af8158840b2be45718b01040a170a266c4cd0aa518663569554833f08640cf46058bee353a18fc6051689056631f80610c7100fe247803f0936177c6a3831f10fa2efc44d81591b3d163e2ef94a3126e18e218fcd4709a10a66659920684db03845058ace849f018426181318d5e20a409880610c5618c414c900104da1d044f788b70fb2197c30c906b1866093a14ccd8b0262018481281310d5e1fd43b588b701ba2aec048806110520a64b1b865f143e42ec8b68bb8853304c4357923707e23272136c1310c6218ac03086af2746276405e9123050e0a6413688f1063e0b42098c829228e163c3578677026215c43e9810907ae126427a458f9052451c98c86af0cee19e4691868522ce448c51086f1148e451456c858f23a519e64148679228d05160f5814490b7081c42d4979875a25e24e4d5dd26b923e64308eb507e23af422a8eb88b8f044c2e3486190c23b0424b849b090637e47598e2b0a423aec01681a51d6e044cadd85c690c31c14add8483093612647608e2b11f2384c7ac802d092e21847af81a52656213449983f11ec63d749948f33024e1c0485d85b505de0994a0848f9892e3b042ea849b1c5637e475d8eb3005a069447c4999805a4caa430c8611d6d23e63d38ad290c3218475f48f5805a06942e348619c5656ec75d85d50dca1e9c4308e0f203a23e446748618f4e1754089802d034a1034430900f11ea355c7a282a91d1d23d6423932b1d651f0e3e185d2915b16dc2df8bca9133083c6664837977612fc03b8a7a853320a4318862b106e4e8c31d865f0531218e85989988cef19dc090481b89d2505a403c63d0c02257c25490b0859b0b34154962c8ffb1a343df47cf9e5a1d5c79447cd9da23b1476647c58a5a1dda3ddc7bb0f8a174a3e4c0610d1244a4a4685748f7f018436d4749a2ee43423a2c207100900860ef8020836f395c30081b68ddf084c0a98d648d97243448988ab1fea0dbc0ec80fa8d7701dc83a4637890a13e207ec07702aa4224866817300b2267c07e4633a9ee2f1a316cfa9284d157e29786fd28310246048806127c502460489319105223ac36c4091a632024441486d90d52291a23fc1b3218111f66f490e90db10a6686f829888531824214842b9a420092029c05309b101862af806115761af423e849b1e3e380c21585230a5214b42418f111e363c84ad68efb0ac61e9c14e8089198511f6215805f07e2018491286330c5a18dc1338271011a37747e58a9b1d7110ae1f895aa80cb05040e0406180c2082c0a08a071b45018655d855f00c228ac4128065052b0fc40a5817480cb14a429687d480c32aec31992250abe18b431b806507e2018436a86cf0906125c278847d0856) (ReplayFast.packedGroup 6 0x160420891c72392119c5c48809014e274c44083c884bb04045c9839f159201dc5388401069103b61cf8ac916f20eac5a4839d04ba03b45c1425d82022e4c27488270b2a0e7c5648b7907562d240808b930ba610443c7919f00ee29c412e8b590a822e248cb84730d7203a426c81df097615dc5b48cf50a960d3441383fd087640ec2928907138d15060808b93073e2b241d58b4904ba2d6405388270b2a174c208878f233e06041ee820301aa492c1e488710cca214c7fa88570faa239c4898a15149e35ac0d9854119ea2e322e9c39f15922d241ce810117260d2440443ab8756491c5c1459194c649ea1d5c39f15920e4c076c80902022e4c1cf84ef114a29242c084110f1e047c07684730e5e15da076c0ed09f104061cf8ac900be209453883ab0d1615c45c188210b222de41c98595255a223442688c1082224543c78101233e174c5c48cf528f251722c8c3ab0d161e441e093508a7f017c53884db09ca40b45c443ab80be29c41cf8ac91692029c8da8b890792215484683ab17224db4200c3af00d90eae02f8a71073e2b245a480a7236a2e241e48ff5117e1a24412878f0b221f6c1c6888d11b904062c88100873f0e7c5c9805f14e213ac1cf8b9300be29c446984011706082429f8b49001a2e5c40a83ab118202ec42c858317224ef44d588f0873f10045c182090a7e2d2403b931f001a2e5c1d5866b073e02eca7b8819258a16045c48b9108e615e4397c50928f1100644b84011726234c90c440191d2083c29f8b490cd610045ac807714e2081c3979409073f14fc5a4818b073d1cbe103853f169219ac05080c5016e210c3978b8901d2427c0fd839f96f206341cf92c51721100629f8b490cd6464c5bc88090d42212420080a10b023f8a29fd2811706225c0068b970a7e02ec2c08583019248745c8453f8a7e2e0a44bc89700be13a45c948f180ce43545c448d380be29c41038331001a2e5c2b88b8311a6032403692f7281223040c6891511e22e42469c05f11a629c2478c4eb25b523a60068b9691a72d240a08a0711a60e345198ccf16f20e5c03648d391a623762b88b8291a7281c0a0820b02e60cc4566806709d603b4410897d29ee46a45c49479019a1ab427895552b961d9c7df92b68a7f14fc5cb484d909a003439b8ac8912f13ac538484d80be2134538485f80be29c41d6884d89d602ea405cb9315922e0c5cb91f7101301dc53843b5876a46f23d5c0d101e11c5e22b8dc28e070f3c00683cc8def0ee497441b1819202dc42f820b036225dc50e4671894252b232fc4ef01b1036e0a490a281b3036406d465b8cb62fbc554806c8cb72fa45ef83371809036e62e8c3d066e325206cc0db01b1192627c8aad023d191632d865f0fe917d634a815e8bd33d0c4cf88088a3707ac4058ace8a2711d426c450b90461c5c2e944cb8ab64d6a263c10907ae0142056c0ad09f112be4118717139d108635786ad28490f4e2278eae865f475c8e842998286282c09d8298849b1c842ca84e08497453431c41cb8b8216ec126832e832b060494a40dfac1a456a041d3750496135a028d56900ee01441f880df0106191427c890126e5020e02883f101be19140418077155a4a1c9b9408387e2037c3bc85e90106469206fc0df0c8a065403b8811011a0aec807419580f62f6206fc0df00a23e841f883d30a423e2c82f8e4681bf0fc43e6405180a20fc4768405181be126c0ca80511bf506563228ed280a3037c2418ec70b9e037cab48885096e125c76786110812192c82088e5107a214472e82170bee21cc371842100a21de4296900f1c5a54f414e899880a3037c01c80510906014cab492e9110a125c24d8ecf039613c409e882f0a22374c8e487f91e9e0652210c79f2b7640120cac0df0072014424180532ad24ba4322849709363b3c0e584f1027a14448e492a7164614840ca405181be12dc32288010fe6132c26386ad1eda106424d8a17092e1b8c287949d07e22214ab4877b00a219c409e8f8f1c363dc47bc8e710b9e17d43259041042e4952028c6e31eda19147c88e1d1ef63e347b98e730c96410410b85fb00a2237441e88d310e610842ea853b1f2614b44788f87288a31fc1e1413d9242188459840df81be12bc28d84190072123c2528a17208a04f429985130a16367c944413d891e411440085230e06433408d94350279146e06f848f10fa55a416744af8a42037c24780390a4e4114953864507e255a436d95471d9e403c0648921059e3f0443e40dfaad217b401c864501be149c258847708ea148415984730a5a511438283f10db6551c9748ecf12424d4c4538b3316022ca46508b2081bf19141f886db0c8a17b401c80df095e148c23b851b0e060454324873c8a3741ec03d91a481bf55a41f88f8b0ef217b432280391c5a511447c8e470a361bdc24590452a8e13ac55b80df1336514c81a46f7896214cc23a8473024e245c9c38d9f2b95146ea808f831c2e3e142ea802d060a4c847be851b225e3e042398b308ce30504a22464980f62762323c2cf143621f49449451142d171e7168f811c2e3dd427b8f7d005a171a322c3f109323b3408f84551da1095624c811e846f1c7c474410d86ba3d0a004c10d10ee0c3412a8d67001208da31cc5dd02b116c62b0831e80a70164029453d806e01040ba440f89f211dc26c40ad9b3e)))) (q (q (ReplayFast.packedGroup 6 0x259c53a4439887209bc974847f05520ad421c826f2be6436c1f880370426362c8fc807b0fde15bc2f98025248a11a430cc48b0a52286c0b945f3803e48322b7c3f10ab33cac773844f1e4112fe2b08b2a88730fc401b90bb010a016421c44058fe2101223fd0971e563c84227900f1dcd11a6795813d1e4d0ef626d90750c3229b21d1c77901b50d0e29e8be4862b180444d42698b2a19f493041b392c611b207ec269002223ea04cc6b1142d00be5d883a300ee29ec1de8bd501fa00bc5e783bd17aa157464c83a3036601dc53d8207062a4b5c488891310fe22844a98ff508d22eec4e3806701f603340698099173e08b411c8b470ade0d0c12f4469866e38ac9619274877b362c1d1c3a300ee0ef21d1c1b308d22f1c5d883a3071e0e9c1058bc115ae2f5a234cbb1071a084c0d9846921de2f5c1d9839b0f3202ba234c38d2b9a2f5403b8a7b01fb0d5c1a680fc836701dc53d8141015e2ec4234847f071a0ecc1cc95cd17ae2f040d98bd488ff11a423f8c9910260d6c5eb87212b5a1de223fc077062a0504057812b0b3a2f442c5807702560c540a080af0b3a2f442348bb108fe00bc5e7855b062a16244338fbd18922f0223fcbd70f1e209cab64469828201dc5d88bc707460ef60178bcf062a156c319402fa01e00ba0d9c559289a03f65dd84bf168d00be07e800d01fa165405785f301fa1e5c5e88183005e433427d81b32c5e04ac234868f0fba0e346be8865211a241445d9433111a2f041de8bc688d30554017855701fa01dc53d8469036e3a3444e831509f21d1c5ea44698b7e19f481d87dd101a209c1c68469178d06ce0aa8557083a43342f9876701fa01dc39087250a4a2f545d881b308fe1ee43a5878d10ae2f1c1a087368e9703f43908bd50e4a01dc746831509f21d1e2b08fbc88ff43eca9941b38e4232643928a7b040e11fc0d98699142e2e7c5e68d7501a64bca017c0fd0fe21fe4400874b0e7e1d1c017919f17762f5493087d5176219ec19b8737178e34344c58bc08f2f4744284874726d214bc39dc479223917ce07e800d015e16145e891d10f2e4fcc3a3911c81fb2f5c07e85810b12160c05785f317a103f65eb80770e7603f45e38a3d062a02ea07ec0af17ae204c03b815501fa0d5c825812b17624ba418a83b307aa1674a348bd081fb084c3e58bd50e7e26241ad80fc8f97084c3e5874b25220d3407e47cb906e2d1a39dc1410e760cc439b8bc706b60d345ea8bb1177657bc3cccbc10b2e226239dc20b028233da39bc07717620c5483783a3074e00345eb443b88763902397c3450c4625d41f987eb12ad06ce50a81b28e27156c22e46f189f656c2338c76f01bd074ea6881d28cdb42ec3fe900e8cd70f8c31dc9a901b517ce0c686f085a703340ec905905a50bf61838e2882e30bf4966408f9066023a061c141041605c466480c31ea5152e2b886488a8f512432441d3987a0e5461841bb99963244199834118dd06d63d3903881d749fc01e805f01d606d42a581bb2046434c25085472a964d0c1eb83890f9613d20ddc0eb24fe4c649a1954b2732003402f854b091206d404686bd093e174c9fd871303763dbc0b182d103de4aec1c88ed31d8636a4585866c8377174c9fd805f036a152c93f803d09e208ac2db93ed0376074c6f245d3807a06c22b9cb9b17460e545ce454ba4fe4272225ced108963b0a20ccee31c5e3b9c72f81f51d3506d693f896481d749fc4b293990ff603ac3579443036a4aec006927324fe017c0468091072238b47688ed51a063ab49fd8f6a836b49fc02f86ad273a1aac2b940eba632152c93f85472a9602dc0dd86af28861ab401e805f011a15c442181b501d610648c5822b271650bc905454b8a8e15c41eb4547a4fe552c36d8825225219c49d3849f1b290e8e1d283a3015d15062f0959910c514fe10385f2832b0e640ca400985f20022272c799203d03fe07f8546834713bc0d144bb902e3cea256c7ef0c750bce0a882f288771f6439d44218e4243da20cc05f084110461a888ac881b1604a31440184322b42118c015046100be33e802e876b0a8c20643ab840e335a1cfc35117a50e762db8f7684eb136c6ec425d856e0fe2080c59b09da2482076c4db155a11cc62780ed0b6e106425584ad0d2604043fd92130aee4e7454a410188e6571caac81eb04e903b623985110d62285c76593970836290c25584ad018e555a06dc0db16920e7c07693a5172e2b240808b9300be29c444b814998d647ec0ec8f3d121d04060768b97073e2b2406d8b4909d20ed206dc39f01da2e5c56480db16f204045c988092c7e01b2080c101073e2b2406d8b7901da2e5c14e89c1137e1af4416868d0a7e5a5a080c0ed073e2e0c405839f01da4e945cb885f1591036e1cf80ed274a2e5c56480db1706217c40540db877226fc4e0839f01da4e9414e810116b201dc53880db0ae22e4a080c0ed172e0e7c9d28ac913f60a0c5c1880b075a017c53885cd1712139405d40ed82022e4c03b931f073a2e0c076825d16920e7c1e08149266a104456487370175052608080ed04ba2d2403b8b93263e29c41e0839f159227044df8b590292047c85186950b0210448e392e70fba122429288a6873b01dc53880ed04ba2d241e0879102022e4c4e089bf13f62d640a490a30b02533212ec0ed02022e4c1cf8ac904ba) (ReplayFast.packedGroup 6 0x1b1a18cc3710c5104de8ea813684eb195c14b94292b810926a428ae6826f0924248900f0d2a475424a84910a5a0f941ae90c9094e128c0328521053a037c2f18319073a12346af87270de604dc1c3860704ea171a09bc137290512b63038050892b0c6403b8fd3201e12461f2826f07ca09c4a89839d87ca09bc1f28271093255da120c5c104820e7221ad3851bc90bb62ef82ec81830b8c06042f38282082c1798de7010228ea1fcc7350bf615221d8c4e721a90ebe0a08938812b025404e84d8810746b404143a9841624941d486828493092434691e4875357040fd8491092a3e6a124c24904160ea42b8800d0d1a03ac2cb81c724365112124c68904921b4c03083ae8493018412486cd075f19b4a8942498dbe01842b88249075e1a3408443af89323daa1d4c68d26fd092634683d68107092402d8082873701b469f8b3a86b750549de4325ac1a0c549a6405380a60c6618c946523cd0c66029835723c909661f180da80a71ccc192805309e21ab43ff405384260fe41cd831906b60c9412c85e7288e1a5c32a805321022ae404083a906d2307c99793fd12490ea69318ace87370d6c192839b277a01dc2b882131e86267c83f87f10fe60c5c1cc851b0f850e6e1ad83250d1a1b24109907f0fe21fcc18b83990f8607ac5b18acf0286280a1ccd32f217a2eda1cbd3751fd22c0c5a5903686d3285c35290f086b709642b89556869f01dc324432580ee152a18cc25905a7179c9144259856e4ba206fc06104b2037c3b6862f0ed2194416985dd20010b860a0820b221e0b8212cc06104b21a541b442d380c21dbc12c867084db4f3493d84f8841f0b3c878418981aa1a7c42d4099891e126c268408f89ae122426c403b8076036c2b0818901322e54047803b01b601dc5378213041e0cc45b3870d19ba2ddc1fc83b9005e41d40a4420f81322e54047803b01b61d845b341898076036c2b0808f01322e545c085890076036c8958b66811f023c04c8b9516ce2b1c01d80db0282165c377889916de57bc5bb408f81322e545b3803b01b61c345638b81068206244208b8b065e2e3a01dc099172a00ec1368b8105a62b1c2cb85930192083c1e28fe31fb23f545c78b671b122ddc047858316de0e6c79b42d384da2e0401d8099172a1aec5b3886701362dda136c07720ea00ec04c8b9504da2b1c0648b67074e0b4c837858313262e3a169c03b0192165c149c3311f3d09b604c897917290806100920101ca09b2100c6b322f61adc523409b8772573201dc0770076076404d403b80ee00ec04dc09b09f21aec08f409b80ee29bc04c8b95005e1aec0a48ac70b2e02645ca807714de081c04d80fb1fea244c96d8b2d171e156c5c5847319b5026e0338acc80770264017807714de2e5435d8149158e08042cb80cd03b6034c06a8b57170e1ae401d8583171e571c8e4847324261f4c5bb8edf0efe107427d850917162c0c2ad854511660b4a01dc07714de03545c380d316ae1ae40668099005e2e5435d8149158e08042cb809b1026081c2d580bb121a2e04455820f00762e3c0c695c7239211cc90981fb0fa62ddc76f877f0a9a2c0c169403b81322e54409807714de081c2d5890f1292243448280d5170e034c5ab8149158e165c3c191d923061ecc23384fb0e0a13543ef803b217612ca01dc597016e126c01d8536829316240a4409b805e02645ca807714de081c332809b171e080483a92c484032e541d88b668137199404d80992aae00bc03b8a6f2572378c5238201170e0a4c7fa83c905cb02844c9429381322e5403b8a6f117e25fc5c0835b0ef108068aa9212813700bc04c8b95102601dc5378207158e0a4c2c48319255e21b45c78b87235e2dda04cc07714de0b94411832517020804017800d158e0a4c1d4809b111a2e3c460878f084221648cf850b079202645c34201864a2e04172872110460d3c1c683cb158e1a544e78b8f0b0a08021c0d08f00fd0d3e2ca82e50e425532192c2e5064a045e34a83c7022d0c9603b9075001a0b943908595064a2ddc5638b67069e16145c784af14a50d3e03b8a6f05262b1c0178397040e4684435908d1162243c1a785ab16de1f840ca42e5801a01dc83a80db0ac22d9c2ca8a6f21424b5c487908d121a22ac56382cd1702209c1728381005e4db45c7878f233e08921c0c5950d2a503caf98d0d0efe0d345bb819516dd0b961cc83af16ee2d1c34a8d0c859b0e94b2c424583ba22c2100cb6700ee080483a906e84030cc41a0833301b6591c5b7407f840216146b8401980220064122807e85371714172829a83cf221c009806127c615bc2f090bb24120fc4acc81e70c562aec15d86450536287c25690c9135a524a0f3c06127c615bc48585e1217648241f881e72b32017c3cd96011b1a18041c085f3261e0b3463e8543023e4fc421a45f38ade0e042f080612c0227d449e9598870336342ff879b110e004c03093e312161784acc86d10daa0aec2a9829b070215c47c4456f83ce566403086af026215bc36886d50f36221c2f08d8d27c60054aca85530bfe0aecb168679261d15be2b781311fe115beacc82cd0efa490409880612c02018444393f70f150b36346959883cf56640f380612c02209434588870bc236349f18013002a27d42a995950bfe0aec3c89093161e0b34916447f8ed622da234cba900da)) (q (ReplayFast.packedGroup 6 0x4fd4746887d16061fcc35a9001064a09dc1f1907481cf136c55693f509a501d654b85831521015600f820b0426077c0fe85f5082a01dc095804302d214b43bc917b017a1844291813b094e56c42bd804709b613e424c8483015a12dc20e8b032c16015403a89b30b562444487891911aa423446180e70e262ca458e8afd16120ccca7e40e781ce3d446be87131565039e053811501ce3d7c7b095071ead045638991e31872321c076c3b30b39039e38980a9991a312c1998c6880eb10542cd8921188a02a403a845d0ab64d6c59383330b1231a2054cc45103e53f44608915092a2c9c0fc81a90b3a328a03ac8d71226236446189b3188a12549ad955f06660b7a02ac5f5003e05a429687790086148c023849900ee126c24184f9096e56c48bd813b015a2c0c26d80bd03be15ec253820b04261d3c70280551c2238547098e0f0dca11b480a8ce480ab582cad8861100ee49ec49081cb188a0ccc16f94f7188a0ccc02a855b1c46387c2b18c6480ab0c0c622855b20ca0ccc5f54047803e05a429685f50ef2177c03b8043094e04ec8bd81670256082c10981e3023e2ab49f880ed022a21f489f8475091e10cc30080472002094c4069263053a0dfc6e0805508ae389202ac1fd004e01d4422884b0152000c0bf81ab211a243c22b85a8803f349430c8077003e13e424180550a5a1de42ef852301ce56c4315831a80ab007c2fa80770906126c27c861902e605d456785a100aa0cd401c88c50c66307c50d8721064217f4868882b098e12b49f3933a803f007c021803902e9007e31a801f02a220043f9952f0f8a0fc4668415182a2180a00fc01f0036483231ac7790a5a03e40ba46199a4a186408d804300ee14b4291877922f656c40a880ad0c5718041cc4151808601dc08f83f1155a05dc0a8913e86ef1f541bb87dc8c3317d430c966f0c561a8a319c17507e21de2315d66f1fb5186630c835d159d186603b81eb23de00e450145f59a4a14a42fa460387e205d22fdc497023d17d60ba83f10a4e1de2146c2a9051917ce098960103ce36342f082a912e5178e85d84368b8f0a0c1df818b247a1bfc93545c58b02166606480648b2701dc33745458b82180c9c844f3a90a19621bec3c106f90e46084818b072112e609b94228963346c04f447b988a516c27090ba881b09dcad18ab0877b14a43ee432d8c42189406d42eb8bbe056214dc0f921050976186875905f212e4673423386ba0bb2110c111010d05f614d880f05e1021e043817d04fd083e0a1907a8203274c94c90a281f301dc2f693b302023ae41f880f90ef2403c022888507c6047c1de87fd155a083c40087f326e247e42cc420f859e01ec03b84d7227e23b409d814f20961662080c11f07e217b49d980f900ee1de40808885224e23b42cc84551d79040680783f1242a040480785ed27660114109825d041e1cf402c960723f228049bb87f3003e186489f84b1085a025c67b420f8bda4ecc807821304ba57cc03b83f101f21de40808045110a4ba437b9377234a186483f8a01096208843f8801f08ee025c23d94031f922ab498282eb194a390c7ad4101a01e0aa42f693b305c24ba407c83f10ef20144156950113521b5a07cc5ed234a1484293852d201e4ecc1f8804500ee01ec0108fad01f243442fa9031201e17b48d287fd07e2047c0808f2308aa3c6a07cc5ed234a403c9d9852d00423eb42068cff0a42149c02285930d2a03e405c9377055603cc4f4926111e60cb403e40f98bda14b49d98acf19fe103401091a5201e3eb42c9871d21d61a543fe80770a4e0114258820f05761ef407c420fa67e08cc08f8545256503e62f68521234a149c807840d276614b40108fad0b261a5425880f90e3a1ff403d82bb0f8e083a07cc0f908ea3da2107c0770bda4ecc279820f0c91164e2f68d5f0e4e1bcc2b7440d8bda469429085270a5a403c9d983f1008a57ccb0382b72c6a4ddc36d80770426412c6c58a01143611dc5568f07081a3c222b7c4ad0df20e1a2a9cef31be907d671b8e671e4e07d4752454f87a2181ca9c44ad87a212b2264c0c90b2e0a3a01ac167006a05ac04b84c9183d129e41184a68a9b1de433540ed81da04022a5cfe1159e2dc22a4c27302e907760ee88910585132e3c795d4864318bc3b4876d002a31b431a430b8d42034c277885a8397132c33b414b8e4e181c3798386802b1dbc2a4814b002a42e43e881e6802b15242ee82710ede0c2c1af815325fa00540a5832124124bfc8f780112b3217140e581e70d5e35720a5c14b0bba48243b790c10a9209c4185835f0a96360c0db454b8ede17742a4814b2412430413892ff21924bf400a8d6314221cec8cd454984e23f42185d20904e24bfc8f7814b0ede33a42b889c704261a44a1f830b229e488c32e81068a8b197c54d454181aa15022a1d4f728b5150634f908523bd146e08988f48a17180c2f0815889ab1ddc3a0907289a31a2426888250dba1aa435584d50e3218e226ac4d1104a1e72268c4d109aa13443cd882500c2079c1f8854122d617841e38015223e154c63c930e89ab018426144d18da21b3c41280610a9e2e9409880dd07e21a1c3ea9073092e10da257c96b0c91129e8bd8777017a142c88944a389d601fa24ac55b25ad12462ad8d3282df0d5c079816e87cb0524b4b439d89321f721b8c7e10fd2) (q (ReplayFast.packedGroup 6 0x1bdc21c8b312526399c75d8f1b1e26097475241b380f601dc505813b02d6023401b888505ce309c07c8483270217b44f58523092e4a9c92d900f04e61de44d48167028205840dd831907a215d488984f9219a12dc1c58e971d663afc75b81b31d750e2e036807700ce196c54d8c6701b2034c2ad85bd08f6353218ccd77296e0e2c8e184cd21cd06ee3bc93810a960dd494985c1239e0f0465688df123a06ec1778319088617bc10b8ef51dda3bdc77485071de10b9e139816b0ef226a403d814125d2021436b82e70a520e7407c42e782d601ec04282730ef226a4173837f86fe3ae2173c06d06061562042c0511d863b3401b808504e60b9a0d8c11f00ee0c6c13792e904e603e40d8814107b106c603b831b04e6047c1378059006e4ba407c844b27e206c41f443d9a7e2112a049d4b90a4201649d8920507e217ac868871f1b9a147428680f307b2024c74644038a42016403b93b1063600dc2f580090a3a143433f8fc1004a0f642118e8d13da024a1ecc07709f212ac52284b487a70dec2868dcd00ee00dc98c8d2f004a0084567809f2b72341432440e780ee039a1e6c595013a0f3482d84d12a950f361e6809d274e3f049f19128879b018404e9129013a36549d38fc0875303340ed935686f353848f4435b813a018489486ab1202552c1084343813a240218fc09d0f850c667358e6d0f4e399a177cf291e561e9c79140cb81960ad48078eaf22e63af42278eb881970ad485a85bb216e403c03b803d27da02349d3831904ca0c7c00680cb1f2a350c265834313020bbca0894be86871ccc18fc2b5063242dc13290b50b7616e48b98077007a4e9c18f8f67119a100c7f589a7276e032a18fc319056a42d48b98077011a03ac9d3831f07ae10e44d490710bb10c7e15a900f1bb50c6615a900f22e601dc04693a70a72127ca8940b7816e01dc01e808d27b10c369a79366858b1afc9854089896e0224428932b053a0d0a044c08911a223942d793b4852f022408988c9268d09ee13d894e81cf0274073425980ee364a0f9c06102370024a85408180da0cec60e400980c200247d0805f89e2072a004c18709e2415400493c50b8216fc9be964d010201ec912806100720274894954b275e017c75686071aee4f0c1ec838702360962004c4f1278a17042df937d20aa01841e9964d010201ec9128009007202745de83792a9606ec8a6805f03e6204412cc0612b4659341bc93c526fa0f4c12c8acf205109668a68061013a552c3048155010201ec912803920ba155482f838708764e220f9c09d03e6058a02fc3d1055235dc1c587af05de049c15940398072015e06480ea807300e403d80811462502201cc597001200e402b80c91f3d015e6f080be8073165c04e805f052e015c3569555006600e425a4057823e017c4cf800914f209641f8805705350a5e02f899f0282218427890bf04b30274064921d09663d0424042239536196c67c80d322ea169a108c09d0751002604e829d0a0a002401b90d919810026162835b0422489404082530012088c1c6840d110a141414e809d21b2072c79490871cd23cac4d484db03ea3a9c17c86e7061a0d1c62f88a9017625346724211801214141f18f1d0ac2036a004c50508360c64335831906b6020403d82590836088c20688850a0a0a740fa881113522b3c0109029052e00220facd130455002604e954b0396002424b81f52812374c82d8b30801308446fe8419082e113c4638f211d46002473242598632106c111840d110a14141ad829d013a10cc3ab8259244a24047e1831f0282329c1e681ed130110ce20d840d013a585a18fd6171a064a2a18cc41b0a0a027466042c5910a141404e8c52844714140e580372b76136c282829d0446050493482c509e9088e206829d06320bcc111431989b60c6420d82c5abf214141ad829d013a017c66086fb0b620c7c162441b853a4ec218cc29d276256ec20688850a0a0d6c04e86bd04220f8c7618ed11cba37f476a85f7082e1d5c18c431f853a019c18f862d054a1f3a206c29d01d50d6e14e80eb06b50ea62ca880286b7027492b850507520a741ad8c272a690ea614e909707510f4eb27937287530a7401b916503950dfe1e98ebc86b702740758fc4866b00f44434325802a093c03092ff0e290c6e01b955081fb098c07e430f831a1dd432981e123710bc634e900884eb49ec32441b98282165c0dc424180c2451a0e5c09d0db5061e04e87be82d3034c3f6915711260c3c2fc409d957605a426d8187013a27bcb3c4187830e05a455d813709b6027421f80f90819061e0b4805f15760f8c536417f828218c20b4c68d215a095404e86c1023d05460308276813b1a3409b835b026e02747d0816909e205420b4cb0302d1054609b809d1f422aec346929f04ea05441209037208645c438085e70b961954ae081eb12e20bc204ec1510d1a05a43068b032b464ccc76b80e90cae13c4ae0926d013a13c455d8cfb13aa433409b86851f7e245c28a838701e642f20b4cabb026e1a340c3415182a205a4b2687ff00b204dc2f382b724c604543a18acf00420ea41eb4169826e179c15b922882a305a4b31815082d305a409b868d277905a609b853d132d054609b8abb04ee0adc85641158ff61fbc36f40e781ce106c2f2822a81cf123426d85e5026e2ab434080f901ce) (ReplayFast.packedGroup 6 0xde9809139268100d624d80f880430aa40fa4009801200d403b83f100b22b3c042808d0e3e1de42f583df0c92025c9e780210362135a010c077006a0164567808500f60fc4046871f0ef217ac04993b107be0024324809f012e4f3c01b8b43110a0b44868960b25d202a426c932f0b82032c0108499055a12746fe93c3114e181c7638ec3011237ea010c035001201649748885011a582c1f890d1159e1c7c1688779276200dc5a1808507be01dc32485eb012e4f3c03d8093013e02a426c932f0b82032c15d80210512181c25684f481970fc40f7849b2786181c27a402180ee00d402c8acf010a01ec3d281fd01260fc4046871f0ef24ec41ef80090c92221416885eb012e4f3c04f80a909b61dec406803716861c14868960b25d20084033949320be064406585810a4e13d47a885ab12263fd407d80d30cb25214600824911fa301a065c08d00b20fc401a8acf0e3e02143bc93b107be01dc00486490bd6025c9e7803716862214168960b25d2019c45384b300a223e47a882df0196196457c81c10b79032e1808333188a38da054d0d10912121c23b84c5057603cc11b8d60813f16fc2188512812f2884b27851281270fc402c808d0ef2021403d8009006a05541bd95b113120f4c049408d806a016401b8009011a4ec45a185eb010a01ec974802107e2025c1fb914d2902395c218814b0f99025e04f8097006a016401b8009011a4ec45a185eb25d22b3c01083f1110a542c47680a9080643341348f68815301dc32483f10892465c9d886952a1613148ac841d09ea12dc4428275053a019c99786090f760414886810703de43cc0dd81fd12b652c417a8cd500d9027e04b803500b200dc004808d27622d0c974888500ee019c47c80f90932149c290849b114e498486682751f86196c54d9191097e16f204bc08506b602141f8809d2a9600d402c8037001202349d88b4325d20084a40856f03e502360048059006a0fc48ce408580b20fc41f19205010901660048035006e01dc1379631276655a40b6808d06363d0c2dd8a0300b210141ff405980b20d7a004c00907e202343bc871b006e00241f8808d0ef20754b1a920500f6032c01a8021110a01dc04f89e90e3e4bc40f0801f02aa025c8e7842c813f002401b83f1011a1de40ea871f240a4364978829d2c6a17ac4428035159e0b4403d80cb21a200846c5960b071a01dc3fb80ff11f203e424185f50a4213e426d8acb0afe198c04f82b3096e0f441b09111188a53dc2ad80a90b122c9a07fc03707e21de40ea871f240a4bc4b1a80cb21a20e344428077012e4ea49e783d10df20d849b2910d0b02112403b806709b6220c07f855b01762ffc7cb8aa281ff156c05d8c88812f1c7c97887790bd6434411b843f0b9658ec27c408d806a00dc03b826f2c624eccab4816d02ca043418d85bb140655ec937400980ee002413783f12ad2113202cd29124dd002601a8acf004222141f880cb07c6023402c809d0072552c0e58901010a002408d923f0bda403c24182110552027c1e88215240603ca042c1c50c75016601a8021011a02141058885159e01641688097056e0aa40fe80cb071a00dc03b80670c9203fc47c80f90bda42ec26d8483092e473c4f580f301b22a6c32d82310a221a849ff8f97149a150a07fc3f10892021403b8649006a0084046820b110a2b3c02c82d1012e0aa40f080cb07e2136c8e780ff0bd64bfc33d80f3064e04a452a94b90f7a1f1c2868c9b2a1503fe03b80671352153403680f32c5e42948f98b31064e496494e8ae1089e088a04bd3b1201e58bc1eb405987e20164807809722b2112202cc7fb0fe62004042820b03c202340658035159e00dc442807705520adc16580ff0aae016418d915916d210bc267821f0c8d03fe4428035159e0b2c1f88077286a1924a8586b5110a20047e18035006e01dc03388f901f217b485d848301b22a6c32d8497142e01ec7b2830b1f2e46fc09e408581960fc401a8acf004200dc0b98925010a50d404b82a91436542c24180f8812f0fc4807950a810b00dc03b803502e600845678925029e27a406580850c9208ac15491ce811b032c01a8acf004200dc03b8571042605cc492907f029e27a43f9808504560c8c01b8077006a2b3c1f8857104260084492817313d241fc3f98885011a0a6c224408dac22103a042c5b70732103c2a34035810a02348ae8034811b023429681b2811b02149c08077011a00d404b852b0969025e0428037006a58d403d8161110a01dc07f826d012d03fe9c0808d028d025e0b58167012e03fc60f416187e205ac0b092ff0a5a046a0b0c035010b0fc412e816b25d205040b082e70a4a14b48ae807b010a181c0f684492a1613344c7425d87e201dc04682e724d24574296950b0cfe0972173c3e302d60b9c4d483a2806b05ac03b808d27020fc41f189a90ef2036c0d9803504bb01ec4ec8104806b00d40b583f113520f8c3bc80db036601ec0a0803707a235dc4c7807b07e24e0403b808d02c21124a8584cd13b2147a01ac16b07e226a444283e30ef2036c0d9807b00da01dc046857123f210e432484490fe200d47e18a0b102212c41ba81bb05f20dfa0ddce9b1d4e113c75141b385ce4e04139816b0ef226a403d8253028201dc0468037110a03e46138523092e120c2f6900f254e27ac0d985712be6))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac04b401d82be0d741aa800d0e42208c03f84eb003a2b145838073010e03045908625202e06245738b1b01d21ae41688fe901060dec4c4826d0abd0306006872110461344afd8b3516361f9458e4087826e108200ec82302be04dc39089cf00fe13ac0068cf902be0d741aa8331062a1c8400e8b6d16c22dfc2c2808716fa2cd4ad8861109a213ec01d86750fd25882043c585071a156c2d380e712222d0445083c128f62dca00ec07f09d6003467c815f06aa0c543908073010e30ec62d80c10b021f040908d91166a23ac3948c870fca156c64085a71222244c47f88a11fea485c00e80fb083a300424283a88243184426887f5191e1a646ce40c1987604dc19887211046444c3ea8d950ee61dfc3c880dd0c2231cc6478195061606244578c01190221fc0eb408780e6208c03f84eb001a33e40af835d06aa04dc1988315071a1c842c2859522261f546ca83770ee61dfc3c880dd0c223a940438c3d018258843788d52810f086c0c18585230e02940908c59140a317416d90a71f2e37b46a686cb01a2021a090c21b014a161416b82d918ea429c6c3881d1a9a1eac6b4407f801a057c1ae8355026e0cc418a872110461084090859522261f546ca87730efe1e4430884eb19f20e341f688b91156230448a88bd10fe06ac191825f226a170c1c693dd0ab601fc1a481eb032a3194631966d131107ae5ba81eb18f50d265f6819517ed097e1c683ed1182216448a88bd10fe00ec039825f121203ec11680cd05a201fc608432386464c0ca334323871a0fb44608915117a21fc89a85c309462d946218be103d701cc0ebc4bd04bd06ae67c838d27ba156c0eb832303562c0457e81eb226a2624b368afa86470fb445e887f158201cc13041d7871a2c5458991350b862624588966d15c906ae1f688b911564a5c16b8b2f03ae1fac437412182be04dc090415f80a6057a060ccf90efe1e3c19185850306030488489e7032227940fe8c2b00e6169ca8a86cb121a243c48980a3014a22ac482908d1fea0db42b681ab01f64354088864f08de03444644323810a172461d40e7814e039a18ccdc7060e369a18ac72100a65402189c00902e9085616e85aa83e3027410a407d837e01f202ec1f100b90c4604e8a3e85d70f2c45142d382822b7a167c09d26890b2e04e9146855b027481742a1813a1b62120c09d0481096609b8dce84ab02748034205813a552a0f5c2050195072615189c8826b0bfc09a405d80ba13320e3c1a713a103161388033069e00340a0864115b61dc41f894a50bc247bc403405180122b32027cf031c620bfc74e40338b2e050402781cd079a079caa48032809f013c0648009075d013e02785710e05013e0a0820b031607240e383bf01d500ce2b88033071a0e444c840338066072c0a08571079e082c0c581c7018a126c278805310862a2c480950b009e10ac3414033828207347b790fd03d600cc3fb805104b107ae0a081cd1da236cc22984591ff9077602a82ea836f0f84188831303b904fe277813f1f39039e0c185852a29038e2c2834881bf06442768c3c80f713bc1f78d6a80a70024029813705a501de073825480a7002404e8053026e05d402a9577026e05d404e805300aa2f2404e8487093a04dc02981eb01be05d40a08055217a1a5434986811b1606dc29785b5056e0ab41c182a080a7027403b864107c6036c04e83e300761aec0298137023e127425084991f3e549cabb843500ce107466a40778d2604dc03b839d062a0274b06834f013a04dc167831880ef038c04e869500a620bc16583df00ee0c8ca1e947700f62ac2191c09d0d2a014c41780e3059604dc167832285971a04ad18b0300c618347b4828f0dfa27da147c6b928ed038e1d180e305961a4c14742cb87a61122147c1370d021264a0183972a15038e1d1809d026e0e7461f821d08221a4c1f48079093a121c25084990d021a5402984b9051e492407194b70596153a1f4c693026e0e8c1ce823f082230fc1e98137087e10c416590428747027444d84110c810b2e1d1931c83d7176c04e813719fa17c41a7831903d62b3c1658b6287bf02741a743d9926e15121e9c0e7023d0e8e3408916873b002413b40778d7203a403b439b8e7e1f8a18fc31f1c7105e6938817887330f1455f438b813a1344894437f8de643e21bdc4830fbe01e21b4c2bb06d2424a090c4d102410dd6275810c8233050483d80250232520a1b4c013110d0d7e34f84df29fd0c7e96a811e80ef01dc18f407580ee01d2193c0771b0909d603b8274864701dc3e1431b80ee12ba18cc07706d10be603b839a85eb01dc23442e780ee47f2165c0770bd102b603b80ac853701dc31f426d80ee18da134c0770fa5097603b89b0849301dc532423780ee2972118c077281908ae03b93c0844701dc9f841fd80ee4fa20fac07718ed07ce03b8f5083df01dc8f641ed80ee29b20eac07712f5071603b8a7e838301dc4c241bb80ee260a0d9c077151906c603b8a96832301dc547417380ee299a0b6c07714d5059e03b8a7482cb01dc53b416180ee2a720a7c0771505052e03b8a58828f01dc53e413d80ee2a22094c0771501046e03b8aa0821b01dc55340ff80ee2a4a07cc077150d032e03b8a5a815301dc54c409780ee297a049c0771509023603b8aa2811301dc555408580ee2a4202cc0771549) (ReplayFast.packedGroup 6 0x240308fa1085e0cc48a680d1018e00440e584f1013a11f2068c4db000220b40c983e31cb63daca8483072541031e00082290b6e072c27890bb0241004e74081cb09e2000485d803925fa004c64f8595059d0246030800107ce024426d84c303950246030800107ce130c030800107ce57e42c3811f09e2002485d84372b461ba2030c5711052018404882a0816b1c846a44033806605fa048c6a90d56200403088291f4d018603080010072027404886a90d9e42ec8b580131445024605b80b507e2024421b40b5818e0fc423f87f501ba04c405a8039013a0da2063c3f1000256649de40b7800242ea05acacd07a102464148001049e0c9426a406190520ab202fc38d0311015e06880fa8073002401c403f892639f201cc039066a072c24d95768073024401c803f007a02e401c803f00ae027475f8db10ae20f3435e89e919f2017c75784a5091e05dc24d8ebb03be078c08f81cb022a0954ae082e7064e097430882ed0afa3f243d38ca52a05017e14e85d700564de420b8e3f1d66232c73b849312560abc75d8d8f1d59015e92780b515b900fe2b883cd016e21e201cc0eb0072126c21b84f12b4637940008039093633ca01cc5710002047c0e58039007e07b4173834504b900e621b8255018e02e4a868b031a42042a000c0011cea00240c38001093600040c3849f0002015c0008091079a018410280eb056a0aac7b59225035500ce019803880030024000809d1b8a37c402f400182a20024000805f0bee098c6d5845b1cc900060f5800902a206540eb8001035210740ed802700c209e402f85cf040a061c04e86bd0bda403c15d84f1092e0d6c82681c9124e066c8098fa506c20f4441683f514960c44287819883b71934151805f0b9e061c26d806104a61af46588db90812413c200892712521b8c13185ed2026001c41a83111b56431413f92fb0c52203415f8787245e1cac3e441a984f20a8c02f85cf00c20d0c10286bd03b6101c0d441db84f20a8c02f85cf00c20d0c10286bd1dd210240d4c4010dc6098c2f6923f03e100060048061156207ac02f85cf03ae06540a88009030e136c12986bd083a07f46dc8dad04c6403c6d5829d0552125c8278db31b82249c3d6898d035221dc80280d515aa076c00041fd83d6017c2e781d7032a061c35e845b004e3a0c77d900f053a0aa424b8ca915a907ae004805f1b4a116c70141d7830e120c0ca4151801205440c380612cc62ac2072c0e508b63ae20bfc03303ae210c0bf41db8d4e48bcaa082c083af00cc927418f8c2e1cb49f2405f80c2017c0c78061073a568c00480611561063e030819512ca0184703818f00c209bc6e1418f83ae065403081cb0906063c29685211dfe3c8c71c80a71e29063e030818f03b6019c55841db80c2075c791819500c2072c2418eff00c206540e5900f06b61af424184f1053a0d0c10281d703b615dc78e9277219a32920edc5230e9a009c72c8ad483af06540308497039506ae3038385290214e20cac06103230024abb418f80c202747944189862a04220c1c33106ba0bd20afc5f50a650486a8593c52aed039e9e38cf881cb00246d840df86e641e489e8d13044a0d2c38140a7ab76146a043c19100a22be40ff80e5187a021c34f84e701aa029c62085892996361c2238d4c810f039406f8c370242039461e8191003a31040288af9010e039c8fd8bdf121a4ad43ef890504d2119c8ed8c3a824330dc09080e500a2057c04392b482bf06440288af903fe048403680e5187a4ffc3f4805115f203a435c80e5187a205c043826909b230ec2338d68824301b40728c3d03222f7c350805115f207fc9ff40e58242310404e86bd13ca279c0c8823100a2204c57c81fd023e47ec1f28149121a244c6158ba92122239c7fa80c109e230dc86a807316c201841a1820502be060c5ef86af010648041208fdf051a03941074183837a48bc8a18c3882bf0aec0c7827912822f7a090c4d107160d0c10286ab04210306050819101922be40608c3d079a13c462092af186d03060648af90912028435e80c100f2021c3ef40c18d7a06445ef8da10b123104053c595018230ec0c8801d00da158461e86210eba07f4a13891312761b0c2ea870504622014198835f06e23fd4487908d121a2414029879f0fba0e34090800d15f2029c8028994824307f40c880f71b02019c9e38af88183064400e806d0ac230f4310875d0e0a08c49ff86990fd607f4a13891312760d7c61b829b122223fc029858d0182444c09f81db23a230e492f83a9083a09a2060c0a10182264c57c40c180a610840368231187a03040908c3708e61f7c2b086210535048634f93fe81fb0f043c8818e8183066c043caf9018230f41188191003a01b49ff869f186e10742b08621053613bc93d811f2c1e021a060caf9187a310406080e795f206442778c4123f6244c49d890d2122162440e823101a63e5cabc92eb1a760b0c0338b610c2201b4116835d04ed03065ef8c3d0322489c5d484ef063629048e58c2a810f20740c884ef0462014c00e806d0ac24ffc31085ad0fd61d7448888d508ba105404380a10209021e40e819109de08c42d6890f211a1c14029813f03b6497c61c8087093e444c3ee838d1b02474461d4087882a014c08240838d5e0a0c900800920d60aec694829f01fa17cc102828c80ff)) (q (ReplayFast.packedGroup 6 0xaa404e8e851cce3a944b081110dce29440cf84831df903060088083007a027422d8f1a813b009c0d283b508b63a0a041c12b039a229c3ee8b0508b64082010c09d011e04dc008874d1e56381c6e18027008a020c71c80c11e4606941da81351d0e3a9c01081cd0fba071c76840c19b86027470380c1092e29ca060c08f201e0a7404e8e07004e04dc008874d09160c3477f408381063c7204ec02b201d023e004809d023e023c05cc45908aa36fa04ec08f013a126c7018f210932004424b80b900f90276004808302e902666e387a71b81023e78e80091b86023c24d809c811f00246e18f1d011e125c04e408f9e56381c0478eff00ee00443a68f1d05de3c8c04c8f15017300242918174811f3c74241848b023e168c791407d9e361e9c78886e5001236fc22c811f090601f477d8fd70c9611c2041ce75001201fc047852d00ee00443a685290a46002404182ef1e46370c78a80991dfe120c04ec457023d0266372864b0ac64d1c470893311ee1c442ae85008107023c03b80110a52148c004845b1b82020c6de408f8a5a00246e3845b1e55020e3aa852d0e9a1e9c3728711128e24ac4a288350012403c1f1829d058a407408f848308b636e203fce031b4a116c703407d8baa116c0728f1b1e22120c67686e51df61814732405b80220e340028f7f0baa1ea41838df300fa0a9471c803500120c6402d876308b2047c03f8673125e120c4278e6080ff192c2418e3080b700144538319060e01f402d8e3880fb09c4030d0bb0069016e22984590bf638ba01cc827139d00d60c883f102ea00042f08271007218f2002c005006a156201ec2a901bd00d61f88dc7000a3b9c2288f20800b38f401a83f11b8e00a402290bb201e221c1298267053a00ac7bf8ec11cda382c15b82a9000a0bdc0268e8b1d5600f4241811f1b3209ea01ec5df07e2371c0028e8b0c9a39b402682171c1600a44f58f0320be102478c8113052e256479384971b3100d60048dc71e5600ce22d8f2080630004320402b80660ad415c803d0036165497e87dc80370aac00d80258b9a00fa00dc001043e0ad40198315055600f415c8e752a02165438e8fc1003600d4247849b00c200fc2c780990a42238c03e835104ed006e01e8e75003600944438602804b000415c82b5007a00cc2ca80b9004a3f0410f82ab1cea00ac004839d1a52042c041402b800216549308fc12a021c74131802b013a023c88e402b80b6183a00dc033248e000401982b5007a0aac00d8a39021e0a743cf82b9002239d401580c30b2a0c5400680a1296220740188ee11cf634740d3807f023e122476c80d100da030457180cb15ee068c35080d306ce214c630813f0ea6247a068c30105f63abc74d8887024e3b8c76e85cf0f6101fe000807f046e0e3c1154031800200c4068864d0c963a1473e81a71786122408f807f071e08da061ce791d86193406e40b7800201e204ec9ed2421024658b806c80670244019803d1cea027424f8449110e152204ec09100660ad404e84f504e6040a04ec0c901720244019821f055600f415a8e75013a1224a37811f06b2088a04ec5390a62087c37a94b906b2181c9bd809d0b6a146400d8d54813b590c1cd8025085210941bf83532785024604880351cea00cc66890c923de0ad40619607043e0aac26d848f007e21f43fd8a17071212942be8767049251b4766403f80020d3a019c0010eb600fc73a82b9056a4f8c1f1803b0066047c85d859e807f42ec01f40918936047a01fc75b013a0ae400882ab1cea0a7401f8e3d0f5200ae713864d1c5e034401580091b4d00fe3ad8091013a0ae400882ab056a0a7405b803f1d163b9c0188e3f12aa231c003849f0926047c78184e3267103462eb80d0807f000414e82b9056a0aac3ad8091013a02dc00887a9007e39ec326849f0926404408f8ed9124e185426e40e187c62daa01fc2b900221d6c048809d0f520a7415a82ab016e0494326864b007d02de00880b70b66193473d8e8b1d0a00c47dd40b79cea14dc0b18011016e3b9c06ec5d7006203468248954816f00442ea81251dc2069c3398931116a400c1db409d856a02749f18ed0813b0ad430880091b663dac24d8459023d024615c875b05560ad473a829d21764f8c6cb82270122113c59f4091a59a05c417e8eaa811f11d41a74083811e0d3a030c001091e126c2908553069d016e0008427069d00e63008db48067004426d86bf1f9e47ac18f4011800a00246e24005800200140088ee51e3e116c2228f291dea18040ee401188a23c7a002c00504b23ca40048e48800b3c7c71d80091b8a116c79484511dca115c08f84971e4a126c2418e091e02177c75f8045014e3c5c2908f2d060a356400240018002018405b8ff1012100062b880610002130c0048001002202dc9ba90bb1bc9004600880610002130c1654011802200cc05b8039013a1fbc3f9882507ae0f4406882832402020c02d80e102860462068c00901a100ce2cb803281a3000405b937500c242ec2618de4816f000405b80090bc502de2b880b6818f06c40659063036502de048800100c20f9c0628153002213441e89131018e02dc0048564818f018436a895f1b190246000804180121e52009c0bf05e9004603080010022079c26140118012000485d8de5018e010400880130122072c27880012176) (q (ReplayFast.packedGroup 6 0x81c01e8137138a270c02f90a3121e42344a4804f121a2414a768109071a207427d87830e16476c0098087042624444a987a9021a1cac27e8bad219a1fc41fe8331009a1d7a086c667009e2074439883d021a4abc0e880cf1295043685189131fea2434473820725f6361c5278447076104263c1870b1afa360496290cf005a044c333870710e903ce036819d02ce00f402f90a3122624ec4878949121a24144558013010e04dc0068bb50f061c2c079838d0776433c5d3870723ea096ca7f8d3b0d3a32aa079c013010e4ba40098087033a0d5c1a682f880bf067402f80f3001a3fba079c0b100be06740b3803d1ae6264c19780a1256204fc06681968163004c0da405f833a02bc7108585175e067402f80530026021c41381cb00da273c3828167007a01343ae405f833a014c0098087104e273c39281cb256233d46b64013802600f40ce816707d604dc029810d114a0f6c058838d06622e64087805f021235bc5de8765047220049ef8a5702ae03cc7e3410f866206e2086c013033a0fac0b4810d175e16140578183037104362c0810f00a605a43ee870524c20434036801307d606740b38207007a04dc8e88d73175a4ac488b8a49177a35bc3b2864282d30434036819d02ce00f4090c38d0ac22922087c10d033a059c01e8fef1c420cbc6b992b1033d04362c0801307d60674029835d017e3fbc71088cd1ae502fe39084e080270fac0ce813700a602fc1ed8581021a1c0c00988cd0f222b2a086c19d026e0fac05f83db00260c547f78d731c41004e0ce83eb002503fe03692e306762afc0c98af4804f56a44869091122a1a848a9938d103a36847cb9221215e17e40138cbf06ca0d9c0fb81690ea20d1c7fd8256816300f409b8087041256a448690910d424e341ed8331033a059c05f8f9708b602c206fc203007a04dcad4819b033a021c05d8979071a0c540f989ff13fa0b741fd4069a3ee06d202bc06900ad02c63508f9719a602c42fc40d98506068a053c3b92c0d013e309869d271d0136310803d826e0674017803d010e01341e380d9014d013601e80872c0e0484036803b01be0674017803d010e013407f80d30a7d0136940810f009e013406f89fb248e04341f280a6824300f4ae6808681b3013c02680df07720f1408683e5021d00f641083eb033a00bc06f80d9014e25e40878121111a230448a803c8243082c0a0838d030e0b4c0c59141199e264405080cd0b02074206cc1d700da20841f580df040e067401781db071a077448989191fea230caf683f300760cc406c8411032603fc88389090142019c1798121217a4b7c8799181051208ec10f817c83bb01b42b089ca83b701b42b094f683af0fac0ce802f01be075c44688c1122a00f400e80a6807b037c10392db23f600f47d9810e83af0fac1c68315014e0eb40c38adb021d074e2b0855b00da223c62541cd8b0201d40cb921c83971c844e741c9903a081c48a885911de16b486a8445149d071e065810f13a62bea0dfd1cd280a05da0dbc053002106d66c58086835714243ba81e90af106a64b48086834f09c401841a380560aea0bdd11b1f8606fc88940d58d3e0354921873902f6248c2be88ef1f5505a635080d307c206dc0b441a18d4216246ce40918c0e5734048419f871a2922062c0c5278d067614e819d23560a740ce90972b3205d20cec009053a403cabb4199836201cc5b54195896611cc05b4193a53e00fa0b8c7e906e2338c362416b805e13bc507402185de008208ac11f008e02e438b8192808f047c0238bc9022a08cc0b84115887a3bbc2208dbe808f2f242ef811f022a05d45b1804702d504be5b0812f12f22afa0c9c11f01723c72000c00103b901560008054808f0004023401f8002007a0c4c00104e900ee000803a830f00040e9402f800200ba0bfc00106e902b600080ac81b3000406c4177800209a20b8c00126d505ae00095be82bb0004b0641518002189a09bc0011af104d600085f0826300048b7412f800207ba093c00117b5049600089b282430004a434119800250f208ac0010501043e0008b00821b0004618410b8002300a07fc00117c503ae0008c8281cb000408640df800203fa06ec001164103460008c8e8187000460b40938002024a060c00117f1029e0008c54813b0004577408b800228b203fc001145d01e600089dc80ef00044ed404f800227c2026c00113e5012e0008c888093000464b40458002306201ec001189900a673a816b005214b46da4029826e00f4295852d005100f6295852d026e000403c84b48053457c8bf400f801201fa005c03d1c0a37fc06084fb008a04ac03b80111c06002c453819d0342069c2998563198a00a4089840b21b258d414e8df70432022c99688e511c2222c00788f7218a012402588cf048a1bb2005c5630052044c097885d0ab6002a01ec0c1005201dc008804d014e00f404e80c2807b06940958f030baa1e9c67881b5076a3b1c027803d1cf9013677e80c10052044c78d804d08b63c8a026c00109f601dc0088a251cce085c026844501e23bc425b815d05d9030e06080a71df6030c17684451dd1030e77d845b1dfd03060048dc11b4a029c6dc409d8a5a01140048cd125f9020e7918e391e2a146c77f403380121d8c050808f004204dc80785d100220ed46d68e270066009c00880830182) (ReplayFast.packedGroup 6 0x73405d401f807a005c0a386a100da004c940808704124ffa00bc017003e009c00e806c804f005c00f8087007a009602985610c4229243ae838d0e0a540200bc017003e021c103803d004e47dc5f386a1004a00f400f8087004e47dc00b8be70336081c40e80df0b021614628888f189606f40e98c47149247243034027802e007c0138087002600f402f8be70192409c4c9838d17c2160c452405f80be009c0098081071a409a040c03d003e021c1038137054e170c79f861101c1017e02f8027802e007c0438207007a207409b8ae3160a3cfcaaf85170c0e009c3d6858119be4be48e3893f11de03ca02fc01300be0cc4264405f803e021c09b805f07b5007e01e801f0d42081c6c58025a7fe01b200fc013002e007c9238be6803f007c01e802500d202040d08d8b0659020601e8025003e081c40e9579157d01a69408012804b005c00f8b4d1b1600c41f1401f9f62004c103803d2502581c1dc82c9002e00f409b8ae317ba16240264017803e3ec401e801706621d1200bc01f002600941e38017250200f40348b050b0a314404091f90fe208f48e88c472332312a040c01f002600941e38069002e4a04582858518a2081c01e813716d6362c0368623042641fc3f887f323a20244625833d185101a600f8fb1002e014c009801f007a16240128069073200443d392810e9e188c3ae8213078641fc3f8831680d3004c00b8581003e4a042c4834b15ea27ec57b878507ba337c103803d103a47e43f887ef047a474457d80d515f9009600f92e9003e362c1988207007a2014036401f803e009400b858100a601a405f80b504d60622034c03d0026009400f80fd00d2230448a93051ad501a600f8025001a00f404380530a2e0cc40c9824d0102470407f402580a600f40438013003e004400b8581040e009403487ad054e230447780b119be087c10e80f30a1e1444504879281e7119c23981c68163004c00f85c5002d01a6582805f8b0216640094025807e00f404391f7002e1614628819b0b02004c4b5847307f606fc52481ab2609007e01e8087002e1604103881d00be007c0cd91f70b0a00740128c51033233643128c47239247341fd83d102ee36cc1178ed0803f017c00e808700be00f400b8581002604dc03494a9019203cc2c180b10a2e23040e4801f188d03ce00b80130192021c02f803d0b0204dc058851711820724621801f8d7203240a2820b02822b3450382d1003e59bc8858106816316041494069810e017c01e80170b02207409b8069004a223c57e849106620ce457a912d2c1605e4123846708f211cc5238afb0ef218442a04069831a3eb4009405f810e00f40368121040e005c043803d00da017c03485810026207409b80530fba4984382872f157e16145b2933523a20b8c1588a4880d304e4009405f80be00f4043806d0242006202fc06d010e00949718966804b04bc5b54019a04e004a00bc013007a428c48c88c300be01a40588087114a145c1c6801725c6409c3d1401780a6004c01e80b1010e22941c690a31232230c01280690a2e0cc406c87410032021c00b83fa81630094109834d257e0246954821302a60d3414c829080d3017c01e90a31232230c009802b00d257cc04388a50a2e0e3418a92e318ae0b8c6a58009217901a6009805f004a00f485189191186014c1988517010e27ec1e381a321520a1c0f09501223a37ac663405f83260096009802500be30a49238025007a428c48c88c300be30a40068af50026014c04388a523820e3406c8c1c80bf009401e90a31232230c009805f15ea4a04034405f802600f4851802500be277c4878949211a243415e8207103a04dc8fb808713f6362cb038c1d00da0e343c28039035a1ed4831902b0e5a1cac8044069810e004c06485c712d2307202fc03d16ba24644618913127624344828013026e017c0368ceb2bda3084043927b14c64a04233847315ea476c611405f802600f402f806915e9017e56d928103523072012c03d026e009404388a507b60cc419d838d00da0c54009820105c20242012c013004a017c923803d2146244c49d813716d603cc0588c4681e700f400989fb186a428c48689050b22119c8fa847318a1017e0098025250227ec01e90a3121a2414489805f15ee03cc57d859108ce11cc8fa8afe81e72afc49d81370161017e012801313f600f485189131276243448282bd026e01345af805f185a02c66758fb080bf1644233847323b630ba026d0a3121e2524846890d1156081c40e81ad0f6a008c83192e1014a0444099827e807322ac40e81ad0f0a4b843da92f5074200e2012c0132c0e0aa40124039a0c61c2c86786e705e1004e0588013010e06740b3803d00a601b40268baf0c4215843ae87050072067407980af00da06dc0b3803d0c4215843ae85d500be428c489893b06be2eac0268baf1386271409b8bb50e0e1ea42c591c908e604341ea8f7881e703cc0ce806d007a059c02f90a3122624ec1af8bab01d201345d78013010e084c0c68a0703f503ce0ce806d02ce00f402f90a3122624ec079404d80da06740b3803d00be428c489893b009a03ce69d8b98809b004c043806d01e60134413819d015e059c01e805f2146244c49d890d120a04dc8fc8b3b0c4633ac1b88bab132a119c3ef841d1a2d01360ce80af00a62ed4008819d02ce)))) (q (q (ReplayFast.packedGroup 6 0x3ec069810b00da1f7a001c037000612dc05b811e8007013c0348037024a014467c803d188a16a4489893b1fea2434482891111aa007c00395370c4a01cc23290cb0006231c65e91da80db182c93d404f80d2014467c801f00da007c0278051164a049467c803d188a16a4489803700d224ec66c841d024a32143ef84671ad218941b8406d80e64b02034c051012e049467c803d188a16a4486890500b202248ed846701ca00dc489893b121e423400f819d00d612dc06b953702521f7c20e92c100e25614034406b816e00dc08f406983e63602003c07301ed000e09285a512263fd448888d5003e067400180e5009201cc3c190d501f603ac06681d901a6033cafe810b08ce1ae426c841d08c6117c30f8934800704942d2891312762434482801f033a189406b95372a0a1a7c03481c10376022400181290236017c4238007123641042b384fb09fa02342a8927a80d31894a82869b0d3e1694489893b06e2244446a807300f611940ec80cf2bfa494446d92fa80bf186c33486c2807b007c01e807300bd008e2c4896d0046418c970822112a1017e01b8125003e0394044862500a233e404b81f50b5a5414488890d121e1a8434f88d511564234094811b239a05dc8d7841d02c2117466e8023196e4b82027c125009202246038d6b09de393a01ec05f024a01a43d08207009e007c01b85ad12263fd407d80cd00d6037458d92c10d7200f2035c03700d2049410385ad12263fd417280f680bf01a4103804f024a007c0358037007e16b490989130ff63fd407d80cd01a612a402f810a80d7037457380d300f501a6027819d02ca3ecc04b404f824a007c0cd8203009e039404481f51a1e244c49d80370c4a48d406b8675083a04a434f8177239a046a027c037024a1e84101801f0b5a244c7fa80fb01a6013c0248c85180e11cc3ef805f883a189491a404f840604942d689131fea03ec06980f7003e244446a804f00be047c312845f021610740bb405f8142105401c404f8b12049410185ad12263fd407d80d3019a1e840279235007b107401e404f8d32367407586b9021500f6254803e8073014c4f1858b032900de274817e805b00c41f1801f803e1d3c0b6803b00620544276802d170a014c2b08cd3284e2d44488890d033a254c4558b41006e2df40068ac50072446410687e70662161c82182d5007a3b441b683c116e500e601d816d003e1d3c0a8802d170a00342b08cd316a206745a08053007200f61c680d905c500e60168b8502da007c3a78151007253243f3803b09da1584a138d010062004c0068ac5031e1c24387819d1682243445589b913763b441e08b7303023f941b740398026007c01d816d0e9e00b45c2800d158a00dc5be84ed0ac2509c487908d0b0e0c0c1828bb31afa2dfa01bc03b003e1d3c0a8802d170a05b40ce8b4109da081c43d833100120bac56280130076007c3a781510ac205b46698b5123322dec35c80e909da509c488895313c2081c43d853b121e423418183051afa0b445bf8b03107100b601d801f0e9e05442b0816d004f1d743868012803f036c4dc816d0076009c5be881d040e13bc00f801d092a4664035806f170a24344878b7b120a42340288ac50b12004c3d1963f025a2dcc8d78b7f23b6360407892c4804f00ec0b684ef01b656c427d81550e7e007c00e8067170a32749528ac52c462dfa00fc16d01b600745c2803b003e56c427d83ab0a122dfa00fc16d01b600745c2803b103a2df42ad8495233201ec488890d16f6076406988ff120a2d4400f841d1606582c737401f8fbe4ad40bb8467133a2dfa00cc8670025005e1a089cc8027005c009813700a6006400680cb003e0c542108117071a02144c38086803f005c00c800d0196080c01e806d003e021c01392e3184a29a40c98080804f005c01e806d0032003406582031009007e02f801980a6004400b803d026e06c400f8019019647ec4bc8913010e24ec016806d004e051c25d835714d100b600b81b1026e006406589790369006600f8331002e0064050813700d2021c01b83da803f005c01e8053002206c43348137023e0064050819d003e066c2cb8003108e214400388d11262432c0168037932601d2016c05300223b8424185931df9007e00f874f007a014c0088017036219a400c8013026e067406582030b1247ec4bc890d121e021c455908d1292070c1c683b90366031c3c292e10046433c0168036803f005c01e8053002201b400f80cb0122009e15e803d002e06c4334801903aa004c09b80cb040616248fd8979009e24344878087115642344a489fb0366031c97080390dd6402200fc0170032028400990db0992264c2cb808714d201d49718eba8033009c1f5801f002e04dc00c80b1083e3094971819314d102c600f93048033005c00c80cb007a007c036809184060206164814680bf491c0094027802e004c0438027248e06c2013c01f00da005c00c80cb002600f409b91fb12a2244c0d9893b13f60ee40a384bb2c0e29a200fc0170032032c09b801f036225440d98589002e004c09b809b010e037c0fc81470662080200fc0170032032c009813700a6045c18a8421010e0e3404283811b01006600b8013026e006409c81b125022b6c04381b3072a02ec7d98074803300340099281010e007c00b813700320e342cb80c9028a) (q (ReplayFast.packedGroup 6 0x13cc452405f80760fac0ce8a0f015e00748fb8ba2809b1c841be4045807613a4029881f07d6067402b8019062a208c390801d071a052c00989cf029e1674b0f8585121a41bc45582f720cd00f601d8ae923ee302a01dc3eb012600ec022801d007a030c0098093074a596a01dc79f002e1e7c049819d005e013404e402f95b6006602c8019180e015c01d802f15e500ee022813d002e0e4c52488a50b0a30542ad888f181d006600b8057005e0064049807700f2027427596968033016402b801900be00ec573405fa3ee019402f858315da223c2ad8aea8033015c0a584e90031017e1ca88a4805f017c017406589de322a02fc017000600941ae84c8805f005c02c8003004a15cc5d18a0f02d6010c05d802f0b0202bc1ae85d300c901666c5805180b2005e00b805080af030402b8bfb038a081c02f8bf300260d04402405780ae2ff4034801280af014c41181cb00ae00345724057862a0e340e28003004a01ac02b883f173501ae00e81c480d303040e284ef1b162fcc8fb83a7149202ec572858317ee0c3c2ad8bf480a3009c60d4047862a39d4029819d008e068c99f810500a614b41de4047806e004c02f816b00d100de01b805115e100de02c8c05006e01646028047018613bca7b80bb226a156c2c08585181230346098473236d01a6021834124a5005e02f8047004e301c0228561002e004a02fc561004e016402f8003004a029c5fe804706ae4ba41c6801323f21fbc3f88213008a35ac48688ab1f462fc40a9830902b60b5482b9067182a49142c58a0b0af6048c0b7405f80b2009c0ce8ba280b3209c00191f90049015e06080e317ed011e0138003004a04f4023819d141e0f1ca26404781f2004c049881702520d04023814b009f517c46089150ac234da023c027001a04f2013c027008e06745074047804e03e4009804702521c341a08841029e3ecca38814a808f024c00180252502052c0538013038a13a4433402780a2009a021c19d1739009e0218af1013a158431080268087010c023810b009b13ac4bc4047808647dc60284ef0b12081c0268012805f067401791f71739010e0098003004a011c913963f0086081c2c484ef009b0ecc1bc87e927fd011e001802501861c342b084eb19ba052406080a7005d010e5d080a717f5000e129802507c6000c6c58030807713bc00c40038006009401d809309d61304061801d008a25e401ec051013900ee001802500760cfc009403b800600ec0129069117a21fc039862504c100ee0298003004a13a4028814b12f204f4009833f059a0f6c07c85850842053a01bc3a500250096021803716b6000c0b9803b007a009406d40378086000c0b9803b09de00da021c173040e00ec27789b5136e010c55e803d01b6004c0238b5b0e1a162400c87b7076623f45a7866906f22d543c091af021a04045a94047a48e067459c403d807a05cc01d84ef033a2ce408b8b5b00862af400c809b169d010e0ce9281167100f60b9803b09de000c00e8b5b006f25e40288abc805b136c023400180020a52011cf11001638d200fc5ff07b1000600085df00aa0464021803f0276007a000c6010001007e0569448800f36cc22d8ed0800701340118003005a014c0ce803700d6001c391871b142e004c00f8c93178a01a402889891d1a2c7c23a84e510ce31ca00fc02d00d6001c0098705033a007c0018023007a013401b84b70ab60144622805f09f656c402788fd1639001e01b804d007a008c001802d003e067425b80572176001a02bc12502560504622801300ae017c27d95b1009e03b402c4057988a049464980d1163e0ecc03989af1a99001e25b8037009a00f41038023024a000c016801f033a14e429a85810b2e13ec2d58911121a243c48988d5120a42347fa893b00ae01b44c4841d00be324c0688a2714522c7c03980070c4a54dc05180a508c2255400988c7076604b4418405f840e04942d5891312763fd4486890500e6001c07d81d900bd01b6027806929da0162034c55b190d017e8c1856b0ad205c4024404d804600b40268d731f662332026c02d111e000c02680598ab62c72026c02d111e00f40118003003e00fc8d78037009e16242ad8073009631c47cb963f0099013e2ad8c8c807b000c016804f00b2156c01e85090119013e0278051012d013e01180890f060394001802d006e588427d803d8ab656c40464023805a014c0ce8315001a008c0b280970782058421080590f1200dc072881d062a0e34390859d2c4204ac27d815f0309008e00e802c800700dc001802d062a003467c838d00a6067401180e502ca505c1e0890d00260584455842100b2419c94b82d5225a02a2011c02d003a000e034819d003e00f40288cf9006e000c02780cf024a31142d480d124423004489893b1926017c5148a27178a2c7c7fa8057121e423448688ab00da33840528023002631cc1d98283025a20c441d88c71112105c13e811f1d26125c74a406d83b203bc0e783b30025013e068807300f5000e092805119f200f462285a912263fd400f8037005a01a402b890f12922434482819d0006022c03f804901ba1e0c8ed94ed09f6013c07583c908d60294ad8804b002613fc1d98831113e40ac281404f80060124092805119f200f462285a9121a241406e94ed09f6476c233803700d2244c7fa801f00e6) (ReplayFast.packedGroup 5 0x334485e802d0e423f748e183d0805b02f48bd8009018a00b4154861100a600f4370963b007d00f66c58009017a42f4154838d2c16014c1e886f906c2417cad8852f0b02220c2ad80bb191a023402581a1163900ee0178009073a2a7c6f28cd10a4a26f201cc3410666522cb0582de806f04940f98c45006e0ecc0248a35146e085201bc0dd1346268410a402f80aa0c4a001ca41000500ae1638002804f49ec001402585a2000a010c287000500761428002803300040104017824e092a006cd0714323f72001c059005e0064602800d071a010c00b83cb15ce004c1e080570252042c40e81810b2a13bc103819d00a6000c01286210ac2206c7d18911121a2fa44a988ab06a205ec11f913b17fe257400e841306d63004265850b1416009c05b8e54804f12dc44a84731ca100760178059021604a41038019180a158440d891112a6188400984ef103a2ffc4ae830525d9006601780590252006400e8c068033000c012835d003204ac1894019805e01643cf8043001a00641df80130252042c2778ae7035e20741c6859d180202842c491af0072162c05b80551ca500360018025001a009c1ac800d005600bc094810b09de081c050879f0032009c001802500262b6c5738589076647ec0d78869122604ac0ec8ff501ea019c6684019833a0062015c02f001a009cae680430f3e067400c8003004a0d743a4802b006e1d04b05815b04ca334485e814314320e2201bc00d004e57340178be9000600941ae879f033a0064021874900560b541798ae7021604a427791fb121e423448888a111fe162410389d700260ecc096905f2b622ffc0a68739063a156c0a68e19242e0fe405180a5046900ae99d838703be2802006c02f0076015c02c810b180e0c5401b8013001a3e8c5f4400d805e00ec02c8c0700a600ac0948003004a0034573810b0b2a3f0493095010e3a1c94277835102a60e7c9b8815b0656011c132905709ee34a4866809f016d00ae01780590056010a01dc02f0076301c017804300a6000c0128045007a2fa2022c02f00260c5401b810b02521cc419b8621299100f60d1828b0f220d442088153223a02ac3eb832b02b6087430e403b800600941ac8050805f00bc01d8037002d00ee009803d068200ec40f804f12ce052a01ec02f001a005a017c19d007a0034017403d80a6011402f804d00ca00f42c1858515e500f6029804500be01340328069007601ac57691af28d200f48cc8aea80d7014c022805f009a0194034803b23ee30548d79469007a46646074069827a16240a5406580a6011402f804d007613a4032813d12f2052a032c05f0076014c022804d07d6))) (q (ReplayFast.packedGroup 4 0x46da400f80122ac4001c00f000a050c0118029002e0e7429289bd000604ec015400f800a008c02980110012006c15483290e9a003cabb8523003202e408f8483002a116c14e8dad013236f46dc87b11b810056790807d1c05003e01183290017002400285292aed001e4de8b03003a0aca002c007000a1484293801b000200240054007800a002418980152aed0016002801300a6006c004805b1efe40841388006800b0024009817504c609c400d8035022a014c00484970032284c00880050552008c013800f05fe00b482b83c1077e00bc22d87551b8202640d28b36805f3fcc78d81a5006500b6751845b1b5d009e6d3845b1c69009601389030049008e0168023005e000409a81310bba172c30083f11b6900be0118040805b008c01680b3005a050c011916b0ef100b6030802386ba00b2005c29d022a120c011800b08b6020c703400b9b4e002c6de402d805a00bc02a8eb9001236c42288eae805f0024668402d805a00bc1338027007d00be0178190805b002400d8013043e08740178053007618bc133802d057633441908009114602f45b190bd2c16362c073803d23020a241748387122e4fbcad895d7062a00246c5829d1792040c8d784db007200da01ed29303c900b601d82672c1618bc017821f003600246c582a9018a) (q (ReplayFast.packedGroup 3 0x241948db48007000c0298005002214b4014839d001e068c003803f0036002c7e084b3012a198488e82431415001e029800f034600140088029073a050c58195a300c618340069043051e094408e821f0039000e01180030026001c0d3824b03ca008c10f800702b2069c0ae800300a6068c0028143003e0d8c7f040078006014c0d1821f000a050c01180110a5a00a429283f7073a001ca8540118006006c002801704c60644291852900a6068c13c8009053a2ac408a801102c6006420e84db090601742e78015004a116c6cd8da5200a36e200bc009002d00760a189bd0042001a00bc08f2aed000e0048003001e) (ReplayFast.packedGroup 1 0x10012000cabb4001800256b2001d00f0003008c00080310081000601180030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34692 : (runProg 6 (evenMask 217) (s34692,get4 s34692 0) p34692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h48 h76 h82 h88 h90 h100 h102 h106 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3257 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z761 15),(R Z4420 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1657 u88 88),Z5459,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2623 113),(R (R Z6952 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3514,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1048,Z4802,Z1048,Z1048⟩,⟨Z1923,Z5727,Z1923,Z1923⟩,⟨(R u102 Z2789 102),(R (R Z7405 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z390,Z3721,Z390,Z390⟩,⟨Z1300,(R Z5112 u90 90),Z1300,Z1300⟩,⟨(R Z2104 u42 42),Z6320,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2958 113),(R (R Z7544 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z621 15),Z4004,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,Z5265,Z1491,Z1491⟩,⟨Z2348,Z6588,Z2348,Z2348⟩,⟨(R u63 Z3125 63),Z7714,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 (R u48 Z3274 48) 63),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z906 82),Z4512,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1791,(R Z5513 u90 90),Z1791,Z1791⟩,⟨(R u36 Z2664 36),Z7018,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z247,Z3575,Z247,Z247⟩,⟨Z1085,Z4851,Z1085,Z1085⟩,⟨(R u102 Z1966 102),Z5855,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u63 Z2815 63),(R (R Z7495 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3773,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,Z5145,Z1371,Z1371⟩,⟨(R u106 Z2170 106),(R (R Z6364 u24 24) u88 88),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3003 106),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z684,Z4145,Z684,Z684⟩,⟨Z1510,Z5325,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6688 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3183,Z7751,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3328,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z952,Z4648,Z952,Z952⟩,⟨(R u36 Z1825 36),(R Z5541 u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2698 u100 100),Z7096,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u102 Z289 102),Z3618,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1153 u24 24),Z5060,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2001 u47 47),(R Z6012 u108 108),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2880,(R (R Z7511 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3832,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1407,Z5197,Z1407,Z1407⟩,⟨Z2198,(R (R Z6394 u24 24) u88 88),Z2198,Z2198⟩,⟨(R u127 Z3051 127),Z7617,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z715,Z4247,Z715,Z715⟩,⟨Z1535,Z5360,Z1535,Z1535⟩,⟨(R u113 Z2531 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3213,Z7852,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3418,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z4763,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u36 Z1841 36),Z5607,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u113 Z2745 113),(R (R Z7311 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3666,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1260,Z5087,Z1260,Z1260⟩,⟨(R u36 Z2037 36),Z6136,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2911 u88 88),(R (R Z7527 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u76 Z593 76),Z3875,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1447,(R Z5224 u90 90),Z1447,Z1447⟩,⟨(R u48 (R u36 Z2259 36) 48),Z6522,(R u48 (R u36 Z2259 36) 48),(R u48 (R u36 Z2259 36) 48)⟩,⟨Z3094,Z7684,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z743 79),(R Z4372 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5426 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6845,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3261 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4440,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5486,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3524,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1057,Z4812,Z1057,Z1057⟩,⟨(R u102 Z1954 102),Z5740,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u102 Z2793 102),(R (R Z7409 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z403 u88 88),Z3739,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1310 u18 18),Z5121,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u106 Z2110 106),(R Z6332 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2969,(R (R Z7548 u24 24) u88 88),Z2969,Z2969⟩⟩,⟨⟨(R u79 Z646 79),Z4020,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1497,Z5290,Z1497,Z1497⟩,⟨(R u48 Z2364 48),(R Z6612 u108 108),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3140 63),(R Z7725 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3295 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z4535,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1811,(R Z5520 u90 90),Z1811,Z1811⟩,⟨Z2669,(R (R Z7082 u24 24) u88 88),Z2669,Z2669⟩⟩,⟨⟨(R Z270 u38 38),Z3587,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u82 Z1107 82),Z4857,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u102 Z1970 102),Z5868,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2834 127),(R (R Z7499 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z455,Z3811,Z455,Z455⟩,⟨Z1389,Z5180,Z1389,Z1389⟩,⟨(R u106 Z2180 106),(R (R Z6372 u24 24) u88 88),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3018,(R (R Z7564 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z691,Z4168,Z691,Z691⟩,⟨Z1514,(R Z5329 u90 90),Z1514,Z1514⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6737,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3195,Z7767,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3373,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z964 u81 81),Z4692,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u36 Z1829 36),(R Z5575 u90 90),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2705 49),Z7117,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3633,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1174,Z5071,Z1174,Z1174⟩,⟨Z2007,(R (R Z6048 u24 24) u88 88),Z2007,Z2007⟩,⟨(R Z2885 u24 24),(R (R Z7515 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z524 15),Z3847,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1420 u12 12),Z5206,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R Z2214 u47 47),Z6410,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3062 127),Z7640,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z720,Z4268,Z720,Z720⟩,⟨Z1542,Z5371,Z1542,Z1542⟩,⟨(R u113 Z2537 113),Z6818,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3218⟩⟩,⟨⟨⟨Z147,Z3455,Z147,Z147⟩,⟨Z1004,(R Z4770 u90 90),Z1004,Z1004⟩,⟨Z1885,Z5642,Z1885,Z1885⟩,⟨Z2764,(R (R Z7317 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z346 79),Z3682,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1280,Z5094,Z1280,Z1280⟩,⟨(R u48 (R u36 Z2047 36) 48),(R (R Z6238 u24 24) u88 88),(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨(R u49 Z2926 49),(R (R Z7531 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u76 Z603 76),Z3880,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1465,(R Z5233 u90 90),Z1465,Z1465⟩,⟨(R Z2317 u47 47),Z6548,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3099,(R Z7692 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z747 79),(R Z4380 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5432,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),Z6853,(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3266 63),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4464,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5500,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,Z6976,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z3542,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1064,(R Z4821 u90 90),Z1064,Z1064⟩,⟨(R u102 Z1958 102),Z5745,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2797,Z7436,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z414 1),Z3760,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1350,Z5130,Z1350,Z1350⟩,⟨(R u106 Z2116 106),(R (R Z6350 u24 24) u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2986 u42 42),(R (R (R Z7552 u24 24) u88 88) u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z657 79),Z4044,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1502,Z5305,Z1502,Z1502⟩,⟨(R u102 Z2382 102),Z6648,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3154 127),Z7730,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3317,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,Z4544,Z935,Z935⟩,⟨(R Z1815 u100 100),(R Z5529 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2684,(R (R Z7087 u24 24) u88 88),Z2684,Z2684⟩⟩,⟨⟨Z275,Z3595,Z275,Z275⟩,⟨Z1111,Z4882,Z1111,Z1111⟩,⟨(R u102 Z1974 102),(R (R Z5973 u24 24) u88 88),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u127 Z2846 127),(R (R Z7503 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3817,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1394,Z5185,Z1394,Z1394⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z6378 u24 24) u88 88),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 Z3025 63),Z7575,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z702,Z4188,Z702,Z702⟩,⟨Z1518,(R Z5337 u90 90),Z1518,Z1518⟩,⟨(R u49 Z2514 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3199,Z7776,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3380,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z969 u81 81),Z4708,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u36 Z1833 36),(R Z5580 u90 90),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2727 113),Z7149,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3641,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1180 u88 88),Z5075,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2024,Z6076,Z2024,Z2024⟩,⟨Z2897,(R (R Z7519 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3858,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1428 76),Z5211,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2236 u108 108),Z6436,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3080,Z7649,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z726 15),Z4296,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1549 u90 90),Z5409,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2543 49),Z6829,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3222⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3464,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u82 Z1011 82),Z4782,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1896 u38 38),Z5657,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2777 u38 38),Z7349,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z364,Z3688,Z364,Z364⟩,⟨(R (R Z1286 u81 81) u90 90),Z5100,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u102 Z2059 102),Z6280,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2940 113),(R (R Z7535 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3885,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1473,Z5245,Z1473,Z1473⟩,⟨Z2329,Z6562,Z2329,Z2329⟩,⟨Z3115,Z7701,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z751 79),(R Z4409 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1630 u24 24),Z5442,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2595 49),(R Z6875 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 (R u48 Z3270 48) 63),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4492,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5507,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u36 Z2657 36),(R Z6987 u108 108),(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3557,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1074 u81 81),Z4827,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u102 Z1962 102),Z5752,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2806,(R (R Z7490 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z3764,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,Z5137,Z1364,Z1364⟩,⟨Z2135,(R (R Z6358 u24 24) u88 88),Z2135,Z2135⟩,⟨Z2992,(R (R Z7556 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z669,Z4127,Z669,Z669⟩,⟨Z1506,(R Z5313 u90 90),Z1506,Z1506⟩,⟨(R u106 Z2393 106),Z6672,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3165 127),Z7737,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3324,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z948,Z4552,Z948,Z948⟩,⟨(R u36 Z1821 36),(R Z5536 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2694 u100 100),(R (R Z7092 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u102 Z283 102),Z3614,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u82 Z1121 82),Z4902,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1978,Z5992,Z1978,Z1978⟩,⟨(R u127 Z2852 127),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z486 76),Z3828,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1399,Z5193,Z1399,Z1399⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z6386 u24 24) u88 88),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3037 63),Z7585,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z709,Z4209,Z709,Z709⟩,⟨Z1528,Z5341,Z1528,Z1528⟩,⟨(R u113 Z2526 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3208,Z7799,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3397,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z991 u18 18) u24 24),Z4753,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u36 Z1837 36),Z5587,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2738 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3660,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1238,Z5082,Z1238,Z1238⟩,⟨Z2029,Z6100,Z2029,Z2029⟩,⟨(R Z2907 u88 88),(R (R Z7523 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z551 79),Z3866,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1438,Z5220,Z1438,Z1438⟩,⟨Z2241,(R Z6476 u108 108),Z2241,Z2241⟩,⟨Z3087,Z7665,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z732 15),Z4328,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1553,Z5417,Z1553,Z1553⟩,⟨(R u49 Z2549 49),Z6836,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3226⟩⟩,⟨⟨⟨Z173,Z3500,Z173,Z173⟩,⟨Z1023,Z4791,Z1023,Z1023⟩,⟨(R u102 Z1905 102),Z5662,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2782 102),(R (R Z7400 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z377 u24 24),Z3704,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1292,(R Z5104 u90 90),Z1292,Z1292⟩,⟨(R (R Z2081 u100 100) u112 112),Z6306,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2952 113),(R (R Z7539 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3984,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1481,Z5256,Z1481,Z1481⟩,⟨Z2343,Z6572,Z2343,Z2343⟩,⟨(R Z3121 u108 108),Z7708,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4415 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1653 u88 88),Z5451,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2609 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3258 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4424,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1659,Z5461,Z1659,Z1659⟩,⟨(R u113 Z2624 113),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3517,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1051,Z4808,Z1051,Z1051⟩,⟨(R u102 Z1951 102),Z5729,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2790,(R (R (R Z7406 u24 24) u88 88) u108 108),Z2790,Z2790⟩⟩,⟨⟨Z397,Z3724,Z397,Z397⟩,⟨Z1301,(R Z5113 u90 90),Z1301,Z1301⟩,⟨(R Z2105 u42 42),Z6324,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2961,(R (R Z7545 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z622 15),Z4005,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1494,Z5266,Z1494,Z1494⟩,⟨(R u48 Z2351 48),Z6596,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3127 63),Z7716,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3291 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),Z4524,(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1808,(R Z5516 u90 90),Z1808,Z1808⟩,⟨Z2665,Z7026,Z2665,Z2665⟩⟩,⟨⟨Z249,Z3578,Z249,Z249⟩,⟨Z1086,Z4853,Z1086,Z1086⟩,⟨(R u102 Z1967 102),Z5856,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2823 63),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3774,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1375,Z5146,Z1375,Z1375⟩,⟨(R u106 Z2171 106),(R (R Z6366 u24 24) u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3005 106),(R (R Z7561 u24 24) u88 88),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z688,Z4147,Z688,Z688⟩,⟨Z1511,Z5326,Z1511,Z1511⟩,⟨(R u48 Z2465 48),Z6710,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3189,Z7755,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3352,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z953,Z4676,Z953,Z953⟩,⟨(R u36 Z1826 36),(R Z5561 u90 90),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2699 u100 100),Z7100,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z290,Z3619,Z290,Z290⟩,⟨(R Z1154 u24 24),Z5061,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2002 u47 47),Z6028,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2882 u24 24),(R (R Z7512 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3842,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1409,Z5200,Z1409,Z1409⟩,⟨Z2205,(R (R Z6396 u24 24) u88 88),Z2205,Z2205⟩,⟨(R u127 Z3056 127),Z7633,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z717,(R Z4257 u90 90),Z717,Z717⟩,⟨Z1536,Z5362,Z1536,Z1536⟩,⟨(R u113 Z2532 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3214⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3420,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z998 82),Z4766,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u36 Z1843 36),Z5627,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2750,(R (R Z7313 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z341 79),Z3668,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,(R Z5088 u90 90),Z1273,Z1273⟩,⟨(R u48 Z2038 48),Z6144,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2912,(R (R Z7528 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z594 76),Z3876,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1452,(R Z5229 u90 90),Z1452,Z1452⟩,⟨Z2300,Z6536,Z2300,Z2300⟩,⟨Z3095,Z7685,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z744 79),(R Z4376 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5428 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),Z6849,(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3263 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4448,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5487,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3525,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1058,(R Z4813 u90 90),Z1058,Z1058⟩,⟨(R u102 Z1955 102),Z5741,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2794,(R (R Z7410 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨(R Z404 u88 88),Z3756,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1341,Z5125,Z1341,Z1341⟩,⟨(R u106 Z2112 106),Z6336,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2976,(R (R Z7549 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z647 79),Z4028,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,Z5300,Z1499,Z1499⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6616,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3151 127),(R Z7726 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3297 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z4536,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R Z1812 u100 100),(R Z5521 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2678,(R (R Z7083 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨(R Z271 u38 38),Z3589,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u82 Z1108 82),Z4858,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u102 Z1971 102),(R Z5934 u108 108),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u127 Z2837 127),(R (R Z7500 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z459,Z3813,Z459,Z459⟩,⟨Z1390,Z5181,Z1390,Z1390⟩,⟨(R u106 Z2181 106),(R (R Z6373 u24 24) u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3019 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z694,Z4172,Z694,Z694⟩,⟨Z1515,(R Z5332 u90 90),Z1515,Z1515⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z6765 u24 24) u88 88),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3196,Z7768,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3375,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z965 u81 81),Z4700,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u36 Z1830 36),(R Z5576 u90 90),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2706 49),Z7121,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z294,Z3635,Z294,Z294⟩,⟨(R Z1176 u88 88),Z5072,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2009,Z6054,Z2009,Z2009⟩,⟨Z2886,(R (R Z7516 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z525 15),Z3848,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1425,Z5207,Z1425,Z1425⟩,⟨Z2229,Z6412,Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z7641,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z721,Z4272,Z721,Z721⟩,⟨Z1546,Z5372,Z1546,Z1546⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6819,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3219⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3456,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1005,Z4773,Z1005,Z1005⟩,⟨Z1886,Z5645,Z1886,Z1886⟩,⟨Z2768,(R (R Z7318 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z349,Z3683,Z349,Z349⟩,⟨(R (R Z1282 u81 81) u90 90),Z5096,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u48 (R u36 Z2048 36) 48),(R (R Z6240 u24 24) u88 88),(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨(R u49 Z2927 49),(R (R Z7532 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u76 Z605 76),Z3881,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1468,(R Z5234 u90 90),Z1468,Z1468⟩,⟨(R Z2318 u47 47),(R Z6552 u108 108),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3106,Z7694,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z748 79),(R Z4392 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1606,Z5437,Z1606,Z1606⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6863,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 (R u48 Z3267 48) 63),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4468,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5501,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,Z6980,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z227 65),Z3543,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1070 u81 81),(R Z4823 u90 90),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u102 Z1959 102),Z5746,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2798 102),(R Z7448 u108 108),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3761,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1351,Z5132,Z1351,Z1351⟩,⟨(R u106 Z2119 106),(R (R Z6352 u24 24) u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z2987,(R (R Z7553 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z658 79),Z4048,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1503,Z5310,Z1503,Z1503⟩,⟨(R u102 Z2383 102),Z6652,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3162 127),Z7731,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3319,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z938,Z4548,Z938,Z938⟩,⟨Z1817,(R Z5530 u90 90),Z1817,Z1817⟩,⟨Z2686,(R (R Z7088 u24 24) u88 88),Z2686,Z2686⟩⟩,⟨⟨(R u102 Z277 102),Z3596,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1112,Z4889,Z1112,Z1112⟩,⟨(R u102 Z1975 102),(R (R Z5974 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2847 127),(R (R Z7504 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3823,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1395,Z5190,Z1395,Z1395⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6380 u24 24) u88 88),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3031 63),Z7576,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z703,Z4192,Z703,Z703⟩,⟨Z1519,(R Z5338 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2518 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3200,Z7778,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3392,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z970,Z4728,Z970,Z970⟩,⟨(R u36 Z1834 36),(R Z5584 u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2731 113),Z7154,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3644,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1181,Z5076,Z1181,Z1181⟩,⟨Z2025,(R Z6084 u108 108),Z2025,Z2025⟩,⟨Z2899,(R (R Z7520 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3860,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1429,Z5214,Z1429,Z1429⟩,⟨(R Z2237 u108 108),Z6448,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3081,Z7653,Z3081,Z3081⟩⟩,⟨⟨(R u15 Z727 15),Z4304,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1550,Z5411,Z1550,Z1550⟩,⟨(R u49 Z2544 49),Z6830,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3223⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3465,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u82 Z1012 82),Z4784,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u102 Z1899 102),Z5658,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2778 u38 38),Z7350,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z366,Z3697,Z366,Z366⟩,⟨(R Z1287 u81 81),Z5101,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u102 Z2060 102),(R (R Z6294 u24 24) u88 88),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2943 113),(R (R Z7536 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3886,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1478,Z5247,Z1478,Z1478⟩,⟨Z2338,Z6564,Z2338,Z2338⟩,⟨(R Z3118 u108 108),Z7702,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4411 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1631 u24 24),Z5443,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2596 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3271 63),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4496,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5508,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2660,Z6988,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z238 65),Z3560,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1075 u81 81),Z4836,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u102 Z1963 102),Z5830,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 Z2808 63),(R (R Z7491 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3765,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,Z5140,Z1366,Z1366⟩,⟨(R u106 Z2167 106),(R (R Z6360 u24 24) u88 88),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z2994 106),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z671,(R Z4136 u90 90),Z671,Z671⟩,⟨Z1507,Z5315,Z1507,Z1507⟩,⟨(R u102 Z2394 102),(R Z6676 u108 108),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3166 127),Z7738,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z949,Z4628,Z949,Z949⟩,⟨(R u36 Z1822 36),(R Z5537 u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2695,(R (R Z7093 u24 24) u88 88),Z2695,Z2695⟩⟩,⟨⟨Z284,Z3615,Z284,Z284⟩,⟨(R Z1126 u88 88),Z5057,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z1989,Z6000,Z1989,Z1989⟩,⟨Z2855,(R (R Z7508 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3829,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1401,(R Z5194 u90 90),Z1401,Z1401⟩,⟨Z2189,(R (R Z6388 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u127 Z3045 127),Z7587,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z711,Z4211,Z711,Z711⟩,⟨Z1529,Z5349,Z1529,Z1529⟩,⟨(R u113 Z2527 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3209,Z7812,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3399,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z993 u18 18) u24 24),(R Z4754 u90 90),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u36 Z1838 36),Z5603,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2739 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3661,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1241,Z5083,Z1241,Z1241⟩,⟨Z2030,(R (R Z6114 u24 24) u88 88),Z2030,Z2030⟩,⟨(R Z2908 u88 88),(R (R Z7524 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 Z555 79),Z3868,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u76 Z1439 76),Z5221,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u48 (R u36 Z2247 36) 48),Z6492,(R u48 (R u36 Z2247 36) 48),(R u48 (R u36 Z2247 36) 48)⟩,⟨Z3091,Z7669,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z735 15),Z4357,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5418 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),Z6839,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3227⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3501,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1025,Z4796,Z1025,Z1025⟩,⟨(R u102 Z1906 102),Z5682,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2783,(R (R Z7401 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R Z378 u24 24),Z3706,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1294,(R Z5107 u90 90),Z1294,Z1294⟩,⟨Z2083,Z6310,Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z618,(R Z3995 u90 90),Z618,Z618⟩,⟨Z1482,Z5260,Z1482,Z1482⟩,⟨Z2344,Z6576,Z2344,Z2344⟩,⟨(R Z3122 u108 108),Z7709,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4416 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1654 u88 88),Z5452,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2610 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3259 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),Z4427,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5462,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3519,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1052,Z4810,Z1052,Z1052⟩,⟨(R u102 Z1952 102),Z5731,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u102 Z2791 102),(R (R Z7407 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z400 u88 88),Z3733,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1304,(R Z5114 u90 90),Z1304,Z1304⟩,⟨(R Z2107 u42 42),Z6326,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2965,(R (R Z7546 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z634 15),Z4007,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1495,Z5267,Z1495,Z1495⟩,⟨(R u48 Z2352 48),Z6600,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3128 63),Z7717,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u127 Z3292 127),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),Z4532,(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z1809,(R Z5518 u90 90),Z1809,Z1809⟩,⟨(R u36 Z2666 36),(R Z7027 u108 108),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z258,Z3581,Z258,Z258⟩,⟨Z1096,Z4854,Z1096,Z1096⟩,⟨(R u102 Z1968 102),Z5862,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2824 63),(R (R Z7497 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3794,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1376,Z5147,Z1376,Z1376⟩,⟨(R u106 Z2172 106),(R (R Z6368 u24 24) u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3008 106),(R (R Z7562 u24 24) u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z689,Z4148,Z689,Z689⟩,⟨Z1512,(R Z5327 u90 90),Z1512,Z1512⟩,⟨(R u48 (R Z2475 u47 47) 48),(R (R Z6717 u24 24) u88 88),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3191,(R Z7760 u108 108),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3353,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z960,Z4684,Z960,Z960⟩,⟨(R u36 Z1827 36),(R Z5564 u90 90),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2700,Z7104,Z2700,Z2700⟩⟩,⟨⟨(R u102 Z291 102),Z3620,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1167,Z5062,Z1167,Z1167⟩,⟨Z2004,(R (R Z6045 u24 24) u88 88),Z2004,Z2004⟩,⟨(R Z2883 u24 24),(R (R Z7513 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u106 Z503 106),Z3843,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1412,Z5202,Z1412,Z1412⟩,⟨(R Z2211 u47 47),(R (R Z6398 u24 24) u88 88),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3057 127),Z7635,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z718,(R Z4259 u90 90),Z718,Z718⟩,⟨Z1540,Z5368,Z1540,Z1540⟩,⟨(R u113 Z2534 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3215⟩⟩,⟨⟨⟨Z139,Z3451,Z139,Z139⟩,⟨(R u82 Z999 82),Z4767,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u36 Z1844 36),Z5638,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2753,(R (R (R Z7315 u24 24) u88 88) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z343 79),Z3670,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,Z5090,Z1274,Z1274⟩,⟨(R u48 Z2039 48),(R Z6152 u108 108),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u49 Z2920 49),(R (R Z7529 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z599 76),Z3878,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1455,(R Z5230 u90 90),Z1455,Z1455⟩,⟨Z2312,Z6540,Z2312,Z2312⟩,⟨Z3096,Z7688,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z745 79),(R Z4377 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5429 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6851 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3264,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z786 79),Z4452,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5497,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),Z6971,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3531,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1059,(R Z4814 u90 90),Z1059,Z1059⟩,⟨(R u102 Z1956 102),Z5742,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2795 102),Z7423,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z405 u88 88),Z3758,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1343,Z5126,Z1343,Z1343⟩,⟨(R u106 Z2113 106),Z6344,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2978,(R (R Z7550 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z648 79),Z4032,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,Z5301,Z1500,Z1500⟩,⟨(R u106 Z2380 106),Z6632,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3152 127),Z7727,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3299 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,Z4541,Z917,Z917⟩,⟨(R Z1813 u100 100),(R Z5524 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2680,(R (R Z7084 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R Z272 u38 38),Z3591,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u82 Z1109 82),Z4880,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u102 Z1972 102),Z5954,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u127 Z2840 127),(R (R Z7501 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z465,Z3814,Z465,Z465⟩,⟨Z1392,Z5182,Z1392,Z1392⟩,⟨(R u106 Z2182 106),(R (R Z6374 u24 24) u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3023 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z695,Z4180,Z695,Z695⟩,⟨Z1516,(R Z5334 u90 90),Z1516,Z1516⟩,⟨(R u48 (R Z2479 u47 47) 48),(R (R Z6779 u24 24) u88 88),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3197,Z7769,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3376,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z966 u81 81),Z4701,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u36 Z1831 36),(R Z5578 u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2707 49),Z7125,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z300,Z3637,Z300,Z300⟩,⟨(R Z1177 u88 88),Z5073,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2010,Z6062,Z2010,Z2010⟩,⟨Z2888,(R (R (R Z7517 u24 24) u88 88) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u15 Z531 15),Z3849,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1426 76),(R Z5208 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2230,Z6420,Z2230,Z2230⟩,⟨Z3068,Z7642,Z3068,Z3068⟩⟩,⟨⟨Z722,Z4284,Z722,Z722⟩,⟨(R Z1547 u90 90),Z5394,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2541,Z6820,Z2541,Z2541⟩,Z3220⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3458,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨Z1006,Z4776,Z1006,Z1006⟩,⟨(R Z1892 u38 38),Z5650,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z7319 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z353,Z3684,Z353,Z353⟩,⟨(R (R Z1283 u81 81) u90 90),Z5097,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u36 Z2049 36),Z6256,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2929 49),(R (R Z7533 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u76 Z608 76),Z3882,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1470,Z5236,Z1470,Z1470⟩,⟨(R Z2319 u47 47),Z6553,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3108,Z7697,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z749 79),(R Z4400 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1627 u24 24),Z5438,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6865,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3268 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z792 79),Z4472,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1712,Z5502,Z1712,Z1712⟩,⟨Z2654,Z6981,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z232 65),Z3553,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1071 u81 81),(R Z4824 u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u102 Z1960 102),Z5750,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2799 102),(R Z7479 u108 108),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3762,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1356,Z5135,Z1356,Z1356⟩,⟨Z2125,(R (R Z6354 u24 24) u88 88),Z2125,Z2125⟩,⟨(R Z2989 u42 42),(R (R Z7554 u24 24) u88 88),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z659 79),Z4124,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1504,Z5311,Z1504,Z1504⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6656 u108 108),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3163 127),Z7734,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3320,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,Z4549,Z940,Z940⟩,⟨(R u36 Z1819 36),(R Z5531 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2688,(R (R (R Z7090 u24 24) u88 88) u108 108),Z2688,Z2688⟩⟩,⟨⟨Z281,Z3604,Z281,Z281⟩,⟨(R u82 Z1119 82),Z4897,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u102 Z1976 102),(R (R Z5976 u24 24) u88 88),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u127 Z2849 127),(R (R Z7505 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z484 u42 42),Z3826,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1396,Z5191,Z1396,Z1396⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R (R Z6382 u24 24) u88 88) u108 108),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3035 63),Z7577,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z705,Z4193,Z705,Z705⟩,⟨Z1520,(R Z5339 u90 90),Z1520,Z1520⟩,⟨(R u49 Z2524 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3201,Z7779,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3393,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z979,Z4732,Z979,Z979⟩,⟨(R u36 Z1835 36),(R Z5585 u90 90),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2732 113),Z7155,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3654,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,Z5077,Z1235,Z1235⟩,⟨Z2027,Z6090,Z2027,Z2027⟩,⟨Z2902,(R (R Z7521 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3861,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1430 76),Z5217,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2238 u108 108),Z6450,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3085,Z7657,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z728 15),Z4312,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1551 u90 90),Z5415,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2546 49),Z6832,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3224⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3467,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1016,(R Z4785 u90 90),Z1016,Z1016⟩,⟨(R u102 Z1900 102),Z5660,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2779 u38 38),(R (R Z7398 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z375,Z3701,Z375,Z375⟩,⟨Z1289,(R Z5102 u90 90),Z1289,Z1289⟩,⟨Z2066,(R (R Z6296 u24 24) u88 88),Z2066,Z2066⟩,⟨(R u113 Z2946 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3910,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1479,Z5253,Z1479,Z1479⟩,⟨Z2339,Z6566,Z2339,Z2339⟩,⟨Z3119,Z7705,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z753 79),(R Z4412 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1644,Z5448,Z1644,Z1644⟩,⟨(R u49 Z2597 49),Z6894,(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 (R u48 Z3272 48) 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z902 82),Z4504,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1765,(R Z5509 u90 90),Z1765,Z1765⟩,⟨(R u36 Z2661 36),Z6989,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3563,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1076,Z4838,Z1076,Z1076⟩,⟨(R u102 Z1964 102),Z5835,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u63 Z2811 63),(R (R Z7493 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3769,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1367,Z5142,Z1367,Z1367⟩,⟨(R u106 Z2168 106),(R (R Z6361 u24 24) u88 88),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z2997 106),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z678,Z4140,Z678,Z678⟩,⟨Z1508,Z5316,Z1508,Z1508⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6680 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3175,Z7744,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3326,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z950,Z4640,Z950,Z950⟩,⟨(R u36 Z1823 36),(R Z5539 u90 90),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2696 u100 100),(R (R Z7094 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z287,Z3616,Z287,Z287⟩,⟨Z1129,Z5058,Z1129,Z1129⟩,⟨Z1990,Z6004,Z1990,Z1990⟩,⟨Z2859,(R (R Z7509 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u106 Z492 106),Z3830,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1403,Z5195,Z1403,Z1403⟩,⟨Z2191,(R (R Z6390 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u127 Z3049 127),Z7601,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z712,Z4212,Z712,Z712⟩,⟨Z1530,Z5350,Z1530,Z1530⟩,⟨(R u113 Z2528 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3210,(R Z7823 u108 108),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3412,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z994 u18 18),Z4756,(R Z994 u18 18),(R Z994 u18 18)⟩,⟨(R u36 Z1839 36),Z5605,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u113 Z2743 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3663,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1248,Z5085,Z1248,Z1248⟩,⟨(R u48 (R u36 Z2035 36) 48),(R (R Z6116 u24 24) u88 88),(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨(R Z2909 u88 88),(R (R Z7525 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z556 79),Z3873,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1440 76),(R Z5222 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u48 Z2248 48),Z6508,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3092,(R Z7680 u108 108),Z3092,Z3092⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4359,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5419 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),Z6841,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3228⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3506,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1044,(R Z4799 u90 90),Z1044,Z1044⟩,⟨(R u102 Z1907 102),Z5706,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2787 102),(R (R Z7403 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z379 u24 24),Z3716,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1295,(R Z5109 u90 90),Z1295,Z1295⟩,⟨Z2095,Z6312,Z2095,Z2095⟩,⟨(R u113 Z2955 113),(R (R Z7542 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z619 15),(R Z3996 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1483,Z5262,Z1483,Z1483⟩,⟨Z2345,Z6580,Z2345,Z2345⟩,⟨(R Z3123 u108 108),Z7712,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z758,(R Z4417 u90 90),Z758,Z758⟩,⟨Z1655,Z5453,Z1655,Z1655⟩,⟨(R u113 Z2621 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3260 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4428,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5463,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3521,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1053,Z4811,Z1053,Z1053⟩,⟨(R u102 Z1953 102),Z5738,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2792,(R (R Z7408 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R Z402 u88 88),Z3735,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1307,Z5116,Z1307,Z1307⟩,⟨(R Z2108 u42 42),Z6328,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2966,(R (R (R Z7547 u24 24) u88 88) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z645 79),Z4008,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1496,Z5289,Z1496,Z1496⟩,⟨Z2358,Z6608,Z2358,Z2358⟩,⟨(R u63 Z3137 63),(R Z7724 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3294 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 (R Z913 u81 81) 82),Z4533,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z1810,(R Z5519 u90 90),Z1810,Z1810⟩,⟨(R u36 Z2667 36),(R (R Z7068 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z261,Z3582,Z261,Z261⟩,⟨(R (R Z1102 u18 18) u24 24),Z4856,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u102 Z1969 102),Z5867,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2826 63),(R (R Z7498 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3810,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,Z5178,Z1388,Z1388⟩,⟨(R u106 Z2179 106),(R (R Z6370 u24 24) u88 88),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3013 u90 90),(R (R Z7563 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z690,Z4160,Z690,Z690⟩,⟨Z1513,(R Z5328 u90 90),Z1513,Z1513⟩,⟨(R u48 (R Z2476 u47 47) 48),(R (R Z6734 u24 24) u88 88),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3194,Z7766,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z88,Z3372,Z88,Z88⟩,⟨Z961,Z4688,Z961,Z961⟩,⟨(R u36 Z1828 36),(R Z5565 u90 90),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2701 49),Z7107,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3632,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1168,Z5070,Z1168,Z1168⟩,⟨Z2006,(R (R Z6046 u24 24) u88 88),Z2006,Z2006⟩,⟨(R Z2884 u24 24),(R (R Z7514 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z512,Z3845,Z512,Z512⟩,⟨(R Z1418 u12 12),Z5205,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2212 u47 47),(R (R Z6400 u24 24) u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3061 127),(R Z7638 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z719,Z4264,Z719,Z719⟩,⟨Z1541,Z5370,Z1541,Z1541⟩,⟨(R u113 Z2535 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3216⟩⟩,⟨⟨⟨Z141,Z3452,Z141,Z141⟩,⟨(R u82 Z1000 82),Z4769,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1871,Z5641,Z1871,Z1871⟩,⟨Z2755,(R (R Z7316 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z344 79),Z3680,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1277,Z5091,Z1277,Z1277⟩,⟨Z2040,Z6168,Z2040,Z2040⟩,⟨(R u49 Z2921 49),(R (R Z7530 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z602 76),Z3879,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1456,(R Z5232 u90 90),Z1456,Z1456⟩,⟨(R Z2316 u47 47),Z6544,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3097,Z7690,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z746 79),(R Z4379 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5430 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6852,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3265 63),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z787 79),Z4460,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5498,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,Z6974,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z225 65),Z3536,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1063,(R Z4815 u90 90),Z1063,Z1063⟩,⟨(R u102 Z1957 102),Z5744,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2796 102),Z7426,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z406,Z3759,Z406,Z406⟩,⟨Z1349,Z5127,Z1349,Z1349⟩,⟨(R u106 Z2115 106),Z6348,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2980,(R (R Z7551 u24 24) u88 88),Z2980,Z2980⟩⟩,⟨⟨(R u79 Z656 79),Z4040,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1501,Z5304,Z1501,Z1501⟩,⟨(R u106 Z2381 106),(R Z6636 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3153 127),Z7728,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3316 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z922,Z4543,Z922,Z922⟩,⟨(R Z1814 u100 100),(R Z5527 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2682,(R (R Z7085 u24 24) u88 88),Z2682,Z2682⟩⟩,⟨⟨(R Z273 u38 38),Z3593,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1110,Z4881,Z1110,Z1110⟩,⟨(R u102 Z1973 102),Z5960,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u127 Z2841 127),(R (R Z7502 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3816,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1393,Z5184,Z1393,Z1393⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6376 u24 24) u88 88),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3024 63),Z7567,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z697,Z4184,Z697,Z697⟩,⟨Z1517,(R Z5335 u90 90),Z1517,Z1517⟩,⟨(R u49 Z2510 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3198,Z7772,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3378,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z967 u81 81),Z4704,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u36 Z1832 36),(R Z5579 u90 90),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2719 49),Z7127,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3639,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1179 u88 88),(R Z5074 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2015,Z6068,Z2015,Z2015⟩,⟨Z2891,(R (R Z7518 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3854,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1427,Z5210,Z1427,Z1427⟩,⟨Z2235,(R Z6432 u108 108),Z2235,Z2235⟩,⟨Z3071,Z7643,Z3071,Z3071⟩⟩,⟨⟨Z723,Z4292,Z723,Z723⟩,⟨(R Z1548 u90 90),Z5405,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2542 49),Z6826,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3221⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3460,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R u82 Z1010 82),Z4781,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z1894 u38 38),Z5652,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2776 u38 38),Z7332,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z354,Z3686,Z354,Z354⟩,⟨(R (R Z1285 u81 81) u90 90),Z5099,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u48 Z2050 48),(R Z6276 u108 108),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u49 Z2932 49),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z612 76),Z3883,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1471,Z5244,Z1471,Z1471⟩,⟨Z2328,Z6556,Z2328,Z2328⟩,⟨Z3112,Z7698,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z750 79),(R Z4404 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1629,Z5441,Z1629,Z1629⟩,⟨Z2594,Z6866,Z2594,Z2594⟩,(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3269 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4484,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5506,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u36 Z2655 36),Z6985,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3555,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1072 u81 81),(R Z4825 u90 90),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u102 Z1961 102),Z5751,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2801,(R (R Z7489 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,Z5136,Z1362,Z1362⟩,⟨Z2128,(R (R Z6356 u24 24) u88 88),Z2128,Z2128⟩,⟨(R Z2990 u42 42),(R (R Z7555 u24 24) u88 88),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z660 79),Z4125,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1505,Z5312,Z1505,Z1505⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6660,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3164 127),(R Z7736 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3321,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z941,Z4551,Z941,Z941⟩,⟨(R u36 Z1820 36),(R Z5534 u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2691,(R (R Z7091 u24 24) u88 88),Z2691,Z2691⟩⟩,⟨⟨(R u102 Z282 102),Z3613,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u82 Z1120 82),Z4901,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1977,Z5986,Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R (R Z7506 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3827,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1398,Z5192,Z1398,Z1398⟩,⟨(R u106 Z2187 106),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3036 63),Z7584,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z708,Z4195,Z708,Z708⟩,⟨Z1525,Z5340,Z1525,Z1525⟩,⟨(R u113 Z2525 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3203,(R Z7788 u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3395,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z980,Z4752,Z980,Z980⟩,⟨(R u36 Z1836 36),(R Z5586 u90 90),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2733 113),Z7157,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3656,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1236,Z5080,Z1236,Z1236⟩,⟨Z2028,Z6098,Z2028,Z2028⟩,⟨Z2906,(R (R Z7522 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R u79 Z550 79),Z3864,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1437 76),Z5219,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2240 u108 108),Z6456,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3086,Z7663,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z731 15),Z4327,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1552 u90 90),Z5416,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2547 49),(R Z6834 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3225⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3498,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1021 u88 88),Z4788,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1901 102),Z5661,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2781,(R (R Z7399 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R Z376 u24 24),Z3703,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1291,(R Z5103 u90 90),Z1291,Z1291⟩,⟨(R u102 Z2072 102),Z6300,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2947 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3980,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1480,Z5255,Z1480,Z1480⟩,⟨Z2342,Z6568,Z2342,Z2342⟩,⟨(R Z3120 u108 108),(R Z7707 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4413 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1645,Z5449,Z1645,Z1645⟩,⟨(R u49 Z2598 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 Z3273 63),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z903 82),Z4508,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u36 Z1770 36),(R Z5510 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2663 36),Z7015,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z244,Z3572,Z244,Z244⟩,⟨Z1084,Z4848,Z1084,Z1084⟩,⟨(R u102 Z1965 102),Z5836,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z2814 63),(R (R Z7494 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3771,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,Z5143,Z1369,Z1369⟩,⟨(R u106 Z2169 106),(R (R Z6362 u24 24) u88 88),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3002,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3002,Z3002⟩⟩,⟨⟨Z682,Z4144,Z682,Z682⟩,⟨Z1509,Z5324,Z1509,Z1509⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6684 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3177,Z7748,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z951,Z4644,Z951,Z951⟩,⟨(R u36 Z1824 36),(R Z5540 u90 90),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2697 u100 100),Z7095,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u102 Z288 102),Z3617,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1142,(R Z5059 u90 90),Z1142,Z1142⟩,⟨(R Z1998 u47 47),Z6008,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2871,(R (R Z7510 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z496 76),Z3831,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1405,Z5196,Z1405,Z1405⟩,⟨Z2192,(R (R Z6392 u24 24) u88 88),Z2192,Z2192⟩,⟨(R u127 Z3050 127),Z7608,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z714,Z4245,Z714,Z714⟩,⟨Z1534,Z5352,Z1534,Z1534⟩,⟨(R u113 Z2530 113),(R (R (R Z6801 u24 24) u88 88) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3212,(R Z7824 u108 108),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3417,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z995 u24 24),Z4757,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u36 Z1840 36),Z5606,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u113 Z2744 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3665,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1259,Z5086,Z1259,Z1259⟩,⟨(R u36 Z2036 36),Z6132,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2910 u88 88),(R (R (R Z7526 u24 24) u88 88) u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z557 79),Z3874,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1442 u90 90),(R Z5223 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u36 Z2250 36),(R Z6516 u108 108),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3093,Z7683,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z742 79),(R Z4371 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5420 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),(R Z6843 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3229⟩⟩,⟨⟨⟨Z179,Z3510,Z179,Z179⟩,⟨Z1046,Z4801,Z1046,Z1046⟩,⟨Z1913,Z5707,Z1913,Z1913⟩,⟨Z2788,(R (R Z7404 u24 24) u88 88),Z2788,Z2788⟩⟩,⟨⟨Z386,Z3719,Z386,Z386⟩,⟨Z1298,(R Z5110 u90 90),Z1298,Z1298⟩,⟨Z2096,Z6316,Z2096,Z2096⟩,⟨(R u113 Z2956 113),(R (R Z7543 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z620 15),Z4000,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1490,Z5263,Z1490,Z1490⟩,⟨Z2347,(R Z6584 u108 108),Z2347,Z2347⟩,⟨Z3124,(R Z7713 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z760 15),(R Z4419 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1656 u88 88),Z5458,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2622 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u127 Z3256 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34692 ok34692)
