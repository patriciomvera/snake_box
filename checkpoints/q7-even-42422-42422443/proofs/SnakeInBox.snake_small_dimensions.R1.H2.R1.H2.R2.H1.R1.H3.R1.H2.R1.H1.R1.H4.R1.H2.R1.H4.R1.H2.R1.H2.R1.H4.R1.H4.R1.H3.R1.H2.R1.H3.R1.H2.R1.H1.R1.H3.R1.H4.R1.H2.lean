import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s28519 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 9002956971651933814852) (lf 57349)) (node (lf 319523) (lf 963880277192015896) (lf 319523) (lf 319523)) (node (lf 7047028745) (lf 1004400582834143244) (lf 7047028745) (lf 7047028745)) (node (lf 1117024664621465828) (lf 1062970471157170268) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9740205143286557491204) (lf 3391835) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781505959233624260750) (lf 9298140883638609985564) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079625) (lf 1098983322371915796) (lf 16175079625) (lf 16175079625)) (node (lf 16175177961) (lf 8707854069482969071624) (lf 16175177961) (lf 16175177961))) (node (node (lf 5570207763) (lf 109964249595928) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476296319124) (lf 8264979113515059462196) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794139) (lf 1004418177033715754) (lf 1794139) (lf 1794139)) (node (lf 136905775554745) (lf 7305739396888977145876) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111115) (lf 98965710602256) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 9150593980134220103758) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 134155384815676) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 882796790993616934) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335431) (lf 3162419) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 1135030259721961496) (lf 1368103) (lf 1368103)) (node (lf 12175328519691862294538) (lf 990868890211549196) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 7231754255613330292744) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 3309923) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 136351522422836) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 679957) (lf 891802892548751396) (lf 679957) (lf 679957)) (node (lf 16443662515) (lf 7231871351402665394188) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496403) (lf 1116999920441557020) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107859607) (lf 8265006136212335362102) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 891810589130145842) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 7748515297854340235284) (lf 16980599027) (lf 16980599027))) (node (node (lf 86322065875085) (lf 810733698323546136) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 666607518017028104) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1062957277017636932) (lf 7047258181) (lf 7047258181)) (node (lf 17249050849) (lf 1098976173398392882) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 9463472261) (lf 9463472261)) (node (lf 10994736881380318601250) (lf 7084360458003596869660) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1810629) (lf 765693306889125908) (lf 1810629) (lf 1810629)) (node (lf 16980484331) (lf 738665109706276872) (lf 16980484331) (lf 16980484331))) (node (node (lf 1155211) (lf 3482023) (lf 1155211) (lf 1155211)) (node (lf 31339638579237) (lf 117660629778496) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852302357) (lf 1099000915631702052) (lf 7852302357) (lf 7852302357)) (node (lf 139104933028069) (lf 8560181039900245147660) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838675991) (lf 16107462768) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119897) (lf 8265069188806141919290) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101305051) (lf 1004410481391730744) (lf 15101305051) (lf 15101305051)) (node (lf 68727329235005) (lf 9003074038853966594068) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319055) (lf 14362001432) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 1004410478170505224) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1062958370959122502) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 1062950674377441336) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3342663) (lf 9597689991) (lf 9597689991)) (node (lf 1941669) (lf 9297996768450533867548) (lf 1941669) (lf 1941669)) (node (lf 16040714439) (lf 1004411578487455764) (lf 16040714439) (lf 16040714439)) (node (lf 16175194287) (lf 891787497708158984) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 3539325) (lf 11745222791) (lf 11745222791)) (node (lf 64325524299813) (lf 131955757547606) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120967255) (lf 1004423674323501094) (lf 8120967255) (lf 8120967255)) (node (lf 16712130791) (lf 7231889370199221420052) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797321) (lf 1117005970372755534) (lf 2214797321) (lf 2214797321)) (node (lf 67624059232307) (lf 7896134315027861192776) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827035) (lf 122608700391484) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 990882084149493796) (lf 1056863) (lf 1056863))) (node (node (lf 6509830173) (lf 927841584031383576) (lf 6509830173) (lf 6509830173)) (node (lf 127008023044231) (lf 1062972116733624328) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 1098989372571549770) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 1044942872669356092) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548869) (lf 3309863) (lf 9003056050843736145988) (lf 548869)) (node (lf 1368227) (lf 963883575726948376) (lf 1368227) (lf 1368227)) (node (lf 15638012103) (lf 882810539720867852) (lf 15638012103) (lf 15638012103)) (node (lf 1117024664621449416) (lf 1098999263142862940) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 109960357789828) (lf 3342685) (lf 109960357789828) (lf 109960357789828)) (node (lf 16174817455) (lf 105564793733166) (lf 16174817455) (lf 16174817455)) (node (lf 7718264915) (lf 860280998322323492) (lf 7718264915) (lf 7718264915)) (node (lf 17248952553) (lf 9003074032256896827400) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570453523) (lf 119859854393368) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 9150449850652492824628) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 1062954526829281322) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238713) (lf 8560117993903508357140) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15944730714125) (lf 109960827043856) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810909) (lf 9150593984532266614870) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990887) (lf 909834889686761540) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 882798990016872490) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7158066364012550996100) (lf 3326259) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 102265050841116) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698504331) (lf 1062954524816015372) (lf 14698504331) (lf 14698504331)) (node (lf 15772246187) (lf 8559919828922833928200) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 3228009) (lf 13624500363) (lf 13624500363)) (node (lf 133602945179827) (lf 109963377180726) (lf 133602945179827) (lf 133602945179827)) (node (lf 7852417093) (lf 1004413778584485924) (lf 7852417093) (lf 7852417093)) (node (lf 16846315699) (lf 828739301277106188) (lf 16846315699) (lf 16846315699))) (node (node (lf 3557007381) (lf 12483584058) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651925142) (lf 8265069186607118663734) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 1004418177570586674) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 7453376399873705295892) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572181645) (lf 900805692213133336) (lf 121506572181645) (lf 121506572181645)) (node (lf 70922862567481) (lf 860278797419986952) (lf 70922862567481) (lf 70922862567481)) (node (lf 7315693605) (lf 1098986069003329604) (lf 7315693605) (lf 7315693605)) (node (lf 17249018049) (lf 9002902918560800620594) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 9297969746852769595420) (lf 11745452171) (lf 11745452171)) (node (lf 1810573) (lf 1004400583371014164) (lf 1810573) (lf 1810573)) (node (lf 1974509) (lf 6789167505832317108232) (lf 1974509) (lf 1974509))) (node (node (lf 1187981) (lf 3277173) (lf 1187981) (lf 1187981)) (node (lf 33538661834773) (lf 138551351017536) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116164807) (lf 860288695038050342) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863588) (lf 9003001976861882023948) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282159251) (lf 16912449603) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719541) (lf 9298167921729048674362) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832853149) (lf 945860937456959544) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245805) (lf 7231925407792333471780) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269903) (lf 16912449560) (lf 1269903) (lf 1269903)) (node (lf 11953940559313576148996) (lf 909832137216704520) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986815079) (lf 1099000917913403462) (lf 7986815079) (lf 7986815079)) (node (lf 3293449) (lf 8117450199120411656248) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3260747) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 8265006121918684200988) (lf 1433647) (lf 1433647)) (node (lf 1695945) (lf 945860935041040404) (lf 1695945) (lf 1695945)) (node (lf 16040911023) (lf 7305793433487435923464) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 3539327) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 131956428636256) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120885273) (lf 1098983323579875366) (lf 8120885273) (lf 8120885273)) (node (lf 16577880247) (lf 8560054943508725055508) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946378251) (lf 1117012567442522202) (lf 1946378251) (lf 1946378251)) (node (lf 138001260109995) (lf 8043744296414825070664) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 111057050353724) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 7748515306650433257508) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346513) (lf 1116992771199516696) (lf 4362346513) (lf 4362346513)) (node (lf 8486466154191170060422) (lf 860268902083624972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 990907373118521426) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473693) (lf 1044946171204288572) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 8707908158857985982556) (lf 77978150488493595035746308)) (node (lf 1315079680977813508) (lf 1135020364117164056) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 13490495625) (lf 891789698409218060) (lf 13490495625) (lf 13490495625)) (node (lf 7315742763) (lf 1099005865245966440) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812045835) (lf 3473761) (lf 1812045835) (lf 1812045835)) (node (lf 131954281660560) (lf 100067638165556) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970954113218) (lf 1004403882979688484) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679251) (lf 6789068428839538032652) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 138551552344088) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 9298059832039456702516) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439131) (lf 860288695843356722) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284664) (lf 891794094777925652) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537319477261) (lf 138548129792016) (lf 33537319477261) (lf 33537319477261)) (node (lf 11658900736126696718364) (lf 9150666047623862812768) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1925315) (lf 945863680263340100) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 9002893906963499352106) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483101701) (lf 3277113) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 117658213859356) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1810635) (lf 1098955282677751820) (lf 1810635) (lf 1810635)) (node (lf 68727060930661) (lf 6789068426640514777096) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 15944059559941) (lf 3244397) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213598867) (lf 138550679928886) (lf 133603213598867) (lf 133603213598867)) (node (lf 958557) (lf 990882084351082532) (lf 958557) (lf 958557)) (node (lf 8389566579) (lf 1098955282677465100) (lf 8389566579) (lf 8389566579))) (node (node (lf 810733704834072708) (lf 13423108168) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 9150666024534118629430) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369947) (lf 1062954527366152242) (lf 8389369947) (lf 8389369947)) (node (lf 16846119099) (lf 8707773011286746021908) (lf 16846119099) (lf 16846119099))) (node (node (lf 990879889489084556) (lf 1134992876326060056) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953526433) (lf 1004400582565707784) (lf 12953526433) (lf 12953526433)) (node (lf 15906709733) (lf 1004413780866187334) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 9003056040948131495986) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 9150404801462079504412) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906414733) (lf 105013293056020) (lf 15906414733) (lf 15906414733)) (node (lf 2072813) (lf 828737102253850632) (lf 2072813) (lf 2072813))) (node (node (lf 1286285) (lf 3449251) (lf 1286285) (lf 1286285)) (node (lf 64324987412501) (lf 131954818023496) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951382) (lf 882796792805621798) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135041812513980596) (lf 738671706776043540) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429905047) (lf 864793393975787578) (lf 14429905047) (lf 14429905047)) (node (lf 105565532897460) (lf 8265069192104676802624) (lf 105565532897460) (lf 105565532897460)) (node (lf 139103322218653) (lf 1044940129259290680) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224653533) (lf 828752495416639524) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1564823) (lf 864790088797028376) (lf 1564823) (lf 1564823)) (node (lf 98530627489893313900199942) (lf 1004418174752014344) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 990902981514461258) (lf 6912794663) (lf 6912794663)) (node (lf 3260685) (lf 7748524324844804292664) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 8043681221830785957916) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101190345) (lf 990873288258060308) (lf 15101190345) (lf 15101190345)) (node (lf 62129856946281) (lf 8560172030501967134728) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731940489) (lf 927831143100301328) (lf 9731940489) (lf 9731940489)) (node (lf 134702322573477) (lf 138555109113976) (lf 134702322573477) (lf 134702322573477)) (node (lf 991305) (lf 860288695306485802) (lf 991305) (lf 991305)) (node (lf 2039929) (lf 801722101559345172) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957988797898440714) (lf 1117024662070427760) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126004372998078618) (lf 8265123239698251857992) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876645) (lf 120959097602108) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 8117513238520078680100) (lf 2105567) (lf 2105567))) (node (node (lf 12953329821) (lf 1135009369000722456) (lf 12953329821) (lf 12953329821)) (node (lf 57729259987013) (lf 738667311078342668) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 1044957723190165586) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473695) (lf 1098999263142838332) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 1335429) (lf 1335429)) (node (lf 10773348927598900822020) (lf 1135024762163740696) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 945860934504169484) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1099008059235991647) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033385995) (lf 3162467) (lf 5033385995) (lf 5033385995)) (node (lf 63225878470707) (lf 113261777895476) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206034056095482002) (lf 882810541331480612) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 8707529812508821061644) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 837759151358033948) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 7084387493895012302902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 882810542271004722) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056315) (lf 1044916484390223892) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569869) (lf 8265006115321614434320) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 860264503768612872) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 1004423676336767044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 882803388063383602) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 138548935098396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624713357) (lf 1004392886789505044) (lf 13624713357) (lf 13624713357)) (node (lf 1639378441600868458) (lf 7748299118475156291592) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1206980094371930116) (lf 3285391) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8929061900174174208146) (lf 131953878499386) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 958485) (lf 1062939679261450276) (lf 958485) (lf 958485)) (node (lf 112434676557187077582389300) (lf 8117450174931155845132) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 810733704834072708) (lf 14631067738) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023607) (lf 8265006138411358617658) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321693) (lf 105015708975160) (lf 6510321693) (lf 6510321693)) (node (lf 70926889558077) (lf 8707854076080038838292) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 778267) (lf 12482723864) (lf 778267) (lf 778267)) (node (lf 581699) (lf 105012487749640) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1004423676470984774) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 909828284765143096) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 1543577607) (lf 1543577607)) (node (lf 11476967565) (lf 7600896313666168111132) (lf 11476967565) (lf 11476967565)) (node (lf 43435743043599) (lf 882786897200971796) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 8117396129536604045320) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 3375485) (lf 5301739535) (lf 5301739535)) (node (lf 31339638464533) (lf 136353267253326) (lf 31339638464533) (lf 31339638464533)) (node (lf 712777) (lf 909818390569893926) (lf 712777) (lf 712777)) (node (lf 7986896983) (lf 747678906030800916) (lf 7986896983) (lf 7986896983))) (node (node (lf 18143619751945) (lf 1008916278633300040) (lf 18143619751945) (lf 18143619751945)) (node (lf 136352328261814) (lf 8855446067257749012544) (lf 136352328261814) (lf 136352328261814)) (node (lf 778331) (lf 1098983324787834936) (lf 778331) (lf 778331)) (node (lf 1153060609606975708) (lf 9002839860469435924516) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8191210140627507527822) (lf 1116991671687872536) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393167559) (lf 1044940126038065160) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257831) (lf 1044946171204460618) (lf 15638257831) (lf 15638257831)) (node (lf 3457297) (lf 891820483057057852) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271621) (lf 3227993) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040452267) (lf 8265069172313467502620) (lf 16040452267) (lf 16040452267)) (node (lf 1646737) (lf 1044957719029415956) (lf 1646737) (lf 1646737)) (node (lf 132507192107241) (lf 7748542312855034740744) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1319057) (lf 1335320) (lf 1319057) (lf 1319057)) (node (lf 134702591025301) (lf 9150404814656219037748) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510157849) (lf 1004410480452206634) (lf 6510157849) (lf 6510157849)) (node (lf 8121131065) (lf 8707664924895688933396) (lf 8121131065) (lf 8121131065))) (node (node (lf 14698127515) (lf 864770297587499024) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026781) (lf 8043744299713359953998) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 129755190755388) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 801731997163995174) (lf 2056415) (lf 2056415))) (node (node (lf 15101075617) (lf 1008911876090232856) (lf 15101075617) (lf 15101075617)) (node (lf 57729259986953) (lf 1004393985764278284) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 1099000918718709842) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195173) (lf 8117477227315245695044) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 8707854102468317904964) (lf 90117)) (node (lf 352291) (lf 1008916274136809496) (lf 352291) (lf 352291)) (node (lf 13490512069) (lf 860288693293219852) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110461640) (lf 1062970465587028060) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 79174032212100) (lf 3490139) (lf 79174032212100) (lf 79174032212100)) (node (lf 1581231) (lf 9298167905236374257692) (lf 1581231) (lf 1581231)) (node (lf 15101141137) (lf 1099000914557960212) (lf 15101141137) (lf 15101141137)) (node (lf 16175177961) (lf 9003001974662858768392) (lf 16175177961) (lf 16175177961))) (node (node (lf 3422740499) (lf 113262784528408) (lf 3422740499) (lf 3422740499)) (node (lf 9002839869819446395028) (lf 9297996781644673400884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133398278219) (lf 990896932791222314) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456441) (lf 7453313349478921994260) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698373275) (lf 100065222246416) (lf 14698373275) (lf 14698373275)) (node (lf 35738221977629) (lf 9298167932724164952142) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 891820491177246788) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 1044926379994873894) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1204363) (lf 3227955) (lf 1204363) (lf 1204363)) (node (lf 30239724199943) (lf 1117024657037197336) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233317385788735498) (lf 1004423672578670604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 7305541231908302716936) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3342691) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 138550545711156) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241804357) (lf 1004411579561197604) (lf 6241804357) (lf 6241804357)) (node (lf 16577880275) (lf 9002776796880513089548) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004497941) (lf 1134996726765027356) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 8855301946572114755638) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 1004411580500721714) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 8117450179329202356244) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230805) (lf 819740897712504856) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 1004384089891045384) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 1062957271447494724) (lf 7047258149) (lf 7047258149)) (node (lf 17249050817) (lf 7748515314347014651954) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 7379508363183486566428) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1941701) (lf 1004396185324437524) (lf 1941701) (lf 1941701)) (node (lf 1941739) (lf 7231862342004387381256) (lf 1941739) (lf 1941739))) (node (node (lf 9731940485) (lf 3506545) (lf 9731940485) (lf 9731940485)) (node (lf 31339638579221) (lf 123158187999296) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 860280998456541222) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 9002920912068589207564) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3691175955) (lf 16644333688) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023577) (lf 9298086856935755857978) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218715) (lf 1004411580903374904) (lf 139103322218715) (lf 139103322218715)) (node (lf 68726792364093) (lf 7305658340891777351716) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564833) (lf 15033171992) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 891817738707189768) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1062972120894373958) (lf 15369543845) (lf 15369543845)) (node (lf 3178761) (lf 1098979471933276216) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 10134560903) (lf 10134560903)) (node (lf 1941645) (lf 7379562406379015110684) (lf 1941645) (lf 1941645)) (node (lf 13893165199) (lf 909832138022010900) (lf 13893165199) (lf 13893165199)) (node (lf 16040943823) (lf 990866690986704904) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 3359103) (lf 13892968591) (lf 13892968591)) (node (lf 64325524299797) (lf 136353804124246) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510272537) (lf 1044940128051331110) (lf 6510272537) (lf 6510272537)) (node (lf 16712130775) (lf 7305676346494193844244) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825410057) (lf 1008923977362178134) (lf 3825410057) (lf 3825410057)) (node (lf 94905178124558541550665754) (lf 8043708267617806041160) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 108864469516348) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 1044925280483246116) (lf 1007735) (lf 1007735))) (node (node (lf 2214797329) (lf 963870381587218456) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489772093634) (lf 1098983321566609416) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15503777959) (lf 1098989367538212938) (lf 15503777959) (lf 15503777959)) (node (lf 3277083) (lf 1062957271447273532) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 90119) (lf 3326247) (lf 9003074065242245660740) (lf 90119)) (node (lf 1400995) (lf 981897974504865816) (lf 1400995) (lf 1400995)) (node (lf 13490512009) (lf 882782499154460684) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 1099000919389798492) (lf 1925227) (lf 1925227))) (node (node (lf 109960827576454) (lf 3318163) (lf 109960827576454) (lf 109960827576454)) (node (lf 1581201) (lf 109962840309806) (lf 1581201) (lf 1581201)) (node (lf 63227757748243) (lf 860285396368900132) (lf 63227757748243) (lf 63227757748243)) (node (lf 1974505) (lf 6051198665889813790732) (lf 1974505) (lf 1974505))) (node (node (lf 10134659219) (lf 123158389325848) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 9298023803242437673012) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825607806998102042) (lf 1062972119015325738) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141303956185273) (lf 8707691946493453205524) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537051025421) (lf 119856431841296) (lf 33537051025421) (lf 33537051025421)) (node (lf 11658630518499585720348) (lf 9298167937122211463254) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1892547) (lf 909834883244310596) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 1044928579018129450) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 105563585773596) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314800843) (lf 1062926485121916940) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 9002641686692668473352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816485367955) (lf 113261912113206) (lf 102816485367955) (lf 102816485367955)) (node (lf 5570600981) (lf 945860936114782244) (lf 5570600981) (lf 5570600981)) (node (lf 16309182643) (lf 8117396131735627300876) (lf 16309182643) (lf 16309182643))) (node (node (lf 83417800140907063963435012) (lf 12886237248) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 9150512902146787754038) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321755) (lf 990896933328093234) (lf 6510321755) (lf 6510321755)) (node (lf 16846315707) (lf 8707754996888236507156) (lf 16846315707) (lf 16846315707))) (node (node (lf 720662262378037388) (lf 927827290380009496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806208975238779568160) (lf 1004393985495842824) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564549) (lf 1099000917779185732) (lf 7852564549) (lf 7852564549)) (node (lf 17248821441) (lf 9002920932959310135346) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 6863008536317934354460) (lf 15772016811) (lf 15772016811)) (node (lf 1941645) (lf 860288693830090772) (lf 1941645) (lf 1941645)) (node (lf 16980484325) (lf 6789203534629336137736) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537246853) (lf 3342709) (lf 10537246853) (lf 10537246853)) (node (lf 64325524299827) (lf 113263120072776) (lf 64325524299827) (lf 64325524299827)) (node (lf 118211661586583) (lf 1004403883113906214) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513076) (lf 9003056020057410568204) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429642899) (lf 1008913530592428078) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297269) (lf 8265042170506912530496) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103053766813) (lf 1004418177973239864) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245789) (lf 7748434241857140441124) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1564827) (lf 1008901980485435416) (lf 1564827) (lf 1564827)) (node (lf 1026930679425286276) (lf 909801897895477256) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 945866985240674378) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 8560172056890246201400) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3293515) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 9298023790048298139676) (lf 25841409253391) (lf 25841409253391)) (node (lf 1843407) (lf 945837291984273428) (lf 1843407) (lf 1843407)) (node (lf 16040714415) (lf 7453367386077380771848) (lf 16040714415) (lf 16040714415))) (node (node (lf 18143082815497) (lf 1335363) (lf 18143082815497) (lf 18143082815497)) (node (lf 101716973740181) (lf 136354475212896) (lf 101716973740181) (lf 101716973740181)) (node (lf 794697) (lf 1098969576328912934) (lf 794697) (lf 794697)) (node (lf 16577781975) (lf 8707628896098669903892) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 1080987068958376032) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109979) (lf 8265105225299742343240) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101304993) (lf 115461539381308) (lf 15101304993) (lf 15101304993)) (node (lf 2105595) (lf 8560172045895129923620) (lf 2105595) (lf 2105595))) (node (node (lf 6509830161) (lf 864793387331960856) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 666609717040283660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 1004423677276291154) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 1044950569250865212) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 9003074078436385194076) (lf 1106053)) (node (lf 1315106070263537698) (lf 1008923970718318616) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 128106595131529) (lf 1004411577950584844) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 1099005860212703327) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885787659) (lf 3490145) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 102266661453876) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 105014366797860) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852679219) (lf 666609714691473420) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 10469269532) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 8265069185507607035956) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139083) (lf 1004403883919212594) (lf 138003542139083) (lf 138003542139083)) (node (lf 1121531563521933496) (lf 909808493555843092) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537050976269) (lf 7084369458605781860368) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 105013293342740) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 1004418178778546244) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 9003001993354556440618) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652258) (lf 119857237147676) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1941707) (lf 1099000914021089292) (lf 1941707) (lf 1941707)) (node (lf 13429788193594314408036) (lf 666607515668217864) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887580933094851559428) (lf 3260781) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 6863008549520194945170) (lf 105565599039546) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 761877) (lf 1004423674189283364) (lf 761877) (lf 761877)) (node (lf 8389599349) (lf 7305793435686459179020) (lf 8389599349) (lf 8389599349))) (node (node (lf 85771907383428) (lf 13422362691) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339772813337) (lf 7379562422871689527354) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241869853) (lf 1062972119552196658) (lf 6241869853) (lf 6241869853)) (node (lf 9298289549712696230074) (lf 9002920916466635718676) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 990878240020267148) (lf 11677319192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17248559289) (lf 828737102455177224) (lf 17248559289) (lf 17248559289)) (node (lf 16443580645) (lf 1004418178912763974) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 9003074055346641010738) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 1400997) (lf 9297978754052024352796) (lf 1400997) (lf 1400997)) (node (lf 1062970471896088716) (lf 81370236289044) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1957999) (lf 7231952413996934955016) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 33538930286629) (lf 136352864600136) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553853078) (lf 1004410480183771174) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1135043461982748852) (lf 7748371182666264117268) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 963870385950048390) (lf 1135009371618508858) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1116998273120780468) (lf 9150512907644345892928) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980353181) (lf 1062954527768805432) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527069) (lf 7231952429390097743908) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1826967) (lf 900818886352863256) (lf 1826967) (lf 1826967)) (node (lf 98531217785703672605851654) (lf 990896930509520904) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 990902975072010314) (lf 16040927463) (lf 16040927463)) (node (lf 3293453) (lf 8117513249515194957880) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7305658333200028598407) (lf 3195219) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 8265042150715703230492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893181585) (lf 1004423673115541524) (lf 13893181585) (lf 13893181585)) (node (lf 70926084186217) (lf 8707745983091911983112) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731940489) (lf 981874338628845584) (lf 9731940489) (lf 9731940489)) (node (lf 134702322573461) (lf 6863008549512073887796) (lf 134702322573461) (lf 134702322573461)) (node (lf 598041) (lf 105014769451050) (lf 598041) (lf 598041)) (node (lf 66528440393833) (lf 7231925398996240449556) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537361555) (lf 1135043458626453624) (lf 10537361555) (lf 10537361555)) (node (lf 1126004372998013082) (lf 9150593976835685220424) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942181) (lf 120952655151164) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 9002956954059747770404) (lf 2105535) (lf 2105535))) (node (node (lf 15100813469) (lf 900825483422728216) (lf 15100813469) (lf 15100813469)) (node (lf 40136939708425) (lf 1004392886252634124) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004680) (lf 1062964973599031378) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490079) (lf 1062977062656868412) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 1597573) (lf 1597573)) (node (lf 12148056197) (lf 1008926169741606936) (lf 12148056197) (lf 12148056197)) (node (lf 12175328519692063694914) (lf 945832893937762316) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846266603) (lf 1099008066416705644) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033517067) (lf 3195235) (lf 5033517067) (lf 5033517067)) (node (lf 63225878437907) (lf 117659824472116) (lf 63225878437907) (lf 63225878437907)) (node (lf 761939) (lf 882795693293994020) (lf 761939) (lf 761939)) (node (lf 16577896691) (lf 9002677717688710758412) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 864780749122306076) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 9150422830154240180278) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855771) (lf 882803389875388466) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615731) (lf 1062930883168141332) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127537679366701088780) (lf 9150449830861283524624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516143) (lf 630578720997998600) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1044942878508122180) (lf 1876069) (lf 1876069)) (node (lf 8657838145) (lf 990889780730888242) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3277117) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 7084333436405832597532) (lf 1400875) (lf 1400875)) (node (lf 15906611403) (lf 860278798225293332) (lf 15906611403) (lf 15906611403)) (node (lf 1639378441399517284) (lf 8707529810309797806088) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9731940491) (lf 3375473) (lf 9731940491) (lf 9731940491)) (node (lf 8929061901273685835922) (lf 138550948364346) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852499013) (lf 1062972118612672548) (lf 7852499013) (lf 7852499013)) (node (lf 139104933028083) (lf 8560172032700990390284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 98966516703364) (lf 15033172003) (lf 98966516703364) (lf 98966516703364)) (node (lf 66524279136281) (lf 9298023806540972556346) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 122607895019576) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889492541) (lf 9003001981259928535060) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 86441664369572614215221262) (lf 12885426200) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 122604673794056) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 1044943978019749958) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 945857082320977976) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 2617319431) (lf 2617319431)) (node (lf 15906201765) (lf 7896044218846057807900) (lf 15906201765) (lf 15906201765)) (node (lf 12322920488879339945998) (lf 1004410478975811604) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 8560117987306438590472) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 3391869) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864357) (lf 138552290541646) (lf 64325255864357) (lf 64325255864357)) (node (lf 991319) (lf 945860936248999974) (lf 991319) (lf 991319)) (node (lf 7986896951) (lf 8707610881700160389140) (lf 7986896951) (lf 7986896951))) (node (node (lf 31337759285257) (lf 1008916280780783688) (lf 31337759285257) (lf 31337759285257)) (node (lf 136352328261812) (lf 9150593972437638709312) (lf 136352328261812) (lf 136352328261812)) (node (lf 778327) (lf 1099000916973879352) (lf 778327) (lf 778327)) (node (lf 1153060609606910172) (lf 882795691481989156) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 2214830105) (lf 1135006070465789976) (lf 2214830105) (lf 2214830105)) (node (lf 127008023060679) (lf 1044909887320743944) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 1062960575552520266) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 909834881834975292) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133852274697) (lf 3277145) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745419407) (lf 9298086840443081441308) (lf 11745419407) (lf 11745419407)) (node (lf 1974497) (lf 1062954525352886292) (lf 1974497) (lf 1974497)) (node (lf 16175194345) (lf 9002920909869565952008) (lf 16175194345) (lf 16175194345))) (node (node (lf 1204243) (lf 548888) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 9297978767246163886132) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120967193) (lf 891817740988891178) (lf 8120967193) (lf 8120967193)) (node (lf 8121032761) (lf 9002812830075578630164) (lf 8121032761) (lf 8121032761))) (node (node (lf 12550627475) (lf 1008885487810838544) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311931) (lf 8265105228598277226574) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 129757338239036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056383) (lf 9002812839971183280166) (lf 2056383) (lf 2056383))) (node (node (lf 1008911880453062800) (lf 1080969471201902616) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7047028805) (lf 860280996711710732) (lf 7047028805) (lf 7047028805)) (node (lf 136904835899593) (lf 1044956072647655516) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227941) (lf 9002920942854914785348) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 9003002007648207601732) (lf 155653)) (node (lf 417827) (lf 1117002666804314136) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 105012756185100) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 1062972122370768988) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 900799099506311300) (lf 3178845) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433745) (lf 100067235512366) (lf 1433745) (lf 1433745)) (node (lf 1080987069697294480) (lf 860278799299035172) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1974509) (lf 8707908112678497615880) (lf 1974509) (lf 1974509))) (node (node (lf 3422773267) (lf 117658683621400) (lf 3422773267) (lf 3422773267)) (node (lf 1098977826827436180) (lf 7379562419573154644020) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 51133398212635) (lf 1004423674591936554) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956283625) (lf 7748461254658811691028) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8043618171440365453450) (lf 102264245534736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311925) (lf 8265123247394833252438) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876131) (lf 891820484734795844) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 9002812842170206535722) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335443) (lf 3277107) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 98966515908636) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698537163) (lf 1044940126306500620) (lf 14698537163) (lf 14698537163)) (node (lf 16846250187) (lf 7748263089678137262088) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476885643) (lf 3178857) (lf 11476885643) (lf 11476885643)) (node (lf 102816619602099) (lf 102266795671606) (lf 102816619602099) (lf 102816619602099)) (node (lf 7852499027) (lf 909832139095752740) (lf 7852499027) (lf 7852499027)) (node (lf 16577880243) (lf 7231925394598193938444) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946361877) (lf 11678277678) (lf 1946361877) (lf 1946361877)) (node (lf 7010591510958326464662) (lf 9150449851752004452406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 909832140035276850) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 8707745989688981749780) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223348365) (lf 837755296490422296) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 860277697908342792) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1062972120760156228) (lf 7852630117) (lf 7852630117)) (node (lf 17249018097) (lf 8117450195821876772914) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 11074084997) (lf 11074084997)) (node (lf 10994736881380117200906) (lf 8264952078723155656732) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1613965) (lf 860285395295158292) (lf 1613965) (lf 1613965)) (node (lf 16980517101) (lf 8560027915313891016712) (lf 16980517101) (lf 16980517101))) (node (node (lf 10537279629) (lf 3539313) (lf 10537279629) (lf 10537279629)) (node (lf 64325255864371) (lf 131954281152576) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839151175) (lf 860285396503117862) (lf 5839151175) (lf 5839151175)) (node (lf 136905641205941) (lf 9002956940865608237068) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838659603) (lf 16912449571) (lf 5838659603) (lf 5838659603)) (node (lf 11511308769138242404404) (lf 8265105217603160948794) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 123709890977949) (lf 909832140437930040) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 6789203550022498926628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826977) (lf 16107044888) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 891787499385962504) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1098987173548294214) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 7305793459875714990136) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3195211) (lf 11208302727) (lf 11208302727)) (node (lf 15906152589) (lf 7600923335263932383260) (lf 15906152589) (lf 15906152589)) (node (lf 16040714383) (lf 909808494965243924) (lf 16040714383) (lf 16040714383)) (node (lf 16040943791) (lf 1044909887320457224) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987297813) (lf 123159932829786) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120885321) (lf 1062954526560845862) (lf 8120885321) (lf 8120885321)) (node (lf 16712130743) (lf 7453250299084138692628) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 1117010368419266646) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 8265069196502723313736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 122608834625596) (lf 1827023) (lf 1827023)) (node (lf 1007711) (lf 1062939679261163556) (lf 1007711) (lf 1007711))) (node (node (lf 4362346521) (lf 1008906378532012056) (lf 4362346521) (lf 4362346521)) (node (lf 7896134315035445444742) (lf 1098953083654496264) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266164902) (lf 1099000918181838922) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 1098986069003108412) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155655) (lf 3162411) (lf 9003002015344788996178) (lf 155655)) (node (lf 1466531) (lf 1008919572671741976) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 1004410478438940684) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 1062977068226936936) (lf 7449976939) (lf 7449976939))) (node (node (lf 109960827576452) (lf 3375457) (lf 109960827576452) (lf 109960827576452)) (node (lf 1974465) (lf 123156980039726) (lf 1974465) (lf 1974465)) (node (lf 102158438020456222074355730) (lf 1004400584444756004) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990771) (lf 6272559594774731063308) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 131954482479128) (lf 10403094675) (lf 10403094675)) (node (lf 65424767508531) (lf 7896107282434980642868) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510733439179) (lf 1098983323848310826) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284712) (lf 9002839851673342902292) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 18143888187405) (lf 123154966773776) (lf 18143888187405) (lf 18143888187405)) (node (lf 11658900736126696767540) (lf 9150593986731289870426) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1892515) (lf 1004413780731969604) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 7748515309948968140842) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 109961632350236) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 1062972117002059788) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 6272559592575707807752) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 133603213615283) (lf 123157516910646) (lf 133603213615283) (lf 133603213615283)) (node (lf 7852417045) (lf 1004418176631062564) (lf 7852417045) (lf 7852417045)) (node (lf 9224480056519836713138) (lf 882782497342455820) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626131) (lf 13087801408) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 9298086854736732602422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 1004423675128807474) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 9002902902068126203924) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117288054694580748428) (lf 963856087935844376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806492703664705601568) (lf 860280996443275272) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564517) (lf 909835989198389318) (lf 7852564517) (lf 7852564517)) (node (lf 9482761497348356702400) (lf 9002956961756329164850) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 12550758539) (lf 7084369465202851627036) (lf 12550758539) (lf 12550758539)) (node (lf 15906611397) (lf 1004403881905946644) (lf 15906611397) (lf 15906611397)) (node (lf 16980484325) (lf 7231925392399170682888) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537246853) (lf 3252619) (lf 10537246853) (lf 10537246853)) (node (lf 29140480991253) (lf 117661166649416) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951430) (lf 105014501015590) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1135043461982863540) (lf 6567779561946705330196) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12282159239) (lf 1116999921649516590) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184567) (lf 9298059838636526469184) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980386013) (lf 990896933730746424) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719085) (lf 8117369123332002562084) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826971) (lf 819754091852234776) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 1004413776705437704) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 945866978798223434) (lf 7047274535) (lf 7047274535)) (node (lf 3178765) (lf 8707746009480191049784) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208417415) (lf 3342667) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 7600959364060951412764) (lf 61026049810471) (lf 61026049810471)) (node (lf 1974479) (lf 1004418175557320724) (lf 1974479) (lf 1974479)) (node (lf 8855513644349823500462) (lf 7748515291257270468616) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1224996691971784716) (lf 734172510832263184) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134702591025331) (lf 138553498501216) (lf 134702591025331) (lf 134702591025331)) (node (lf 991329) (lf 1099000915765919782) (lf 991329) (lf 991329)) (node (lf 16577781943) (lf 9002776801278559600660) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 1117015865977405536) (lf 6107144219) (lf 6107144219)) (node (lf 855786745484361882) (lf 9150548940839411433544) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214564941984) (lf 115455096930364) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105591) (lf 8707745998485074772004) (lf 2105591) (lf 2105591))) (node (node (lf 6510092321) (lf 963872580610506776) (lf 6510092321) (lf 6510092321)) (node (lf 1646665) (lf 1004384090159480844) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820872) (lf 1044950575089516626) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522845) (lf 1098993765584617532) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 9003074085033454960744) (lf 1138821)) (node (lf 1315106069256880132) (lf 1080981565829988376) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15638012041) (lf 909832137485139980) (lf 15638012041) (lf 15638012041)) (node (lf 8255266859) (lf 1099005867393450088) (lf 8255266859) (lf 8255266859))) (node (node (lf 5033271307) (lf 3514795) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 105565196386356) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089988771729391762) (lf 90166329311268) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896947) (lf 7231790286609372577804) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 10940022812) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 8265105214304626065460) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139035) (lf 105015306321970) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058410315186360) (lf 945837291111677972) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51129237020685) (lf 9150404794865009737744) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 105014501302310) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 990899682979577924) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 828760191998033970) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 123155772080156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663117) (lf 860277698713649172) (lf 1663117) (lf 1663117)) (node (lf 13429788193594314408036) (lf 7231790284410349322248) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1206973497100812292) (lf 3309933) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8929061901273753084066) (lf 109963645616186) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 958533) (lf 1044940127917113380) (lf 958533) (lf 958533)) (node (lf 8121131061) (lf 7453367388276404027404) (lf 8121131061) (lf 8121131061))) (node (node (lf 98966516703378) (lf 13825761358) (lf 98966516703378) (lf 98966516703378)) (node (lf 66524279136309) (lf 7600923351756606799930) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 1098983324385181746) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 8117513229723985657876) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489035404) (lf 12080021528) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1153027620231119008) (lf 860288693024784392) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241477) (lf 990900782491205702) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 882806686598266936) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400973) (lf 7084387479601361141788) (lf 1400973) (lf 1400973)) (node (lf 1695823) (lf 122605479100436) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 7305739390291907379208) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973575) (lf 3187075) (lf 1140973575) (lf 1140973575)) (node (lf 33538930286613) (lf 138551887888456) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 1004411579695415334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 8117306064141126238228) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 1135012670153392192) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116998273120780468) (lf 9298086860234290741312) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1135030266232520860) (lf 1062950674377728056) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345131228) (lf 8117396144929766834212) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564815) (lf 963869282075574296) (lf 1564815) (lf 1564815)) (node (lf 98531217821732469624815622) (lf 990866691188293640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 1004423676739420234) (lf 16577798375) (lf 16577798375)) (node (lf 3326221) (lf 9002956965054864048184) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3227987) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 9298059818845317169180) (lf 11745452199) (lf 11745452199)) (node (lf 1843401) (lf 1044940126843371540) (lf 1843401) (lf 1843401)) (node (lf 1657395039200723052) (lf 9002893888271801679880) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1187981) (lf 1134996725959720976) (lf 1187981) (lf 1187981)) (node (lf 101716973625493) (lf 7084369478396991160372) (lf 101716973625493) (lf 101716973625493)) (node (lf 991257) (lf 882810541734133802) (lf 991257) (lf 991257)) (node (lf 8121131113) (lf 8117369114535909539860) (lf 8121131113) (lf 8121131113))) (node (node (lf 10537361547) (lf 9663873040) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 9298167929425630068808) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 127550328660028) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 9003001990056021557284) (lf 2056439) (lf 2056439))) (node (node (lf 12953329809) (lf 927847081589604376) (lf 12953329809) (lf 12953329809)) (node (lf 7047028807) (lf 860278797688422412) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803303) (lf 1062972121699680338) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522847) (lf 1099005860212703292) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 1138823) (lf 1138823)) (node (lf 15369412773) (lf 1080987063388209176) (lf 15369412773) (lf 15369412773)) (node (lf 12175256455500754599946) (lf 1004418175020449804) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726091) (lf 6051162634893771505672) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3228003) (lf 9597722763) (lf 9597722763)) (node (lf 92484965266054652776169490) (lf 123157382692916) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 680005) (lf 1004410480049553444) (lf 680005) (lf 680005)) (node (lf 16846332147) (lf 738667308729532428) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 864776894858919964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 9297996782744185028662) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407790235) (lf 1004410480989077554) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615707) (lf 1098959680723976212) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280084) (lf 8265069165716397735952) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 1004379691844468744) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 1044942872669577284) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 1044932977064640562) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3326269) (lf 4630683653) (lf 4630683653)) (node (lf 58827831894059) (lf 6715425576528734748700) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832722061) (lf 1004393986301149204) (lf 14832722061) (lf 14832722061)) (node (lf 1639378441600868452) (lf 9002677715489687502856) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10537246859) (lf 3441009) (lf 10537246859) (lf 10537246859)) (node (lf 1482805) (lf 109964048269376) (lf 1482805) (lf 1482805)) (node (lf 6241689621) (lf 1098983323445657636) (lf 6241689621) (lf 6241689621)) (node (lf 136905641320629) (lf 8707745985290935238668) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1677910035) (lf 15033720928) (lf 1677910035) (lf 1677910035)) (node (lf 35737953542169) (lf 9298059835337991585850) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369885) (lf 882810542673657912) (lf 8389369885) (lf 8389369885)) (node (lf 68727329366109) (lf 8707908119275567382548) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319067) (lf 13422362648) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 882810539452432392) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 1044943972181205062) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 990893079265771576) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 4764803079) (lf 4764803079)) (node (lf 15906201741) (lf 8043618171436002656284) (lf 15906201741) (lf 15906201741)) (node (lf 12322920488879339913230) (lf 891817739512496148) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 8707691939896383438856) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892722831) (lf 3416479) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864341) (lf 119861129461846) (lf 64325255864341) (lf 64325255864341)) (node (lf 712729) (lf 1004418176765280294) (lf 712729) (lf 712729)) (node (lf 7986667575) (lf 6789167512429386874900) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677893641) (lf 1117002671837872200) (lf 1677893641) (lf 1677893641)) (node (lf 1531963) (lf 9298167925027583557696) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 107764957872188) (lf 778319) (lf 778319)) (node (lf 1139548161054703836) (lf 891802890870947876) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2214830097) (lf 837769590141796376) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 1062954524547579912) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 1062960569982378058) (lf 16040911015) (lf 16040911015)) (node (lf 3522833) (lf 945863679390810172) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9739988966106397196292) (lf 3293529) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452263) (lf 8265105201110486532124) (lf 16040452263) (lf 16040452263)) (node (lf 1843345) (lf 1062930883168428052) (lf 1843345) (lf 1843345)) (node (lf 16175194345) (lf 8707809033486695284744) (lf 16175194345) (lf 16175194345))) (node (node (lf 1543675923) (lf 107214597963800) (lf 1543675923) (lf 1543675923)) (node (lf 828761849185206420) (lf 7084387492795500675124) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8120770585) (lf 1004411579963850794) (lf 8120770585) (lf 8120770585)) (node (lf 113643749955258445950943288) (lf 828743699323617300) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698111123) (lf 1116971880478343184) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 9298122896727891165262) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 134153237332028) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 7231952430489609371686) (lf 2023663) (lf 2023663))) (node (node (lf 1335331) (lf 1116998268757737496) (lf 1335331) (lf 1335331)) (node (lf 4899512329) (lf 1004396184787566604) (lf 4899512329) (lf 4899512329)) (node (lf 136905372803273) (lf 1044956066809110620) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260709) (lf 8117513256112264724548) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 8707908145663846449220) (lf 286725)) (node (lf 1351843) (lf 1135017065582231576) (lf 1351843) (lf 1351843)) (node (lf 110514274869385) (lf 122604942229516) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664621465800) (lf 1098999268176199772) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 900799099506311300) (lf 3277149) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1974447) (lf 102266258800686) (lf 1974447) (lf 1974447)) (node (lf 1728595) (lf 1004393987374891044) (lf 1728595) (lf 1728595)) (node (lf 17248952553) (lf 9003056017858387312648) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570256915) (lf 117660831105048) (lf 5570256915) (lf 5570256915)) (node (lf 1098979476296204436) (lf 8265006135112823734324) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 104576584825608357357961242) (lf 1044940128319766570) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283577) (lf 8117396136133673811988) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1286173) (lf 105562780467216) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 8855446079352376918102) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 1004411581708681284) (lf 1925351) (lf 1925351)) (node (lf 1827007) (lf 828755793951522858) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1597587) (lf 3309875) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 100066027552796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772377291) (lf 1044912086343999500) (lf 15772377291) (lf 15772377291)) (node (lf 16846250155) (lf 8117197971152999383048) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624369291) (lf 3211625) (lf 13624369291) (lf 13624369291)) (node (lf 100617462112403) (lf 105565330604086) (lf 100617462112403) (lf 100617462112403)) (node (lf 6241804309) (lf 909817291058266148) (lf 6241804309) (lf 6241804309)) (node (lf 16846315731) (lf 9002812825677532119052) (lf 16846315731) (lf 16846315731))) (node (node (lf 3556974613) (lf 12080930868) (lf 3556974613) (lf 3556974613)) (node (lf 9076653869361651925158) (lf 9298023804341949300790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 945860937054306354) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 9002893894868871446548) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682645) (lf 864776894657298456) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222010401) (lf 1004392885984198664) (lf 35738222010401) (lf 35738222010401)) (node (lf 7315693637) (lf 1098986074036666436) (lf 7315693637) (lf 7315693637)) (node (lf 17249018081) (lf 9002893911361545863218) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 13221568645) (lf 13221568645)) (node (lf 12550791339) (lf 8855247889082935050268) (lf 12550791339) (lf 12550791339)) (node (lf 1941725) (lf 801722103908155412) (lf 1941725) (lf 1941725)) (node (lf 16980517101) (lf 6789149491433807593480) (lf 16980517101) (lf 16980517101))) (node (node (lf 10537279629) (lf 3178869) (lf 10537279629) (lf 10537279629)) (node (lf 33538661834789) (lf 136352327729216) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003799) (lf 1004400584578973734) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461493) (lf 8560280119092047478796) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838921751) (lf 16912769148) (lf 5838921751) (lf 5838921751)) (node (lf 11511308765289750364184) (lf 9298140900131284402234) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16980353243) (lf 909828286174543928) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672121417788) (lf 801730897652367396) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269911) (lf 16643981336) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 1004411577682149384) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1098987168514957382) (lf 7449944167) (lf 7449944167)) (node (lf 3227913) (lf 7748515317645549535288) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3244363) (lf 13355786375) (lf 13355786375)) (node (lf 129753781928076) (lf 7896071240443822080028) (lf 129753781928076) (lf 129753781928076)) (node (lf 8781650092016033906830) (lf 1004413777510744084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 1098953083654209544) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 131956025983066) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839069209) (lf 1062972118746890278) (lf 5839069209) (lf 5839069209)) (node (lf 16577880279) (lf 8117333085738890510356) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946378259) (lf 1008926176385433690) (lf 1946378259) (lf 1946378259)) (node (lf 102816351084699) (lf 9298086864632337252424) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 111063492804668) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 1098968476816998436) (lf 974959) (lf 974959))) (node (node (lf 6509830169) (lf 1080963973643681816) (lf 6509830169) (lf 6509830169)) (node (lf 8486430125394151096454) (lf 1099000913752653832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 990907379560972370) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 1044943972181000252) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3195179) (lf 9003074072938827055186) (lf 155659)) (node (lf 1351717) (lf 1117005965339246616) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 891817738975625228) (lf 15638012101) (lf 15638012101)) (node (lf 7315742795) (lf 1062977062656868447) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 1974417) (lf 138550143057966) (lf 1974417) (lf 1974417)) (node (lf 133605361377491) (lf 860288694903832612) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986913395) (lf 6567707499954620760076) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013707411) (lf 136352529055768) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 8265042163909842763828) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003542139091) (lf 1098971775352168490) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812360888) (lf 882786895388966932) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537319477269) (lf 131951059927056) (lf 33537319477269) (lf 33537319477269)) (node (lf 11658900734477227950108) (lf 9298167939321234718810) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1990891) (lf 945863686705791044) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 8117450191423830261802) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409359877) (lf 3522871) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298439) (lf 113260167282716) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663173) (lf 1098983321835044876) (lf 1663173) (lf 1663173)) (node (lf 68727060930667) (lf 6567707497755597504520) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 15944059559947) (lf 3178861) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816619585683) (lf 136351656640566) (lf 102816619585683) (lf 102816619585683)) (node (lf 761925) (lf 990896932388569124) (lf 761925) (lf 761925)) (node (lf 2007157) (lf 1044912086343712780) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626117) (lf 13422362659) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 9150593966940080570422) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 1044940128856637490) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 8560199058696801173524) (lf 16846250171) (lf 16846250171))) (node (node (lf 990879889489084564) (lf 1008892084880637976) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806492703664705568800) (lf 860285394489851912) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6778560549) (lf 909835982755938374) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 9003001997752602951730) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 11074183301) (lf 11074183301)) (node (lf 15772115115) (lf 7600878299267658596380) (lf 15772115115) (lf 15772115115)) (node (lf 14832672909) (lf 81368088805396) (lf 14832672909) (lf 14832672909)) (node (lf 1941733) (lf 9002812823478508863496) (lf 1941733) (lf 1941733))) (node (node (lf 1155205) (lf 3424633) (lf 1155205) (lf 1155205)) (node (lf 64324987412517) (lf 123158724870216) (lf 64324987412517) (lf 64324987412517)) (node (lf 999917328870719638) (lf 882810541465698342) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1117027414004498612) (lf 6789140490831622602772) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14429642887) (lf 1116999922186387510) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184565) (lf 7896134310629814681664) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101304989) (lf 1004423675531460664) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719069) (lf 9002812838871671652388) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237135) (lf 837768490630152216) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768226848834) (lf 945860934235734024) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798631) (lf 1004418179181199434) (lf 7986798631) (lf 7986798631)) (node (lf 3244301) (lf 9002893914660080746552) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 7896107269240841109532) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1695889) (lf 990896931314827284) (lf 1695889) (lf 1695889)) (node (lf 1974385) (lf 8117450172732132589576) (lf 1974385) (lf 1974385))) (node (node (lf 1224996691971784712) (lf 10939924496) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 99517816152213) (lf 138554572243056) (lf 99517816152213) (lf 99517816152213)) (node (lf 794649) (lf 860285396771553322) (lf 794649) (lf 794649)) (node (lf 16577650871) (lf 6789203541226405904404) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959644179) (lf 1135030264486920288) (lf 3959644179) (lf 3959644179)) (node (lf 1126004372998078634) (lf 9298122893429356281928) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 843877) (lf 122609640030268) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 9002893903664964468772) (lf 2105583) (lf 2105583))) (node (node (lf 10805813393) (lf 1008908577555300376) (lf 10805813393) (lf 10805813393)) (node (lf 4899528773) (lf 860277698176778252) (lf 4899528773) (lf 4899528773)) (node (lf 13282196226605860044900) (lf 1044950569250971730) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 1044956066809086012) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 1204357) (lf 1204357)) (node (lf 10773348927598900822020) (lf 1117010363385823256) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1044945627757707400) (lf 909804096918732812) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7181262891) (lf 1099008064269221996) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885902347) (lf 3539297) (lf 2885902347) (lf 2885902347)) (node (lf 63225610018867) (lf 109963242962996) (lf 63225610018867) (lf 63225610018867)) (node (lf 1089990970752647314) (lf 122606552842276) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255332403) (lf 7453151215494289850380) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013756563) (lf 10469531676) (lf 12013756563) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 9298167918430513791028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003407855819) (lf 122607492366386) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410180968632) (lf 990873288056471572) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 51131384569877) (lf 8043618164838932889616) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 107764958093380) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 990899676537126980) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 9002839868166017318962) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 131951865233436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832722117) (lf 738671709124853780) (lf 14832722117) (lf 14832722117)) (node (lf 1639371844329750628) (lf 7305577260705321746440) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1206980094170578948) (lf 3342701) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8929043885775664726162) (lf 123157785346106) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 565269) (lf 1062954526426628132) (lf 565269) (lf 565269)) (node (lf 8389566517) (lf 7748515293456293724172) (lf 8389566517) (lf 8389566517))) (node (node (lf 98966046916740) (lf 14362632278) (lf 98966046916740) (lf 98966046916740)) (node (lf 35737953558553) (lf 7896071256936496496698) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389402717) (lf 1099000916571226162) (lf 8389402717) (lf 8389402717)) (node (lf 68727732019261) (lf 9002956945263654748180) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 778273) (lf 12214255640) (lf 778273) (lf 778273)) (node (lf 565315) (lf 1004403881100640264) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 990900776048754758) (lf 15638241445) (lf 15638241445)) (node (lf 3227907) (lf 891813885987225656) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 1941675) (lf 7379535384781250838556) (lf 1941675) (lf 1941675)) (node (lf 61028197556295) (lf 882810540257738772) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584210991) (lf 7453313342881852227592) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 3219847) (lf 3154255887) (lf 3154255887)) (node (lf 64325524332597) (lf 123159127523406) (lf 64325524332597) (lf 64325524332597)) (node (lf 794711) (lf 909832139229970470) (lf 794711) (lf 794711)) (node (lf 8121147447) (lf 9002749779680795328532) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910025) (lf 963880284506996808) (lf 1677910025) (lf 1677910025)) (node (lf 136351858475188) (lf 8265105220901695832128) (lf 136351858475188) (lf 136351858475188)) (node (lf 794719) (lf 1062972119954849848) (lf 794719) (lf 794719)) (node (lf 1153060609606975724) (lf 8707691955289546227748) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1826959) (lf 1008905279020367896) (lf 1826959) (lf 1826959)) (node (lf 98531217821735768159698950) (lf 1004423672310235144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 1044946177043005514) (lf 15638257863) (lf 15638257863)) (node (lf 3375377) (lf 9003002001051137835064) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271623) (lf 3178841) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745452175) (lf 7896134290838605381660) (lf 11745452175) (lf 11745452175)) (node (lf 1974473) (lf 1044916484390510612) (lf 1974473) (lf 1974473)) (node (lf 1657395039200723048) (lf 8560181037701221892104) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1187977) (lf 286744) (lf 1187977) (lf 1187977)) (node (lf 134702591025317) (lf 8264961099116549947444) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120967241) (lf 882798991828877354) (lf 8120967241) (lf 8120967241)) (node (lf 66528306077753) (lf 8560090972305744085012) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550643867) (lf 819734300642705424) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026805) (lf 9298276015816687157320) (lf 35738222026805) (lf 35738222026805)) (node (lf 942183) (lf 127556167467068) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 9003074047650059616292) (lf 2056431) (lf 2056431))) (node (node (lf 15100813457) (lf 963875879145439256) (lf 15100813457) (lf 15100813457)) (node (lf 4899528713) (lf 747674510333100044) (lf 4899528713) (lf 4899528713)) (node (lf 136904835915977) (lf 1098993770618060882) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178789) (lf 8560181070686570725444) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 1117015860944044056) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12175328513094792527882) (lf 990896930777956364) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726059) (lf 6789032397843495747592) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3260771) (lf 11476770955) (lf 11476770955)) (node (lf 92487031319406406334308386) (lf 131953475846196) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 958547) (lf 891817740586237988) (lf 958547) (lf 958547)) (node (lf 16443662547) (lf 7231862344203410636812) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 963877533110681628) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 7600923349557583544374) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 891817741525762098) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 7305793440084505690132) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280076) (lf 10469212184) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 860268901815189512) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 1044957722250641476) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 1062947375842558002) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 10994520702000933650442) (lf 6862999529118679597084) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15906463885) (lf 860280997248581652) (lf 15906463885) (lf 15906463885)) (node (lf 16980484331) (lf 6789140484234552836104) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537246859) (lf 3457393) (lf 10537246859) (lf 10537246859)) (node (lf 33538930286643) (lf 113262583201856) (lf 33538930286643) (lf 33538930286643)) (node (lf 7852498965) (lf 1098968476817285156) (lf 7852498965) (lf 7852498965)) (node (lf 139104664576181) (lf 9002893890470824935436) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3691192343) (lf 15033172035) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023605) (lf 7896134307331279798330) (lf 66524816023605) (lf 66524816023605)) (node (lf 12839492374438441861148) (lf 882806688410271800) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366077) (lf 9003056024455457079316) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319063) (lf 13825064984) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 882780300131205128) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1062958376529264710) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 1044936275599523896) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 4765048839) (lf 4765048839)) (node (lf 1351821) (lf 8264979100320919928860) (lf 1351821) (lf 1351821)) (node (lf 13893198023) (lf 891794096455729172) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 882780298319200264) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222795) (lf 3506557) (lf 11745222795) (lf 11745222795)) (node (lf 33538661720085) (lf 123159664394326) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510272585) (lf 990896932522786854) (lf 6510272585) (lf 6510272585)) (node (lf 16712130803) (lf 765693304540315668) (lf 16712130803) (lf 16712130803))) (node (node (lf 3825410069) (lf 1008919579315667022) (lf 3825410069) (lf 3825410069)) (node (lf 33539064487979) (lf 9150666030031676768320) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 107758515421244) (lf 1843423) (lf 1843423)) (node (lf 1153060609204256988) (lf 945846087204700196) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 4362346525) (lf 864791188308672536) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151111) (lf 1062924286098661384) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 1062972121162809418) (lf 16577781959) (lf 16577781959)) (node (lf 3227925) (lf 990899676335603772) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740205138888510980100) (lf 3359067) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452239) (lf 8265123215508996046876) (lf 16040452239) (lf 16040452239)) (node (lf 1974417) (lf 1062972117538930708) (lf 1974417) (lf 1974417)) (node (lf 1974511) (lf 9002956938666584981512) (lf 1974511) (lf 1974511))) (node (node (lf 3422724115) (lf 105564055535640) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296319140) (lf 7379535397975390371892) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12691900407449786056728) (lf 909832139498405930) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 136905775554793) (lf 7231952420594004721684) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550627467) (lf 85771570872336) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 8265123242996786741326) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 134148203995196) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 7748461264554416341030) (lf 2023647) (lf 2023647))) (node (node (lf 303139) (lf 1135012667535654936) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 860285394758287372) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063176) (lf 1044957723861254236) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309861) (lf 8707809066472044118084) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p28519 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c6104823087d30f041f444d58ac61352269c56309a513462b184d0864b0e84192432987420ca215dc20d05750ad610682b48573083415c4251841609421f5c3c107d50f9e1e083e687c70f041f143e587820f9224bc3c5092d13362b184cc899f158c267456d8abe15b2293c5610a4d148e2b085228a43158429045258ac2149288ac3c12229439e1e290e6a163170485850c5840e431282fc56320bd06d610681b4a0e30e84838463d841218f2098c04321de04c211ac5e3046920b6468882ca23b091c1b6511b82ee06aa88cc2310466004c2be821ea22f01940388416a22b01c42f183eaa227038406f8028a223127c25c84b51e41443e55e89bd066e2aa224ac3c5092944360ef8379221705ac0ce5109895a3ff2883c5b10c0944160f08897033a1fb642687ec8797011c1e5465d89ea13b426d8a128cb7197432d8598919f23444675103a20626ec19c89b6a2070d0c19d8aa6a203176430050ff80ca010c04150fd9e4e128480050fb9e764014255900c892b1aac24a4aaf955e271a05ec175017a06aa323c79f0c8e1d5a87cc5630dd60f6c26950f7990637e42558daa892b046c24a4371873e0dc287ac04500ca020a40bc83f102d2abe5638337155d43ce0888496a1e3010c09990ef803e020a876ccb3093632b2875c17f06e543a60328236a1cf15842b18490a1cb17842ee87888543081415050e3878a044424a50e18e4e0dc286fc611040642121dac7a3076943761e28494a1b7172c02e85f3010222ae45587c991161f2286cc2090bb208ca82ac6771033415440c47c181ae09ca2e7c5cf0d2a0c542bd82290f82228a1b9c39f06e5435e1cf872706e543560bb81b0a1a716842f946698cd219942cc50238406024c1224b09a046105a57cc4fd16d5277e27484e309ce2dca4ecc8a70f9927364ef89cd13b22bd41a18af893b30cdc19d8b08939b277c4ec89cd06722742868c04f0261433e3ba876b0e2943363c58744a1970e7c34e86a106e943261cf869d0d420dba863c2030136091242ac88b10a943162e18053043d1f8644587e0a1871a2433e8788a053161c2c487329023178c81448078ef61ddc3ba822d065a073c14047d9873a1eac0fc83b482cb1e8c3ad414383d61e5c2ab86570736035c1ae888d1122239446087ef1032238c3ec88bf218209cc07680ef0cea19dc11d85cd00b6024c01686110b3a091440a8811111623343dd889d100e00442bd822902861b6c0dd876902ca1c641b950c18cae0e6c06b8270a17f155c3cb8568a163081c17d90b0a17b080c349835f053e40e4120504d8b4a413285dd09f0f3a1e2285cc3c10aca158c1f550b78e061c2c3c450b58136090a410c8d5104142ce10382f52163013c10f4f6d9eda16b42d4900a9edb3db42d28f6ea15f046c24c431987320c6238bc71710a142b601983c8846b0824038827d046942ae18d9028a153158c816802902e60762853c8e51031066e2ab85690336429644790a391ba1f9a850c67720aa21ba84fc7230e42166284ec209046940a61049028a1370e741da50998b661c2430050978e4a152c3ad50958cae19da849c55703da424c2b4884911272254449509383da0eba848c561073e1cc43c441b58d56046c15b41b3836606f40da50858af6421431d42178b46085a847c5d100be0f5246bd01b00fe1f163fc871791ae1f12389c7170eda1c4a846c8b10ff5422e0c38130a1131cf431d50878af6421645788d51131420e0ff8037043142063078636a0ff07fc1708218a0fb184431b507b81ee020a83cc0f3010541de1e4863b20d7214c458c8cd11612036835880c8f7b21543de90758ffe406a839c04120c941c63778151065141be07b8086a0db1fdc80d486390c641ae46a884ea0d3007400a8086a0cf218c46a87f6842b00e410185af042941960798084a0c706a409950618d521cc415c505f8dde0544268413b90c623543e641358dfe1c143c4408d8276005c09a408b811a004c045463d8bb20c8403682368c7318f42b88638a0bb042c098505b8c1e18ea82ccf1d05ee3bf2810c5990cda1a743c4410b821a042c0ec475f8aca19ac233475d8eba1dac3af480b841a0bcc81047c18f82202a42fc88b10bd4106820880ca0af1da433b88e320ab239445d485991aa218a3d8c7b110b1414e0878136a0a3216446a88a4914f235440647b58f6a229a827c1110265413639f863a904b008c09947b98f72209242dc7b510b521d643388cd10e9412e1df83caa0931024301486b90d62052823c3bf081e0f2a822c63b2087218c820c8d5115d40fe3c58676900b235c402503d8d16180a81dc10f027121ae3de886a900723544015039904640de4668810a06b17342f95033822204e2818c891205f23043ec502d8296053c014502b829a0524014502980e208da1d6c395075927a6051827704a11b4e175810f056d1b3636985810d99277e4f4902906820cd44ef502993d22c9419989fc93d30cfc198833d13d1409e27784ed09ae285a812c49b095e3f1a811c3e908d20faa810c10f0d420ada80fc1bf038e06c280ec1c1039206c27eac4bb09463f5280dc1ff04293d167a2901b203a3d9c1608fa09e8b3d1416b82bf05a63d3a80ec2c505b63d1a80dd01b1e8b407416582e11e8940767ac82c71f2d406e7a88f95059e3f0a80cc0490271405e24e84af1e69) (ReplayFast.packedGroup 6 0x7cc2b651a783d6469a8f4c8010fe5479e8158029054e0ca257cc6550ce9284e45c87e893bf1b5c19d86fc89cb277c50f8a0309ca284a4efc9df15f22e228f0c4ed09d628128efd1e109f2477a8f2c6551139478e0a884d4a3c347845b684fb1401478627084e31409477e27b84df142d477608c811503b1476e20880470111476620a8606a3af14d421051d582ee0dca8e9c2bd238e3d1241ac365106a210a8dbd1b7079144d60f69134a33b1a843674609913a4672303c6070afa1822818d03101d9435e0bb90d6a3a3091c1b9519fa33e03b28e7c05b0451473609181db033945ce0f09172a397010c042482f81a243520a3c147105d47264618674a38f043c15951c582a2134a417c55b072e1b7414a8319863220bc3b451c3828e1b7455751c185720ca2890c0ef2242067283fc05b0b9a41fa8dfc7ed0e891f9e29d87e68a0f05b428351bd8f6a22628ddc0b50faa215a8dcc24500b61eec40a51b78be646d63da8850a3671cbc8d8c24f06e546261cf9188a35f422404151ad82f215140d851ab8b661b3a0cfc3ad033e46a63f58848a34f036407651a58cde0a428d1c04f043d45b60328028a1af091c86b417582d645b20b9c17302ea00a28b6c38122d9468634f90e2a33f40bc3f7519d917619d28cdc76d0eea1d6a8ccc63b116f1f5445b519781a219440d990d503621d6c3ae81750e4642c48cac25104cd464e393875aa3231e3c1bd9136a31f044409b518d8dce1e228c5c65908b546263958371230f1a943c451858cb209c28c1c5f323031ed43fc517f807202da8bec62704a145ee3978372a2f31c942a1875aa2ef1ebc3fb8218a2a30e1c8a851758efa0a028b9c53b0f1a15a28b8c6510e4e1e848b7c54d0eb545761c3915ca2db1c7c1b2516b8b7e412a8b4c78f22cf0eb43a388a31085459603d80eea17b07b485e50fd8f2e43f485f51639002215a8b0d02b0655457e06d845ca2bb077c29d90bc81871cc429340bb818602ec014515b81b211741fc8676a26f0eb489b80eca2b3195c89d88c50ce91fb63f688e0a2af067c89080eca2ab019484e51538bb242728a8c78f0759453e0bc8524a29b195422d514b8bc60fa28a4c16d0a6a1c7428451478b52451688f9143a11a18ea852c1e1214945060c187310a4944fe092819ca27b1df4269513b83be44e63cc83aca26f1f6c42451358f360eb2899c045043d44c6056841908a5429685f90a5033d42f63cd90bca25f22e433b48c590962312896c045212544ae2b491299126230a3eec7dd01dd449e07b808aa24b176487451238fba19da890d02f0fd1447638e8506a1fb1d1c451888ea1b742fc81880eea17b0eb442488930ad142d640b87f2a15b013c849c5b7043d4226030806303b141fe3dd87f0a0ef018c1924aaf8376227a3eec7dd118923a600e808291cf036407748399072225a472c11b0d560ae2471c013003e04e246ec7450b4a1d1a0a1c39f0285236e1db90768b9f08042e748d787f2436a0cdc1e10335235616590bc91a300c446b48cda22243f2464c5a5211123061ca9092917f0e7c88e47c187361f0244ad103155d222e1db90ac9107185c85a484d8b5a41fa10bc1ff042d0a76102829c842307fc10843af872a0eba138c39b04e109061018240848b080c12242438406090a211c3bb084515a62ab8568879f0ee41e743d587720f52114c2010451089e100822684e70e6c139441f8776107a18bc399062d09be1cd826e842707fc109423f840608fa10cc1ff04310a8e10282a2853f081414f43ab872a0eaa1e4c3b707910f461dc83d087a70ee41e943d787720f5a246c3bd091914262ac850888b7157422d47e3909a1f8a425c84d109520e64268838905f2134417481f909a207a3eec84d0fb906ee44a81ba8fd722543f54871912a21c241fc89511051f6e44a87da802320fc008483d907e20f2400c83f10011f5641f87d48f9720fc3e54829907e20a23ddc88b0f7521f6445887c8fa7222c3e948b9918222fa40dc8c1103520ae468882a9147237446d488191ba220241ac8dd10692276472889c8f7f23943df487f91ca21fa437c8e510dd20ce472883282e322e40b848a191722322443c8b9110d21ee45c887a907722e441d4831917220c2433c8cd10cd1f3e46687ce8feb23543fa47af91aa1eba3b4c8e90ed1227e4738768913b238c3b4457b913e15ea44dc89d0af5226644d857a8feb22642bd47f3914615ea3f8c8a10af506ee3f981ba8fdf1fc40dd47e38fea06ea3dfc7ef037505c63f1817080231efc00847bb8f7600423dbc7b700211ece3d980108f5f1ebc00847e783c2155c2b4888f11ba1f9c0b5819d11b61c7c3a2888d11ca20cc1688363872e0d8a1b2c39706c9142e2ac850a8a0f1564283445d8aba117220ec3bb083910861dd842088370eec20d5017896e405a1e5c3bf07950ed61ce83b4a1d3082487450e1873e4382879c3c521e542ae2f190aaa17f07ac85f50c78c2e431a857c6ab215d447e2d49082a0c30834830508f8772423a140c3a30501087e103821e88cf1594233451f8ac2147a216c3c308591b4e10686d2864f0e84193432b87420caa196c3a1065912461e2849086eb0e7c1ba436f873e0dba1b6c39f06d908de1048236846708241194239841208e24f4c20b13d10ace10682b2856f083415b4499878a1262249c3c50925)) (q (ReplayFast.packedGroup 6 0x46f42f94cdb8c221fd257acaf5011d335e1d0839d1129333e30b841e999b00c40178c3498bb303c62e81951b6933262d19183042d33162d682cf0431330e3e2901a990b167c37a88d692ef25dc19c897897eb16b47084ba987420e8c2f1807104712bd61d083a321b10d162d48219211a416a047c345199e023c66f9239190a2ea45fa803715ea1fdc3ff87fb10b21f4c4588443085e339466b85a9245e416c61dc09523ae02da57ad239190a2ea45fa8345199e2bd415e911f24412ea61a28445199d0d1604784af19bd023e2948345011e48e46428af5057a110422384490862333c6728bf519ae16bc01f922f223e02543fb87ff0ff621643e988b1084202dc31d816d03be0e1c8a891a903392e560b18080951302543ff8a3b8fa602da48ec06720dd171e2e583ce86c301248314345a48e48e4642803b15ea0af42e3836119be12f466783450ffe1f840958195088a2fd2450c09b0c2e10821b0d24715ea0af42e39239190a00ec1b087ff0fc204ac25b8ccf089e492a2e3d239190a00ec09284b3096e337c6678361089e1ffc5fa84370fa6335c1c8c095016d0d8691c8c8500762bd415e82190b5e16a4667844d19c90d1691c8c8515ea0af48fd430d8e120d62137c5bf08220f2a047cccd011e047c1cf81c303960e741868cc5068a2fd40d5819314aa0d7c6618257061a33141ce808f023e070c0e5834503560e7c5fa819314aa0d7c1b083a1149a0a6491c8c851752338c2d18af5057a00ec10c87fd10760e4448e83a314761fdc0ff8b9507263394917873b0fea171c2e4826e868b0c34662834506be22821a2d239011e2bd46428ba919c6168c15e803b04321ff441d839f073a0e2c09289ea861b490c66d830d0689228612a8cc2868b023c08f81c303960e745fa81ab032628aa186c08f0956129c667844f19bd023e57a8c3b061a0be4674923f05d633146669239190a2ea467185a3057a0e7c1d1839d068a084c91a8ab30ffe1ff41af87d31142330c35c861f04ba0e041288bf5011e00dc05b47698ffa228435c434587420e74922430d87420e74664910307460e7491d8a8915ea48641798cc519920af491c8c851752338c2d182130ffa20c41a2830d199a0d841af8cc315ea48e464282bd1752338c2d182130ff622c45ca839304ae339491786370ce61da290ccba919c633243b98781073a33a438786f7158d2ea690c8ba8835f06ac22781aea43348e49114ba9a472321457a82bd243200ec10c87ff0fc2491c25b8ccf09662ea466f812b089e492290fc69f0d912ea60ae84b7243e2ea2924cbf524924862925cbf52493064c666523f8d2648fc6625247820203fc66d9243198949163788358a4870e7c1d0924182361aac15d523f873e0e8434686910576046c66d521998764864662839f0742043c15d86ab19b62bd4179849f19d148be308922f1985483690680b4a433486c90c523d8006001412290390545486691c8c85175200c46668af5057a486412a8263198633941af85a904321fdc3fe88a71076431c1c68cd70e8610f466f521997522fd490c923b873e0e745595219a47232140188ccd06be330c5af80e72432095c6725219a472321457a82bd0b52447c91787ff0ff61f4c45880b9070218ea5afc3a3073a4862591cb5f06762c8a40fc8bb0ced1da632b826f84de207c3b4523599ca33343bd8773073a48d4674523984be48e461d8bf50386072c1308253199a06ac6618193247633346728af50ef60e7c3b9839d14aa0d7c66282f119d21d5c39f8a6aa477333457a877b073e1dcc514835f06f6331451c82f10ead48e657a877b073e1dcc17d82ef19d23314666826104a633943ab8cc3246f1cfc1af8abaa46b1d5c39f8ac8a4671a8415a4b0386f22c0a918c093016d48be1cf83a30c16183c12880a919ad48b639a86d0a4570d7c914c611204548363e787faa03306a480c4a3f948228fc1bd8a48a4170fe42e5805d07a948262df83caa40b0fc42e590d295f7175c1f44af58742483457a8cc5240a2a4257ad20b190a0e841ce9209241a33341d0839d15ea0e7c579877b0ee60d7c1bd837919862bec51e82572423154c3ad520ba41a0e7c1d09227198a48449058af304a633341af8cc2a42343146678ce92422130461d5227873e0e8415a82b30b02489600b821ea42333a41cf83a1073a471c0279211198a087c16285b71992483e9078352a44732142d785a9199e48862218ce4a43f333c90ec413243948361d0839d06a248328d2c0e723494836906839d242a332290ec5b50795486e1d1839d01ee48663458290a42f1a7c8795215936a0cdc54a521387420e741a8521199d20e841ce804f043e16dc671920f15420d4c37b8cc8a41f1dcc1d08781073a0d44387520985824822906d205198a483464282c7199948369028cc507420e749058ce9058a4822905d205198a0e841ce90b118760b0c904c3511991481e02285c1043d48161cf83a1056a0acc8e385810d42005c61d821f19d20b94642520387420e8c0328230a403195c33a51ffa3fe2c141bd8afea3ff0dfc1c28b32a26f07a489b51fd94862c441c08afea30f1aa48c347478e3e1d1a8fdc03b0421462e06d918a818f031c0f781b0a3f302043e28218a3ef060c3988522a3eb1e9c38851f38f4e47aa8f8c16b0e3e0d8a8f7c6510eb547b6376832ca3d7) (ReplayFast.packedGroup 6 0x273c1328c25240600b45ec4265811e480c4e780b904ca2e940168bee84cb02e44e78d030b860a64017802d17d242cc4e78c0304ca18b457a877b0ee61e048588757185e1c3c602873f0dee2bc214cc0b9139e340c2e183c704ca00ac0478b99006a2e7c922821f053242c45d782bd0c222f8c3498bb906be48f24e7c25f24a202e493584451931099605c808f04ca294c4e7920324d5294e05c8265011e2fbc01691d684cb023c901826514a6110c681cd03006600b46044d03977a00e45cc4a53985200b45ee4265888a023c9018a53006609945ee4a5384ca36824e7cc9908a232da14dcbfb19ca305212dcbbd00ba360a05cc0b904b63264221839f0746023c1d082330b0e08c400e82510172096c644805715ea32d45d48c9f1932480c5d283f9088a2fbc0499245191608141dc85c5196e1674308829b0cde11dc31b9119139d0a6e10283a3073a0a4493b84790f9a0a6c4e7425b84b6097c14cc39f0746023c1d082330b0e08c400e825119ea09841cf83a3011e0e841198587046200741288cf317f649146778205175233ec1dc8af51a0e17143bd87730386072c684859d088210bc681875b036233fc0cc87430c1e298452982992109096e04792031752345412d91f924ab2ef41fc8d82a3f3023c1f683a3074208cc2be82310026412a6ddd22b102a1f4c9184d158406023c1d183a1046617141188057248a2ea412d825f04c236ec33784771a2a273c1af8d791ac630142ce86110772024c31b9119853622ba68ac77b0ee6070c0e58d149b77023c922877b0ee6070c0e583a3073a0a440738479139e36ec68acd1917fe345469884410eb606c469581990e8629d26ddc2030746023c1d082330b8a08c402b8ba906be35e46b18c050b3a18441dc809324421f3414dc7af05361fd24e7c39f1569096e57a8d9b2232023c9228af51a5e09847068d77245620543e98441246206646fd40b995ea023c5d483c7240602e46dd8cb517b20fcc12d888b04a64914130825f109e341c6978e0d1aee3094453922a8173023c9018ba9073e0e841d1839d0b4249541e488570faa08c41198057003a15f42c385c504a247e412f92570cde0a4407380b924422e6493a83a304be0f2442b87d5073a19bc14880e72442300c04783a3074208cc2be90b3139e2fa42608c2e817316841e488570faa2fec5d68cf3017249d40c98cf1216630fa92bc08f07460e841188261073e08cc2c3801d04a2171402b85a11752480c92a83c910a622c492b8bad1a1233cc93a863919e21cfc4e78d0ca4af0e8c04783a1046617145d4920324aa16841e488510f6a17b43789257011e0e8c1d082330afa097c13092450792213c453927924fa49fc8598d111a7248ac6a9527f98f631449158c44a4fb2fa48598c02a4f3080c04783a3074208c402b92450792215c3ea83b724f203fc0088093180649ee1d0839d06b149e65ff8d15032648c28fcc39f0746023c1d082330b0e08c400e82510b8a16845d4920324aa0f2442887b510ae1f5464492770cde17b437891f8a4ef0e8c1ce829101ce03249108beea4eb21443da88570f960e841ce92590102434c1a18aa6a4e72bd40478ba907fe0fcc6dd5271807633345cf526f8d3e4372413c60f104d0d163a18344a4db0d7c67a526b807e00cc5d252698d3e1662933c58f04a149961cf83a124860aec3508df6a4c703fc0808c8b248632aa930c093012a33d46728d88a4bf217c3f8525d8c2e42d4863525ba206434a92cc03310ae21443e587b501020cec869480d901a0f2292bc3a1073a440a92ac3f107fe2f0a88cc25f1849209e337863684b749546cd85ab0b4e384470689cf104e096c68349cf84120e841d182f72231209e92a8d9b0b5638445d48dbb24062f641f980330ae6354441392351a5e273c6bb48279aa22f6415e82f105f634bc6bb8c7506be056c07f82a3104e1f246e25255a40608241cf81c303960e841d1859d0b42167c6d08da7177a08c4119911921624914132801d0b0e0bdc62b8d19181206ac1288d3d1aba056c0c98cf506be26924e7c2bf139d494e92985a30b423262929cd9b0b5e32d2928d203011d491e08487aea47f0e7c1d0810f0575206690088190f8148562dc87530d9147e61d0839d112a0d646474a91a42a2a426e2c05d010135c601d815b23f1273e1cf83a1073a0d7c57e8af3066e273a693c2bd246a349c64c8ce91a31349e15e92351a4e322c6b58c8f241e349c15e85b9247e1d4c2578cae9ad70afc6494d27857a491c69382c7058237142dc8d711ad548fe1d083a3247e1b42927c013249b007c09b4d6b893a1b4434f8d6a9ae31d4c2578d70a497480c5dc4dc5a41e3562693d235175234d46e28d271a5d49269018bae9a4f00fc80d85b90ff21ed490286f10d9e1b3434f87531a4e128c6955247857a48d435782cf05b63444907c3a1073a483a8d2c7ff0ff21f243da807f234a17c2922c39f07420e8c118801f057648fe2c48232a4772ea41d083a31a32347c6458231007e01945d79239a306406a91ac39f07420e8c15a82b30b12007c11c522f873e0e846d392331a3137161cf83a11a3e48cc6e251fb87e20ffc8fd5223813e0942910c093016948669018bbca3f7480c5e151d7a4062e928dec0f50521460e1fc87ff10aa222a674c2c71ab933961cf83a319c718a4054825099bf))) (q (q (ReplayFast.packedGroup 6 0x12ac6f64c5d870e2aca5d4cb5f18e9140e340860682b70a640ad80f517d1056e0478ba901ce294c01f924305b208643ff87c902b6140c25580f1179d140e921850297530a6492180f518322fa460184ad185e2bd61cf83a10d420bb415a4a538532294c62b415b80b6056c03e4a53a48612846c749cf8c2218ec1c090c68533490c1d0880b021e0a646048d8f0092369c25290631b29187e308863485330e844059243053230642548c2e89170e7c1d192228533490c1d0880b021e012414c8049095212ec8318de6853337dc25190631c0d05061cf83a1028200fc14c91c7057a085c3ff8855087f0fec1e44299828200fc921839f07420a646348be90952320435082bb056a005c00f82bd05da085c62587ff0ff221543da848b087e2e7a245c08f0b9a0e841ce83ff24b50a660a082990982122a2f7c0670109122e921848b0a0712ac60c448b807e023c10b9243073e0e8425592651bee005c00f86a1056a0bb46a4848b179e016c1ff8d7089171ffc42a843f87920fb483242998282490c1cf83a1057a0b9415a86a104b712ac6fb414185260e7c1d08141057a471c91782e518ad05069218d8f077a302404785cd04020e7c1d083a302820acc8e382b50046315c346858f0076094410b8cf50fee1fd430886171b4210fc6c441418282084a10ac39f0746187c9114141811e17343fc87b5181205042f7866f01ea02620a0c3a1073a05046d382ed220634f20a0d2431b1e1bdc69e82eb017312b462b409987460e74148408f811e02e414c85a314a600c42818215028248d415e82170ffe21544e7809918110506281814101720a642d1820f2476023a10ac50314a6050405c82990b46023c5d48af518ba339412d8d1f1a3233bc8c1821484b72bd462e843319ca140c05c8a53006201d414c85a303fe023c5d49243246a0af410b87f70ffe1ec442a89cf1b06096c92a92611b42363c67a83b90b960f543dd86110915317628180b914a600c40a082990b46023c6c48d2507fe222c91a8857057a200410b4af58a0602e4529803102820a642d1808f1752025457a8c5d1a3e48e468c4c5d8776140c05c8a53006201d414c85a303fe023c5d49243246a0af410b87f70ffe1ec442a89cf1b06096c92a8da11b1e172c1ea87af0c1e122e24587f495eb02541dd85030172294c018807502820a642d1820f03fe2bd40478ba9072618b469382170fee1ffc3fc87b10f9221543da89cf1a32360c5cb825b24aa490c2e583d507a637143d7807f0be217cc6c781450caa11640f181070f2206ec8e445038172294c01881410532168c2218445085e11042818d3117fe3494695860f012a406c3fb87ff0ff621643e988b11a29140e220842f088a110c05c8a5300620a640ff808f17520e7c1d083a3248648d415e82170fee1ffc42c87d30a0648fc15d80fb0046007c11c858704a236fc6cd83bb012a1eec05b805d18b9366e05c8443088a10bc220924314a600c414c808f246a0af410b87f710b20e7c1d085030576008c1d1801f0472161c1288dbf247e1ffc3e98cff1ba2366c63145038172294c0188299011e48d415e82170ff622c43fb885924861104217844508860e7c1d083a30b121a342c786a1047200741288dbf0a0636d467f8dd11bc2380630888c88a0737cc6ed8e011a12025430b85029b6b02e43fd88b10ffe1f4c3fb885914a600c414c85a303fe023c5d483bb0c1e0254210863b0fea02dc29a85cb1b6936fe6148c19182a307c5fd860f0136140e28184209b3706549184d0387fe0f22607c3f10791294e0478141249249140474451a11a18da0a0c141088a340c0a0845101720a642d1808f175210bc220901b14a61fdc3ff87fb181e36b46da88590fa630ee4588c3a9a2b108405b853520b5294e04792031a06114405c82990b46406c5298b990ff622c43ff87d30fee21640a08441085e114405c82990b462f4c5e48c3ba0b6183c61d4a538172114414c85a320361fe43da87ff0f921fdc3d885cb07f201745294d039a06114405c82990b46023c5d483a3073a36fc2e5920317ba0fe402e91a52035340e221814188a202e414c85a3011e2ea40a0807520361fdc3ff87f90f621f2442a87b5139e360c12d92550b96294e6e283d50a0b13a42f9414188a202e414c85a3011e340c22880b90532168c0478ba90ffe21545299219011d026614c808f1752360c2e58b97015a02e42d1839307f2017480d87f70ffe1ec442c87c907aa0f4c6e2807f03c6050406c844b086a11246d08d891b2a467c307850501321082681c219058e492a529d1fb079111460479203017200c401b803f177a11145cc4299811e480c57a829908a2112c706445195ea2f6414c845114a6366c4e78853116209941d1839d0c6e19bc8de4a53888a0a62228c0b9041e2bd492985a908a2383214ccaf5053238345298af50172083c221925294a72bd414c8e0d01722f64018901b15ea1ffc42a89cf0886366a4e7c0b90062294a14ccaf5184a02e45ec80310b52099414c8dd7012a273c3fb87ff0ff621643e988551162108405b863b0a6a37ec2208d9b14a749cc1e449cf817216a4018901a85332bd46128ce51a0e2bd405c8bd9006216a4132901b01261fdc3ff87fb114e1f4c4588243016a18dc31d86570f1641543e042658c22183c6838ce51bad02e657a808f0172) (ReplayFast.packedGroup 6 0x31b2841c74318a937fe2d190829be31a8408782f30571367e2d78a5c98f3480c6cf84411bfe31e4831849b1be148b6208904aa40731e4831849d1be1385602f85d107a531e670a9203097231e2911c7b72433219c20f52039c2a423424f8df0a173019c85c51fb8ac61594033840707c947e62c78498a3c715842b28629815218a421651d78d420ae28e4c7350aa946962b18561208946763bc87710eb5461606d9184a25344a42b4419b82da066a8c8c7990caa07a48b3d167075d460e3cb90bf225344a433b5167a25e211a03ec55f0aca020403e83ed01ce12128a5c49d211a307288cc0652207010c83d50e782221262868c4e9162942362b1856120a9419608790d0a0c71a7c87350558222124a822c3c5215d16f62de9132a0730b9410c4c13982644545fc503380ce0f922a8c7a10aa247aa6fbc73103060dca6f6c387070227aa6f3c78f0e3a459a6dfc0712295366e3d287149b2b46d42f8422780be089a6b5c2a3207248a2672c5d707cd3226392851e9903162411b4c6980ee02ca083c095016902461de810701221eba20fc095083d31762e583f900ba0f4a20fc60f083d305618d823697271c9c3ab4b478b9a473a593c5cb07f217ca58dc3ef07912bce37791e294bb00fc10c4a53812a183c822841e8e6f00dc0188e208aef09340bf836c868f042416382a3068e08622b9c5770ae6084c3fb88a710421cda2bbc29f247a1ee43fe82108aeb0bcc8ce400d97fe00341638c04801b30142d7803f04321ffc42a800d05f20f2427883fb15421c24612400d807e16bc10c87f7114e2084529829b10b2200c0478c030616003415085790aee1a3434c82291832002c52e400d811e003c0068109045230642ba869f14bb43cc280842094a70d7c8638c15095e127460f8c19132f1a7c39dc50d21e51cde14f829d0af2003c122434790421fda189d1510f7e21020cfc1df033d03160628d5d096e3142120c75302e316e436840c5818a302425b8be8818b0a640a080c502e2050468c82c7073e09545798cf4831f0c2c1a3417198ae00ec68c82c7172e0bf41318da10b5208643fb87ff0ffa1fec45388210fc222c44cb883b065e03fc047839306be18440c782a3053a0904122873b0e6e1a54189826d04d6025c44f8b1b0376076c0b8499784aa33d210ac15d0101063e07f808f07260d7c3088241048a0a8c1c6838f053a18d4136826b012e1a5434b8799031e0c4c55740c5842a294c01f85af057a08643fd88b10ffa20ec3fb8821114e200425b80c504aa30fa062c35f018a090411f85790a17003c15140c586be0edc1318c7b0c220314122800f053903160478225062a0c4c135826d06be2e4c10083930c2209143f980970d2e031431a838d071e1e640ef8aae818b0d7c593838b0f1e023c1128315062609ac136835f218e318c5c98201073e0e4c30887430e6e09143f98c6f113e025c34c883f037631a428581e90a1a29740628996964f0e7c1ce8c5c82e30d7c41d838b03ca1e3c1d78849108206ec44e8105012e1c740b84b2587fe17ca58dc2bd073e0e7462e812a842b0854529cc45097a1124695448b8c2218ea10ac2c714a612dc2d7803f187e08542458c7b0c1615fc2c782190ff622c4826863b245a3202529c2c7073e2bca469c84b11a50a6664c8299096e30d214cc14119322fbc14c8a5316352c765a38b490a5e298258dc049093a12bc6558caf022206a409c4af386be2a4a529cc8f096e30d417c8cbd009212a425d8cab195e04448314a51854620a43f949dd8f2a0eba14ccbef0532322c047830b065e0e7c1d08c9314a60bf412a8c8906be2c7452581a9195e098c3a18cb685330a64645808f06160cbc1cf83a1073a324c52982fd05fe27743618cab16362c942518379195e06a45284a53857e023c185839f07422bcc1af8255191127766498c8b073e0e8417e82ff0d862c6c672835f042a322214ccc8b1ad60a643788c8b011e0c2c197839f07420e7452989dd0686273458c8d95164e1acc65e8ce51956324c2518381195e06a45264d95996e322c39a8c9305fe0d7c6728c891956366c34c8109115e208415049dd8de2294c02482991916023c185832f1b2a32dc6728cab0d32042425182a1195e208c0d488b113ba324c525835f1912122c6dac57f0b1e1b22525c39f07420e7458c8b1d070e292a4eec39f07421cd46498d9b13ba32226cdc5a70916182c31d4ce5996e1dec3b981cb02221a7c24b8449195e14946728c890eb60e7c1d08c930e860d7c58e4a539916023c185832f073e0e8461a84ab098232ac65e869f19260bf457986cf06be15fc2458c888533322c14c8a531915365665e84a9097632ac65781a905fe40ca529c08f06160854644839f0742324c4eec35f13b90a6610a8c89011e0c2c1cf83a1073a0d0c58c835f1925096e0f491908283490c0a0825b193232ac14c8d95197a0bcc5294d958282490c12d8c99095232aa14cc39f0742471c15a86a10531360e20485fe853332f464c84c11869096e12d8ba924860a646b8c0b91b1d0a6626084a918d1096e6938ba90282490c14c825b1901349e1cf83a10d420bc415a4d1585d2489a5d4c39f07420bbc8e34a53895630d214cc293193248bc1788da68283490c14981410b5e16b46c7922f1b4e0bcc0adc4a118ad050652982990282056c5d48b5f2486)) (q (ReplayFast.packedGroup 6 0x2f1c88a8baa9867158c2b28d43222a332a609c5630aca304a616c5630aca40ca5fecbfd05820b4c68b4bfd9a760b1c68944e18abe158c27090d113ad138627084fb13a92fb607890fe8fe3001c5f687f1089631fa3f8c00717da30cc63c800717da1fc46c68cda8fe3294461c81ff188630b46418bfd18f248f42d183bb0fe221546338c5b1bcb00fc1e44c67800e11145f64c2d800e2fb463c8c2d1b1a37942df8c5a814315842b280a10859310e307861118ce478c6214de587da363462d8dcf809a412a616ca511872001c5f68c79185a336e2228c5a986710d46334c2d8b461ef601f87bd07912ff62b185610d221a4c636904518912946528844917f9066e003855f0ac615845b68a6f16d22dac3c9819a97fb29440038bed216230cc8468c1d088212a46064b1d8406167466d4a518ef21dc4130875b04c2001c528825f184630b43a18c0694a32944003804f0ef2157c0e281cd0ac2097c1298c2306e62ff40d88c07163a0d7c600810f05de0ae42c0821e94a3001c12f8bec83af042434c8a50800f001c21981d68f8f066405b41d7800e31e46f287c71b9e478c621859d086e316c01c8d8d03ae0f226e7cc791bca1f1c00391e3188631cc6e786110b3a00e46c6908311b51f1e45480070f8e10c46598dff085e32726ffd08d094632b23e3cde5000e10c43e34d0b86e637c20ebc611012600e40eb4ca9a36a434a3e3c42f23c61f1c654489b87f646da3e3c42f18f242343e3889b216236aa44dcc79085e42343e38dff0c2216741db80391a16226c3468e1b094637e270dc5c105f646743684dff98f217342e590b119d9226e01c83b70c22080c44d90850f9e14f49184d0b8406013c63c85610aca141470585c105f64674368868d0b1e226c21687cf0046342a3e3cdff09761f1a6ffc611040616746c992391b320ef439e8691210937d62e090b29bcb001c4548c7f197642346fa8de5086e381485884a51c35379663f8cbb1b4a42346fa90b10952386a6efc05b11a1373e2178c5a9b1b48ec1f88c609a17422c9184d018fa641d2454c0071152478c1078ce7815a099a654cd0519f2128c8468d00915310cc003434790420a7a0ebc55f0ac2339a03ec1dd2241001e03e88a924ae0d1c0eb8d0b000e02543078c790b3a377c39a863b116a21546548d8d1b9d377e03e88a924ae075c1a38c790b3a001c68580950c1e32a46c6855f0ac215540c380b70faa215c6e7c441087e3272654c55f0ac21ffc3fd87d31951363663c8347000e167480d4d33808643bc09b4d0ba11a373c24e84411b19340e1ff888a83af01f44549257068e423422081d72162340c6e784a91bc9340e03e88a924ae0d1c3078095211a11040eb800718f216742af856124aa339e42b88530faa32a645880b70c762f360c391c883af31e42ce8d8d2472364c1dd90b11b561a441298d6119f21cfc86f4007815a00ac01c802d006e001c6548d8d03ae2f32003c03700720d1c003800988823272003c60f0012001c63c859d211a110491c8d93216236ac34890850e7e35820ebc5c3077e081c84687830ef2075c3b8855f039a1dfc2b091fb2162087c17782530eae1ab4055862b0aaa1664096916d0bc90d1e6ef834719ce00e401b8da5218a32ea673cd0b17c2339c6ef8347012a0eec63c8d03109e215c3ea88011aae32ec0278d330272061c05b4d3381f6043c3d782051a65340e6858be11bbe0d1c63c8dff1a0632ea6ffc04f1bfd340e2d18d0320d937fe10f90c50b3649546d24d7b84a60dca681cce7012a0eec0ff85a30f5e03ec09b80511a063692685cd0b1bbd355e2d1901a9a17010c1a3924d22050d1e04a83bb211a37d463c82bd068e0bd41758cbb1a6607fc01b8dff02121fdc3d7805719ce440c5f04ce78ac6159402e805b1b8644546734347857a42346fa8c7903a61dfc6ab925b05f60bcc6bd8cbb065234cc0ff85a3006e37fc0848699068e1fdc3d7835f1042015c68582a1061648b4673525ba11a37d424f8e1aa4b30ffc92c5257888e01f2876c2e121d9495621f8c78a4a3321c88a8ca2a4971a841798240915301f463388a90882316c01c8c790b420fc41e4844718fe025442988b10abe158492581870aaa1cd482d524b98b600e463c85a107e249161e488570faa02da454c07d115201f46338c6118f202b42af81c5039a15842d0803924760f242238c7f248a1cd4924c1ab0aa9491642988b10b42416a91dc5630aca0fb41ff83e500ce2e8a454c44118b501f603e88a9247631ca91ec5630aca17342e58c3d222a318291dc4b1190522a603e88a9211a126c2588df8964b168459252398ac615942e685cb246b334c88a8d86a45b09d41184dc9a11a364a676c5630aca33b488a8dc8a1cf158c2b090e6a407043c15c50ed859e345a454c07d115130ee2e1922c9153382c846849f1bd51f1e2548dea8a0b158c2b285cd0b96122667091151b7101f6831920300fa12246f5849d1b31122624d9063095e364a03ed06318f216fc028904b07da110c208840308ee01f46e7849b1ba901f68318489093637d45e88db30b3a00b402e85cb0a0a217403e83d48a0b219c61d407d8f8e22a4282807c98771f3c61d4489812a0eec8318deb1c0a2f5c6dc859d0c1e01742e584c507aa217442d8867084237ac244889903fe080c87682531a09480e8318c730936) (ReplayFast.packedGroup 6 0xc9c0a6909c8fdb14f43f641d7840a075a1ecc3d9099949d6104820d064d49ce3bb876f0ead350e2e986008ccf199c6a15271809204ca932c4d1099a053c1f3525d878a0f04266525b841a0f143558598a4af40b426952558a8e149291cc4d32472133235acb770d6a2c423f6c7450fda06728a7c6b71541152e2a5914ea4a3008c00f80e4a49b05441964a47824a049c5235105a20a15a291ec1e703c6263291dd0b906b12cc61a18337166103760f780dca473052c24b52358f0a1e0c3be832d06ce0762916c3d90cd947ee2e883d6a3e3060c0bd8496a3c305441954085803e0212113c5d1044d220644088429a0300dc6809220a0cf419c21051c98076406a3f3c78d0fcd47160368236a36f239419651b5952e26f40918a2ca2db27142778ae8972345b451184ef172127f64fe84ef16b546b60c18374a33b01c484e432180da0c828b6c4f509da287242fc4ef23c11b5e36b813f155d2026404885f211d0c861908236a2b7043c15b49d9a44227649155151806645428acc40d00ce33928aac4150115454603f87178e2e222a467c17706e122f646788bca29707bc0d54d959b2a0f22150c0ff0541075e1de81d69137168444d51218776497246dc5a711b500360a0800ca207024c3e3443f807210fa58dc0391635206632b8818a1fb1e648ac47e786fe1f9a5c4c65d171133f60f58cfca1d300dc80d50e785f2484a86fc5a720b537962d78de49b870bd46e149558062355a39bc03f0e6d254e1c091f0841f083c938495183be4542491c1f32359220e10188829237047c5284919923624644a98379124524661bd83871231246e4a889550702246a681c5a11a0543460498611048531a61dd809518d21eba52ec5a114b942e637791c4a15f174c2ea8788a1171a8417686ce831f0b040c750838a7643f283cc2471bed41d60bc8522a0db01bc1f25039838e06fc0d650318bb60f9a5bac06b03b1281e5038b7509e62882503c4eb09de281a813c34b046537fe54e84eb152d370e85890b30b6e483a006c00d181136c68c382b881bb159406e81d8920f08241e085e3213d241648289070b3127466d88129024a27426d8c9a7024e29025c4d027143e409c26e8b889b1b195406c8849108e1f6c43888b922b603ba6a1c6630b3133f606b9031217d23063cd88c099db036432a845c83f307e43d5856c99c31a843644ca38f3a1c3264ec1f121352fe632a918297db0ce419b8a1e85431a4c15045ed85ca0b44646419b97da17b40cd85e717f2047c003844118452fe62f38c430fe12fb624d85ed20c6179c6518c1c8bdb11140cdc5e718861fc40038c9d2296179c62187f1211a027c64e8bf9079a066c5f684168337179c528809f07ea33b42f385a1007e0f2442887b50bda1bc43f884af19c2136c0d4819a99db127465645ed8b4214142f6866f0abe159407a848499c312742578dea993b310c04f85e7000e29443f88c0d193a42346c984c50b46027c1fa8bf9079a157c2b185e71b662f0420b803116d6337627784ed11ad1b2e35086ca99b71a846bd82b8975717045d54cd585be0b6469d4cd3909e0f225fcccdb19a633545fc8449095e338266dccd5088a2fe266ac5e71947001c621cc4318ff31fc25b84b91b55320600f8c8098ff12846219063096e364a621c4411885319e42f87fe9887310c83184b30972382a621c4b3094237aa619c7570aa9304e2218e0497570bdc10f44398ac61594928409f813e10e2454c5630aca48d221cc5e7000e304c3f885630aca42346338439222a22a46c384a3089236e2454c5e719b510e62f387f1211a319c0038c130872334c251844919c110e6227849b19c1027e04f8bab02ba157c2b1825d9386135c4e0409f88720974651809f1bfe304a12ec43919aa028607b90f4813f027c2f388a920c641d204fc09f0b1633b412e80a10873102c616425d8ac61584348869318ce42bc63f40a18872328c0ff8ced0b3e027c2c485870a0a179c619906d000e1fc460990e70142319c6d883bd0fea185c3078cfd04ba370a619c59f0fee363460ac03b207110e667685e70972294204fc5e72172337463f91a518ce027c6518a51188612b4676409f99ba31fc60a8c332172350c66e8c7f182a168c0ff91a518ce0ef485c85050bce027c67e90831b0e422c60984391b62185c83c87f121a233b434887f50fee084a868c7710efe16fc38a8574a117337463f91a518ce179c25088a8a107337463f91a5093a319a04fccdd18fe469463390b919aa019410485e720f2001c3f88c130086043c04f8029077e12746c3507999ba31fc8d290758942319a66ed0b919aa01940e9877f05263374194823699bb42e466a90e922aa363466e8ca31c3641b625c8cec9c370bdc9034cdd9b1a00ec16685a304d233546ff8c1304ea33f404982190fee229c41082430af233726ffccd51b67019402090789b1b33542f380070fe22fb46094c15a172305263fc5630aca31fa6a1c2d31ac9348e17b90c499bb0c2418d8d2301fe0a8260accd500ca305266dc007088a304a665c2f9198f06a404645058b9617346638ced20c61414633849d2471331e2e585cd0bce127c25c8cc718cd14162e585cd0bce418c63384a10936001c282844f1825331e84687f098ff348c88a8cc698cf158c2b28cdd222a36ca621c5c105e244ca5d5c5630aca)))) (q (q (q (ReplayFast.packedGroup 6 0x4d4e8468deaa6a3040407f93508d231a4c34893519a5a46946f5534f8b5e0ff43de51818b4625548c08b268a0f14cc283519f81ae467a9a6c6e309994d2e2eb83e282fb06040be53499ae6357c25e8c528c3b1ca430e8524a68f0d3464e442b8e521664215852491c31a7434f90749097060c3988370875b238442583aca37f0e1c29e91bf227d18761e185b90c3905f60be80288187060c06147298e521cb42cc534580a2412a9a1c80125514d0600c80250265209600a8824800715742ac8002a67f071c268461d8c3a166299ec85b0b8d414e01c932f10c60f22177c2ef20a5101e3d286e30e190226033840701114cee00f8132a673011c20385eea66f15642ab85490a9e2dc299aca530d6e447a999cc670b8d000e42e87b110ce213c20e800307914cbe2ae8559265d4cc62ae85590c1e106a2e3c55d0ab6171a997c09508394cb60888028a6571ec4905416f80ba0f4204bc8a7012e09140b787aea653154c97453278c1e108292cc02d00fd473e2e6805b109e496440191ce8c6b1cfc2d286348cb3036c32c4347861608442b987f70af20d1a991c3a10dca1e222fcc071264517d62fc85f50b314c964c0807b13694c8e2f183e6a29f1bac26946058b0e15fc30246b58d6a1acc8a746a38d4e1a8c3c444d58dce1e2435384d4a64312ec2608ed4a63f176411b469b8d3a1a6c3c4531d8b821b4298dc12d025e444a1d5d0a310860eaa36fc6e10dbe16628b7c64122dd4c663d4834f19394c5e2fe8d9aa62b041c09d841ea62317dc98853138e4a1c843ba8ca30d8248e41ed909ea62317ec84f530f881617ba986c4cb00de0fa2985c6e309a54c2602693078b6a412a981c5870b1e4c0a066c12f019a06ca982c57d0b02499491c9303892e007c1f3530187c64a5c97fc5df0f114bf62be821ea5cb47fc97245bb8b76412a97dc5c320954be62f58a9ea5ef08241405175a2ea0cb297ac57d20954bce23e8290a5e301ac1f252ef83d20eb2972cb4d06ee2cf294dc1e90f3236341d6518b8f224a6a32cc65923164b9413952ed8d3e1242940c58d25014bae32a8ccea5d319443ae51b782a242e482f919d236d4b9e2fc85f5213d46168c2918b25cb21c440e419b833631e2206c5d7081a180a964c37b14512cd65328b3507022d52534ca2b15920e045594839907229a2875cae515da14d451a4a338a7228ca21fc5a1087d2c6e2d38b1a849b093487552c583524b22949c62d252527ee3c889faa0cb0bbc832515f8cb2457a10bc031042d4aa62d490e8919f1cac467454b8e4a152a8f0c6ef23c146762f1919c98d300b463451978aa6465a584d2a9161140c623090308cf319e496252878ba616d43015111a50e417a336c5d30cd923364669111096e127479b43cb8b760f2a971c5dd0465285626b8a14a2571e5c8958674a5c3064c6dd52df957a2b4c1a189bc918b23141d752dd89ba2b7a96dc441082d4b069608ac4a5b3174c96bc5b70c054b562db8d42a56b176c230866c999f44e4462c8c52569026e04d8ccea5a71284259900c9e6b12e4258849f1e6928ce2958a32a5a31f1410852cf893a3dca7a1c05b00ba3d0a8b1cd9f22c63792959c30725660bfa966c5dd21394b2e2ee827d21394b26024904ea58f060c87052c58ba64b0e2d88602a5832ae41bc8a3694072dac26e8a02a2531e5c894500fa01e13dc27c89c6a01f270c27e8aea93c31b0c65143398672278273fc49d096a39fa7ffd00f2016127c7ff500f893a12d4807499b8d56266a95bc5a9043146663088093233202d2949c5a71ed92db650b8b6c94bf297c949529f8eee1dbc3ad4b1f86762c7a4fec9fd09ea4ada949d29f25254afe8ee8492a53717ac33b4b6da53613d426e8b6ca57b1df42ed9265252d2fb60f681e514052cbe5f68b2f068627925b9cf3509523c8a50fc85f16e6280c2788a1e875f1e641d752bb8b5e1ef295cc6c305fd4ade27689f8a56b1e6433a52b3821e04ca958c15d1df94abe361870ea55b1b0c38852ab918a44e2954c3c1077e105a52fd29f03ca077c4d7483990720dec1c38a5e90732d241bc8a8282eb45cc41c8174965f2fb459752998b721b2a916c5db24591e0e3c287830c46094494c80a303b108a602f8228a3df1ddc3b7855323dd44fe29e913ea51306fc2b64a6b86fa0dfc53549938ca2264a8fdc44903f13e5677e8f95059a3d428b7c64d0b31266e08d8496932b0a94944837093271ddc3b7916e92fb017c8fd497792fa25dc1a1833b132525f64cd897d066e2652661ccc301012dce27a8b72a54f0dfc52b52a5837e0caa951c37d166515de1528576a533029494c52a18b1a164c3364a6994d22ce41c08b5c96870de45a14317827e0c5a5acc37b14ad2cc635082b693f71e4c3ca8b5891a3017446849e793ce0ce44fd4b2396622c8a94fc1ed03c2079c4d3529da53a0fec2008e5ea53b3f841fe8e64a537280426d8a04942f13cc27884d9142d4a663118250a52f176c1f141f783ee15b294ac2c91f2d477e7e18efd05a23e52272d1df09c9495e92e925694c30ddc1c1838514c14a4e4fc81db14d14a4600e8250a51f169c8a8528d80d60f9a945c9af0252275a944c1c706512dce27784f316e54a1e0a8925b06594a160b681ba919f0ab446752838ba6180a940c02107cd49fe0879018a4fb16242c7866ca4f30cf455052778652) (ReplayFast.packedGroup 6 0x15a2616c6ef2499308e1ff8ca91a051436286899a9827058c6e24b9580b62e52059c0b3222930262db90b2977b22ac2f94b9788be17e2543c6a3092d2a162c485810bfd29563458606947f117c1f34a3b859e0b841728ef09447288c16682df1f41288e78e82c71df5116e06c81df072a15741d7919110924a1442388b9109221c43ed879903d22be432a80d90b3a116c076860f015e18ec821932692f714e4460484d8c76410486348358f464842409c57f0b1e1b423e3ca3f14c229ac52a47bd81a206c23ddc0950f8d1ce60cd869a8d2f158c8c64695a30e0aea13dc27b21391a465918a228c2b010c9964613838e0dc22b9c78f02da14d40cf43a986f244ec0b58834874f1c9c0b241f58f5207d484d43938afa162436843478f52327218ac7a9268d0c462a981b2853f1a4c1af829e861f0d34151c6e50e290a76287849084db161c2c782b924ed084e2d18212801b00345f7423f8416081c13342239336485c17f41918b4e16842d5901482b71b242c48600820b127425a8ec48207161c2bf860081e316342c286008173082c97b40b3a0be2042048d0b9233a4782007c6e5065100166ae8105057a040c64c808f073e0e8c0028cf519c6095c12a8d891b42302430785a9223e498401b91450ffe1cd439f87d31b4e2f5c05b8c57030e0e0417c82f314961a4469e4005873e0e84002835f1a3249046c7800f1b4e37c40ad400f800a0d7c68c83a1073e49046c784ad18ae043c4bd4005820a0e7c1d080051a3249046c7800f05d62bd405c400f87420e7c0028d192482363c1de81031932050401b9261020a0af40478201172e0e4c69e82110fee1ffc3fe88a70fa620ec11f824504da09ac30a800f04460c4418787bb012203ec15d86a11b4e02cc0c881bb113e0ea439c838c81670e3c059838b0e7207a4557400f873e0e845524005820a0af40818c99011e0a740028d3d0616084c2b88572800b0a74082810319320e8c1ce8005115e003c01b8031181203145de826301e20be46d082911b4e18443378634801f041415e810319320e841ce8219109a494c1868da6800b041415e81031932208400785710af2086400282a2853b041415e81031932023c3fb8821053a0c5469e429d86160d1c002829c862b1fdc18a800f9042229c08282bd0206408c12280c5001e0be43de82a2862b1fdc4108105057a023c2bc86130c2a184414f8315073a0e7c5598da1172e0e4c1d3868515710e9e3cc8608820b040c64c839f020a0e9c6ae82c715250e9e082810319321a54604803719d20e9a34ac25518450e9e082810319320e7c1d18d5d06be33d4671825704aa36246d08c090c1e16a488f9261228a1ffc1c08a3a820b0e7c1d08d19245e49048e38d708207304c68c8a85172e023c1cf839307420e745438d3d0616097c604826104a630b46ae8da119ea2c6415f922b074e0ea4136826b10261ee414e829f020a040c34b8695155d2a1e6098d191b86315c07f9213057a0bdc6d3869318263464130825304be30b46d08cf51ad63022542ca85150e345468c4a87873e0e8c6168a86950b023c1d083a31a7a304c68c830b150930b61298c23a4da3572609c39f074249046938ba91b1e02e605c8da697af00d40c980b688a316a422892a892f70e7c1d0924105660bcc6c7849f1b4d209e1cf83a105d60aca3dec6931b4d1a461858d18891307940f4897a882745bc3ab40b5816a32cc2448a510826366468584ab0d22382a3d9c20301261eba244c4891c0a02d41308cb28913122420980b519661ecc2db862d043e012c22944898826366405a8cb30f6644b45eb803326aa12242db83b723c610d42198d051846381410180930b4e222c42787af26a2468c63947b38826366405a8cb31a16382c17d906318e612ac6f54691a0c637aa209c0b51966014c2098c79081e4bea249c05325f5104e05a8cb300a6104c61d8bd68827111461180b51966179c528803526a2110c702859d0a0a10bc6ea860f012a0eec2b185610aca12242098db9013e100c10083e307ca1ecc0088589003e20143f98499168e1a446f583091c161a6469682f1056d104e2228c23016a32cc2f38a51006a110c70280b5196643142ce80b51966179c528815d190a235c70586fb05ee353a05ac4131b32111405a441388261ef45eb44138b5e00fc2098c7920361ffc42a83c907da0fc46168db8882702d42af856501e610549ab40b5a08e366405a842f1ba902d68238d99016a16a460940b59846124c5eb90471b3200dc80d87ff0ff61f4c4588c43012a157c2b28007082602d40738443090a209c70250479a16382c831849d1bd5342e26084a926a631ca249cc23006e07fc2b185610912342c70585ad208e37548f18d050126406c3fb842f1b320edc3d784a901f6124c6f551bba376222a823cd0b1c1616b461180950776122401b81ff0abe159480d87bd0fee1ffc6cc87af0fa64d4400380b501ce4d62685cd0b0913158c2b2805b00ba1222685cc230ef207348238dd523c6341404987bd1b32418c6f583bd26b64d440848d0b18e5411e61183bb012a1ef46cc935b26a2411a685cd0b1a594d6e01b81ff0abe15943dd87b70ffe1f3c4aa80b501ce31e49acc68b081e1212823c5bf184631cc0038051208d1ef62d793550f794d5e3458484a6ab0fb42b1856507fe0fcc63c934b1b71)) (q (ReplayFast.packedGroup 6 0xe6c1348597040e164c105892304ce24e4399862d0ab211ac95086090daa1e22012c025128623e427e8475126100961ba8927041a0094103801912cd021e043893d124a0a1405c4375a6320834103834f26820bf205cc4f7017219844928b2712520dec1bc894706ea245205cc0b909ee198627788fe8a971e5c32a9123234d13de141892481731e6c85e80b9015a0344480892512de44dc06c8934817313dc4a0892503da152c06980b90ca625b4667454b89ee2504492896f226a212443890bd0cc223c48a684190a6e14ac29c88f511e6152c4764661a26a211c45c884910e21f6c3cd81ed226e03bc01680ef124a25bc49a865519da2be433b859d19b913de492896f0412082c3308281039e24dc23b928112624c2c27b8942926f24dc26f84771261240629c88ec86eb0824105855323de0344762408788fa249423d8475010e0a0c477854f03e620bc4b7820d040e24c44a08935125623e4494929b06ea0cf41bd832f0686249c4a392b912850dd60f487991201021e4928283010d08fe2a681f8810f11d458587a7124a11ec23a8b0b0b0a163430180190042021c8258375088e112411f43758ada07041ba8b8f01721df4696835113c2246494e8930987707a41d74b8f841a082410581bf038245d2585c93111f213f44a14375841a082c0de81c116160dd2593c20d04160db41b781c916171ddc05c4973839e0a024b3c967026e36824b8c1e925d525be071866b017125b6316823e92d70344324823e92d33fc47b082cf1f351d66392875892cf165c2c286d092cb0834105917692c71b0c09b495f81a2099a4aec68b0c0124160c189048ccb1994140495b8eea1db4811837092af17342d185f2929b1df43b7870c92971b842f2492d80361cac39785f4924300cc46d491f896a127c7fe4911896212bc24d9000921f14cc29e8539171d24361c08b0a920b0834105873106e9240e3cc916687f3240c72f83f91fc1240e1f983f11cc924066c683ae91fb119c24248938f3a4aba38bc1bf21350c4e1ca816d0625191e372832a8b2b00cc38b45918e4e191a2c5c7750eb1160e8288b26878b0a9417e43c38702442a1e0c36d06de06f43b5909a81b703440d9401b81b6006c702890281b70f041e2801b099e06fc06d925d0eda15b444943bf8f4e15b2013c4a11ff9006e06d85950b0616442c588fd078624144b1801b23e6240200dc3c3123e16442c585830b2a241406d8027077e006c1e28133024a405c791890b89363c821e1c3c324c124261c38572920313d44b240db81b62404481c4ef2549240606d8e0511fb159c2ca85830b22162c930924c81b723f41e180db1c0a255a06dc90112ca036c490490189ea13c423a890091fb49844b188939c0a25b427a890a8f271e6433b43c388ea137493440db878249743be83c3078a133c0e78467038e1dd429388fd07321b54702922f24da4a143c9890308ee405406d896d12d225cc4b8894d0aae1c7444f88931875036e0ed83c10786119c1cc84fb0676259c4af896b12de15640b686550e3a1b5c44e80db108224b44a5490392b613ec4ae47939216243c48489032082244448087930e3a11dc61d890d23ca2232936c47524d948be2a68e05245e242c952c4ed121d4a16702928509f213f44b652859c0a242c27b890ea4db381493684f509e62572936ce05121e13c44804957a4da258c2ca85830b22162c48284f308ea255a936c5950b0616442c5924c9fdb3fb424e8fe49243153c490526989b22402930c4d709ba242a926c4ef1209253e25084b71fb924b64ee892c91fb0f041e28e0515e623f427a894ea45f381427a84ef0a9a25b2909c6e50e2148460ef816d033947a638e878f0e89091604a86170489478e0e68788a3470be409b518d8dca0c9a431c863083d45de0bb836ca2df0b4c6cf448d8ab6156424641ff83fe00dc04a9176960707fc2d4860f23d20862530cb0314c1451623a85548c270a9419383250eea184a6eac5a7111525862d7901a929b195c32a89611baa253238bc717010144ee3ba876b0e2144463ce92aca20b4a9484d42298ba208a2823c7750ead28ee06b81eb01d9288e51d8a22a08707ac89550418aba240a811c1bd2135405680a896d0f2e25c280ac7910f2625aa766c1f107693b1680e8280925b0a0c4964e0b869e1f62702c6e324b937ae7f58fef09463f826eac66b07820f0c07184668ebf038c3af4dc5854a003a6e1c34d0dca0e84194832703a6053496587889b731a9c2484b03870e1f1a530c7c714c22c0a6d3c725092d36866d082e1144536866d08ed705963b326d0c2c905c63d3a519ca3321d5274e3c48517150d14be29784fd09ee275a297cb0f09f6274a0f0c1e10a5e44123a3c37b0e8d366619e8333154d36561e083db24d2326230cc6190c361e221a0c3411529363e37791109b1316e46b8c69f0da135ae32786430b3135763ce8714823730b408d905e970f13bc5c34d4f8296326269ec69f092d34b63be876f0e29346635d86c10b310c3e3d4830e9a2b27fc1bf89ea9a17342c78784b51e39342e25b84b91fc92cee1c48b3a9a0b052c2684b938f462e4a67acf2709623c8a674c4b7096a3d02659c5c105f61b42654c0391135326637184d0990b338417e4c73807a0f2262bc5a10b9a3652285c35f0a16091204dc09b10d6220a61dc1e10a5e) (ReplayFast.packedGroup 6 0x78415e8b2705960b241638bfd18aa30746264bfd990633045fe891a98ab2fcc61ec70908712fce3de80b514a21fc40038cc717e52c9e59382d11b02418c2508d6e964f0a4c5934c078f7a110405a4bfd9ab630246604b2783c234ec62a895d1b86325c6048a5092bb0af44ae8c550f7a02d40038cc7180d25760f08d3b057a1c242d98931a35616244ae44398abe158c5c441e183c224c4858843905860afc62a4439857a078421c85b7043e005c4988779039a094c1b991d72162345c16a8c489263078415e843912620b7416b90ad18a924c60f08439057a42b464182d51b0110e60f08a5105ba0b5421c819b1b0110e60f08a5105aa0b746c081e114a20b0c16a82bd04420cbc68b877f03a60cac3bc81cd0d4235ec15a41e19e460cbc0f0811f19a907867cd819b065e1dfc0e984390656176493a85b306521a842cc8779039a078461c91b11be107862b18565065e1dfc0e984390656445419486a1057a0b4c7fe90630ee2158c0e2909b1aca35bc26289311582078451844399f36066c83185630aca2ff461e9115224a10e46368c61174613140b189c088733e6c0cd8bfd187a449419790630ac60b646568439164e13144e04c3d987a0b646434f9b865e3e6c66a4ffd8ee21dfc366893d0e293e6e197877f03a608841958bfd1e473c8c66082d7192d3c8e16d82d31b012ff6197880b17fa323415f8c969d8b445c11b4e059c0a00f40198ba29c0b316c0178bc099ab381466a8c4d05a63152702cc9118720b5464b4ded81ee45526e2c3331641370e8768d81058e34da6c6c3f707de2f026b5c5d90c053466604891a99fb47e42164ce78ac615949a54cdd87ea158c2b28d87080240cc5e045ed898a423a167c5610ac60b3c82285ed18d9333e4008d9e932b265453a4b6f89c613e45b74c1da16232425dbc01326752e3e2af856317121c245938c4d02c62e8a593c15d02be2eda3dec7790f7a1dc42948b270eb52dd68e78d0296b3001c60e4b278ca21ef63de855f0ac2243c593852b0a622a0a593c5610abe243c540853714fd2c2e3888b888f7b073429481c50f7917b66fc82e519590b3e2f68c8318720b3c62445ed8bda34dc1668cc0813f016c02e809e95bb153c8f9499596b2298a4adcded134a0dec4d347178692256c4ca83290ed61c5a474c01511d129ae02091ae94c31b1435e859892df25ac4b6c4ed09de271a4b5c9c312cf13d4575496589ea13bc5c04961821e0bcc09b45838b06482a493c9270296133a4a3c6e30e2100960b680249287405c791492981ae24a24a0c709235524f62d986d0926f2c3426b8b0e80df01bc5ba479b8bf617dc2cc41e18ac2157c56e8adf02da1e6c0f04931926224da49cc22121ca17640cd49378aa22b7a49acf6705a23d1a498c4ef138124ae34f91f121c124a60f590da924f133485c86e7056d0f4e92f83d2924b16342ec85d700e600a23eec1e300f61f748c5491f80a2463a404c809045124662ec82090b661c1409a869b0c4e166248ac2f1120b48948eb4215805e08522edc5db25fd006e00d8d189203006c6b546158036185230ec01b0c39104e00d84128857006c215472980361ca20bec01b02f905ce00d817291ff006c98848f980364c4a47ac01b25cd1b7e00d86de91e7006c98d48f1803645822fac01b0be9199e00d866691df006c8f34669803619a205dc01b0175196e00d865a91db006c85d48eb803642a2426c01b213d210e00d9020904f006c81547d7803640b2014c01b0051166600d85988f271adc29b87448e8f14ec8c147398dc6366a36bc1cb23c51b56258891e8ceb195c3c946618086468a304c3a514c1173e3d48dc28b2f023c39c429f85960a7a2c9c03f12c116161a58dc4853b1a9c14e44898e4a49520f6c1ed091115ce08788268a5b006c134808722250d961cc86d683b7076c89f43638406448211ec4b925a507f61bb8a6a8033006411e865103fa081c10591fb04cd0a3e3d09178847b15cc0fe41658e4a05920fec93d09de23e2012c535239900861b1823d06c900660108019010e0094495894712521614147852d0e3e250431690fd128e0064495847d127a07f40f69168804b0084043826900320a444b58019123224ac4a38929122a009423d853b127916164a3837b1251031e0bc8549018d07f60438269122a24f40fe81ef12d60a422b9c47b010e09a4979452d810e09a4103820b033f46f4133402592a2210c451878f02d6081c1058747004a067a010c021128d13de30b884c817311f423d829080430834105836d02ee006405c802086eb00e491840b992560e1c48a402180320834105836d02ee0dbc38c8905040e24ac49c891503be14d42b9802522d10066145828d003224f40438207041623bc4a0894703d6195c0108929017224540f881fd19fa009489541fd8a5214b449c81790f7902e638f820704160e0429d816b21064294012c62d19cd00864758087041a07f41059177028645cc48a4019928e008400c80b90106009205cc28d0b0a163423a8602804b0a344a0878b11de00943d5839d040e082c05c891506ea099c31680871282195c23a844308d619d4498893511860fe4438915e86eb0774043865701ae02b407687d710de11d4222846b126224d41fc845c817325043c5896512521c7c06880b8847b08f42e740b992ca021c4a086570abe))) (q (q (ReplayFast.packedGroup 6 0x288c49a8ed08e2f0a9438b495d8f4215342b649578cd2250629682809233117c88a48ed80da01a40e948ad8b3e40d2454c50109310b468f0849485430b441504843804604da3dec7bd10863cdc25d8f209087128c2528f268f7b2dcc79d4789814a074a3c3c1f1223501be3718714800f001c037477f800e46ba3bcc00714d51dc600389188bb7001c2ed4619800e1862351c00713a51a6e0038a868d2b001c34a4661800e4afa26ac00709a919760038db08acb001c3514563800e1a6a2b0c0072601157e00393228a0b001c85744e1800e430a262c007230d121e00391dc889f001c8c44439800e4222167c00721c9097600390b68483001c4764135800e04d20f0c0071085042e003810a83b3001c3c441d3800e07620e6c9f909ae27da0e2c25d09de4b720cdc6df0e21002600381a120b9001e0048ded12ba001c1e38b27093a31fc8318b58800f301c00340b5a23e00dc906409f8b1216043014007800e2c9a025c5d10fe9001e603804b0f7a02d40038c0d199631fc62d404b8abe158c5c4804b180e001c60687bd016a157c2b086c301a21552025cc0720c6364c00481e10ee2157c2b1877f0aca1384550871522b2361c26289d5162a13e420a8a50800f301c2af85631886316c0038b89180e418c6c98565001245646c384c51ac21dc40e2870921361de42b181cd009625044fb82f30d860dc450c837b13d9012e2af856309de2b7a004c04b090e00240f08c0722c62f02025c7870012027c01881e122c6301c9688b95182622a2004c04b0f7a02d40cd8bb1093a00220cdc04b013e0cbc330865c813f027c3de80b50482066c16781d28337280c5f3843900962e9c0f086f10e1231e40cd850512ae3324456803f1002113c5e04a03940612e45d14487980e121a501d08d093e2f42227c04b174e07843de80b5089e11345ce911f17c10b3e1e383ef059d090604f8a03048210e23f8c5810c0109065878b0d0096090466090630e120be465684a10fe1090658687710efe090417c8b8f0e1909063c387710efe2eec0ae8c7f081e09043864bbb8fe21c246414b0f8ee21dfc357870d081e2c3a5d8ccad211a30e2586cb0d0e122e3e2078b2798fe2c3c6d58c83093a42346fc4b0f98fe12d424f8dc918b52c363788787009607843b8877f18f21c342829063161632b42508bf2961700c46644a038f0e157c2b18a019406135c2778a0094a307842af8563161a138c58747878f7a02d41fb8441059d027e04f86610942352a330c7710abe158c3bf90631615027e04f8c4c8483078463c819b0482085a04fd08d1a96301c24e8d408097027c02587710abe158c3bf8b0a813f012c83186611a96027c17d8786813f027c63c894121622e3a330c7bd016a157c2b181c5039a15845c4866102c642c44a086c30aaa03440d5494183c2157c2b189d71237135c4ea4661a162418c5e884a11745027e2f3891b14a2027c3de80b520c619842208d928cc3179c2508a5083a711045e0409fa0c6074c2d085e7013d074e2508bd08097012c3de84470169012e4ae8d19128238140258a5118f21dc43bf81d30de21c3417b8bab002e19841298b27096e34746d28c0d25c233e2593c5051776308c6b046618ef2073466d41d383a6012c3bc81cd0efe198417b819b17560d5c110801719b60cb2330c95d038a3464330495d8f7a112405a49419a321de43b88d2304c21d5c12f81c50f7a02d42af81cd0ac249223e2d1010659012e12f804b05ee34643de80b50ef21dc42af81c5039a15840d58447186519860e681ab0f7a02d43bc87710abe1584619404b8b6e34643de80b50ef21dc42af81c5039a158410f8013002e012c130825303560dcc3308709186519863309153050e4402330c1c5039a06ac3de80b50ef21dc42af85611866074c3bf91d7065a0d4c14686010aeb162436744879b1a0b3e1f682cf18f2339c5e383fd1b0d0b3e1f683fb19b909063e2893883c3078459382bd0f7a02d4243824117fa250416782df0fe2001c330810f011a06a460042cf890e15d41678d6f094225724a0c575057a2ff45f982cf0cbb12846564241890e15d40f08b27057a1ef405a824117762e9c5d882df0d422e8c0879019173a2504003424197fa31e42438575164e0af43de80b50cba32345f986a1023e090404f859d197519765fe8c79080214142d1865d0be622b440089548cbb157c2b1865c813f31e4200809f0a0a157c2b187f1042a19745de4bfd890e30f40f044878f7a02d42438bfd093a11046d54bfd893e121a49cc03100b60202482c73f11b5121e2ba82cf195a37e41708d6e859f121c831908d059d15d65938575120a418c8d28d36920b2c9c15e89051a5224e48628d1c9273078468c8b2709563122482c779039a094c1b98575057a43140f08d1921ee0af42e089048aeb15842b181e11a3224e4822857492732c9c68b82e3189115d62ba82e3095a35ba2bac2bd03c234648628c5b095231b20f0c1e1057a15d46ad8d3b05c20b8c6488c4d215a29422bac1e1164e344c0e9877f0aea066c110832b101633540f08b271a261a8415e877f03a615d40cd822106560ad43bc81cd1af515d60f085610ac62c9c68990451a9615d43c3c4a1189915d62d981e1164e344c350820d057a1e1c3bc81d30ee207343bf880b1be20cac1b985750da224e4127801a964f) (ReplayFast.packedGroup 6 0x252e35e866917ce36cc3138275129629826d9cdb304cd405607b808b200311d40e24cdb8cd2336a7fec27d06592ad656a8abd06f62ad27eec385070629d25aecad5070e28b259ccb3906fe2d72588d1ff25ca2c426d9c0411b662502296c52d0cc93dbe5a18b348eff010c0d381a30efd270627a89c0935f29f426e89ae96870e1c5a14cdb99b609027a4cf4905c20b1c7d34f499ede0b2c7a44f699ed23dba75bc49f1d6d3da624f8f689b4312d424f8fdc926b368449a4fe79da212dc7ad470d8f021dcc3864d93857249f432e4c138226364a085c10b026d2bde3c087730e291ef660987bd097e2bda7e1c7a70f421b32151c7a70545136627984d913813ede1ad83510f4e1b943864fad9f5a270a4dbc9b7066226ea387c7810ee61c3a7d6c99f136a26e43f389c89f3713bc4e44cdb845a252a216c74b0e4a10b42294117822e044c66d82b49a972a8497c8a96958f08b448047a38f46352a312cc550da2188693e856286831884312433f867e0d041a1927886830d045634c238abe308a5b9c55f06a1135689e84d48c9b19345b94e7d807e39f27a6c7a70e193cde0e0846698870e846214f23854a4b1a790d23917113c16633908e986730cc5644e9586ce499c15d4e8b8dca23ba5c3c5870afe180a50acb87142a28725c3c4dd170d337601c8cdc9cfb00dc01d8e949c4705dc6b84e058e7e46626fcc7750ed61c3255fc77d0eee1ab433347f18b121fc2555c9bf15560cdc55f4da786f62ada68bc9b906f62722599c387166530765f991632642307476b492d8e0e345a47cc01721dd21ae441886b11411e4e17091628f1b1e9449643138f1a1e4a0efc1df06251cae3908da6885323fc47c42ad8e560ab20c0c18108510f2e20883ca9b9300642cc42cf84420b3a6e2c5e103b1370e2ad91c29b2b36549854db18f1e46fa6d5c033237507fe1dd81fe8627156418940978406025a377c6ef236d23be93a88ee9b4b41c4116925a99eb0b7c1708f0c856305ec1584c7f895e31fa5f9cbf319e9305660a8eff09423f1a63fc4b518fd305624e84b71e09303617082cb1e992cbe54e833d13850ca6194820906492bde2538c1520011aae35591f111c923c693a88f093cb0fdc7e2433b965e0cea4ebcc0d15ee275c19889e495ef0cdc19e8af68563006415883729b27045c0e942ad855a0dba5b7cb6f043d36365168ad5070e2af2534ca691b1930ce61989c894d329a41c383791575363651c92c91455361e155836c96772a74576838914692bf64d784e714f90ac612782b106e124364868afc83fb07f459d4d818fae13426bdc379167935c60528250982743ec60991090f7935be5218b05070e2c4234dc4870d3535963718d5c8d2f1a5c0ec4d618f3e1d6a6adc5632355352e39281d89a8304b409780289a774c0c93242cf811e0b3a69bd06d233a47b41f14b0387762c0a587c1cb161d05fe2c4817f0a2a00a40bd90289a53071c05588269a2f1c0468b4d1d86e605ec535836e9a3316e4364400d801a03120bfc18102fe1cca0a9c15303a5345e30c8a609a27270c5618337155933e629c85371471339e2b186c889ab13548a7859899bb00f47454b578dd62d5a66dc39f03a5335600c801b0ead2a062958a80999715f42c486c8999339cc74484a91cf9331e3d2870d0f021e9438684070eea1582660c5f907c641b48f64cbb985a17e485c433f936a26ec19f89c69363256c4d84cad80e605ca194c6e90651325e02885ba8c37186c3994a8793862a1c4e04c918dd20cb2264c4c903b13236397872b0f35321e282909899072adc38f8aec8b5716ac2d792931eed31fe5f98f3a98f31df43b7871098db175c8a74c618f0207442694c5b937a13bc5674c558dbe1c32626c7312359054e00e815287d3001c1f44c4991da08c2621c6e903b130f62c490dc9873111c0fc498392ea0cdc4c14c33866e2ac2611c2cf046d249e0da8926983b12f42608f74982b12f43de4c138f7a130487d4c0d960e37144fc4c078c361cac2cc46978d2e1bac2cc4b5787b617920e6c1cd09de13745ab433b96420cec5ad497983ce25e22c1c6f70b05300679e8f2507fe38ea5fec48721b92fce25b84b909664012376c5db07cd1ba637686e90b31189631281d897cf1c0438381d897c310041fa8e2282a7008c0a94bd1898a1b4a19dc33b13f1057e0b1815e977b39447da83f31f6d1be65de86fb0df23fd25e3cbc71fc20fd47ec4bc787de0fec7f34bc1800a2ee41ff8d7696e71b7c38743f987f22dcc7ec4bbd9f861bd47df4bbb973a1dd44494bb18e4e2e725d3c4bb1fe9057e0af8e3297474ac47284b9d8d862e563ce8756971f1dd43b5870e96e73f9c1ff8e6085cb3f0c1728efc85630ac42cc4b6f802e29aa5acc2dd1ecd08e6167823896a716fc6b8411d8392073c08e4b2ba3ae0ad40a48b148a5f14bc5504b23849e18aa4f3c11302a51a4659189e70d212c9e5a9833716552c56323832b0baa17fa587c77b0a4920ee2d68c148fa320ec3e84b0d8b5216b47a04a318c1e1142510c60f20cd286650c84e709be26bc510838713f128665188ac1070e28645b78b8a950f137c27189bc94d7131415b4a5185c20b1c7d64a238cfa4a0a216c6250859146e28d86d694071ca4292492d873e24b40ec40b5812a02d2214c4290a4127de0bf817b0051274e6fb899a926b)) (q (ReplayFast.packedGroup 6 0x2e406d8a191f3625ea6dcc44705221c1c0fb8c5a925b369c1a781730e12189400c841708f20a441d1892d07b640026d3c1731b4e19443664da782e60be42dc8651243e35ee2238026988700141fe83fb17b1198687d84d08a2314443304c0d85060d4248dc4ef1235069e2d890168347069c0d181d28f7b30b43de905e9087005442144c9a1e6143c2648a7e82e7111c0b9482787fa0fbc5e147d789e6256a055c0ab0fad1da62d68769043108d6408823518851aa635491d486d7074c1b58f888d4f209c19646798e4a36e20b9c2570cf207e46068fb70cf21a9c8f5876d23e607e413181f30362407c0d9801905d604bc0b98359065a08ac05c4c0d8b6207e485687a70ada07dc0e0829108ea288c30185d905012d361b7836d0ed606f42b64b49a1320a42580c941052129fe2b290e28d4f19e40fc86a69223066451c46d592221b52353c65104ae29fc48886a71b4d29fe36a8a7f0d4f1a9c53449579af62d323e2c6e90f8919e660689570cf2095c58087bd12212ce614082909603369c12b8651201a45dc5808537095e12c42778f911f4e0d7c4f84b0196022ce41c2837716914036130808d126a29227cdc6a706da071c64c4957981a255c17584af17e5255e32882570cf230344ab91771b4e403429b8f9aa1cb0fb4301500d895e12c47c88fa706be2ada4abcda719f2255a6d3c4af09623f9234bc76d0d2d2c1e82f8b8896032c045834c0d8ca2095c36a86a714fe19e460684ef1a2d303632882570daa1a9c53f8679162f2bb46d38ac295070884408808f09a61db426a46a79bee266c35346d58daa401424e900c94ff3fc425a8fde949329fc29c85370ca2292253fca450a7a194458b46a786de0db435391f092d305e42904957907237dc8754531950614c453f48fd886623f2472c019055a0db4334904085570ab415589568cf3439433c46978eea1df434b47bd91ca266a33cc6430c9e0a0c1d983b104ae0984131896f069a40cc00c8c55073a1ef449a8969011a24440d88179203e4074330869b261648b433c48e59bee23924b4cc0d12d11ef64e987bd011a43548e350fd8736467a7bac0f7052118967ba84750c493dd6877806292970d3c4a54c0d981a3dd41638faea1f71dd43be87810d2d045e08b82b6a1ef10cc876462584c218944a590ef8516022a312c2611296189420590b9069a2e22312c625224d43b684c88110ebd1896130894b0c4a43961a7896e93a7274c920462586ae0a0c1d9839d082a0064328864f08d2190c31245db8bb61662694cd290c6d0afe15f82d3191542365498a2506f22a52548c7290a4d0b7629e8a34858b2a4416e82c51de12a4678e82c31f41113e2278a9121191e260518788a11b113c84650c3821e1972857c6a1231941ae8358e2907f63882835c3fd08023aea777cc8f058e344272dcac3070a2bb24c3c36921851e363d280190f1a19724c1c983130d35be5dc8be30e7e2f7266dccdb1add34a683583c89a0b073c69442ef809e0bba566c2cb05c63bba4f1c33113c50936126836f05560dcc01481c7039201ca543c2872339285e15d92411a0913665438a170f4a1a2c38a86e31a5a433c2af828d1fce120426c910e950f285c3458e5b0f4a1c543718a8709022b3426e89bc950f1e9434587150dc611dc2734a178d162a1c24090af09020a34143889525be024450b50afa15e396e72d8fcb0802394a72dc3fb07fa396a68bcd171375436e8c689b6a04715942484a91849e16620baca9d154628940ba8a9293cb408c4f28e5293ff2bf453949b7936e2a424d8cfb525763d424adc95b136227fc1bc89f0830b007c0c24ad18b7e373a4b8c989157a2b2c4b88ad0a187189c39950bba16e42be85789bca16f13cc27889c6a15f13d4569506d8bf241b2856c4750c0d39a62008e68a153082c82e8a6120410cd619a8a9687d3175c1f450a588f2181a84fc5050b3141b68f083e320da177c19550998cd6038c140508da2f61662543c477143d139e5008a8709f2139c56f4185803a061447650898dd20c9a841c033007a38c2833c5b30c01418e3cd905d8c46189c09a42d185a24902828d0b9205941060e48280a06b103c5c34d9989e6270a4dbcd99136d40ce54e84ef136909b68a9801f04d940b640891c52615408638286ff20412aa65548a96a057417c40884cd099e17848e2502387fa0fbc72a50218482158c49e501989f22b0a80bc5d70c05405662d84f31fbb13ac4e14aa9937a0ccc55449379fba24da7f3c6e303890b961728f509fbb13ac54e4f8998260ae26d9c2b7036a353a031c0f700c52a060c98db2921f243c29b8a8096032c041bd8b1699b73f745a6838914c5018e4a58253008a43d4041806300c23e241ac835b05d245d466d4f8992960114041806121ea094c70d8ded129a0a0466d4db3806a36ea4a5c94b01ee0e8c66dc08b08ee0a424a5c94b01ee022c20583592172278623a8b88929703dc6f6808b07da104480a86e3081642e4266835109a6071c0df801911d2495c021804108ee11d4148826913c20af447c832f19b61b1435e82ed129606ac91c88bf04ae10cc280897b1fce458c7c4886b1fb525ee41c84ef1362256c4bd89fe99b703dc0458477052237b46fc91d124820c124a1c6e519b5242e3618df91739009e80b80270966242a013d017004e250a63fcc7f17e5) (ReplayFast.packedGroup 6 0x135426680ab02961a8a03dc07b13210c8e1f78e7684670c8c1194105820a307475f4ce18d0a02ca50cd19d143108e60ec8323047133567f784011cc5261e262898703b132b63f891aa990b16a48a192a898ab1c9c3d08756983b041475b4a6388f2124a2a1c5431ed1165e1fe83fb1c890de61bc8a630706165a609c49f1cd91d4e1858aa48b1b1d4c2c64c0d87ca0f8c00992fc980f0f941f1801325e90c0e24a830296f739ec2548e788b5716ac7b64b6f8b7e4d124e0c01913812d5e1ae8df0966f11043ae45758afa15d2293c73123ee10c42934b2783222c9c80485a5200d2c9e2ce859f2015298e9518a628a33390c2008f6a823336fc1409099252d029e08c80a70a3233f2563c6fb11ad29ae2d1859f0b3a3dda4bcc25d0c0d02960e98c13014907b60f68978933307b453581e313312a6e29a853b15c904c63bf81309527424418f884a94d707b44bc89f894c3078c87e4927a172249a4bcc1eb12f129465288a6a8bb718642ed49f59536135c54e4339867227d2524c5570ab615745bd42dd99f20b7457649ef81564c2a4b2c6bd0f3523be37d889a846b1db411a422f845e23ba462d01f09a11eb619389cc8e0f396c54e46e9968a13744f7415384664b8c8148dc4814709446b880a302a519264e68d3883c30784276c64909c50aa6642830683c32594154840f055200642d8864303c217dc530826105fe496c22386d48553110c1544417946a13bc4cf42a98c861924328869d0552105c3ec896e882f11d414883a30b72338431680190f5a339c13e866b211213b2154c6430d3a16e400c86df082e0aa43d48714882f1e9c38a42a984ae09840f0869d0c92190c00c8a610522105c17e82a905fa274c6bd4417803216e435e866905e61ba420b8b570389105e87f8811082d1ba6116918c8d3b1c4c4b242a98c9e190c37482a9158d07864b2869d05060e7432786430c92194400c87a90dbe0784388469d8d3a259208ec281023a250234ec47504ae098432886490c86193c3838263088e0a441d181710d3a1a848648a93026a09f48c689b7118a06cc0fe8f9514923ef2462c17105221a741d1813504fa194c00c808d203e36540b886a1231a26dc31688c49527095c383865102e21a841c98d890c92190c3278263088e0a446968a930886009a549c08d203e4074194828108863b12383c7130c920a44130826304ae0fb4223870705a6103c60e4707888e31e4046901d05021c4c04685f70032103c204843320a21c1c36a4a6795262a8c1bd8a948ea3299c1be8b368c9b256c277883883c318642dc839308d20782320c0512565163632087510c9905fe2c6817e86870d0c5934009839600225acd1d305a523ce00c88f2857f0afc77740a5814a3a525a6c34b1d150f6e37583da8f471e9c0374763873a1e8a010c76300412cae3508b2a967b07748ab43d387720f4a599d22716dd05fe2c3817e801306f40044b1f8732370a30ec5b90c39104e00c8412961307946d84a439b4a4782487c79d19a914c6487853089db2254276496588ea25ba276cb91148619544b28a0f09da2832383c7070b02438a4b9c0d124e11ba615486e9065619a44b9434386862c7a055c1c7039e02aa582cafd0332065c7484aff888e06ca57ecefd1f7a065475446a9821e1aa2571cfd51f9d1aa68ad86a9056529fe06780548eb3134c24c4543896a4b3a172c7a10a861d620d8d01d203e32b40d842d385ca0b4c53f8b591da129fe16b82d51dad0b961728cf51eb20b8c7674a6f8eda43ea4ffc40908cd271e12392029383301c1b942d385b20b4c16d8f1c9353388471284a91c550b1616291de89b7136c57184dd138d136e26d89c087b70f6c26644e3888602ca26fc4df13fe29bc27189a88c4b20443af86248e0f41540bc8706810b005c0424a75995e065461a4a57802e0aea462ca15118a0732528c39f056505f60be8a9094872e4446289fc830b061484e4a19985a34da086c10d0365280e1b490c293e329447a582cb1ee52656646837092f7004c84948c583da2312479c8f30dad255e32a899c925b005410f490d9b423fb2264c5650991227e0f9854f105d1f5e3d38c54826f06c486a8d70821b04dc08681b08f8f125453f830486f32bfc582837914851dbe1bb8a288e0f438c82a8589140512ee25e84bb20b11b5e0e481c103550dae18e831f06d61b5c0e94661a3fa19849538a748cc30e241be8b3c8c4326544ab8b3306ba0e044ca46099a2a0ddc1c289f083fb18843e3860903f9137e57e84f909be26b2312d19d04624b8c03484668c43182448687c68b9f195c44f459786ee295a2c5c28b06b508d63b785e483ef1db42c54173837e1982059c1730b72095c6d387d7016619446c48171088e10cc35083930e021c1c0fb82350ada07e405c81bf038630347fe8562846b204c38387090032121411a909905220e742b192b5269a071211ac6a10d3a088411a85970ebe4b8c2e7829083ef07dc237926509cd02ce3eb81731b4e1c0438387090b72189432883931b1205c440984690d42188420b80b3125a0d42310c39d05061882496cd8f065a053458447d782e6369c384862504ae18b417682f90d860d3c1a5892d12f60a14223843301b643b42428b4d14321f5c94e4a1994d225c24bdc92d1b4e0d3c0b986c305f20bb4384862504ae0cbc6dc929d088e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c47088d770ef218d4706461f873e0e841ce870f16b20bfc53386488be329ac04785cd0ff61fe445887b50be20ffc5ee8bad1ade187a6a1ce110e7e3832364cd4321ce03243644d43a1ce032404782210f0a07541ce824b088a1362474c5af07fa377a3bcc2651c191b26878862981ee18a4858808b03c2099c0d481a503421de43b980990ada1e046f68d9b12dd18a612a825704de1b2407b8ded0116102c80f846908a611d431488e920ea133c8678b8891d34684985896e8d931b2407b80990efd1b26858847f011623a43bf83a30f020e7c0f0879504ce09442bf858f262e1b22691d0c51a460ba40044d358a9206ca24ac927092934ce0bb86a906d932a6345905d21521184262c2790cd9045e2628116858f0b1c8b14c238c22421c83e4c0f824a049c5124a519ee2128476a476d8b6e35aa121c00b00ae090c134909c84671dd43b682cf04650c7e3b6831f14a12f363d4834d2425242e361812f177523fe47f890a96731c8c8ca4af1a19e34b461140b7a23e1ffc3e987f710b200dc30780950842451c05b850117991a5e34b84cc900b16242c3895d0ada150439945938bb2427400985b72126409c880421389b2181a004c0831e9e00243ff885504263e9c6f2859307fa393a2c9c0090ffe21540418f4f04263e9c6f28ded07f63ec2109c213088a3a9a109c2131f66020c7a785a900121fec45887f710b210bc2208fab1f5e025482d8a890a6a4c9a109c4430426112c75342139f4e095c7c280090ffe3e840418f4f007e1f4c88184471f5d00260048fb101063d3c1098ea725523ecc01b859304223e9c2078c971269084e0418f4f088a164c7d3400981063d3c2d18d350b2625541098d5721d247247d38e4f057a00ac7538efb0822002483745bd80ba0fcc92c459b80ca41ca21cc1e12585020e041825f1d4d0fae1e483358f9e214a041c08307d6393c8968fb1008a43148998fa70b3600e421c906f066a019c4288c0f1f5110e604190c51f4e00e41f58e4f0b7a3ecc899859b1f420fb469983c8866b1ed44028083218a3e9c8968fb1008a10e47cb906f00ca019c7bd8fa907e208a419a920492f703ec09c43eb84a60faa206c97b22a50fae7c2802d1f4209847d983eb1f4e169c3e788531a060f247d885b70d1610321f5d0c5010710e47cb82611f660fac0418fa71f42103c2208fb10e263ebc3ae86fb0e862bc21f5cd4301070fac7d4825f1d4e020c727802d04c23ecc2d383f31116214c59c8fa090c716dc80b43eb8106393c21c8f9707d63dec4318ca91f622dd46a1c4931f4d32a610e88631233175c81e48638106393c21c8f9707d63dec20184091f4e2dd47d843eb8106393c12f8ea704c23ecc21c80711022178c83883eb08aa36fc1f6891908063eac7d388631ba910361f683f30c06175c7d4408381ee020c7d8825f1d4e10e47cb90f501163dec2e684111f4e1bec654408384be3a9c1308fb31f42020c2db840d1f5248747d385a700722c6c699c85316731f3c6a140838d1610e4146847f0e26011421c8f97010643d483b88948873098421c8e4f167234cc86283fd1f4d34ce59c8d5d1f6634cc6048fb10b3a10e472780331116214c12f8fa104a63a9c3e78f849a6734cc7d04d5da18a3e9a699c25f1df63ecc75381931a663e9c2d388230126350e1298f849a67431459cc2f516723e9c2208efb09663eba5cec3ed09252ce617a8b9c88733ecc21c8fa7167203dc6998b9c96732ce47d94b9d896e3bea59cc2f51df610e425b8fa691c70fb489344399bda3ec42ce8fa1218a0bd412f82531df63a9c7c28035032622dc3a184411f5d018689380f703c100264718061002600240d284388f9f024c81b87cf116248a405b838109152b365668e8707f639d2566c3fd080240224f1c9e307120e1c54a49e3944a0e1451548ed91da4c7a492c03d00723a6a3cac651025a15442a9919b1aba25ba2f4cacd252a3c3205ec84301790c4667184528497095459c41ef8eda411a096c0d1025904be00c89e2825b04b42d99328825b1a2c12591d90d162e7432881ef0132099c12583110bd23b34148827704924ca46a18601020600646568c87025e04b480f89248bd31a2c04c8795265107be5ce865104ce1a2c125810303de0a142a98136849719443ce8311173a099c2f4824b03de0a148cb45e99d9a0a0c98c870910862e545c9872304a1092e3458b9d01321e7484b82670622363c00c829121ae092c13a82790dbe09042c485f721e64ca436187091656321c4ea85e8973b2e741884d958e9e1d2c36185050c012e7685893289603094c58048ff803223fc5ce4d8f8b6a034420793450621321e3a7874b0ac6427a3caccad05f206cc3a7874b190d1bf63ca86fc9af7016c3514d718b6a35aa69bc46b0c5106c600c81b0951300dc54490e89a2b110c3ae48b7a46222dc24545f58bea37e267ed0dd0da90dae84c8484822f0dac08b4cf581ee01142f74ce78a1e1a6a66ec47f0115330e2048ce4983b49d419386a10b31278e47f8b9493ab436c19f48c79d7e1cfc7564823807249123dcce7d19b919d695586748c67278c4ea45e9a04a3f2424e8fd28af7169441187b9104222c42bd88c70c6617a435c46058c0a11dc0814a3f8bae102451f46878d0e19ec26445458a8a47aa351c03119850c8e1ee84d282970ff419140ab94de) (ReplayFast.packedGroup 6 0x20c13082e905ee0bd410386df0e161354053825d077a16643cd85d9038e081c26a807302ff11f427340738392071c039820709aa06f42cc851112ba15b410d817e8a2307240e38073037a072c5fe8207090a29ac218851d0eba1ccc10d89f6877b072c2b288cc814f072c0e481bd0b6e081c3bb85d325b2166423486ad014e1444229408380c60a2c045841101050e3e0cb81931d910e2e25c84b31fe10d8e25b80048107098403f82e905ee0bd412f82531a1612e425b80831f223afc540900a853f0114121c06720f5022623b8cdc80ff0984044834f00c60d2c1de807f05ee0bd419a82e9057a3be478d8f3d1c761a4c2cf8243053e097c1298e991dd600b41af838b06c63ce421b8f30853f172c2e68f2b10223b6a121c2f705ea01fc121408984be0bd4044807f04c238ec74c802d1e360ba477c82f7066a0af414f82531dd60d7c1c584411e710e2e3a0819922061f441c7429f80fe098417a8e9904a60bd41308089077a01fc6008f251c7600b417b83351e7a167c1748ef91e360af41c58309053e334a1c5c3350b3e3c9401683c906b23c6c77c8eeb06be213c45390c71e62215c41e83a5071606642188f38853f208414f82531dd5022613082530b260bd403f82f7066a0ba477c8693077a3cf42cf8eeb008a022479585cb1e360d7c1b1842f1e61164e03f82f705ea0984121450b88f207821dec26100fe0bdc17a8243092601fc17a82f7081e090e6748f2480ff0bdc17a8335096a012e025842f05ea012c17b843117e5012e17a824300960bdc19a82e9057a094c25a8ef300fe3b82121c25f05ee0bd419a804b0e7e169415e83bd048601fc285860f04a638b4746802d0c7622d43e987bb08823b9a285c2bd05ee0bd419a804b077a01fc1298ee484870bdc17a8335077a1a4c102805304be012c2d282e9057a022490e825304863a5c7978ee51e52184491583b90b9642d2121c693040a1cfc2d283bb0c1e01fc84282430b963b8a1dec04b05ea0ba412f8e8f05ee0cd439f862d088206cc3ae89111de901fe39f85a50c22122c45788a7104201fa121cef71e5e3ba4119c35f09ed01fe349850a8097097c17a804b05ee342a025c04b0822124a025c2f51d260bdc19a82e91de21a4c10285a504a63b7c308884d1e1e012c07388c90c22229c868826900fe3c643e18ed90b9a1fd41dd842f1e2501fe207868b140a2952025c2f5109a3c3c74982531dbe024c3088e33005a0bdc19a82e91de21a4c10285a500fe3c6453388a721a209a41198ed900963c44202849280970ee40254233914e170c17a8c5105d23bc410385d90c7a090c1de8593233a08cc8a98f150d1219f4270801f0aca1ca43ac4a678c22232645788c914cd01fe5ce802d0d2608142d2807f1db21f0c3e692208f87229c8688269233a3c441dc85cb163901fe308802d00b6173403f87c30fea0ee449984031e21299e2208f16909b0bd417b83c71a15063623f89c481fb166442686190eb5016604985a7076e18440c68189005a236c586888b1b561e2c42780e9114e434432b8677118606ec07e80590f6528866a7905f056d26662b98bd0877b0ef453346eb8b522882262c62309890c7e2d3908084f71df418f406980d209ea191c6eb06451ee61e387b882f705ec6c341ed9332159c0f6424d803209325bbc5b3204109b613690d892870e844a14b2b8b662caa155c20d05552a0e1048a82961b169c694444f8032113a582c39f1a3910b63a4842c89ab318426a49958032265257ec54d25d12b2683690b88faf32640a786e3269a4994661930507261f5a551c7910f162dda4f1c9e315922a8c1c18a38957f2c1457e8eab03263c1a2efc4d1099e177c1f34a05869e0a421e5ca05083d0cd619a8ed707963c9c55f8ded269e38f255fcf3f07963c9c1fd8335161a3b5a492c0e710290cd61e58f27066a38f41fe8abf1e82169c1298eed04be3a6c4928f1c990b2c7404b871b155d2c361e592bb1e4d2b8e42c85550a024c9a40ac3ff0b4236921e5c3cb081e363c2178f3308823cec2218f41088a3a6c5868a20879736841e5842f1e650f2e40a8e3d066a3b5c1e58f4125521fdc42c8f3f0b462b8a510c095255228843078a890a6a3212502c86d1002355a40ac81508863d0240acf3f088a3a6c40a8f0d1a463cb438984010df6058c2018a049a47167401688d78df6058c46b4815805a0cbc6ae8ed7218a094c69190591dda48ac40a87d3085e3ccc22087bb1e7535762ce89550fee21646ae4da5a2a2002c6d54da1888a3a6a6c7c4931dad1a8e020930e89d3017401886a3203646043fb84e926550cd66f68f3f04c23d042ce825304be3c747768e9b066a36846c78925924a0faa19ac25f1d36094c7768f1d1bda3cfc1308f410b3a10442058f271e5a249419a8b1a9b43011483780671e5a37b479f83f11b1f124c7934d7ba68621b2592c44918fd1fe60188d570ff21ed42d185cd07fe2c9427a8d7a9abb10bc7998ae38c1e02545448c850842110429a8f3a957f110c2238c7e823336fc84c92f1023129ae55f846694cf081492346c98d922b8c7eb46c98d923f4c2548fc88d933f542528fc68c930ff42d385948c6b440408190888c3f466c94f82408be303d404c868b0cde1b243bd8773073a02b412f826304aa1d5c222800502820a6430f920f057a367c3fd88b100c6)) (q (ReplayFast.packedGroup 6 0x94c0c7839d0452018c1cf818f07422d640c88265196a38446bb873f228d06461d0839f16b2063c38780ad0ee61dec3ab8191060e0bdc5508d390dee35f20c8c00500720e8c1cf8ce3011e17341d08b590086064417a8c931afa359c3588b0285ef0e7c0e181cb073a06ac18381fc83230e841cf8b59031e1c3c00283a319c606441ce82f50e7e32f46ac8de1139a2a240c392b285eb00141d1839f19c600e417a916311b6183c65242f5800a0fb41f8839f074603dc837906900ce094464f860b228d08a67068cb71c2e35e41fd879282b302b40c780050322099c0ac822905421c3c66b8d5285430e740314229808a08a468382651c2235dc82688af0982229c63a922b175234ba114c03907460e740ea8cf31a1a1cfc07b82910cde18e445a885507920fb41f885ef19f5075607b8611011e173401c83b704020e7c1d083a3073a0a44337863718462c34457868d07da0fc445380850bde0a820acc0ad04ce001401c818f03221dcc3bd875702b208a40ea8bad1ade184462188da83ab00e41cf839d007a341c7088d770e7e22dc0c38a68807b00e404782210f0a07541ce803d0cde1442114c1910ee61dec3ab839f073a38345ee8d791a120ffc0498a69030e208a0acc191011e039c11482f51c1a056470b42f5807220546838e111c0a35da150c2bb1ac648ac68f422980722eb45ee8d6f0b4e46620c7c18f05ea0014114825304c200e404782210f0a07543b983a10f020e74345921b0a22039c15087111a4e11e496b85d7104e443c69c8d5319e2276468842a18f0a07540478221073a1a2c8528510831f0bdc0c782f5191e00140e88781061a0a8404c8ba50696102424184d303890d2e1d0839d07fa443a186c47f09b217f404542f7831e0bd466b8c8e85eb0a74002818f07420e741ac8709096a32f214ec3a1073a0bd2114c18f053a0e841ce8299180a05045ff822905eb00d41a8422984a62fec1af808f073e0e843a98c02831f0e841ce82f7061a0bdc2d982f5000a023c90d8bb909b22ed48b787f70ffa200c418818f25760fb454285ff0bae2f0c114830b175e490c91f8bcf09562e7a0c7c0050de24aec047839f06c613cc5cf818f1be22eba17bc2f5000a486c25a8be285eb4d3c00242e983ba41f4868922906ea122c29e878b0786284c84a42a187460e747ba429d815a17c412f80c484b300d486242159d021004808420594de3602041c05b040a1bd40414205880208520acc05b08021bd492c8083915622b203fc5b7123101ee0ac8155155d01ce24087f0806b01fc25c808304c201fc17482f705ea00d403983bd1fca3afc0c9836b0a522fca039c44905ee00d417a8c7e806b098417b803500fe11042599012806b01fc17b803500e6097c220838e80e7097c17b803500fe3ac40ca84411fe100d603f82f7006a11041c5403584be01cc03f8035005e0ba417b800908823b246dd834a80e712cc03f403585ee00d41f680730106098403f8e671d1201ec73a844109663a0a03dce870b3a31cc42b87d5097a3a0c22484311c560a7473d809522fd00f61ff8c56806b01cc041826100fe0ba417b8493164e01ec1de80350b1e00f412c81931fbe3e647f18fe51fc210c410280ff0d263f6c1dd80950c1e41fc7c082a110da1fcc20f85cb08aa12ea150c0ff040a20a400882a100ba0c244088fd884b3124c03d83bd04c20bdc0398b2705d214747ef90051f4a400c75c873f086a3fe411982591f1d147603f8493077a098417b8073164e0ba415e844908623afc75e8ebb1d4a3ad446382050d260eec307857b05420c2484285cd0b963a8428e8eb2807b39bc72f84490326388201ac035005e00f42248e6e8b1f0bdc174807f04c2020c249807b077a12e41b5451d8c4a17e225dc5f91fb10dae0048fe5200a402c73a8449005e0dac75f43bd896e01fa14ec1931d863b2c7158d03109e214c45388b1139e094c7514197815e01dc008407b84c20bdc249808300fe0ba40cb807b097a0a7425f80091fca3afc805836b9b76094c7c8407b832e098417b85290eba01cc2498b27010601fc17482bd086a0ef41b5800901fe12f48058e751ff61d0c01784bb025603d403d8ad48977098417b900b0e861f7c458905a877b0bdc17a832f0779065e17b849300fe0bd41978197077b0dac25d8fe486d712fc03f434b84a63e4a039c68b00e50a7601a803c80e701cc2eb85b7209102ae59a8a7b06f62962039c25f00e6029e2078492807b00bc01e8e2080e71a2c039825304360ef438580a70b6e081c23c8b8725b2139c63080aa80e70ef41a5834f014e01cc17b82f501322814129836b0bee1474476827d205a07ec12e80db053a233228ec3bd014e0d3c129821b03da179c17b82f5040e0cbc28e865318fe10c44f781cd1206285228ec3bd140a029c1a7825306d617dc174821b01321c2c38185b705ea081c12e8b01023a1ca4011925720450dae3b6836a8a230a441298280877b16dc96a8103014e081c1de839d04360ecc12980ab17110ef62db910102060ba410383591922052430385b722024b5423c821b1601029e856807305d211d4053825306d9029e3b692d90b6e180c23e870b013228144bc82530502070440240738d16072c0e481c7037a0bdc17a80a70e0601cc269858f17fa2332053c1c70b6e180430390f913c101ce0e581c70b6e) (ReplayFast.packedGroup 6 0x18471989550ffe21542218d031e1d02666f684431e1e098476885af04c61ee474986830b6238cc80d87ff0f9202642ec8d6b0872102407385bd1e2102667878e331db20ff476885af078e38cc02d85950132058c77e40998d0602ca047c49305f902161cd85ce80c74b0c23c8438809b43141334047881e4a1a015c1f106a100364cf8129136900160c780050ee61e0438a8085143e0e8c1ce80b8800b001412c8085000a003457a802b191648240028047088632da023c04717de00140428b6f174a333461a9263031e32d42df808f04021dec0e5859d088210bc8258ca50a4a005c1dd80950c1e34f483f86991955011e002808515a100ae015800d15ea00140428b6f0b7e063c1cf83a32412373c5ec820f173e2ebc5cc85a3059a08643ff87d3008e2eb467180c4808f00140428b6f173e024c5eb8bb88057003457a8005088200142df80851b9e00ac4aa87ff0fa600c45b7804717d231bc0a08c630f763142023c0050b7e02146e7802b12aa1ffc3e985a300620e7c1d180471a562ffc0ca9231151233bc6718d24808f0014023842f000a16fc0428dcf183e412c00b877b0396149469e84a71831011e07f82cd0b46001404285bf2096005c047805b0ef6072c0ff81411ba2149469e84a71b9500ae018808f000a02145b7818f04020e7c1d18c751a5e309416680ff04221fdc3ff87e10fa605646fd8195246204ac6348d0719c6375a006c00d008e018c0158e17009a30bc04c80050dd611047034099800a10bc6f04063808e070c006818f00c60a845ec8031005638343bc901b03861fec458818f000a18ec39e84411bf5018e1ce8063008e0034002839f0746013404c8b9903222e7c41d87ff0ff61f4c4588101006e001412b8bad089a48c40ca8bd2832300dc2b98baf198a1fec4588085000a0e7c1d185bb020311045ee8bd30dd638045e48ce317590266023808f0b9a063c1d0839d0e1a100437a8b0b057a0d52026c4450009011e65e818f196a167c04785cd001a0014100802b196e0564657873d085e32941dd860f094a32ac9218c8b0d264212015c0850b760012006c099032200340c88099000a0144023804d005604020e1c18f0b462fd2080c005011e08043428c2917ba31ec70b805b10761fdc2178ddb077602543d780ff020234c49218df283230264316866f000a014402680150ef60e7c3b981cb074611ec220842f0eaa14940c881c30c16183c308825119fd070e2288c1f185e12fc5f44191800a01340e18051039606b45f78a750a6232ba04cc19108fa02620c8c18f010a1c3450f418f831e2d7c04281d10f0211f426884e6831f05645af847f000a16d4042904b085e005c587809f092d05662208004828310bc00241338776025491140b586860ce450740858f02001420181d109a60e8c1ce81c509061204148403d8b5e00e480d87ff0ff622c43e987f7114e34041748374801b1a1465b4005801a00f40c78005010a33841318257191e35446788d39180600fc6ab87f7114e02d49218d490946111c6a640b59a220d7c12284331a890216197818f15ee335a01ec261001b063c00283b7011e08040a08085001a35dc7068bd90b4e00cc02d803d04be094c6938c251a0e34bc0498dbb0f9e061c0c987b718ea03ec02782fb027100f6002934f196900360428141000a0e7c1d1839d007a0034056826719c6056426c813303220a446f880e7102a2e945dc8bc9057e02d20acc0050282021401e815924f506462d080c507fe340c95d8857192630d465287d5012a2f5a062cba517722e7c0628bc882b30014935808f0b9a1bc444d403d9a4e0a74129825f02b2094c0c88bb5124a00f20c8c08f16ea2eb45dc8191175d04ce0478bdd16ea354a042c141031e001404290b11a4e386c099419186be0642099c25304be04cc6838c251aee383463a8d2f00724b82099c1c30396097c0d5804504a616840ac80390266075c0ea8d7883af0e7c1ce81d7188a34c40c988b70e6a29a20ebc35f0322354c9708c4a8323023c1cf83a10ea50566047839f074230145ff8bfb18060c2c1af8aa48267023c1d08cf319de30fc678830b0326289a042c39d00c600140c7814124a600341d1839f015a099c6718085026632d46bb8dd7018a31d2099c0050282003401c808f0b9a0fec47792bb191d03160c98a88810b00e4047839d00c602146a980c51c1902161ce80630072023c0428d771a7203162e688ee810b0e74031839f1be2023c15f8085018a099465a8dd71aa2451c544830b0e6a061c1c08a4a810b010c6458d2522c602d454483ed01ce061c0428132818b023c2e68039076e08040628ca5012a183c1fd83c911b6208c427838110b21fd40eb93270d1a32ac28090f2818b010c16383ed07e2031405a8a8901ce061c5db91ca818b24746d6400d801a17c40624141831e00140478159028208a414c80c5007e0642114c7730ef61d5c1cf825f04a630145ff8c29185e48dc5fd41918be230146128bff185230bc13382e10b9a1a4c11d8b03053505660c78005073e0e8c0ac8ce304a606441148e0d196e385c5ee8d7907fe1e4a114c005007208a417a82f717824aea17bc08f05c238443fc8be285eb00146cf91630ff62f0445882f51bae0ffc5e442f5811e437c6a187f91add08a665a8ca5192632f45d283ff0c1e24120c8c00502b2))) (q (q (ReplayFast.packedGroup 6 0xf2c6f14363808230c46bf85590aae1d0c0cc853f268622221a9c5cb0aba156c02f901b18ce0f5a020c041088a36a2020c041063310d46f14041808203cc2ae85590ab6183c20d886510b2216c4278de507da4c3c8398dc700ae01941eb85d119d50a5e14b871b063107de2c686c303ee224a1a1ce53257638fa073c0e70d9906ae12a8e230355052e1a183fb02950d0e1a183f707ea39c21a1ce691fed0d0637092c281cf32b43cf80e684731a2c3848606800b0d0c002847504721c2423d86068473001423a8341047215343d0856d08f606fc6b58b148473154411f854d06860014222847516de45c423d82392466124c4db8abf06a508e6361860682e7005459c4005800a11d42494005888a08e4328854d0f421d6c391828f13260d0c35f917106820064133847508d6412c00a8017167234f413a8005180e05cc2b64353944a28a451583771f2908e61a982390ca215343d0919b0e2908e61a1917106a611d41a0904b002e475c00a80130926373c35d86510032153411f87a10e0215b4235842f037a06fc2448d3d1932301c1a88943065a2ce4966823886ab294424d84b31da50d4e1a183410f42264c1a5c22f0d9d00168cd85e5000908f611e8f3506690d0e2a68d148683192c2a685bf0eb903f694d8a98800b001407e4339800a32a2085c00502150c76002861e86370014673430d800a321a185c0051b290c16002869685ef001457842f5800a1a1a08bc005022d08e6002823885d700144c34131800a04c2174c0050bb5054e0028152814700140514185800a0612170c0050f8d0b3e00284c8834700140d142cd800a2dda165c0051f110b26002877e858f00141f442bf800a364a150c00506810a76002869a853700143764299800a2f9a13dc0051891001e002800684d700143b84265800a186212ec0050d290916002865c848300142b2422f800a158a114c0050ac1089e002850484230014243420f800a0972105c005048104d6002813483b300140ec41d3800a074a0ffc4250ebd075e00281a11a82069400341d5800a082c83141d185261abc08f80b28397001493e856483870054216419186fa01820c7c0050f1209420acc1e322c90506021903a8257178411740dd85920b2c19a40a5800a04ac0c7810f05d609ec0ac84c50e16050405281bd037e0ec414880dd01190296002812b031e043c175827b02b21314311870b02824ad4232892703220294175924f13cd063e002870b05d609748618727031d064618e831b246a1e0a0c7c00505d6043c13d899921862a4c4c3412b800a0bac087827b031e04ac18e81910282070c3f8810324060da41b381d903a6119433641c3800a19f450184e083230bac2c5868907661fc44e3829082570bac09583b306a5063e1d8835a82b3001433e878c828300141238279218504ae36989990cfa1fc2065c00503e2032c47540ff8d7e1b1c2cc40f58b72082435092990b321d243a682ce81d312d425b833481670c1401a8300813302641fb83ef1cbd02667ec83fd1cc1018604c8ed1012e3c3c0308f1b088a10bc2208e931e261bac78b4099812e3c3c04c80f50132018478d80971e1e012c77e859d016638cc22284031d26058c788802d158d02ce04c809708223c3a04cc09709263c3a025c04b2189025e04b8e330166026487a80e881d7169c40688828133025c7198ded012e38cc074804501663c6407583ed07e20262075cf1901d203ac12f8e9281d73b6405980971c6603a4022930f1e22017c2e6820100c23c6c2d383b7007203ac58d860f012a213c3fa87af0f62216434680fb07aa17b499384c311523c52075c0611e36169c01c83c910a622c442b87d5109e200c3d88ed90b9a313c629805f07aa38540759185044d03ae45380390b9a169c1db861120fa43441ba9221163a1ecc24586710ce609ac0ee86d9028a3212074c0e925763b42074c09711c638ca04bc3fd00c23c6c2d3812b1d26222c42988b110ae1f5442788590f6200cc6278c53012e3c4c3078095083e041c18f90df0842208c06c865501d61e2c29a816d0e3a06743f287e910de21fc3df889d117233b488e84c7241619da04bc0611e36169c0958e931116214c45888570faa213c3d888a7269e3b440198419012e3b641298edf21a241f4910848b04d2035c32b86590f1646741398f11214e317440f409781fe016c0308f1b0b4e04ac749888b10a622c442b87cb109e00cc947808101d603a445380611e364d3c76880330b4e0edc6278c5304a63b7c0ab861121a241f404b848b0fde195c3c5912e81ff018478d85a7111621443da884f10064d3c07f8ed082574d3c12f8ed081ff17348e78b4721a63bf418486f1006a0d5a073c0051ab5031622482668167018478d80e7018a3c3c2d380b31da203dc719812b01fe3c42095c0f71c660a140598ed1018a3c3c073919d11d23b6207fc3f311a102ce0628f0f08fe03dc0598e32818b031478c840f08fe031478c8101092603fa080c5b50bae101430140ff80c23b440628f1901ee38cc78d85a908fe039c78880ff1ae23b641fb8dde81ff031407ac40f1e31031653180e71da203dc719895500621ffc21787d31e26041c07a8e92816702cc07a8e9300c23c6c2d380e71b56039c0308f1b00164a3a059c3ed07fe0fcc78c88631e2102662f78f1080c3026478c82611da2) (ReplayFast.packedGroup 6 0x4ccc954416f864610aa085c04b0882042a09dc305269a36d2085c1b3021504e6997813b0721042e0208441021601740ca81931ae501762ae855700ba11d42348a788217042c220842f088615746388c7d18ca4cbc432885b02de317c201805d092614f461b85a914a5042e008810b04de2e82085c441002209bc2598bd480bb15742ab8a6d08d629ca025c041009600442ac855b0aae0bd402e820306ba117c23183531936081c02782fb0b82042c5b88b6b07be0f740be81110996068c09c410b85f6013c2b5810a86bb15742ac855716c615045b243538022012c17a845f1b160d9c18cc4471b450c262d9891884070104008804b05ea017410184530aba117c56542038022012c17a8203006e004402582f51b2e0ae615c932f10da1f543dd8d5e80bb0104025830900220bd42058bbf00ba0e82184c01105ea1fdc42c932f1b16117c2ae855708ea2b5a17ac40316dd012e008855d0ab2155c0258d8516de10bc220847508d2103c2088daf16fe29246de8bc5265e450485c886d1be22d0459488011a42255414a8ca105f62c4a084c5590aae06643a1853e8097012c084805710c2200417a83751b45015e2ae855b02de0f445df805700860e2a17ac04b002242c49548c9a857310cc6c5420384c2326a084c04b1b3a171c42e8867265e362c08482030866368a101cd9d0b3a0ae464d803706a644646684109809636742e38861100200445df805d92aa42c464d404b823e00442218b6f085e103c208805d10c221744008867265e37645e58ddd0b3a00b44aa88d7194e012c6a3405d8b8e05bc5ed4041802201045f581091816110c5b78c2b085e0fb4201840f182e3044613805d266104260208beb002212bc24e8c211836485c0848549011904262578c21093a306c0848c1100822fac008820310da200415e82fb17e2297461385b30812175c17a8602821301045f580110612217443384af093a30840848c1a861301045f5808306d62fdc88c8b9a857342c4008420380822fac00881098d3e1cec60b9331088e30aa038c69902121232020c04109663082020c4b70882302a008c20300e20044020844109623082101c44500e105be2ae855b02dd058e9988d8a80e30e3c0b180711b2d058e0088449071e302a02ed33d10c9004602e8011008215740388203096a365c249842f1962058c6e9420380ba010425a8441040610c46c542038aba183c20f8859115e41346af4163883e21b440085a5266903ee2ac855b0aae2e2c2a38b84810715742ad897c80e312c4020405d86320e3c6d18319008212c42208e0280230c64008805d071e368a02ec3190082156c201840f082237047078bdf0b3e1bd42c191811aaa096465c401187da01040088403081e104424f84b100ba11046f4405d8aba12c4041805d00e2107c4338878810715745e28bdb17aa171c21b885d24322f2a038c4b1097216942ae855b0aae00b402e841f14a64c5443286b310b613fc03b83d118be01442ae841f10b21f34827818707210176220842f1ba5004602083ed0aba156c008841508120e3c5df8d8500ba0f4442e886700e10046008838f1b3900461c7804100222efc07b84b909620e7a008c041010600444aa8c9a810715743fb885900e3107c6c584b10862365a008c02d008216941f6855d0ab601c46c283b90b8e172c2c1805d10c234fc40b8253006a357c67b922b0406184404992291a360f4c008835d0d1a03ec15c407180820fb42ae855b0aae1bd40388d3f0e26058c27f887710b2107c6c5845f15b101c601a807119a2020c62c804f093e463c6c84071a156178c03888111a36427418482690746094c67b43a38c2223546af43a1880610246ce439f98b2365c1cec2c921e10e3e25a804086eb21744338433265e362a18cc4430082111c25a84b11b2d01fe3d3894680cb0fc42e3404186322f9403280411c32112c2218433186236a46f1932f10ca216442d884f06d6340c6e38e130bae1a0403f92d7197d01fe0208e1906322f942218da90866378c2258c3107fa01fa18cd12700cb019465f83ed008238642258443086630c46d48de300ff16bc82940658082098470c40418082378c2178da9086212bc704404180fe010465f80651b52169c829825f186101960328041197e100c249407f80ca010465f83ed00fe384c1f68041197e0dd45f283ff06310dd61f68065008233d465f4065808232fc6e3806507da0dd470983f106310dd66e3806507da010465f8ded17ca0fcc18cc4931b5101960208cbf06322f941c787b1109e019490e837486c700e41b14065808232fc18c8be5071e019467585d11c2616741ce801f0402218440b885b0772156c404830904be094c6bf8c311a1e48ac3089229001222641ae868d05750e760208cbf06322f941c787b1109e0e72032c041197e0c645f2838f0f62213c032839da3b60dd66d48375163630c21c7c0450aba156c1e885c700ae384c1c5c41520dd0dd6020825f197d0c662ae855b00ba0f4442e886706ea0c6461843758aba156c02e83d10f62213c42e8867005a107c6f18363085e36a21b1c5a7079101061b18da9257601041b183fd1b510c66998831886d715742ad805d07e60f421b1c363088a30c21b3c55d1af6107a020cbe5008237b47094363888210bc70486eb1bc501060208c31006e15741b18e090862)) (q (ReplayFast.packedGroup 6 0x216c24e801b088a015e0418cd101f6171c02b8d9c81f7006c1f683f70b362efa04bc01b088a3162025c2f324fd010620a859a80370104218801b00ba012a020c01b0096010402ec4b7095e31c2020c05d0a82017400d804b008200440848c65265e127442c8c6b08d6111c427869f092e31f421f8b1b003e31dc6618c5e80bb01742ac855715c9017604b801b0096017424e8c6a80bb017404b804b0082064c2558d6c80bb025c02e84310082012c01c80fb027212ac6e6409780ba004434f8547088e10c400d804b008204246328c7d265e0d9c4368c37102e4c741788097188e48ac1298c40821312dc025405d80ba155c08581091469042e00d804b078e4d22084c01b0082064c0cc8c7080bb006c57f81870096017421884b701f7006c020804b007204e4632405d80ba012c1e385590aae114c061c42515c901762ac85570aba2dfc69a801b8036012c1e380fb08a6004402e820301861a7c8718195003205bc2ab817d1096042451a40fb8022012c1e3801b00ba080c061869f21c6065400c816f01f632cc2ab85b9088e362468c866722820af437181b70a361ea408541b78022030c07d8d8905f20af4101801b088e45040ca80190d3e16e4333804b078e0174871816f1966155c30e852507ba1dac23381c1036d05be34f854902f2114c2dc901f02dd065602e819481f70044061869f21c6080c00d804b078e1c942448547038e114c2dc874d0c7e0064537859905d2453a061c11f0036017410180fb0186147c2908775267d06de84d810b9072042a061c2030036030c020804b0072042409c804b003612746e641098406151c294805d023e00443578765037206dc3b08557021206743f588df0e8a2bb2084c05d0aae2adc02e82030aae151c1c08aec81f7030c00886af0eca06e40db87610ab6155c5a2820701f6152408442078186155c2ad8b4500221abc3b281b9036e1d846448969171604260848a7c840701742ac855704062dc42798a1a840715642ab805d0aba11a45bf40ab90ea01c202ec55d0ab211d4235805d0a8202aa02ec46b08ea15742ac805d0157282c2798b6280bb006c02583c708a611ac008855d2282248c04682bd05f20bec3ec810b00ba1944055410b809601046b48c95265e333c436405d8ca23dba00dc10b08d6042c219801b023e004410182f905f6081c14789231096083402e8bb7147e1e8c665847507cd0176219810b0022080c17d820712462edc02e420d80221abc3b2855d037206dc3b0855b14ee2df40848b3e840f34dc133405d80360044101884b0866042c14782f90fb2047c35787650aba06e40db8761040e01745328b55166a1fb2103c0110d5e1d942ae81b9036e1d844d58a1112b61fb202ec01b0022080c17c810b0fb210cc147820720e2212c02583c70aba017453d8b2d08ea11f45a18337041a2d9a02ec01b0022080c17c810b0fb210cc147820720e2212c02583c70d5e1d942ae81b91612017452c8a4f08ea11f41bd8337041b472c5de420780221abc3b2855d0372156c53b8b4f14122c245be4203811a0044218810b1f8647aa085c10b032b15742ab8ad6821700440858425242d042e22f8431021615642ab84cd269a133c3ba81c70a462e3427a8a1a821715642ad8557149210945c2410987021fb200dc4310022202c6f8810b0ab2156c4b080130036080c8fb819502122da2101c01110160bcc350855d0aae438c90b8517084a2d947e1829b2171006e23a8011101637c44b082f304061a84871921708d212540098a3f02a243e4149820d023e1abc2ae87610aae2c4c23c8427133a081c187801b16a22e0c1c292ef108a20ac506833d05cd081e2ab855d170213d450642038ab2156c2ab91f7032a117c2388202821700442188df1101615642ad8557021647dc0ca846b08be080e5798b84832b15742ac855b20be2de2085c0110862485c212810b203a00440bec2f30119042e00882f3011a004417986ab10161a84871815103a615742ab81f309e62832084c45f15e5012e020804b021210bc221801107da2dbc0858c6518fa0d9c2498c36821711041f684930966374c65883671c05042602583ed008200440858d9702fa36742d9868b1ad633440848d8b265e21b443287d510b6020c6c285d725ae17fc64d8339006e0652084c1091b2d06b634580110b664392084c68b002216cc1f68d6b19a2357c2198da30212221444487b11002020c6c285d725524b5c64d417d8216365c020817d1b4616746af87430212222444388011166122c67b92a904a6326a0bec10b1b2e01040be8bbf005a0ae20caccf72206357a0bec8e30095042e18c8011008210c46c583671936042c8588c588217157420f886d0faa02545eb8d5e809705f423481ad0082012c085817d032a15742ac85571a6a2dfa0d6c47502f9065662c84750aba155c23481ad14f105f62ae855b0aae05f45b5846b16c105f6025810b18b201040be82031b2e065402e42038aba1564101846b0a822d8a101c17d0aae042c0258c59008229cc0d6c1931abd05f699b810b002215742ac855702fa06b45b88b6512b223840bc845f07ba187422941ad809615742ac81ac82fb012c2ae855902fa06b60f981ad02f211ac5b1417d821636140259039008200442ae85590aae2dc45b2895911c205e40b785b90b6617046d18d9d1936) (ReplayFast.packedGroup 6 0x19440d8270835b1d240d6420988f2064a103c647136d080e04689d100e907fe16b82d5066907863d382f683af16a47e641d382ba0d0a0ddc21b263906e60ff848481cf176410482cd01cd06de523808d00c106a68148226834b42f44e58675143900462318010807700ec16f834483433cdc2424179806a424a0a9c399072a0e5c58c40a784f605e40a940078a1e14542668007198501d6053807508823bfa03ac0a700ea111c7854075814e01d42248e9080eb06847188ded1e120fec03a92bb1d9d068605381a108623c0a0d0c0751d9e3bf42d380950c1e0ff48b188230712248203ac03900ea38c46f681a91e1101d601c83c700ea06940db8f090b6e1a2c30185d71e020fcc0d041b7807206a60e981a0814f06e474880a71dfe00e40d48f0b0b4e06ea0d4c261036d029e0db82611e16029c784859d03723a440d48e31005a06ee0dc8e911e0e06dc77e8abf0e8622dc1298edc814f029c0dbc1b70376075c77f934f1d9d075e0dc8e911d9e3c1c2218f0b0dd610bc78141b7836e142c78541b7836e38c41f68ecf0b52075c95d8efe83af0fb420784031e1213a478041b79e0e10440db41d387fe0fc4718829f1e0106ee8938e3083733c1c22281b7895e3bfa0d6c74d03b106a678584411e0e10bc78184110dd6124c76741a587da3bfc84181a184c2097c1298f0b1dfa3a4476e85a707d500fe37f82a1000500ce01c8033007e38720ccc55300561d720cac195094212dc73641959c6a127471c419383c2099a0b7c9b9066e2a920b1d34d0d3e48e2006cc0f001900a6014844508f611dc34580890296316a08bc22b1699039600f8244805300a423b847b18b500a623b846d00521a2c6634029888a11dc236847f0d46136423d87a50e0219fc0ec80290d8a05bc07281630e5a34ea014c287088a11b423d847708fe1a8c26c87090cfe1c043d28193061e286406780d1005207ec94681168327111423f86a309b20a341a8416f88ee1e940b780190b32058e067847f08f60a341438029805203961f684e6805300641f083dd01a203040fd8d8100520394108413982720ff41fd8e848273401c2008e728237165c28c410ba01e0fb423f81390236058c99c819507da1b0c0c985bf2096110408580cd05b9064e2df8192832b1a2c0be4193a096004c2368ce482c70fb423f808b0d16058a08dc3ed08fe1a2c08d808b02c5046e345900f07da046c0bec40709cd046e09c85bf00320fb480787a502de196c345828d150e139c3718d9b03b20d4482f811b0e562d4a0b7c22f0d3e197c95e416397c23b041fb8e2882731a2c1f6847f011641aa085ce2708023b1a084c47b143d03ee07d83fd07ee3c7a07dce3507de38da079d08d01e628ac1be8ab281e70e0c3b740cb80460abc12840bf8e120d6a05ec5b3044e180a015c651005502ae00c865a813b07344eb833d09ae18ca04bc269010e19a2015c79d0056154c8c9402b8f2a15440e287010f3a425c00c86bb0d821b0c04b835100561ddc41a402b8d761e7484b870124721b0c3608019012e00ac1a8855103b2082c3a5842907ba0f84145809d017a039414e80cb118902761448484812f48e40a886ef20be19a44cd81d9120e0cb2000c001052d0216000808480f7000403d405980020162041c00114c102060008aae80e3000482b406b80020d92032c0010fdd017600081ba80af00043df404980021f8a00dc001113900462ef83e480172c448bb8cda800716cc11785988003000c25b80010036015c024801b00162efc07986a280170124001801b002200bc02e8d9d0bae042c64d80650e1234fc16c844b1b464adc0d6800a80cb0044345804080bb0124008840100ca326c2e0805c80cb0124001840100d6002e0088049000612846c8869f02ba00bc032855d0ab2156c2ab87f70ffe21643e4887d1272020427f8cd1001612cc3788b971b2e362c90a84230c1e368a032c0490006004420583a1177e01942e08c9b00d61fdc42c809680d7085c16f8d5e80cb01241f6840b177e0e8402ec0970022000c2508d910d3e05742ad855710da21a4400887b09fe1bc437d86cf1a7e0af401a82171935012600d805d0021000e000801b0022000c0248c5918be01762df84031b9d0126001801b009202fc412404980ba004403282f50022006c024904f00e23644179806a80e3006c024918f20763644035cd1b0156025a032c05d003601240d4801903ae463c0328d910936365a032c2f500210176000801b00af11146c240038006015c00d804900ba01940d2904e80bb006c00c81110092000404e802900d60172032c01b009201940d0904e80cb006c008869f21c600040e984cb00bb4b142578db680af006c224805c808316cc2eb8d828007006c24e84af089237a2000c0010036000c02b8c7700e237bc02092c5095e37f2001c04107de0194020801b089210d40014057896e010600081091b3a0fd407d85c68003042400d84490002365c04b886510b6015c2598c588003006c21a844900020fbc001c04110ba219c2ae8559000615c420d4041895e374a000c01b086a15742ac855b06d6020c1f783d1079e002c000856f0792213c42c841d1796010466c410b84be006a07dc85d10ce025e00d844b086a058c6d14071893a006c008849b0942025c07d8071088a365c0258d1a8213111400d40fb90e6)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc414081c90382073c45f8c6d10164114022807301d64c240d78267089a0282022c8bf1016091c2d989b7055629fc984844304cd00be0399127050616cc30185d7050a027c6b58705008a2cac40582bb24821b0c00b81a9260e03ac017910e81d701cc60a404580e6449c14185b30c06175c1428b870e0a02f46b58a23002609a404386ff008a00ec0758199061a1b0c392816305b2023433c820d00ea0b7c1aa40eb80e6449c01d82830b66180c2eb8285035203ac17e807505b20574304820c81d72dbc4f281b90a8a29a44d840458b66180c2eb870500e6443c17d82fd0d862dbc0d4802f813229a42a281b8802709a4043870500e616cc858825f04a60a14141804500264b646b58603017a2e1c28885d7039207040e786d709aa03ac1b6802f221e081c10d86c3260e29a404c402f810e1c1403980a1061a00bc28981a881d70bc459940a1877e2afc26f402f835229a42808fb910d63e1a009c253050a0114141826104be42c413480870dfe1c1403985b307da17dc0a28013014207240e786d704fe113c01f811d00ea00ec017815d12b63ee47e08f8701d6103c7da411d84d2021c2fb85b3026a1ca4382822f0dfe01cc10382f104360474248840902c5004e2d986ff04d2021c2fb814505061c14039931f04fa40b4009801f026a08bc1d08729093207320ebce2f1c5a0d7c03041cda162094c2d9821f030a30cc0b782f103ae01841bd84750399075e0b7840f094212dc4a78f8d06be3e8a0c2c073081e3052050c269010e01cc2d982810cca025c4b2869f0d42013417d8c14808b09a4043808b0142481c02288f90a5a25920adcfbb093a3ed20a2c6bb012e082a05fc6fd11a62772039c0bf04721c242d980730d9a332c6da86010902075a039c0bf04721c242d980730d9e05140fc84810615051605f87090b6601cc367860503ad01ce11c87090d3e1afc0a2870900e502fe38482390b660614240815b0472061424087090b66422c00c87a1017e0d6418592890671061611c84090e12061209dd21f027508ce05d826683af00642d98b8914de084c07f86bf03ad084e00c812c83af175c2e987631e41061691d8b88828b2c1c1ab412d8b66332c6da829d0c01017e32a805e82231954850914c8103485c17e405f8f2219da01dc1111ca600ec70f8039025a111c2188e5d1cae169c04a860f00be0fb423a83631046236c42781870e6a2b8a02fc12d088e3974088803b1c3e020402f412d8222394c2578e588223110420781111cb100ee729844b089210d472e8e591cae169c12f8e3f04aa3944724803b0e8608cc27b807516ae392a088cb6f096601d2040c30913c9017e2188e570d1616cc6b58e470402394c1b1884f10b20254993841f0c1e214c45888570faa1ec42d38039076e2ecc1098a230c0604d42e285d70e321fd472a8823020e0c7c86f845908ae017c847816d03ba1e2c3d781450db20202062c5af03ad01b667e86d5022231fa00ec5b10eba16dc062806d0b6e0074096915300264aca036c01d069216c43ae82a90b6e15fc34580c522a64a440cf401d8b6207bc93982a90b6e16042bf806d030a454c00e868b04a2067a062c275018906162db85b104ea099c224875c80db176409682830ec6454c86c8185003e01b41d891c086930a0c1a490d88553176439385b10afe243c2c886070eba2e4c2db844908f20aa21d1c01911ea04d21d0cc8d219d0e7e8a281f883ef07dc5dd439983660b720fdc3b103f50e3e068808c871719445ca812f171d0a76344829c86eb194489d8b94833319440cc4367a33a20446df8a4320bd0d1633388fc84f71ea413d42e58f52066a0f1c28d00fd06de0f8882e831b19140cc407f938a0dd44e2807f146e13bc56e8ae880ff0d144e2807f031a2b140db8ab905ae05b45739079052106de03f89c506d62b1203fc38f158a2bbc1c58a37138a01fc54f8383036d01fe8b68aef06ce1b0c4e281e300fe137457041e395de0e2c51b83670d860b945738533065e0e3c56289c515de0e2c51b8125031a263c0f184e318aa2ae496083ab22190e3e577838b146e0d161a2916c871715448b6437589ea0ba21a2c18706ce382c54f89c5047e0d14577436785d213d44e2418d86ce13bc0c6436b82d60b5a1b3c47d15d10c0e937830286cb1c4c174415f82be2e8a1aec5d7220d0aa62ec829104ea0aa21a9c71315410d161c481b6858b1b8c1ec41ff83fe0b1213dc6df0e290846108827a86872544440914884e31f048dc8270840f081c19f433982061f12052c0a50d510b0e73f82c2866b094c183432d99c2099a18cc72f164500961c4802485eb1dac18c41ff83fe17a208ac11505e9011e33d8046864b19f42624323806a252a078c0f10c69060e0c1852686371dac40243198eee0c6a186c5b306190bee19789d485ef0cfc44a82a506490bd62658c3d26190ba64b68aeb08ea42dc56942d9a64a2a5a16bc951070e46a40ed42d5896e01d2161cc131ce90ae60a190be855f07cc2a790d48553099c0c9910682e308bc0b8420f8c46189c107416f82de2aca14fcce91e4a12e4805429d8cfa000a019c0330e6e390c0168e9e853747441239040852f44443ce86c30eea175420942898dca23c213dc1cb092d0846928821084df1e3c1d691e884570aa436642178822449a106c0611f2a0b641618f4680cb) (ReplayFast.packedGroup 6 0x64827913b18f2066c36a84310c5500be90e802f088200c412c90c500a60a34038825302020c041418bcd227643641269241047900c61468101088200bc3d4828b0b6a103c2228443085e011c3018267044e00c43ec81a1213500c60388b87069e07e42428467039e27a49858369126a24da017c44100620d3c1c7802e80631ea42da8019051a01c481a819a805f13b41a7804d041e0a0c1d881370119004e0098a4113420cdc51e40138026269c19889a280270cf41998a4c800f01cc2d980070d164404038809123c222542d98007003202443458041027600fc0228013005e103c28580711bda440403985e70076031404380310d7e0af48f084c307da1abc16a84af00be12748798f7f01023f4202fc28f13fa2e44460846900bd021e01f82bd0122130c009802f081e142c1f68ded000e1a2c02085b3220201cc01d80c51efa3f1401880819e0a086201fc5b3000e24c2009c02f08f2024400c80070d1601042d9813b0026024401780070d16021a009c01300e616cc003868b220202448f0803f005e103c28580710bce485c4cb828f0102023a009c0730b66001c34591010122478401f802f081e142c03885e70026485c90f828f0102151c0474013805e103c28580730b66001c34591010122478400c80710082179c18284cf039e004c26680190d5e04ec8cd852908ea02044fe8b911182017a048c02f000e2782047c03f216200bc20780731ea612bc7aa404588f200ba01fc03f005e103c0398045011e0b547a9408f80321a2c00392d502060c34096404580e637b401d807502ba011412f8abf0366267a022c0731bda00ec03a815d005e103c28580070d1601042d991011ea63d5c7a18648807f00bc28580710b66001c345910100e60114115803f2336023c17e87ac811f01cc00385b3008a08ac017840f00e21a2c88086a12356009c4cd82d11e46225201fc073000e16cc022803f045501160388007067e01c41788044810f0f6c833405f83da017c04389571205021e02f890323221d9c05f8b8080bf2d444fc8b5b164227ec02f88bd13bd020619d869112ee1e5c23480b517f203642a5852922620442038c0070426001c2d9868b0c0201cc1da87d9037e31b40038b88807f1a2c01f40458d16001c03985b301e2225201fc74b0e9e089c833402f94aa001e34580068027198c4ff40078e0a001c039909b037e1f6437f8013038a102426940138b66180c63684e6801f4a2c09281271489001e007829101ee1bfc38285b3005e11f423c8a230c0602f404f85d7000e110c0d6861b018e011404c8c5a800f16cc0078013052200bc23c8603013e1c1405e80c9000e01c4039930714ae00fa038d307092605ca01fcb6f011e0e4a003c00f052216cc01784790c06175c2378705017a11f406480f70dfe03e401f84530e9606a40638007008a0264500403f8e0a00bc0078291019216cc23c8603017a11bc671843104ce42c401f86c3125a10b201fc7050352145c013402f8e0a00bc2d986030bae1bfc5119091001e0a440b1817e805f00640078291002616cc2fb850b191a0ac409a802f0d422cc40ea82f1033d00be1b784730649004e00786ff0e0a01cc93a80130bee49dc35081d50f360994017803f052211cc03891b3038e191c206819e80e30afc1368149065500fe37f80730e0a441437f870500e609b484d81bd236500be38286ff00e649d4009800f0bee49dc350879b054202442d982f10d860a9c1798303005e0d1c84d81bd152245142078026805f003c37f8073002617dc93b82f10e0a49d4350879b04ca07540cf401380e61bfc93a800f01221c142d985e7224e35ac30180bd170e027c8c6832b0bae071c0df814d0292004c01f82f10d860a94179830321361ccc14880bb2296015414480b90302297c294802f008b256c31084f9107100fe03985b31ad6180c8c68705017a2cac3938392805f057c04c81a513e5004e37f80730b6635ac1958149029a06fc8c68705017a49d40078013165643141b4909b0522110c119401396de1bfc03985b31ad60cac0df918d0e0a02f400782f1078a426c9838015088645f40cf400f8dfe1c1403985b3002600fc09a822f001e35ac3018b87050a463419585d7037e073c140824716561b0c399831b0371003e009802f001d00fe04b827d215d00be03986ff0bee09a404380cf018223c408b827d0599003e00985f7005e003c2858269010e16cc35081d50f36025c13383191229003e039850b0bee00bc2d986ff04d2021c0a28705064e003c13e826b1a0a08bc0dd8266805f09a404386ff0e0a01cc2d9803f054209f460e401384d2021c2d9802f0026323409a827f012e09f413c80450d3e432c0bb808d050626dc0c24013805e01cc14280130e0a01c413e826b263e08bc00f82bb01ce064c4b982fc80e316cc37f8269010e00bc2fb814500261c1403980a101a6073c07180e101be09dc13f8135045e0b3438c872900e2134450b808080e30a140c9828304d2021c976840f015a054c2f380eb02de30cc03f8aab13061e2c32a825b00e22b0436e8aa681d701cc60a8d4102b611d432640a1850616cc37f8269010e00bc2fb8145050a004c02282cd136e09e40c98073127a1a7c207815b01a207f2022c269010e1af44b281d50cc900be89382830b66180c38280bd1ad6288c009802f048e)) (q (ReplayFast.packedGroup 6 0x15f494f8d610e4e012c0a583e701ca286202dc05900521e7c342929f0695016623b86c30211012e1468abd009611ec567404b80b2159c42f804b140101662b38a1f0dca0164197868b1b35016656a85371181012e0c6868b0dc6328c6cd867f065e0a6446087250a7214ac5384045811a01b2021c50b0d0a13b403f862d0032110c32786510c86052c13d8a8b13122a8c40c40418d0a11ac47e403d8d0a13b4029807f0a16095c32786510886111c01e8283213212140208043008a29a483c82ad11ca0aac04b805505020a6c17981cf171e0bdc87986c8808b00dc1fc80450f460462021c05309da142c3288447007a095c84c8685090a248c47981f301b603341118281257a06c2020c6850c5a2af44b88ab5055e2d7201ec50b0d0a01fc276862d05221f6401e8a8b13122b3c56a86570a6e410a01ec4ed0fb200f42758a8d1386035c342807f0cae13b431687dd02b20ba43ed804111862bb43c59200807b13ac4c6403b8c820c1a01cc37306da0bc45c7402d805a110c7b2402d805a00e40308b6f08823d9c2588f60807300e42208f608073047c2948038805b110410b8e41088a3a74016840f006e16742018f5d11ae3d447b08039007612c47b3403b85f2247c24d8f5e80733d842598060806f00e401b806700863f8201cc0671fc20254029803d073a3fba01bc03d1fde00dc7df8053006a00e470d8ff50262028201cc067253a012c73280671fc200dc7df84ed1fe635d401c8059007500e60258039012600ee1298f8a8073018402780671fc2012c01b8fbf09da3fcc1b1884f00d23e0c02d8201006a00e42d383b7104600ec3d74069806e3efc01a803d1fde0244859857d00d20c840d1808c81230244732804b04a63e2c01b8fbf09da019c7f08ff31aea018494e80598126169c02c8822812300dc7df8035240e44640508ff4807b019c7f08ba70122018401e80371bea3efa01ec0371f7e0244030804b015a13b401e409180ce12f47f04067809610bc22080ad006e3efc27682590121012e757804b088a3f82025c449009500de0338fe1006e025625b806080cf00dc030844109663fba021d29d012900de021803700ce00f47b184451fc24d3c7324067a1620cbc033403784c23d8c01b83ed08864aec7f040378896325c01b8fe08087085c7f0804321623fd4051804a80873d8c10b804304862f1c0528fe122c60af416081411f390296197862900cd028e05180a181420182051c0530739028610b84c11fc1025695d8f62806f00dc025c4af1fdd00de7b185af1d5e43a43fb885909da3efc01b8f9d0582027c0258094813f0bfc37c8352809710ec7f488a1093a140490b8fea806f0bbc08783611d5e00f47b1803700963fd42d684ed1f7e0b6c10c87f710b211347f084a91fd614344cd8fe90a02228404ac2571f15012e925804b0079019e37c8364807b3abc08f8f631fe6025401e8f8b015210bc7f092bb253a2f1c00c843100ce18546f5403d823e00f42178fe0812b4aa43fd88b10ffe1f4c3fb88590b5200dc7f486eb012a183c0838391083e420431d932703ba05b432a819d142640fa032c39b00c9026600489b681233fbc7b18ff31fd21bac757408f804600541248940810f05ac02e408180a60a42039c0e91cea12e471a407180e227cc5a58161225101c65f6890280db46d4030405f83fa0182007c08d001e01d2029c47908fa4052026d0191375011e3718162808b17ac1744041803207da01fc2a30dca001c8fa403b830e25ea018c9c9070a26d2017d2411a9e0aca004c03b0f52002484d81c103ea1f6400c828d013e121401785b1034e0d12017c007001200ec1468b870f52006401785b7033500be01780070062002401d803f164a099a01fc7d9066a094c1698dfe80770024285803b0f52426c0de8995000e00c40ff80b3071617ec1a387d9005e006489d8c79128e31fc46682e5007e08ec0ba403f848218ac21e90dd244a099a01dc03b000e00c401788cd179a490201dc009000e17ec2fb87a9213606f4018802f003232341b988cd049e496a004c28b007611a4276803f008a099c0bc8017007600c4017834d069e0a0c00385fd18fe14a42f38041056e00244c0807f15322fe423a8a9c808b00bc0038031164901063d481cb119900fe017800700760064107879b00620a0c276812f069e0d341d88c7f035623348a281b51096123c051403b869e0d340188007005e00ec0da88cc80770a2c893834f09da00c4003802f0de20e9401d829f1a16002416c803f008203a473a40418b4a1cfc34986b9119620f41c684b903ad00fe0748e4c8013342c06e80e900120b8c779403b8062001c017828b051a31fc466828307621ea401d84850a82084201dc34f0062001c1298935224e13b4017828d18fe23341418a9707622e1c0d5803b031e045400680fa8077212c5c9846b0aa900c6003802f006200ec1a6834f1bda023442180d1014a1a2c145803f170e027c141832d04a2212c87982c3121a0b647a4849d13e100fe01d834f011a0a2c1a680a501a2210c01882830326083c1288e23132900ee01880070f520d1c84d808d037a0bfc087803b0bee17ec5e68c79089e097201dc00700620d1c04682ff021e1a2c3ec802f0f52027c5e68c79128e01b415d829705c2060c2aa40318b6e302412982610f520d1c0278007005e) (ReplayFast.packedGroup 6 0x3c2a6843101ee0bd42a181051ffe447c8a380b70ff615e430688b10ed218e400b8ffa801f004c276800d0646001c5ca875d17621c8439180cd01c237e400e8035002a095404b845513d216ac0cc84ed000e1cd42a6843101ee0bd4007401787fa01c200ad099012d004e0068007002601040cc84930075004e00384ed166d0036003800d0a16018c0f78ca2801f26a46648a5316f639aa006c007033219445ca875d03de49cc39387210e460034893913b1bf2033407b800906a2020400e808f088202a4224805301c60b2c046805501a5003657e8007800e003c00a800d0d8600fc1d381f900d200ac3ce875b017227d4009806d00e9003e00a800d0d8600fc0b28015001a1b0c01f81f9001e1aec36080170e02037c27380432471005e00a800d03f2359427340158d8600ac00a801708ea1c9c00280f30131005e3618017001a040a00ac00b00d20034361802b0f3a1d6c3938100801f003435d86c10f3a1a1402c80ab074611b43ad90cf001e09640e18baa801f0034342879d0eb611b402c800f085a005401189630e56009a007c47722d6005400686850f3a1d6c3938059050e00f2006c00f0d8600ac046800c81330114893929c812f1534054400f8d86003c2a6809709de2a7204bc00f0d8626d2007c0990d761b0400780ab012d026601580990a9a105a04cc54d06fa003c004830f0d761b0c3be81c51b660264495933f21c102664dc84ef156d01d637484d709de27b2009c9af09ae13bc4d6400f801e1e743a582990fb23f9c0ec400f8026153401586c30e961e740ec86e30532157c03a891b001d01d6361809c80d31b0c015808c80271b043a5879d03b21b8c361802b00260ddc1c1807514b6137403440138e961e740ec86e30532157c36086c3005601d43a8820300260df426e89ea80f3050c2b440758abe0764582824f016901a61bb83831349018e285812e8083142c48540018db6000201ec7491671004603c819680170104342806302a2142c12b86430c9e002c0038011034e0322005c26304c2142c893804100c605440a781cf00161a1401e82370bc6177407540638a160104031914f09a61b9c05d406380c613b4321864f06cd018e031835d224e01a400540638d0a13b403181a70e2500464e9801080c701043719127001613b400386bd0e2a1ea4031806984c2098c01e40638bf20454083404387ba02a2020c50b09cd0046276826105fe002e285800b0d0a181c008800b0b621a1401f84ed034e2e1c07c8081008202a2008c00b007e1a14276847500220d048fa401180161a14856400b8086004401f84ed0e26002c61c852e8017002c34280808023098401f84ed00223d12005c043224e010c130803f088613b438980110d0a0a0c12b8f45013e352c03186510015018e3898acd0296046483889cd096a3f2a021c03f09da1a7201fc651088600fc00b850b18721ea450f403f89da004400b82570782142c8938007193a00fc021814b08c205c2021c661008900fe00b86851872142c05440178ca21b340038685010200fc3428257002e142c088403f89da34b43d38170802f004427690710b72142c32180c5065236fc0df81cf0d9a142c34284ed002e001c69680ea802f1e9c08b401184c200fc00882b70b122cc434284ed002e018c3894017802e142c50f4017807e004415b86a50b02162459882b3036a13b423a91f504ae27040e384d116d900462858011003e00fc11b8587263e08c40da80690d0a091c088902b09da005c0f080f4802f1c4c5b640118a16005c2dd8257007e13b4089850b224e007c0118017036a1a140218075029640c4008828101021f64327864301ce03ec27240758226142c893801f007e06d4276807513ca0d7464c8afa80eb142c01f86850132181a021c10f09da142c893803f155226f40e98074807f142c01f8042822b1a1408a80ba807f13b401f82a308d62b245b6403f89da00fc2814117888e15b2021c1170d0a13b432780431ad62c548f081c7037e073c163850318f203aa021c64f0c86045c34284ed0e260474021811524b6417c27240438442193c321912709da0a0c1b38042823b13b48f084e6822f1a1427685b9000e1a8432882570d96433c696855f061e02ec08a91e1046a04640404115845a0202088d0f70151041e2198624808319ac0718040805b00b47ad409d813a246c4eb4097812e0202081c79d0eb50406079800d801a0182034c2b319020ad2024c39b01ae012200cc2ed0d860064040405b86f20112029c05300d1006600c805a8087014c021404180a6010207fc05305b103ee00c827a81f3006417240f780a607ea078c01901fd03ae02988fc8007006400140e980a61442073c0190409039600c87d681c3014c50240df80320c7206ec0530495034e00c86a6819b00642fa40c980320c12063c0531601031600c9088817f014c16440bd80321e6a05dc019120102e600c8428816b006436f40b380a648f2054c0530909029602989808147014c4bf40a180a6261204ac0531319024e02989748123014c4c8408b80a6262a00ecd6b000e0072044c99f113e345a043c397010d01b6094819080d3094c5a440678cde078a02cc44900b1016e1ad8359100e03fa02cc6850eba11fc23b808b00b2136423b8ad080b3022422280590d1600a41ab879f08da0a1c23b868500b6))) (q (q (ReplayFast.packedGroup 6 0x430490082730b3a1734914880f0f6a13ec2f9401588ea00160069015000a42ea006c015001a2b740114015804a008c00680270006001c015801d0036278c5348247002a00a451c8ab1186604fc22d846b15b500a600d80230006278c534801d048e005401286f1000e009c0f2802b070e245c4898a27066e0ebc01483ed08d200e45174029800e006c00184f31b19006e0068475000e000c013800d00460094014802b03ca44e4378846b108e22e4013802b09e624bc499801b159500a623a84f315a90096011800d15ba007400380270006024405181e505ae01040b5808b20f20282011c2e909ea001a006c00709de259c0018007001a13bc5768027146a254442487eb070e008c0098b2f024600945728029011a017a014c841214e211441580950056005c62682930d6e0b9a011c4ef15da009c51a89511082429c42487eb070e24ec04a81e50056008c556813f0052005c6fb8a9b15ca24241a1921103be379c058812101aa0364099402995da254442480950056320c55b83a9010e08ec06b80d90086026c56b83432132030c312402389de2bb40138a3512a2210485380950056008c1b58ab68047005c00ac2a50b0a071c1b6400d8016009c0018007005600a400a80950e0e2c5c068800d18762114420882d214e005c8bb91d504ce05ec14982a50eee086c0118aad04420c5a006c1772366233c005832f001a344a00ac4ef000d00362bb8613002a0032014c003000e25bc378802909e6316a014c02b004e079489c884711720fb423484ef15da025449f893b00362b5a00bc23b048e4304021400f8506010a001c0030051001e00380170506003a003c007002f26f401f8fdc800f009c0158093007e270c00588fb11ee013402780071392345c018915d133e233c0bb91b3017a034429b88c105720cbc0218247002d013e01f896e809b00fc014803f1386009c85e8537139100fe01f80050506003c026403f88ea00ac04989bd004e013c94d803e809f009c00189c9070e0222026d0b71379012e0c382dc808b0b7403c400f88ea003c014c00712dd003e01584751386011402189c9012623ec47b800f0052267c8b9801f028626e2014d31912dd003e014802b0126270c47d88f70016003c67c82b91f5900a600989c90056024c4e188fb11ee14a485f82b9111e26e4451871f06fe0c4a00dc01b0051011e12f82531a661e1a022c1eb03ce024a021c01d00862a3423a8043151a001485b8a8a808713bc4d9404192a2212441f87eb070e14f438e826f242212b4283403f88d626fa01ec283151d00e600d91908053195481f40279376009c2778ac2804f11d44dd84f31579007e8b9888f1146428c44688330a761c7c1c087e712a60f0c86681d10025005e0bb803904cd004e8198017152a001400186cd1542004c87780ff003e295474386b30d6a13f44ed4017802640cc0138aa115ba2a5c01580a5002e03f481983a50006278a00dc0d90caa1e640f483951092210442387db10e222e4473845d15f201dc2e586310c5e337c2f9871b114a006c3d886d907a9009e2788a96802f11ac819401388ea40ca007c0d103e220bc06d810d009e0144141831104cd00163ec81f9000615042a7839f069e1eac002846b001e1b8c00980091e99004e37193050006204c368869f01c9001600185410a9e0e7c893834f011a11040138013008a00140a54013a24e0d3c00480170025009e0ca8073008e4bb200cc80b129a2662009c0ff145a0e2456a40038a9a000a002c00914a9000e328828f000a000c69b825508a5000e3d086510eb61c84391919b253e0a3c8b88afd08d611d4002823f0aa200640788dc90006016c98283e3002500663d0856d038219448cd929f08d611d411f8007003200a42fc803c803308fc3288afd0f421d6c0038575003215f42b681c1037e1c8c94f82670182033c013812b1506136a00cc723003100f60df84d316d900ee32b8746806702b40c5820904760192007c3e304524d2c1c98df8801b003c0064019801e0062015c00f00fd00a600780e8804f003c06e4023801e031a00fc00f1a950076040800f88ee003a00bc4410295005610d821d02563722007c00f0211004e893814a801f019c345847b002610bc220800f000e005438990cf16de2d4c28f802318b6278c519821719a90056007800700261a2c33f846d0f4a11ec00b83511bf2139c1178b53144232ea007c0070d16004c220847b001e007419784e7080e0be462d81b3009a0b744608d988027009c345846d08f6003c342866f00260a1c003801d065e00d41918a0718b6099c94e804d0e86046c085823b118228c456b91851519004e89384d900261a2c0a58014802719fc3d2846d0bf2449c26c8351002e001c3728013185a1ef4175862720c20a1c065401387ca3304606801f048a0da40094027a24e1a2c00e8027002a001c013868b08f61a1409c802916a60d4482f84e680531a2c23d817c804f449c003868b08f6003c342801d09ce101c17c8c5b027211041cc8214803b11ec00e4023801e06ca00ec73909cd005e5b9835a802b012c1a84013801e1a14133400f88ee11ec0148a1e801b020413a895e800f001c1ba800d09da23fc00384ed0eba14a45ca87230e4200345d8803506460d3c1978013057a1bc439a81991bf203342f380e1003a00544f482550066) (ReplayFast.packedGroup 4 0xbc7cf8f790c5e18c41128cde803700544b54011800e000c00a84ef15d9003e00a8003030e0b7400a8003001e2bb4048802b217e225c0088abb02d6001c059800d007a01240ab89288023000c0078015012200ac5768797128a25240c380070166003414180450085003e0038015001e13bc04a400f80561e2c0c38007002a02cc002800d0006003c49f801b0086195c06b804b00220074572871d003e2adc0108b3b0e2e2ab409f806b163e020c01982e915be00d43d4800900dd008601580b3127e1c7400f80d70cae0e6c49d878b07da2cf405780b10042008c3f288bb11b2067433b9201219a237403d85c90c5e1bcc3478cde8047035c32b839b214e21fc02b90c10a1204f430b8270803f035c00f401d81ae24fc059802b003a2adc641801f8702007c010c12500f9007e1c080d70cae0e6c3c58077003e207441b88df010a09cc46e8020803f1fac02e81550785007606b802b0cae061c0598df70476005c032881d027e1fac55687171676076a008c0d7002a24ec49f8187000e02cc00283ed005605b40b3816902d62b9455b884b1bee005c40e90a70fb622ec07680ef240202c40c4818b00ee00443d7806110ae1fdc8328363255200b200dc2830019003e1f6802b003e003c8b98891117240bc44690a70f16195c01d8a3b01ae)) (q (ReplayFast.packedGroup 2 0x2c002800d0006025451a81f100364c643d48283068e002418a801300860cbc556839b0cae04fc000801d02ee011c0db80d10f0e099c05f8019002e4b6c1b8881d079a1ddc4388ced09ba0b3c56b82c515bd007601580430cae2ab400986f1127624fc3c5800b07da2adc64180a706fe0a540a3803715be) (ReplayFast.packedGroup 0 0x1c277802b00221e2c0078007002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28519 : (runProg 6 (evenMask 217) (s28519,get4 s28519 0) p28519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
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
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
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
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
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
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h42 h44 h76 h84 h86 h88 h94 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28519 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z7758,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5015 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 Z1838 44),Z6052,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2695 u84 84),Z6694,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z165 u20 20),Z3735,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1181,Z5186,Z1181,Z1181⟩,⟨(R u104 Z2073 104),Z6166,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 Z2897 104),Z6879,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4084 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1337 u94 94),Z5528,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2295,Z6328,Z2295,Z2295⟩,⟨Z3101,Z7109,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4770 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,Z5833,Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R Z6532 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R Z7343 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3553,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R Z5053 u76 76),Z917,Z917⟩,⟨(R Z1896 u38 38),Z6087,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),Z6721,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3773,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1259,(R (R Z5233 u20 20) u84 84),Z1259,Z1259⟩,⟨(R u44 (R u42 Z2140 42) 44),Z6199,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u113 Z2947 113),Z6922,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z460,Z4184,Z460,Z460⟩,⟨Z1375,Z5604,Z1375,Z1375⟩,⟨Z2343,Z6415,Z2343,Z2343⟩,⟨(R u127 Z3151 127),Z7131,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z702,(R Z4907 u76 76),Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5959,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z6562,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3293 127),(R Z7587 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1045 u22 22),Z5104,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6111,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u86 Z2788 86),(R Z6753 u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3830,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1290,(R (R Z5262 u20 20) u84 84),Z1290,Z1290⟩,⟨(R u42 Z2156 42),Z6232,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3002,Z7006,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4242 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1410,Z5683,Z1410,Z1410⟩,⟨(R u102 Z2376 102),Z6456,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3196,Z7172,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5992,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2576 113),Z6595,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3328,(R Z7641 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z5137,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u104 Z2009 104),Z6136,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2841 127),(R Z6830 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3879,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1306,(R (R Z5300 u20 20) u84 84),Z1306,Z1306⟩,⟨(R u44 Z2248 44),Z6280,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3049 127),Z7072,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u44 Z583 44),Z4644,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1454,Z5762,Z1454,Z1454⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6496 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7244 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4983 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1811,Z6024,Z1811,Z1811⟩,⟨(R u113 Z2635 113),Z6626,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R Z7694 u94 94),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3505,Z7767,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5030 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1850 104),Z6062,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2699 u84 84),Z6699,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3749,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1217 88),(R (R Z5211 u20 20) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u42 Z2089 42),Z6174,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u88 Z2903 88),Z6883,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4104 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,Z5540,Z1341,Z1341⟩,⟨Z2319,Z6342,Z2319,Z2319⟩,⟨Z3112,Z7115,Z3112,Z3112⟩⟩,⟨⟨Z676,(R (R Z4774 u20 20) u84 84),Z676,Z676⟩,⟨Z1519,Z5858,Z1519,Z1519⟩,⟨(R u113 Z2531 113),Z6538,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R Z7434 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3561,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z941 u20 20),(R (R Z5061 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1906 102),Z6094,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2745 113),Z6728,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3795,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1265,(R (R Z5237 u20 20) u84 84),Z1265,Z1265⟩,⟨(R u42 Z2144 42),Z6204,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u113 Z2956 113),(R Z6971 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4206 u20 20) u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1390,Z5628,Z1390,Z1390⟩,⟨Z2348,Z6428,Z2348,Z2348⟩,⟨(R u127 Z3162 127),Z7137,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z715,(R Z4911 u76 76),Z715,Z715⟩,⟨Z1619,Z5966,Z1619,Z1619⟩,⟨(R u49 Z2548 49),Z6567,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3297 127),Z7604,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1052 86),Z5114,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6120,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6781,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3847,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1294,(R (R Z5267 u20 20) u84 84),Z1294,Z1294⟩,⟨Z2229,Z6246,Z2229,Z2229⟩,⟨(R Z3012 u106 106),Z7033,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4251 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1421,Z5704,Z1421,Z1421⟩,⟨(R u102 Z2383 102),Z6470,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3208,Z7217,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1735 u38 38),Z5998,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2596 49),Z6600,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3357,Z7648,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,Z5144,Z1129,Z1129⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6146,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z2850 127),Z6839,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z354,Z3886,Z354,Z354⟩,⟨Z1316,(R (R Z5307 u20 20) u84 84),Z1316,Z1316⟩,⟨(R u44 Z2252 44),Z6290,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3057 127),Z7079,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4704,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1491,Z5774,Z1491,Z1491⟩,⟨(R Z2478 u40 40),(R Z6503 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3247 63),Z7251,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4989 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1815,Z6030,Z1815,Z1815⟩,⟨Z2652,Z6659,Z2652,Z2652⟩,⟨Z3455,(R Z7709 u94 94),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,Z7849,(R u1 Z18 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z5035 u76 76),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u104 Z1857 104),Z6067,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2707 49),Z6706,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3761,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5222 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2130 u106 106),Z6188,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2920 49),Z6889,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4120 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,Z5550,Z1350,Z1350⟩,⟨Z2328,Z6402,Z2328,Z2328⟩,⟨(R Z3120 u108 108),(R Z7119 u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z685,(R (R Z4783 u20 20) u84 84),Z685,Z685⟩,⟨(R Z1526 u22 22),Z5869,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2535 113),Z6547,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),Z7452,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R (R Z5067 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6099,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2764,Z6736,Z2764,Z2764⟩⟩,⟨⟨Z258,Z3813,Z258,Z258⟩,⟨Z1280,(R (R Z5246 u20 20) u84 84),Z1280,Z1280⟩,⟨(R u44 (R u42 Z2148 42) 44),Z6219,(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R u42 Z2971 42),(R Z6991 u94 94),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4214 u20 20) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1395,Z5650,Z1395,Z1395⟩,⟨(R u42 Z2354 42),Z6442,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3166 127),Z7150,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4920 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u88 Z1649 88),Z5980,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2568 113),Z6572,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3318,Z7631,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1075,Z5125,Z1075,Z1075⟩,⟨(R u102 Z1969 102),(R Z6126 u94 94),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6818 u94 94),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3861,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1298,(R (R Z5274 u20 20) u84 84),Z1298,Z1298⟩,⟨(R Z2238 u108 108),Z6255,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3016 u106 106),(R Z7042 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4470,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5728,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2390,Z6482,Z2390,Z2390⟩,⟨Z3217,(R Z7227 u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z752 79),(R Z4968 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1787,Z6008,Z1787,Z1787⟩,⟨(R u49 Z2610 49),Z6614,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3376,Z7654,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),Z5152,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2061 104),Z6155,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2860,Z6845,Z2860,Z2860⟩⟩,⟨⟨(R u88 Z391 88),Z4018,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1323,(R (R Z5312 u20 20) u84 84),Z1323,Z1323⟩,⟨(R u44 (R u42 Z2256 42) 44),Z6302,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨Z3071,(R Z7096 u94 94),Z3071,Z3071⟩⟩,⟨⟨Z643,Z4724,Z643,Z643⟩,⟨(R Z1496 u94 94),Z5779,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2510 49),(R Z6518 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),Z7279,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z5001 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1821,Z6035,Z1821,Z1821⟩,⟨(R Z2670 u20 20),Z6664,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3464,(R Z7729 u94 94),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z889 u22 22),(R Z5046 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1871,Z6078,Z1871,Z1871⟩,⟨(R u113 Z2727 113),Z6711,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3765,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1248,(R (R Z5227 u20 20) u84 84),Z1248,Z1248⟩,⟨Z2135,Z6194,Z2135,Z2135⟩,⟨(R u49 Z2932 49),Z6899,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,Z5587,Z1364,Z1364⟩,⟨Z2339,Z6410,Z2339,Z2339⟩,⟨Z3124,(R Z7125 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z691,Z4855,Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5954,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6556,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),(R Z7578 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R (R Z5072 u20 20) u84 84),Z969,Z969⟩,⟨(R u102 Z1957 102),Z6104,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6742,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3823,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1286,(R (R Z5255 u20 20) u84 84),Z1286,Z1286⟩,⟨(R u44 (R u42 Z2152 42) 44),Z6227,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨Z2987,Z6997,Z2987,Z2987⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4234 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1401,Z5659,Z1401,Z1401⟩,⟨(R u42 Z2361 42),(R Z6450 u94 94),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3190,Z7168,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5986 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),Z6588,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3324,(R Z7635 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 Z1108 86),Z5130,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1990,Z6131,Z1990,Z1990⟩,⟨(R u63 Z2826 63),Z6825,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3873,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1302,(R (R Z5290 u20 20) u84 84),Z1302,Z1302⟩,⟨(R u44 (R u42 Z2244 42) 44),Z6263,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨(R u63 Z3030 63),(R Z7057 u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z576,Z4574,Z576,Z576⟩,⟨(R (R Z1445 u76 76) u84 84),Z5747,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6490,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3226 u94 94),Z7237,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4977 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1796,Z6018,Z1796,Z1796⟩,⟨(R u113 Z2624 113),Z6619,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3395,(R Z7688 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z152,Z3727,Z152,Z152⟩,⟨(R u88 Z1159 88),Z5168,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6160,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2886,Z6857,Z2886,Z2886⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1330,Z5519,Z1330,Z1330⟩,⟨(R u44 Z2260 44),Z6312,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u44 Z3087 44),Z7105,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4740 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1503,Z5823,Z1503,Z1503⟩,⟨(R u49 Z2518 49),(R Z6526 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),(R Z7321 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z794 79),(R Z5008 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1828,Z6040,Z1828,Z1828⟩,⟨Z2684,Z6672,Z2684,Z2684⟩,⟨Z3489,Z7744,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,Z7764,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5017 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1845 104),Z6054,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2696 u84 84),Z6695,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3739,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5189,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u104 Z2074 104),Z6168,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u88 Z2898 88),Z6880,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4092 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1338,Z5531,Z1338,Z1338⟩,⟨Z2300,Z6334,Z2300,Z2300⟩,⟨Z3106,Z7110,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4771 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1512,Z5834,Z1512,Z1512⟩,⟨(R u113 Z2528 113),Z6534,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R Z7350 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3557,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,(R Z5054 u76 76),Z934,Z934⟩,⟨Z1897,Z6088,Z1897,Z1897⟩,⟨(R u113 Z2739 113),Z6722,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1260,(R (R Z5234 u20 20) u84 84),Z1260,Z1260⟩,⟨(R u42 Z2141 42),Z6200,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u113 Z2952 113),Z6945,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z471,Z4186,Z471,Z471⟩,⟨Z1376,Z5605,Z1376,Z1376⟩,⟨Z2344,Z6416,Z2344,Z2344⟩,⟨(R u127 Z3152 127),Z7133,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z704,(R Z4908 u76 76),Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5960,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),Z6563,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3294 127),Z7591,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1046 u22 22),Z5105,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6112,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6754,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u86 Z285 86),Z3831,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1291,(R (R Z5264 u20 20) u84 84),Z1291,Z1291⟩,⟨Z2189,Z6234,Z2189,Z2189⟩,⟨Z3004,Z7015,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4246 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1413,Z5686,Z1413,Z1413⟩,⟨Z2377,Z6460,Z2377,Z2377⟩,⟨Z3197,Z7179,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5994,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2577 113),Z6596,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3351,(R Z7642 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5138,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u104 Z2010 104),Z6138,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2846 127),(R Z6835 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3880,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1307,(R (R Z5301 u20 20) u84 84),Z1307,Z1307⟩,⟨(R u44 Z2249 44),Z6282,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3050 127),Z7073,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4680,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1470,Z5763,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6498 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),(R Z7245 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4985 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1812,Z6026,Z1812,Z1812⟩,⟨(R u113 Z2636 113),Z6627,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3446,(R Z7695 u94 94),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3506,Z7768,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5031 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1851 104),Z6063,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2700,Z6700,Z2700,Z2700⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3756,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5212 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2099,Z6182,Z2099,Z2099⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6884,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4108 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z5541,Z1343,Z1343⟩,⟨Z2321,Z6344,Z2321,Z2321⟩,⟨Z3115,Z7116,Z3115,Z3115⟩⟩,⟨⟨Z679,(R (R Z4779 u20 20) u84 84),Z679,Z679⟩,⟨(R Z1521 u22 22),Z5859,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2532 113),Z6539,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),(R Z7441 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨Z960,(R (R Z5062 u20 20) u84 84),Z960,Z960⟩,⟨Z1911,Z6095,Z1911,Z1911⟩,⟨Z2750,Z6730,Z2750,Z2750⟩⟩,⟨⟨Z244,Z3799,Z244,Z244⟩,⟨Z1267,(R (R Z5239 u20 20) u84 84),Z1267,Z1267⟩,⟨(R u42 Z2145 42),Z6210,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u113 Z2958 113),Z6978,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z480,(R (R Z4210 u20 20) u84 84),Z480,Z480⟩,⟨Z1392,Z5630,Z1392,Z1392⟩,⟨(R u42 Z2349 42),Z6434,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3163 127),Z7143,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4913 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1627 u24 24),Z5968,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2549 49),Z6568,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3300 127),Z7611,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1053 86),Z5115,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6122,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 Z2796 102),Z6806,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u86 Z290 86),Z3849,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1295,(R (R Z5269 u20 20) u84 84),Z1295,Z1295⟩,⟨Z2230,Z6248,Z2230,Z2230⟩,⟨Z3013,Z7035,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z551 79),Z4356,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1424,Z5713,Z1424,Z1424⟩,⟨Z2384,Z6472,Z2384,Z2384⟩,⟨Z3209,Z7221,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z749 79),(R Z4962 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1762 u106 106),Z5999,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2597 49),Z6606,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3359,Z7649,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,Z5147,Z1141,Z1141⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6147,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2852 127),Z6840,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z364,(R (R Z3907 u20 20) u84 84),Z364,Z364⟩,⟨Z1317,(R (R Z5308 u20 20) u84 84),Z1317,Z1317⟩,⟨(R u44 (R u42 Z2253 42) 44),Z6291,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨(R u127 Z3061 127),Z7080,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4712,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1492,Z5775,Z1492,Z1492⟩,⟨(R u104 Z2495 104),(R Z6510 u94 94),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3248 127),Z7254,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4991 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,Z6031,Z1817,Z1817⟩,⟨Z2664,Z6660,Z2664,Z2664⟩,⟨Z3456,(R Z7720 u94 94),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,Z7851,(R u65 Z19 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R Z5043 u76 76),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1860,Z6068,Z1860,Z1860⟩,⟨(R u49 Z2713 49),Z6707,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3762,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,(R (R Z5223 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2131 u106 106),(R Z6190 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2921 49),(R Z6890 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4121 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z5562,Z1355,Z1355⟩,⟨Z2329,Z6404,Z2329,Z2329⟩,⟨(R Z3121 u108 108),(R Z7120 u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z688,Z4827,Z688,Z688⟩,⟨Z1553,Z5883,Z1553,Z1553⟩,⟨(R u113 Z2536 113),Z6548,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),Z7485,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z965 u84 84),(R (R Z5068 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6100,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2774 u38 38),(R Z6737 u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z268 u22 22),Z3814,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1282,(R (R Z5247 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u44 (R u42 Z2149 42) 44),Z6220,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u42 Z2977 42),Z6992,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4215 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1397,Z5653,Z1397,Z1397⟩,⟨(R u42 Z2355 42),Z6444,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3175,Z7151,Z3175,Z3175⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4922 u20 20) u76 76) u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u88 Z1650 88),Z5981,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2569 113),Z6580,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3319,Z7632,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z5126,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u102 Z1975 102),(R Z6127 u94 94),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2806,Z6819,Z2806,Z2806⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨Z1299,(R (R Z5275 u20 20) u84 84),Z1299,Z1299⟩,⟨(R Z2240 u108 108),Z6256,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3017 u106 106),Z7047,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z562 u76 76),Z4510,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1442 u84 84),Z5730,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u102 Z2394 102),Z6486,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3220,Z7228,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z753 79),(R Z4969 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1788,Z6014,Z1788,Z1788⟩,⟨(R u113 Z2621 113),Z6615,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3378,Z7674,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z139,Z3699,Z139,Z139⟩,⟨(R Z1154 u24 24),Z5153,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2063 104),Z6156,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2870,Z6846,Z2870,Z2870⟩⟩,⟨⟨(R u104 Z392 104),Z4030,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1324,Z5509,Z1324,Z1324⟩,⟨(R u44 (R u42 Z2257 42) 44),(R Z6306 u94 94),(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨Z3073,Z7097,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z645 79),Z4732,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1497 u94 94),Z5784,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2511 49),(R Z6519 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),Z7282,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z5002 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1822,Z6036,Z1822,Z1822⟩,⟨(R Z2671 u20 20),Z6666,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3465,(R Z7730 u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z907 86),(R Z5047 u76 76),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R Z1892 u38 38),Z6079,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2731 113),Z6712,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3767,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1254,(R (R Z5229 u20 20) u84 84),Z1254,Z1254⟩,⟨(R u44 (R u42 Z2137 42) 44),Z6195,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u113 Z2940 113),Z6900,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4146,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,Z5596,Z1369,Z1369⟩,⟨Z2340,Z6411,Z2340,Z2340⟩,⟨(R u63 Z3125 63),(R Z7126 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z693,Z4857,Z693,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5955,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6558,Z2541,Z2541⟩,⟨(R u63 Z3274 63),(R Z7584 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,Z5091,Z1023,Z1023⟩,⟨(R u102 Z1958 102),Z6106,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6746,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z276 86),Z3826,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1287,(R (R Z5257 u20 20) u84 84),Z1287,Z1287⟩,⟨(R u42 Z2153 42),Z6228,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z2992,Z6998,Z2992,Z2992⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4237 u20 20) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1404,Z5662,Z1404,Z1404⟩,⟨Z2364,(R Z6452 u94 94),Z2364,Z2364⟩,⟨Z3192,Z7169,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5988 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),Z6590,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3325,(R Z7637 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1109 86),Z5132,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R Z2001 u40 40),Z6132,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),Z6826,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3874,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1303,(R (R Z5291 u20 20) u84 84),Z1303,Z1303⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6270,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u63 Z3031 63),Z7066,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z579,Z4576,Z579,Z579⟩,⟨(R (R Z1446 u76 76) u84 84),Z5748,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6492,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3227 u94 94),(R Z7238 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4978 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1799,Z6019,Z1799,Z1799⟩,⟨(R u113 Z2632 113),Z6622,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,(R Z7689 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z159,Z3729,Z159,Z159⟩,⟨(R u88 Z1161 88),Z5171,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6162,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u104 Z2891 104),Z6862,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z406,(R (R (R Z4055 u20 20) u76 76) u84 84),Z406,Z406⟩,⟨Z1334,Z5520,Z1334,Z1334⟩,⟨(R u44 Z2261 44),Z6314,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u44 Z3091 44),Z7106,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4747 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1504,Z5824,Z1504,Z1504⟩,⟨(R u49 Z2524 49),(R Z6528 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3256 127),Z7331,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z810 u76 76),(R Z5009 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u44 Z1832 44),Z6042,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2687,Z6690,Z2687,Z2687⟩,⟨Z3491,Z7747,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z7765,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5019 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1847,(R Z6058 u94 94),Z1847,Z1847⟩,⟨(R Z2697 u84 84),Z6696,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R Z189 u76 76),Z3742,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5209 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u104 Z2081 104),Z6170,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6881,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4098 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1339 u94 94),Z5532,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2304,Z6336,Z2304,Z2304⟩,⟨Z3108,Z7112,Z3108,Z3108⟩⟩,⟨⟨Z669,(R (R Z4772 u20 20) u84 84),Z669,Z669⟩,⟨Z1513,Z5853,Z1513,Z1513⟩,⟨(R u113 Z2529 113),Z6535,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),Z7422,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3559,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R (R Z5059 u20 20) u84 84),Z935,Z935⟩,⟨(R u102 Z1899 102),Z6090,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2743 113),Z6725,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3793,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1262,(R (R Z5235 u20 20) u84 84),Z1262,Z1262⟩,⟨(R u42 Z2142 42),Z6202,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u113 Z2953 113),Z6961,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4194 u20 20) u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1388,Z5606,Z1388,Z1388⟩,⟨Z2345,Z6418,Z2345,Z2345⟩,⟨(R u127 Z3153 127),Z7135,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z708,(R Z4909 u76 76),Z708,Z708⟩,⟨Z1606,Z5962,Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z6564,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3295 127),Z7593,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1048 u22 22),Z5111,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6118,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u102 Z2793 102),Z6761,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u86 Z287 86),Z3832,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1292,(R (R Z5265 u20 20) u84 84),Z1292,Z1292⟩,⟨(R u44 Z2191 44),Z6242,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3006,Z7026,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4249 u20 20) u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1416 u20 20),Z5694,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2378,Z6462,Z2378,Z2378⟩,⟨Z3200,Z7215,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5995,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,Z6598,Z2594,Z2594⟩,⟨Z3352,Z7643,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3663,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1121 86),Z5140,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u104 Z2013 104),Z6139,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2847 127),(R Z6836 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,Z3881,Z349,Z349⟩,⟨Z1308,(R (R Z5303 u20 20) u84 84),Z1308,Z1308⟩,⟨(R u44 Z2250 44),Z6286,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3051 127),Z7074,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z618,Z4688,Z618,Z618⟩,⟨Z1471,Z5764,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6500 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3239 63),(R Z7246 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4987 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1813,Z6027,Z1813,Z1813⟩,⟨Z2645,Z6628,Z2645,Z2645⟩,⟨Z3451,(R Z7696 u94 94),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3517,Z7839,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5032 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1854,Z6064,Z1854,Z1854⟩,⟨(R u49 Z2701 49),Z6702,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3758,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5218 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2109,Z6184,Z2109,Z2109⟩,⟨Z2912,Z6886,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),(R Z4112 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1345,Z5545,Z1345,Z1345⟩,⟨Z2326,Z6346,Z2326,Z2326⟩,⟨(R Z3118 u108 108),Z7117,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z682,(R (R Z4780 u20 20) u84 84),Z682,Z682⟩,⟨(R Z1522 u22 22),Z5864,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2533 113),Z6540,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),Z7447,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,(R (R Z5063 u20 20) u84 84),Z961,Z961⟩,⟨Z1923,Z6096,Z1923,Z1923⟩,⟨Z2753,Z6733,Z2753,Z2753⟩⟩,⟨⟨Z247,Z3800,Z247,Z247⟩,⟨Z1268,(R (R Z5243 u20 20) u84 84),Z1268,Z1268⟩,⟨(R u42 Z2146 42),Z6212,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z2961,(R Z6982 u94 94),Z2961,Z2961⟩⟩,⟨⟨Z491,(R (R Z4212 u20 20) u84 84),Z491,Z491⟩,⟨Z1393,Z5631,Z1393,Z1393⟩,⟨Z2351,Z6436,Z2351,Z2351⟩,⟨(R u127 Z3164 127),Z7144,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z719,(R Z4915 u76 76),Z719,Z719⟩,⟨(R Z1630 u24 24),Z5970,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2550 49),Z6570,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3316,Z7622,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1057 86),Z5116,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u102 Z1967 102),Z6124,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u86 Z2797 86),Z6808,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u102 Z291 102),Z3854,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1296,(R (R Z5271 u20 20) u84 84),Z1296,Z1296⟩,⟨(R Z2236 u108 108),(R Z6250 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3014 u106 106),Z7040,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z555 79),Z4364,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1427,Z5716,Z1427,Z1427⟩,⟨(R u102 Z2388 102),Z6478,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3214,Z7223,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z750 79),(R Z4966 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,Z6000,Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z6607,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3372,Z7650,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1142,Z5149,Z1142,Z1142⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6148,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2855,Z6842,Z2855,Z2855⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3978,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1318,(R (R Z5309 u20 20) u84 84),Z1318,Z1318⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6292,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R u127 Z3062 127),Z7081,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4716,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1494 u94 94),Z5777,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2503 u108 108),(R Z6511 u94 94),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3249 127),Z7255,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4996 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1818,Z6032,Z1818,Z1818⟩,⟨Z2668,Z6662,Z2668,Z2668⟩,⟨Z3458,(R Z7722 u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,Z7852,(R u65 Z20 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5044 u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z1863 104),Z6070,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2718 49),Z6708,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3763,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1236,(R (R Z5224 u20 20) u84 84),Z1236,Z1236⟩,⟨(R Z2133 u106 106),(R Z6191 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2927 49),Z6891,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4122 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,Z5573,Z1356,Z1356⟩,⟨Z2331,(R Z6406 u94 94),Z2331,Z2331⟩,⟨(R Z3122 u108 108),(R Z7122 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z689,Z4836,Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5891,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6554,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),(R Z7567 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R (R Z5069 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6102,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2775 u22 22),Z6738,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3816,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1283,(R (R Z5248 u20 20) u84 84),Z1283,Z1283⟩,⟨(R u44 (R u42 Z2150 42) 44),Z6222,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R u42 Z2981 42),Z6993,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4222 u20 20) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1398,Z5655,Z1398,Z1398⟩,⟨Z2358,Z6446,Z2358,Z2358⟩,⟨Z3177,Z7159,Z3177,Z3177⟩⟩,⟨⟨(R Z723 u94 94),(R (R (R Z4923 u20 20) u76 76) u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1655 u94 94),Z5982,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2570 113),Z6586,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,(R Z7633 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z87,Z3639,Z87,Z87⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5127,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1977,(R Z6128 u94 94),Z1977,Z1977⟩,⟨(R u63 Z2814 63),Z6820,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3866,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1300,(R (R Z5276 u20 20) u84 84),Z1300,Z1300⟩,⟨Z2241,Z6260,Z2241,Z2241⟩,⟨Z3018,Z7049,Z3018,Z3018⟩⟩,⟨⟨Z567,Z4550,Z567,Z567⟩,⟨(R Z1443 u76 76),Z5731,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2397 u106 106),Z6487,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3224,Z7234,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z754 79),(R Z4973 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1789,Z6015,Z1789,Z1789⟩,⟨(R u113 Z2622 113),Z6616,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3380,Z7677,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3701,Z141,Z141⟩,⟨(R u88 Z1156 88),Z5156,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6158,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6847,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4046,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1328,Z5510,Z1328,Z1328⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6310,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R u44 Z3085 44),Z7103,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,Z5785,Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R Z6521 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),Z7289,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z5004 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 Z1826 44),Z6038,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2678,Z6668,Z2678,Z2678⟩,⟨Z3467,(R Z7731 u94 94),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z908 86),(R Z5051 u76 76),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1893 u38 38),Z6080,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2732 113),Z6714,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1256,(R (R Z5231 u20 20) u84 84),Z1256,Z1256⟩,⟨(R u44 (R u42 Z2138 42) 44),Z6196,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u113 Z2943 113),(R Z6906 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z455,Z4147,Z455,Z455⟩,⟨Z1370,Z5597,Z1370,Z1370⟩,⟨Z2341,Z6412,Z2341,Z2341⟩,⟨(R u63 Z3127 63),(R Z7127 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z694,Z4879,Z694,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5956,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),Z6559,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),(R Z7585 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3604,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1038,Z5102,Z1038,Z1038⟩,⟨(R u102 Z1959 102),Z6108,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6747,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z281 86),Z3828,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1288,(R (R Z5258 u20 20) u84 84),Z1288,Z1288⟩,⟨(R u42 Z2154 42),Z6230,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z2995,Z6999,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4238 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1406,Z5671,Z1406,Z1406⟩,⟨(R u42 Z2367 42),Z6454,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3194,Z7170,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5990,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2574 113),Z6591,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3326,(R Z7639 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1112 86),Z5133,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2002 u40 40),Z6134,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),Z6827,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1304,(R (R Z5298 u20 20) u84 84),Z1304,Z1304⟩,⟨(R u44 (R u42 Z2246 42) 44),Z6272,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u63 Z3037 63),Z7070,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4584,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1447,Z5749,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6494 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3228 u94 94),(R Z7239 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4979 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,Z6022,Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z6623,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3399,(R Z7691 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3730,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1162 88),Z5179,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6163,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u88 Z2892 88),Z6872,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4072 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1335 u94 94),Z5521,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u44 Z2262 44),Z6316,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3093,(R Z7107 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z657 79),(R Z4749 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,Z5827,Z1506,Z1506⟩,⟨(R u113 Z2525 113),(R Z6530 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),Z7333,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z811,(R Z5010 u76 76),Z811,Z811⟩,⟨(R u44 Z1833 44),Z6044,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2690,Z6691,Z2690,Z2690⟩,⟨Z3493,Z7755,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,Z7766,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5020 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1848,(R Z6060 u94 94),Z1848,Z1848⟩,⟨(R Z2698 u84 84),Z6698,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R Z190 u84 84),Z3746,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5210 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2083,Z6172,Z2083,Z2083⟩,⟨(R u104 Z2902 104),Z6882,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4100 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1340 u94 94),Z5538,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2318,Z6338,Z2318,Z2318⟩,⟨Z3110,Z7114,Z3110,Z3110⟩⟩,⟨⟨Z671,(R (R Z4773 u20 20) u84 84),Z671,Z671⟩,⟨Z1516,Z5857,Z1516,Z1516⟩,⟨(R u113 Z2530 113),Z6536,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3262 127),(R Z7423 u94 94),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3560,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R (R Z5060 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1905 102),Z6091,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2744 113),Z6727,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3794,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1264,(R (R Z5236 u20 20) u84 84),Z1264,Z1264⟩,⟨(R u42 Z2143 42),Z6203,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u113 Z2955 113),Z6970,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4198 u20 20) u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1389,Z5607,Z1389,Z1389⟩,⟨Z2347,Z6426,Z2347,Z2347⟩,⟨(R u127 Z3154 127),Z7136,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z710,(R Z4910 u76 76),Z710,Z710⟩,⟨Z1618,Z5964,Z1618,Z1618⟩,⟨(R u49 Z2547 49),Z6566,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3296 127),Z7596,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1051 86),Z5112,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6119,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u86 Z2794 86),Z6767,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u102 Z288 102),Z3842,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1293,(R (R Z5266 u20 20) u84 84),Z1293,Z1293⟩,⟨Z2205,Z6244,Z2205,Z2205⟩,⟨Z3009,Z7031,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4250 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1418 u20 20),Z5701,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u102 Z2382 102),Z6463,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3201,(R Z7216 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,Z5996,Z1712,Z1712⟩,⟨(R u49 Z2595 49),Z6599,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3353,Z7646,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5142,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2029,Z6140,Z2029,Z2029⟩,⟨(R u127 Z2849 127),(R Z6838 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z3885,Z353,Z353⟩,⟨Z1311,(R (R Z5304 u20 20) u84 84),Z1311,Z1311⟩,⟨(R u44 Z2251 44),Z6288,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3056 127),Z7078,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4696,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1490,Z5767,Z1490,Z1490⟩,⟨Z2454,(R Z6502 u94 94),Z2454,Z2454⟩,⟨(R u63 Z3241 63),(R Z7247 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4988 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1814,Z6028,Z1814,Z1814⟩,⟨Z2647,Z6658,Z2647,Z2647⟩,⟨Z3452,(R Z7702 u94 94),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,Z7842,(R u1 Z12 1)⟩,⟨Z864,(R Z5034 u76 76),Z864,Z864⟩,⟨(R u104 Z1856 104),Z6066,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2706 49),Z6703,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z194,Z3759,Z194,Z194⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5221 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2121,Z6186,Z2121,Z2121⟩,⟨(R u49 Z2914 49),Z6888,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4116 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,Z5547,Z1349,Z1349⟩,⟨Z2327,Z6347,Z2327,Z2327⟩,⟨Z3119,(R Z7118 u94 94),Z3119,Z3119⟩⟩,⟨⟨Z683,(R (R Z4781 u20 20) u84 84),Z683,Z683⟩,⟨(R Z1525 u22 22),Z5865,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2534 113),Z6546,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),Z7449,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z963,(R (R Z5065 u20 20) u84 84),Z963,Z963⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6098,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2755,Z6735,Z2755,Z2755⟩⟩,⟨⟨Z249,Z3810,Z249,Z249⟩,⟨Z1273,(R (R Z5245 u20 20) u84 84),Z1273,Z1273⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6218,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨Z2965,(R Z6989 u94 94),Z2965,Z2965⟩⟩,⟨⟨Z502,(R (R Z4213 u20 20) u84 84),Z502,Z502⟩,⟨Z1394,Z5648,Z1394,Z1394⟩,⟨Z2352,Z6438,Z2352,Z2352⟩,⟨(R u127 Z3165 127),Z7149,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4917 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1631 u24 24),Z5978,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2551 49),Z6571,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3317,Z7629,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1058 86),Z5119,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u102 Z1968 102),(R Z6125 u94 94),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6817,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3860,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1297,(R (R Z5273 u20 20) u84 84),Z1297,Z1297⟩,⟨(R Z2237 u108 108),Z6254,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3015 u106 106),Z7041,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4464,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1433,Z5726,Z1433,Z1433⟩,⟨(R u102 Z2389 102),Z6480,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3215,Z7226,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z751 79),(R Z4967 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1786,Z6006,Z1786,Z1786⟩,⟨(R u49 Z2609 49),Z6608,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3375,Z7651,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1151 u24 24),Z5151,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6154,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2859,Z6844,Z2859,Z2859⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z3982 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1322,(R (R Z5311 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6298,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R u127 Z3063 127),Z7095,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4720,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1495 u94 94),Z5778,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2509 49),(R Z6512 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),Z7256,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4998 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u44 Z1820 44),Z6034,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2669 u20 20),Z6663,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3460,(R Z7727 u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z888 u20 20),(R Z5045 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1868 u108 108),Z6071,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2719 49),Z6710,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3764,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1239,(R (R Z5225 u20 20) u84 84),Z1239,Z1239⟩,⟨(R Z2134 u106 106),(R Z6192 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2930 49),Z6893,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4123 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1362,Z5583,Z1362,Z1362⟩,⟨Z2338,(R Z6408 u94 94),Z2338,Z2338⟩,⟨(R Z3123 u108 108),(R Z7124 u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z690,Z4844,Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5915,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6555,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),Z7577,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R (R Z5070 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1955 102),Z6103,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6739,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3817,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1285,(R (R Z5254 u20 20) u84 84),Z1285,Z1285⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6226,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u42 Z2984 42),Z6995,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4230 u20 20) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1400,Z5657,Z1400,Z1400⟩,⟨(R u42 Z2360 42),Z6448,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3186,Z7162,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5984,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2571 113),Z6587,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3321,(R Z7634 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5128,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1989,Z6130,Z1989,Z1989⟩,⟨(R u63 Z2815 63),Z6821,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3868,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1301,(R (R Z5288 u20 20) u84 84),Z1301,Z1301⟩,⟨(R u44 (R u42 Z2243 42) 44),Z6262,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u63 Z3025 63),Z7052,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u44 Z574 44),Z4568,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5739,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6488,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3225 u94 94),Z7236,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4975 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1791,Z6016,Z1791,Z1791⟩,⟨(R u113 Z2623 113),Z6618,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3392,Z7684,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z146,Z3725,Z146,Z146⟩,⟨(R u88 Z1158 88),Z5166,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6159,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6853,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R (R Z4053 u20 20) u76 76) u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1329,Z5517,Z1329,Z1329⟩,⟨(R u44 Z2259 44),Z6311,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3086,Z7104,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z647 79),(R Z4738 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1501,Z5788,Z1501,Z1501⟩,⟨(R u49 Z2515 49),(R Z6522 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z7292,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z5006 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u44 Z1827 44),Z6039,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2681,Z6670,Z2681,Z2681⟩,⟨Z3488,Z7738,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z914 u84 84),(R Z5052 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1894 u38 38),Z6086,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2733 113),Z6719,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3771,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1257,(R (R Z5232 u20 20) u84 84),Z1257,Z1257⟩,⟨(R u44 (R u42 Z2139 42) 44),Z6198,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u113 Z2946 113),Z6907,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,Z4168,Z459,Z459⟩,⟨Z1371,Z5600,Z1371,Z1371⟩,⟨Z2342,Z6414,Z2342,Z2342⟩,⟨(R u63 Z3128 63),Z7128,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z695,(R (R (R Z4904 u20 20) u76 76) u84 84),Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5958,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z6560,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),(R Z7586 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1044 u22 22),Z5103,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u102 Z1960 102),Z6110,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2787 102),Z6752,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3829,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1289,(R (R Z5260 u20 20) u84 84),Z1289,Z1289⟩,⟨(R u42 Z2155 42),Z6231,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z2998,Z7000,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4239 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1407,Z5681,Z1407,Z1407⟩,⟨(R Z2372 u38 38),Z6455,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3195,Z7171,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5991,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z6594,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3327,(R Z7640 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z5134,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u104 Z2004 104),Z6135,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2840 127),(R Z6829 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3878,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1305,(R (R Z5299 u20 20) u84 84),Z1305,Z1305⟩,⟨(R u44 Z2247 44),Z6278,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3045 127),(R Z7071 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4636,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1452,Z5750,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6495 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3229 u94 94),(R Z7242 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4980 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1809,Z6023,Z1809,Z1809⟩,⟨(R u113 Z2634 113),Z6624,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3415,(R Z7693 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3733,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1165 88),Z5183,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6164,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6873,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4078 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1336 u94 94),Z5522,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u44 Z2267 44),Z6318,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3099,Z7108,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4751 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,Z5828,Z1507,Z1507⟩,⟨(R u113 Z2526 113),(R Z6531 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),Z7337,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5011 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1834,Z6050,Z1834,Z1834⟩,⟨Z2694,Z6692,Z2694,Z2694⟩,⟨Z3495,Z7757,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28519 ok28519)
