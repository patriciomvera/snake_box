import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s30523 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 8707908146763358076998) (lf 57349)) (node (lf 15100813469) (lf 917520) (lf 15100813469) (lf 15100813469)) (node (lf 1522279351986053138) (lf 981897974504865868) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 16712130743) (lf 1044916484389896200) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624254603) (lf 878301993096364056) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 9150512885654113337368) (lf 16308953267) (lf 16308953267)) (node (lf 138003542139083) (lf 93464864047112) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980484285) (lf 8117234002149041668108) (lf 16980484285) (lf 16980484285))) (node (node (lf 10537312389) (lf 102265520652346) (lf 10537312389) (lf 10537312389)) (node (lf 138001260109995) (lf 12214255662) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 1062930883168428052) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 7969822183543728963604) (lf 3375377) (lf 3375377))) (node (node (lf 33537319477269) (lf 1135030262339436640) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466154191170060422) (lf 12482773050) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250187) (lf 972878680957845560) (lf 16846250187) (lf 16846250187)) (node (lf 3408193) (lf 1062970465587003428) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 9297861658262689251352) (lf 1368103) (lf 1368103)) (node (lf 119311441748119) (lf 1117015860944044108) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445145505848) (lf 828755793682972680) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9887797112474035109892) (lf 1116999920173121560) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 65424767508531) (lf 85766202310684) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718605853) (lf 127550328922120) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 7305712370893166362636) (lf 2105583) (lf 2105583))) (node (node (lf 12282159239) (lf 1597504) (lf 12282159239) (lf 12282159239)) (node (lf 1548475) (lf 13825065006) (lf 1548475) (lf 1548475)) (node (lf 7047258149) (lf 118760074313764) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 8707836061681529323540) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682645) (lf 1134990677302771728) (lf 121506840682645) (lf 121506840682645)) (node (lf 15638143177) (lf 1135009369001164858) (lf 15638143177) (lf 15638143177)) (node (lf 7584211047) (lf 909835982755938374) (lf 7584211047) (lf 7584211047)) (node (lf 3293511) (lf 8560136024794692288562) (lf 3293511) (lf 3293511)))) (node (node (node (lf 303109) (lf 1597475) (lf 303109) (lf 303109)) (node (lf 10994736881380318601250) (lf 837753097870065688) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 48934106505241) (lf 14630649946) (lf 48934106505241) (lf 48934106505241)) (node (lf 8389615675) (lf 909828284765110280) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224988445433233416) (lf 1008892084880695324) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651826838) (lf 9150422815860589019164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297944732) (lf 909804095509356556) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034785) (lf 8117459182130410602508) (lf 8658034785) (lf 8658034785))) (node (node (lf 119307280507029) (lf 1335372) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564855) (lf 927841584031465526) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 972882534013272102) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 909824986230177828) (lf 3227943) (lf 3227943))) (node (node (lf 221207) (lf 900819985864507408) (lf 221207) (lf 221207)) (node (lf 1053955576127045770) (lf 1117005965339246656) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200706664) (lf 972892981051457618) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3424599) (lf 8117477220718175928376) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13745036271623) (lf 1335312) (lf 13745036271623) (lf 13745036271623)) (node (lf 25841409253391) (lf 900803493458673688) (lf 25841409253391) (lf 25841409253391)) (node (lf 136904298930377) (lf 9298276029010826690656) (lf 136904298930377) (lf 136904298930377)) (node (lf 68727732019261) (lf 972888576092618760) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12013756563) (lf 878304194132918326) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297241) (lf 85769423781916) (lf 136901614297241) (lf 136901614297241)) (node (lf 141302345474265) (lf 747678908379611156) (lf 141302345474265) (lf 141302345474265)) (node (lf 3318163) (lf 765693303332306964) (lf 3318163) (lf 3318163))) (node (node (lf 3959644179) (lf 917539) (lf 3959644179) (lf 3959644179)) (node (lf 47834058006599) (lf 1135007169977614390) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257865) (lf 891810589130145842) (lf 15638257865) (lf 15638257865)) (node (lf 3326259) (lf 972880879511109668) (lf 3326259) (lf 3326259))) (node (node (lf 1564823) (lf 136347495432208) (lf 1564823) (lf 1564823)) (node (lf 16040714443) (lf 1135043453861691456) (lf 16040714443) (lf 16040714443)) (node (lf 2072819) (lf 76968229961736) (lf 2072819) (lf 2072819)) (node (lf 3408225) (lf 8117477222917199183932) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155655) (lf 3375473) (lf 8707836091368343273546) (lf 155655)) (node (lf 303139) (lf 1008923970718318608) (lf 303139) (lf 303139)) (node (lf 120410953375891) (lf 14630469708) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 97859890610184) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624369291) (lf 107212584779800) (lf 13624369291) (lf 13624369291)) (node (lf 1515699) (lf 136349643374616) (lf 1515699) (lf 1515699)) (node (lf 138003407790235) (lf 105015977410568) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056891) (lf 801717702841630732) (lf 1056891) (lf 1056891))) (node (node (lf 5838675991) (lf 12483584058) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 12482723886) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 105015306240036) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 7453331363877431509012) (lf 3522833) (lf 3522833))) (node (node (lf 51131384569869) (lf 138549404860528) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047028807) (lf 1135009369000771642) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 1044936275599810616) (lf 1941613) (lf 1941613)) (node (lf 3522881) (lf 7969822193439333613606) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 10847144912192639614982) (lf 963853888912736280) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118211661586583) (lf 1135043453861691468) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456473) (lf 990885382684229640) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85771370446980) (lf 878301993364799516) (lf 85771370446980) (lf 85771370446980)) (node (lf 30239992635415) (lf 6863008536317934354460) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718491165) (lf 666609717040283660) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056383) (lf 7969822179145682452492) (lf 2056383) (lf 2056383))) (node (node (lf 1253401) (lf 10939662400) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 917550) (lf 16980091067) (lf 16980091067)) (node (lf 15906709733) (lf 127556167467044) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 891803990382395428) (lf 3440927) (lf 3440927))) (node (node (lf 121506572181645) (lf 900805692213133328) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829040082955) (lf 981894675969933376) (lf 58829040082955) (lf 58829040082955)) (node (lf 7449960495) (lf 990900776048754758) (lf 7449960495) (lf 7449960495)) (node (lf 3260747) (lf 8707908135768241799218) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1006706695) (lf 107212852920336) (lf 1006706695) (lf 1006706695)) (node (lf 15771984011) (lf 9150422813661565763608) (lf 15771984011) (lf 15771984011)) (node (lf 66526963769369) (lf 136354475212896) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599027) (lf 1044936275599491080) (lf 16980599027) (lf 16980599027))) (node (node (lf 1204243) (lf 1134996726765027356) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 10469507100) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 945832893937762316) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 7969903243938975268876) (lf 8657838145) (lf 8657838145))) (node (node (lf 119309428072601) (lf 136350381572172) (lf 119309428072601) (lf 119309428072601)) (node (lf 96718788228421268288241696) (lf 1008906378532094006) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 1062954526560845862) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 1044932977064558628) (lf 3309867) (lf 3309867))) (node (node (lf 778263) (lf 1116992771199516688) (lf 778263) (lf 778263)) (node (lf 7315497035) (lf 15033172032) (lf 7315497035) (lf 7315497035)) (node (lf 7718199347) (lf 1062964968028889170) (lf 7718199347) (lf 7718199347)) (node (lf 3211609) (lf 8707836081472738623544) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9740205138888510980100) (lf 119857706909712) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142328850567594852366) (lf 8043681219631762702360) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1117015867454570696) (lf 105014501302310) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 14020102025499227553852) (lf 990907372917112840) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1220629) (lf 107214598144054) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 119857237147676) (lf 16711622809) (lf 16711622809)) (node (lf 17248821465) (lf 860290892853379092) (lf 17248821465) (lf 17248821465)) (node (lf 3178761) (lf 891794094777729044) (lf 3178761) (lf 3178761))) (node (node (lf 10537361555) (lf 16912769148) (lf 10537361555) (lf 10537361555)) (node (lf 12027736550504451858438) (lf 123157516910646) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1117020816129425608) (lf 972875382422962226) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211577) (lf 972886377069330468) (lf 3211577) (lf 3211577))) (node (node (lf 1318945) (lf 1117002666804314128) (lf 1318945) (lf 1318945)) (node (lf 131405532717255) (lf 109958679593032) (lf 131405532717255) (lf 131405532717255)) (node (lf 2072805) (lf 891789696731021320) (lf 2072805) (lf 2072805)) (node (lf 3514795) (lf 8117540273311982485564) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 8707908153360427843666) (lf 1138821)) (node (lf 1368227) (lf 6715317487938654404632) (lf 1368227) (lf 1368227)) (node (lf 1089990970752647314) (lf 16912449612) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440295513) (lf 111055640756232) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 15944059559947) (lf 13087473688) (lf 15944059559947) (lf 15944059559947)) (node (lf 12685090965) (lf 1008889886931681304) (lf 12685090965) (lf 12685090965)) (node (lf 9224371956933029609626) (lf 111063492804616) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 909804095509135372) (lf 1007727) (lf 1007727))) (node (node (lf 5838659591) (lf 102265521045562) (lf 5838659591) (lf 5838659591)) (node (lf 35738222026781) (lf 123151745286190) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 105015977410596) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 8707709960891962720276) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280076) (lf 819738698689216528) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259986953) (lf 12482871354) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429734148749317144652) (lf 909832140706365500) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3227973) (lf 8707755006783841157158) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 819738699360550936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9076798002144061571222) (lf 136353267253326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712016089) (lf 846774590507466760) (lf 16712016089) (lf 16712016089))) (node (node (lf 5301739535) (lf 900827138327379996) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 100066027552796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218715) (lf 747674510333100044) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958079) (lf 7305757406889440149516) (lf 1958079) (lf 1958079))) (node (node (lf 48929945329673) (lf 109962102145096) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091037) (lf 1117010363385823278) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 129749620613156) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 801734195516096548) (lf 3178789) (lf 3178789))) (node (node (lf 8117288054694580748428) (lf 1116978477548142608) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175328513094859710474) (lf 622656) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 131407344877774) (lf 1062958370959122502) (lf 131407344877774) (lf 131407344877774)) (node (lf 3408207) (lf 7969840217733447778360) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617434119) (lf 102265520603152) (lf 2617434119) (lf 2617434119)) (node (lf 1941675) (lf 927825091357048856) (lf 1941675) (lf 1941675)) (node (lf 12691900407449987498008) (lf 138555109113976) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16846315739) (lf 972880879511109640) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422773267) (lf 13086851118) (lf 3422773267) (lf 3422773267)) (node (lf 1405189058732695606) (lf 1134992876326354972) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1827031) (lf 990868890211549196) (lf 1827031) (lf 1827031)) (node (lf 141304157634784) (lf 8707809035685718540300) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 972878684850667668) (lf 113260637323342) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1663171) (lf 900819986133090358) (lf 1663171) (lf 1663171)) (node (lf 62129454227529) (lf 891806191083634730) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457327) (lf 909828284765110308) (lf 3457327) (lf 3457327))) (node (node (lf 1319063) (lf 12482723856) (lf 1319063) (lf 1319063)) (node (lf 59928551710733) (lf 1135024762163740736) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990835) (lf 1062968272133914712) (lf 1990835) (lf 1990835)) (node (lf 3391835) (lf 7453376421863937851452) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2885787659) (lf 10939662352) (lf 2885787659) (lf 2885787659)) (node (lf 63225878470707) (lf 927825091357147160) (lf 63225878470707) (lf 63225878470707)) (node (lf 1117015867454455960) (lf 76972189384712) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16980599005) (lf 1044956066809085960) (lf 16980599005) (lf 16980599005))) (node (node (lf 1243008891927830546) (lf 981891933365026870) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 67624059232307) (lf 138548935098396) (lf 67624059232307) (lf 67624059232307)) (node (lf 876645) (lf 909808494965243924) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 990873288056274964) (lf 3326217) (lf 3326217))) (node (node (lf 12550627475) (lf 117658683834454) (lf 12550627475) (lf 12550627475)) (node (lf 113812943986823) (lf 8265123229802647207990) (lf 113812943986823) (lf 113812943986823)) (node (lf 7181262891) (lf 1062954527366152242) (lf 7181262891) (lf 7181262891)) (node (lf 3473723) (lf 990902974870536228) (lf 3473723) (lf 3473723))) (node (node (lf 6509830173) (lf 123151745384464) (lf 6509830173) (lf 6509830173)) (node (lf 15034073288) (lf 123158724870216) (lf 15034073288) (lf 15034073288)) (node (lf 8121147447) (lf 1044912086343319560) (lf 8121147447) (lf 8121147447)) (node (lf 3309923) (lf 8707854098070271393852) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 160535408844834) (lf 7600761203478323494936) (lf 160535408844834) (lf 160535408844834)) (node (lf 103367511432038939215151126) (lf 1117010363385823308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710259417176) (lf 127550328438792) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 42333143965709) (lf 1008913529116033048) (lf 42333143965709) (lf 42333143965709)) (node (lf 103366442500244) (lf 1134990677303492632) (lf 103366442500244) (lf 103366442500244)) (node (lf 68725987057755) (lf 118753631862792) (lf 68725987057755) (lf 68725987057755)) (node (lf 909407) (lf 1044912086343516172) (lf 909407) (lf 909407))) (node (node (lf 12282175639) (lf 10939367488) (lf 12282175639) (lf 12282175639)) (node (lf 1423172670715281436) (lf 109956263641134) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 8929278100447367282850) (lf 111063492804644) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473689) (lf 7969903248337021779988) (lf 3473689) (lf 3473689))) (node (node (lf 121506572230805) (lf 10200743952) (lf 121506572230805) (lf 121506572230805)) (node (lf 57730333745161) (lf 12483166266) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980484331) (lf 990896933999181884) (lf 16980484331) (lf 16980484331)) (node (lf 3162439) (lf 8560181056392919564330) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 15570763942) (lf 100065759117336) (lf 15570763942) (lf 15570763942)) (node (lf 53332287348809) (lf 123159664394326) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956054201) (lf 1044932977064558600) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 13892706443) (lf 10940022812) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418967) (lf 7379535384781250838556) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553499295962) (lf 860288693293219852) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658067569) (lf 8707709956493916209164) (lf 8658067569) (lf 8658067569))) (node (node (lf 84626873552489231146975240) (lf 981894683016511560) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516155) (lf 7379535399074901999670) (lf 516155) (lf 516155)) (node (lf 7986798631) (lf 860290894061338662) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 972870983906312228) (lf 3309861) (lf 3309861))) (node (node (lf 8117414157133615890572) (lf 376848) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 120410416439435) (lf 136347495530560) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242088) (lf 1044946177043005514) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162451) (lf 7969885253729721565240) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208417415) (lf 109964249595920) (lf 11208417415) (lf 11208417415)) (node (lf 1941693) (lf 1008889885857677336) (lf 1941693) (lf 1941693)) (node (lf 123709622509721) (lf 1117010363386036310) (lf 123709622509721) (lf 123709622509721)) (node (lf 16846119099) (lf 972886377069330440) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013707411) (lf 117660831105070) (lf 12013707411) (lf 12013707411)) (node (lf 12416639129) (lf 9298059818845317169180) (lf 12416639129) (lf 12416639129)) (node (lf 106390194929471084095537184) (lf 1062926485121916940) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3219847) (lf 8560280119092047478796) (lf 3219847) (lf 3219847))) (node (node (lf 1946378259) (lf 14362894422) (lf 1946378259) (lf 1946378259)) (node (lf 1459221259950292996) (lf 9298059833138968330294) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 13282196222757368004680) (lf 1044940128319766570) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195187) (lf 1044936275599491108) (lf 3195187) (lf 3195187))) (node (node (lf 1269903) (lf 5100797968) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 1117015860944044096) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 1062970465587028060) (lf 16846315699) (lf 16846315699)) (node (lf 3277149) (lf 8560181066288524214332) (lf 3277149) (lf 3277149)))) (node (node (node (lf 80396297311661228071944203) (lf 138551552344080) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11289920815357025861650) (lf 83570400526360) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357895706) (lf 6375637000) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050845) (lf 6789068428839538032652) (lf 17249050845) (lf 17249050845))) (node (node (lf 10268876947) (lf 107214598438966) (lf 10268876947) (lf 10268876947)) (node (lf 67623924949035) (lf 1116978477548830748) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 990873288258060308) (lf 942187) (lf 942187)) (node (lf 3195149) (lf 7969741118750436147220) (lf 3195149) (lf 3195149))) (node (node (lf 14698373275) (lf 123156241973344) (lf 14698373275) (lf 14698373275)) (node (lf 127007486173319) (lf 1116992771199991862) (lf 127007486173319) (lf 127007486173319)) (node (lf 15906726091) (lf 891813887665029176) (lf 15906726091) (lf 15906726091)) (node (lf 3309885) (lf 990910671452045348) (lf 3309885) (lf 3309885))) (node (node (lf 4362346513) (lf 981897974504865808) (lf 4362346513) (lf 4362346513)) (node (lf 1835208) (lf 8043744296414825070664) (lf 1835208) (lf 1835208)) (node (lf 7986667575) (lf 846758097832804360) (lf 7986667575) (lf 7986667575)) (node (lf 3309929) (lf 8117540278809540624454) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 90117) (lf 3309933) (lf 8707809069770579001418) (lf 90117)) (node (lf 15100813465) (lf 16643981328) (lf 15100813465) (lf 15100813465)) (node (lf 1522279352254488594) (lf 1008919572671742028) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 16577880279) (lf 1062930883167813640) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476787339) (lf 837759151089598488) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 117657945423896) (lf 12550824083) (lf 12550824083)) (node (lf 121510733373595) (lf 105015306240008) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980353213) (lf 8559955859918876213260) (lf 16980353213) (lf 16980353213))) (node (node (lf 702645114753925252) (lf 900822190994817082) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 138001260109979) (lf 1008906378532012078) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 105014500835364) (lf 1876163) (lf 1876163)) (node (lf 3440913) (lf 8117396136133673811988) (lf 3440913) (lf 3440913))) (node (node (lf 33537050976269) (lf 1135030264486920288) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 1008908577555349562) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 1004421476508172344) (lf 16846250155) (lf 16846250155)) (node (lf 3440961) (lf 1062977062656868388) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 30239724199943) (lf 819738698689396760) (lf 30239724199943) (lf 30239724199943)) (node (lf 119311441649815) (lf 1135030259721961548) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070709319761976) (lf 846770192460890120) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 9887797112474236461060) (lf 1134996726496591896) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 31339772698647) (lf 85767007617052) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057741) (lf 129755190755336) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105535) (lf 6936804511016068513804) (lf 2105535) (lf 2105535))) (node (node (lf 14429642887) (lf 117658683621440) (lf 14429642887) (lf 14429642887)) (node (lf 12685107357) (lf 14362001454) (lf 12685107357) (lf 12685107357)) (node (lf 893029) (lf 118753631862820) (lf 893029) (lf 893029)) (node (lf 3522845) (lf 8707908119275567382548) (lf 3522845) (lf 3522845))) (node (node (lf 121506840682637) (lf 819740897712504848) (lf 121506840682637) (lf 121506840682637)) (node (lf 127557845983430) (lf 9298276008120105762874) (lf 127557845983430) (lf 127557845983430)) (node (lf 7584211023) (lf 945864786217418822) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 7453376416366379712562) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 89620398407696) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 7379535382582227583000) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66526426882073) (lf 136354072559706) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255332411) (lf 945857082320945160) (lf 8255332411) (lf 8255332411))) (node (node (lf 1224996691971784716) (lf 1008913529384468508) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653868811560468630) (lf 900805692213428252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553499295900) (lf 909832137485139980) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658034753) (lf 8560181039900245147660) (lf 8658034753) (lf 8658034753))) (node (node (lf 119309428007063) (lf 1597516) (lf 119309428007063) (lf 119309428007063)) (node (lf 70922862567481) (lf 12214337590) (lf 70922862567481) (lf 70922862567481)) (node (lf 16040911047) (lf 990896932522786854) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 945853783786012708) (lf 3309863) (lf 3309863))) (node (node (lf 221199) (lf 12214255632) (lf 221199) (lf 221199)) (node (lf 1053962173196812426) (lf 1135020364117164096) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1990771) (lf 972892974609006674) (lf 1990771) (lf 1990771)) (node (lf 3473751) (lf 8707773031077955321912) (lf 3473751) (lf 3473751)))) (node (node (node (lf 40133852274697) (lf 1597456) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026049810471) (lf 7600959361861928157208) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709622395033) (lf 1135043453861691504) (lf 123709622395033) (lf 123709622395033)) (node (lf 70926889492541) (lf 990902974870536200) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14161240211) (lf 100066497396790) (lf 14161240211) (lf 14161240211)) (node (lf 1515673) (lf 8043708243428550230044) (lf 1515673) (lf 1515673)) (node (lf 123709890961569) (lf 860280997248581652) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326211) (lf 801722100888141844) (lf 3326211) (lf 3326211))) (node (node (lf 3959644171) (lf 1335408) (lf 3959644171) (lf 3959644171)) (node (lf 12027736550504854519879) (lf 113261912113206) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16712016101) (lf 909832140035276850) (lf 16712016101) (lf 16712016101)) (node (lf 3359031) (lf 990895278289027108) (lf 3359031) (lf 3359031))) (node (node (lf 1826967) (lf 138546787123216) (lf 1826967) (lf 1826967)) (node (lf 13893197967) (lf 13422395464) (lf 13893197967) (lf 13893197967)) (node (lf 16980582629) (lf 747674506507681800) (lf 16980582629) (lf 16980582629)) (node (lf 3440993) (lf 8560199080687033729084) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155659) (lf 3408241) (lf 8560280153176907939914) (lf 155659)) (node (lf 319523) (lf 1117010363385823248) (lf 319523) (lf 319523)) (node (lf 1089990970954113218) (lf 15033172044) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 101158828146696) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624500363) (lf 900827138058944536) (lf 13624500363) (lf 13624500363)) (node (lf 12685041813) (lf 138548666662936) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956933029675210) (lf 103360468844552) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 828739301008506892) (lf 1056887) (lf 1056887))) (node (node (lf 3691175955) (lf 13087752250) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150619963546) (lf 1116994970222805038) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 97862910623780) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 7969840197942238478356) (lf 3178773) (lf 3178773))) (node (node (lf 85835946946058649289785356) (lf 1135043456478969976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4899528713) (lf 109963645616186) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930661) (lf 1062954527768805432) (lf 68727060930661) (lf 68727060930661)) (node (lf 3547567) (lf 8117414160427787976742) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290311) (lf 1008889885857529880) (lf 12282290311) (lf 12282290311)) (node (lf 135804116066455) (lf 117661569302606) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775325369) (lf 1044928579017981960) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1171471) (lf 837759151358033948) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 819740898383806492) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839492374438441861196) (lf 105012755988492) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2023663) (lf 8117396131735627300876) (lf 2023663) (lf 2023663))) (node (node (lf 13745439023113) (lf 136350381572160) (lf 13745439023113) (lf 13745439023113)) (node (lf 139100906021021) (lf 16643981358) (lf 139100906021021) (lf 139100906021021)) (node (lf 1908965) (lf 127550328922148) (lf 1908965) (lf 1908965)) (node (lf 3473695) (lf 972868784883023908) (lf 3473695) (lf 3473695))) (node (node (lf 121508719730837) (lf 85767007469584) (lf 121508719730837) (lf 121508719730837)) (node (lf 58829174300683) (lf 109958679560256) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449731119) (lf 1044943978019749958) (lf 7449731119) (lf 7449731119)) (node (lf 3293515) (lf 7305757431078695960632) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1543577607) (lf 13086605328) (lf 1543577607) (lf 1543577607)) (node (lf 1053944578863022218) (lf 9297996766251510611992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 66526426767385) (lf 138553498501216) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980599019) (lf 1062950674377408520) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422724115) (lf 107214597963822) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 1008892084880932892) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 972882532268441612) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 8117477196528920117260) (lf 17249050873) (lf 17249050873))) (node (node (lf 828750302635278484) (lf 136352529055820) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11806492703664705601568) (lf 100063074844726) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 860285396771553322) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 1062947375842476068) (lf 3326251) (lf 3326251))) (node (node (lf 778255) (lf 1135007169977434128) (lf 778255) (lf 778255)) (node (lf 5167996941) (lf 917568) (lf 5167996941) (lf 5167996941)) (node (lf 2023667) (lf 990910678095855704) (lf 2023667) (lf 2023667)) (node (lf 3277145) (lf 8560280143281303289912) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740205143286557491204) (lf 119859854393360) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11142328850567594819598) (lf 8265042148516679974936) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1008925627905540248) (lf 105014769737770) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020102025499227422780) (lf 990910671452045320) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 15944596496403) (lf 927841589735833654) (lf 15944596496403) (lf 15944596496403)) (node (lf 1531963) (lf 123155772080156) (lf 1531963) (lf 1531963)) (node (lf 15101272225) (lf 891817739512496148) (lf 15101272225) (lf 15101272225)) (node (lf 3211529) (lf 909808493555646484) (lf 3211529) (lf 3211529))) (node (node (lf 10537361547) (lf 16913031292) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504854511622) (lf 12214730806) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1925227) (lf 990896933328093234) (lf 1925227) (lf 1925227)) (node (lf 3277113) (lf 990900775847247908) (lf 3277113) (lf 3277113))) (node (node (lf 2214830105) (lf 1135017065582231568) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092016033906830) (lf 113263120072776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138555110080740) (lf 909804095508938760) (lf 138555110080740) (lf 138555110080740)) (node (lf 3539297) (lf 8560262131081817030716) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 8707854113463434182744) (lf 1204357)) (node (lf 1400995) (lf 6862891440528599253016) (lf 1400995) (lf 1400995)) (node (lf 8929206034056095482002) (lf 981902372551442508) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440295481) (lf 115454224138248) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 42332338626571) (lf 963859940656201752) (lf 42332338626571) (lf 42332338626571)) (node (lf 1548473) (lf 9150593950447406153752) (lf 1548473) (lf 1548473)) (node (lf 9224371956382669815962) (lf 111057050353672) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 945832893064970252) (lf 1007711) (lf 1007711))) (node (node (lf 5838921751) (lf 107214866874426) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 7516717102) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 103360468844580) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 7969885233938512265236) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663780156267462668) (lf 83567178874896) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7047159881) (lf 1116994970222952506) (lf 7047159881) (lf 7047159881)) (node (lf 13429788193594314408012) (lf 909830485197799484) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3260741) (lf 8707836071577133973542) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 1515687) (lf 7379517368183718068248) (lf 1515687) (lf 1515687)) (node (lf 9076798002144061472918) (lf 138552290541646) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712016057) (lf 891810587452260360) (lf 16712016057) (lf 16712016057))) (node (node (lf 3154239499) (lf 89620667269148) (lf 3154239499) (lf 3154239499)) (node (lf 93696104730989123407757334) (lf 819740901605031964) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890977949) (lf 860280996711710732) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445859000902036996286) (lf 7453331359479384997900) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 48932092846101) (lf 13423108168) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091037) (lf 1117015860944044078) (lf 16980091037) (lf 16980091037)) (node (lf 7986815079) (lf 860280998456541222) (lf 7986815079) (lf 7986815079)) (node (lf 3195173) (lf 828755793682972708) (lf 3195173) (lf 3195173))) (node (node (lf 8117414157133615939732) (lf 1134992876326060048) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12175328519691929477130) (lf 117653516156992) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 62129856946281) (lf 972888583004946506) (lf 62129856946281) (lf 62129856946281)) (node (lf 3457359) (lf 8117414170323392626744) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 107214866432016) (lf 4765048839) (lf 4765048839)) (node (lf 15906349227) (lf 10201071640) (lf 15906349227) (lf 15906349227)) (node (lf 12691900407449987383320) (lf 8265123247394833252438) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16846315707) (lf 990895278289027080) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 113262784528430) (lf 5570453523) (lf 5570453523)) (node (lf 1405189058262908952) (lf 900805692481929244) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1827023) (lf 1044940126306500620) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 8117540246923703418892) (lf 3162371) (lf 3162371))) (node (node (lf 972878685320454294) (lf 113262784806990) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1728707) (lf 109963377180726) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 909820589593149482) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506479) (lf 945857082320945188) (lf 3506479) (lf 3506479))) (node (node (lf 1319055) (lf 102262098051088) (lf 1319055) (lf 1319055)) (node (lf 7315628109) (lf 1008926169741606976) (lf 7315628109) (lf 7315628109)) (node (lf 16577880275) (lf 1062968266563772504) (lf 16577880275) (lf 16577880275)) (node (lf 3490139) (lf 7748524327043827548220) (lf 3490139) (lf 3490139)))) (node (node (node (lf 5033271307) (lf 13087146000) (lf 5033271307) (lf 5033271307)) (node (lf 11289668611578869858322) (lf 10201169944) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1794139) (lf 105013292728328) (lf 1794139) (lf 1794139)) (node (lf 16980598973) (lf 1062970465587003400) (lf 16980598973) (lf 16980598973))) (node (node (lf 1243006692703223812) (lf 1008906383028650038) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 33539064422427) (lf 8043744272225569259548) (lf 33539064422427) (lf 33539064422427)) (node (lf 942181) (lf 945837291984273428) (lf 942181) (lf 942181)) (node (lf 3457291) (lf 1044916484390027284) (lf 3457291) (lf 3457291))) (node (node (lf 14698111123) (lf 1117010366271782998) (lf 14698111123) (lf 14698111123)) (node (lf 127008023060679) (lf 1008906379606097974) (lf 127008023060679) (lf 127008023060679)) (node (lf 109412288176133265261412394) (lf 1062947375842844722) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3178813) (lf 1044946171204288548) (lf 3178813) (lf 3178813))) (node (node (lf 2214797329) (lf 136347495530512) (lf 2214797329) (lf 2214797329)) (node (lf 1687752) (lf 13422690376) (lf 1687752) (lf 1687752)) (node (lf 7986896983) (lf 1062926485121237000) (lf 7986896983) (lf 7986896983)) (node (lf 3342691) (lf 8707908141265799938108) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 1315106069256880132) (lf 85772107743256) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 103367511432038939215052822) (lf 1008926169741606988) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872528070710259417144) (lf 129749620129800) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9887580933094851559428) (lf 89620399128600) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1499191) (lf 9298275989428408090648) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 120959097602056) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 1062926485121433612) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429659287) (lf 13086851136) (lf 14429659287) (lf 14429659287)) (node (lf 1423205656265465914) (lf 13422362670) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1876069) (lf 111057050353700) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 8560199058696801173524) (lf 3490073) (lf 3490073))) (node (node (lf 121506572230797) (lf 963853888912556048) (lf 121506572230797) (lf 121506572230797)) (node (lf 14564270279) (lf 136351925076026) (lf 14564270279) (lf 14564270279)) (node (lf 16980484325) (lf 1044940129527726140) (lf 16980484325) (lf 16980484325)) (node (lf 3211591) (lf 6936804531906789441586) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106501) (lf 3506559) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 8264961083723387158552) (lf 1400875) (lf 1400875)) (node (lf 66526963769431) (lf 14362214486) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302006923448) (lf 1062947375842476040) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 13892706439) (lf 13087506460) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 102265050841116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160135155868) (lf 828739303625916428) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067553) (lf 7453376395475658784780) (lf 8658067553) (lf 8658067553))) (node (node (lf 84628054144109948558278664) (lf 1008916280780783688) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 516151) (lf 102266795671606) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 891817740720455718) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 828760191729549348) (lf 3326245) (lf 3326245))) (node (node (lf 270363) (lf 136347495284752) (lf 270363) (lf 270363)) (node (lf 129206509461643) (lf 138546787221568) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657386792662171752) (lf 1044946171204460618) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3195219) (lf 8117459206319666413624) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355901063) (lf 10939367440) (lf 13355901063) (lf 13355901063)) (node (lf 1941645) (lf 83570400428056) (lf 1941645) (lf 1941645)) (node (lf 136903762043081) (lf 9298276023513268551766) (lf 136903762043081) (lf 136903762043081)) (node (lf 9298289549712696230074) (lf 990900775847247880) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161191059) (lf 123158389325870) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 10469605404) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695200) (lf 105013292859412) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260675) (lf 8707854071681992327180) (lf 3260675) (lf 3260675))) (node (node (lf 1946378251) (lf 14631067738) (lf 1946378251) (lf 1946378251)) (node (lf 178127595175940) (lf 12214435894) (lf 178127595175940) (lf 178127595175940)) (node (lf 13282196226605860044872) (lf 828760194346844210) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227955) (lf 1062950674377408548) (lf 3227955) (lf 3227955))) (node (node (lf 1564827) (lf 524304) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339945998) (lf 1135030259721961536) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 1062977068226936936) (lf 16309182643) (lf 16309182643)) (node (lf 3342685) (lf 8707755018878469062716) (lf 3342685) (lf 3342685)))) (node (node (node (lf 9597722763) (lf 878287699444989976) (lf 9597722763) (lf 9597722763)) (node (lf 92487031319406406267060242) (lf 1116976278525280280) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 121510733439179) (lf 105014500835336) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050813) (lf 6936642381429482881036) (lf 17249050813) (lf 17249050813))) (node (node (lf 10537312403) (lf 1116992774085738550) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 1134992876326748188) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13060808272824844976162) (lf 1044940126843371540) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3244301) (lf 7305712375291212873748) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 123158389456992) (lf 1286173) (lf 1286173)) (node (lf 8486466157489772093634) (lf 9298276005921082507318) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726059) (lf 909832140437930040) (lf 15906726059) (lf 15906726059)) (node (lf 3326269) (lf 1044953867785797668) (lf 3326269) (lf 3326269))) (node (node (lf 6509830161) (lf 14362001424) (lf 6509830161) (lf 6509830161)) (node (lf 1728595) (lf 8265105225299742343240) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 891794094777597960) (lf 16712130803) (lf 16712130803)) (node (lf 3342697) (lf 8560262136579375169606) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 8117540281008563880010) (lf 155653)) (node (lf 123156108116120) (lf 16912449552) (lf 123156108116120) (lf 123156108116120)) (node (lf 12470512453668972421138) (lf 1117005965339246668) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16577880247) (lf 91262015537160) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624270987) (lf 83567178965016) (lf 13624270987) (lf 13624270987)) (node (lf 16308986035) (lf 123155503644696) (lf 16308986035) (lf 16308986035)) (node (lf 138003407855819) (lf 97862910623752) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104127525053) (lf 8707529812508821061644) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1237015) (lf 900827140340645946) (lf 1237015) (lf 1237015)) (node (lf 7010609527555859234970) (lf 1116992771199516718) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 105014769303588) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 8707691946493453205524) (lf 3457297) (lf 3457297))) (node (node (lf 51129237020685) (lf 136350381572208) (lf 51129237020685) (lf 51129237020685)) (node (lf 1646665) (lf 102262098100282) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 990896933730746424) (lf 15772246187) (lf 15772246187)) (node (lf 3473729) (lf 6936804525309719674918) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 83567179055128) (lf 56628540203047) (lf 56628540203047)) (node (lf 135804250415255) (lf 136347495825484) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130793) (lf 891806189405683720) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537246859) (lf 107212853067804) (lf 10537246859) (lf 10537246859)) (node (lf 65424767508519) (lf 10469359644) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555702301) (lf 129749620613128) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056439) (lf 7305739392490930634764) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 119857706909760) (lf 14429905047) (lf 14429905047)) (node (lf 16980091067) (lf 14630469678) (lf 16980091067) (lf 16980091067)) (node (lf 7315693605) (lf 120959097602084) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 828753594659684388) (lf 3359007) (lf 3359007))) (node (node (lf 121508719763613) (lf 837755296490422288) (lf 121508719763613) (lf 121508719763613)) (node (lf 1663051) (lf 109956263641152) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 945864779774967878) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 7748524321546269409330) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9933258885) (lf 107212584452112) (lf 9933258885) (lf 9933258885)) (node (lf 12550758539) (lf 102264782405656) (lf 12550758539) (lf 12550758539)) (node (lf 66526963769417) (lf 138553095848026) (lf 66526963769417) (lf 66526963769417)) (node (lf 8255266875) (lf 972878680487821320) (lf 8255266875) (lf 8255266875))) (node (node (lf 1224996691971784712) (lf 89620667564060) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1515577) (lf 85767007764508) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 909804096918732812) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 8707754992490189996044) (lf 8657969249) (lf 8657969249))) (node (node (lf 101715631349909) (lf 123156241842252) (lf 101715631349909) (lf 101715631349909)) (node (lf 11806208975238779568160) (lf 963870381587300406) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 1044940128051331110) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 972875381952888868) (lf 3162411) (lf 3162411))) (node (node (lf 778267) (lf 1008906378532012048) (lf 778267) (lf 778267)) (node (lf 8634058124478159274122) (lf 14362001472) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896947) (lf 990907373118521426) (lf 7986896947) (lf 7986896947)) (node (lf 3490135) (lf 8117540271112959230008) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9739988966106397196292) (lf 117658683621392) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142112669538808283150) (lf 109961363914776) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 136904298930329) (lf 105012756471820) (lf 136904298930329) (lf 136904298930329)) (node (lf 68726792364093) (lf 1044946171204288520) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161436819) (lf 107214598045750) (lf 14161436819) (lf 14161436819)) (node (lf 2039993) (lf 8265069172313467502620) (lf 2039993) (lf 2039993)) (node (lf 17248821469) (lf 801722103908155412) (lf 17248821469) (lf 17248821469)) (node (lf 3482023) (lf 828743699055018004) (lf 3482023) (lf 3482023))) (node (node (lf 6107389979) (lf 1597552) (lf 6107389979) (lf 6107389979)) (node (lf 12027664488512367419398) (lf 9150512902146787754038) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 15638241481) (lf 909824987639660594) (lf 15638241481) (lf 15638241481)) (node (lf 3424567) (lf 1044938474622779428) (lf 3424567) (lf 3424567))) (node (node (lf 1564815) (lf 109956263641104) (lf 1564815) (lf 1564815)) (node (lf 16040714439) (lf 963880277192048712) (lf 16040714439) (lf 16040714439)) (node (lf 2072825) (lf 828739301008310280) (lf 2072825) (lf 2072825)) (node (lf 3473761) (lf 8707773033276978577468) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 9518673074317735018500) (lf 3441009) (lf 8707854105766852788298) (lf 9518673074317735018500)) (node (lf 352291) (lf 1117015860944044048) (lf 352291) (lf 352291)) (node (lf 981902380672499858) (lf 917580) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9150697582724241866934) (lf 103358119837704) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7453250302387237781643) (lf 89620398833688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548467) (lf 963853890657894424) (lf 1548467) (lf 1548467)) (node (lf 8191345281055680184474) (lf 108864469516296) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 846753699786424332) (lf 1056879) (lf 1056879))) (node (node (lf 5838659603) (lf 1008908582051905594) (lf 5838659603) (lf 5838659603)) (node (lf 9224227823600260169882) (lf 5100797998) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 105015708942372) (lf 1892515) (lf 1892515)) (node (lf 3195157) (lf 8117414150532183326740) (lf 3195157) (lf 3195157))) (node (node (lf 85837127537679366701088780) (lf 702645106632753168) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57730333745223) (lf 7896107285733515526202) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930637) (lf 891817742196850748) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178821) (lf 8560136018197622521894) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 1116976278525034520) (lf 15503646887) (lf 15503646887)) (node (lf 9076798002144061571270) (lf 123159127523406) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249018089) (lf 1062942977795899400) (lf 17249018089) (lf 17249018089))) (node (node (lf 1140973575) (lf 878304192388087836) (lf 1140973575) (lf 1140973575)) (node (lf 65424633258007) (lf 7379517370382741323804) (lf 65424633258007) (lf 65424633258007)) (node (lf 12839366271999406604316) (lf 76972189581324) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2023615) (lf 8560117989505461846028) (lf 2023615) (lf 2023615))) (node (node (lf 31337759301641) (lf 136352529055808) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548445) (lf 16912449582) (lf 1548445) (lf 1548445)) (node (lf 1941733) (lf 129749620351012) (lf 1941733) (lf 1941733)) (node (lf 3490079) (lf 1044926379994693668) (lf 3490079) (lf 3490079))) (node (node (lf 121508719730829) (lf 10469212176) (lf 121508719730829) (lf 121508719730829)) (node (lf 12175328519692063703115) (lf 1117002666804314176) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16040943823) (lf 1044943972181205062) (lf 16040943823) (lf 16040943823)) (node (lf 3342667) (lf 7453331383668640809016) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2617319431) (lf 100066497314832) (lf 2617319431) (lf 2617319431)) (node (lf 1548459) (lf 900803493190172696) (lf 1548459) (lf 1548459)) (node (lf 12691900407449987498056) (lf 16643981424) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16980599003) (lf 891816085010481160) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570207763) (lf 107214866432046) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023577) (lf 85769423683612) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843423) (lf 972854491702034444) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 8560199054298754662412) (lf 17249050849) (lf 17249050849))) (node (node (lf 972865490711134356) (lf 138549404860492) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11806492703664705568800) (lf 1116992771199598646) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076870068535266164902) (lf 860290894329774122) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359023) (lf 846777889042399268) (lf 3359023) (lf 3359023))) (node (node (lf 86441664369572614215221262) (lf 102258876825616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59929625469003) (lf 16643981376) (lf 59929625469003) (lf 59929625469003)) (node (lf 2056435) (lf 990910671653404760) (lf 2056435) (lf 2056435)) (node (lf 3342681) (lf 8707854095871248138296) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1138699) (lf 123156241842192) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 9150485864056349065240) (lf 1466419) (lf 1466419)) (node (lf 1117015867454570648) (lf 120959097626716) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 114852675792889672121417788) (lf 1044953867785797640) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10182728842672787832836) (lf 13087719478) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064487979) (lf 10469900316) (lf 33539064487979) (lf 33539064487979)) (node (lf 9445746397716005191840) (lf 891794096455729172) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260681) (lf 945837291111481364) (lf 3260681) (lf 3260681))) (node (node (lf 12550643867) (lf 981902377450422358) (lf 12550643867) (lf 12550643867)) (node (lf 118211393167559) (lf 136351656640566) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 1044940128856637490) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 1044943972181000228) (lf 3359035) (lf 3359035))) (node (node (lf 2214830097) (lf 622608) (lf 2214830097) (lf 2214830097)) (node (lf 15101190345) (lf 117661166649416) (lf 15101190345) (lf 15101190345)) (node (lf 2023543) (lf 972854491231649800) (lf 2023543) (lf 2023543)) (node (lf 3162467) (lf 8707836083671761879100) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 8707908156658962727000) (lf 1335429)) (node (lf 1466531) (lf 702645109048705048) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 1008923970718318668) (lf 1761367) (lf 1761367)) (node (lf 70926621024313) (lf 118753161674760) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 15944059559941) (lf 963877532842246168) (lf 15944059559941) (lf 15944059559941)) (node (lf 1515669) (lf 9298167903037351002136) (lf 1515669) (lf 1515669)) (node (lf 1810525) (lf 115461539381256) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 972854491231846412) (lf 974959) (lf 974959))) (node (node (lf 10268893331) (lf 1116994973108994106) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860061) (lf 136347495432238) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 108864469516324) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 8560181044298291658772) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736230924) (lf 900803493189845008) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5973286921) (lf 119859250413626) (lf 5973286921) (lf 5973286921)) (node (lf 13429788191944845590604) (lf 972882535489667132) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3293509) (lf 7969822195638356869162) (lf 3293509) (lf 3293509)))) (node (node (node (lf 73733) (lf 3408255) (lf 73733) (lf 73733)) (node (lf 1908903) (lf 819738700165857304) (lf 1908903) (lf 1908903)) (node (lf 9076798001593970114710) (lf 8265105228598277226574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16711884985) (lf 972875381952888840) (lf 16711884985) (lf 16711884985))) (node (node (lf 3154239495) (lf 107212853313564) (lf 3154239495) (lf 3154239495)) (node (lf 100617327796375) (lf 9150404801462079504412) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 860285394758287372) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105473) (lf 7748479264659274694668) (lf 2105473) (lf 2105473))) (node (node (lf 31338296188937) (lf 13423370312) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564735) (lf 1135043453861691438) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 860285396503117862) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 846770192460890148) (lf 3227941) (lf 3227941))) (node (node (lf 8117414157133615939724) (lf 102258474074128) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12175328519692063694858) (lf 123151745384512) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 70926084186217) (lf 972888576562495562) (lf 70926084186217) (lf 70926084186217)) (node (lf 3490127) (lf 8560136028093227171896) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208351879) (lf 10939269136) (lf 11208351879) (lf 11208351879)) (node (lf 15906201741) (lf 963853888912883736) (lf 15906201741) (lf 15906201741)) (node (lf 123709622509769) (lf 1008923971792142422) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846250203) (lf 1044938474622779400) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659219) (lf 1335342) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058732695576) (lf 109961632350236) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1843297) (lf 1044912086343999500) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 8560262104693537964044) (lf 3187075) (lf 3187075))) (node (node (lf 972878685320454292) (lf 1117005970372755534) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 178127595208776) (lf 7896107283534492270646) (lf 178127595208776) (lf 178127595208776)) (node (lf 13282196226605860044900) (lf 972882534281707562) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522863) (lf 972878680487821348) (lf 3522863) (lf 3522863))) (node (node (lf 1564833) (lf 1135009369000722448) (lf 1564833) (lf 1564833)) (node (lf 6241755149) (lf 1117012562409111616) (lf 6241755149) (lf 6241755149)) (node (lf 16577880243) (lf 1044956072647655516) (lf 16577880243) (lf 16577880243)) (node (lf 3178845) (lf 7969885255928744820796) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2885902347) (lf 136350381572112) (lf 2885902347) (lf 2885902347)) (node (lf 11289920815357227327522) (lf 963853888912982040) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51133398278219) (lf 81370235961352) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180253) (lf 1062977062656868360) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1243008891726479364) (lf 1008913531129298998) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 67624059232283) (lf 8265105201110486532124) (lf 67624059232283) (lf 67624059232283)) (node (lf 876647) (lf 972882532805312532) (lf 876647) (lf 876647)) (node (lf 3522827) (lf 1062930883167944724) (lf 3522827) (lf 3522827))) (node (node (lf 12550627467) (lf 1135024764781297750) (lf 12550627467) (lf 12550627467)) (node (lf 127008023109831) (lf 9150593966940080570422) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 846777891391242296) (lf 16040960235) (lf 16040960235)) (node (lf 3244349) (lf 1062960569982205988) (lf 3244349) (lf 3244349))) (node (node (lf 4362346521) (lf 138546787221520) (lf 4362346521) (lf 4362346521)) (node (lf 1835214) (lf 136352864600136) (lf 1835214) (lf 1835214)) (node (lf 7986896951) (lf 81366276538376) (lf 7986896951) (lf 7986896951)) (node (lf 3178857) (lf 7969903275824812474438) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 1315106069256880132) (lf 702645112269930520) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 119311441748167) (lf 1135026961187029068) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259286072) (lf 828753594659684360) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 9887797105876965343236) (lf 107212585173016) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772796967) (lf 819740897712652316) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605901) (lf 120952655151112) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105595) (lf 7305658327697637818380) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 113260637044800) (lf 12282159251) (lf 12282159251)) (node (lf 1423205656064114716) (lf 622638) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7315726437) (lf 115461539381284) (lf 7315726437) (lf 7315726437)) (node (lf 3277083) (lf 8707773011286746021908) (lf 3277083) (lf 3277083))) (node (node (lf 121508719730843) (lf 1008889885857349648) (lf 121508719730843) (lf 121508719730843)) (node (lf 15638012103) (lf 138550948364346) (lf 15638012103) (lf 15638012103)) (node (lf 138554371817700) (lf 1062954528037240892) (lf 138554371817700) (lf 138554371817700)) (node (lf 3227975) (lf 7305739413381651562546) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 32438747488267) (lf 819738702581776408) (lf 32438747488267) (lf 32438747488267)) (node (lf 53332287348761) (lf 136353804124246) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056315) (lf 846777889042399240) (lf 2056315) (lf 2056315))) (node (node (lf 113259295359110) (lf 963859940924637212) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653869361651925158) (lf 8264979100320919928860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 860290892316508172) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067521) (lf 7748524300655548481548) (lf 8658067521) (lf 8658067521))) (node (node (lf 84628054252200188107210772) (lf 109962102440008) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516143) (lf 900819985864589366) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 909832139229970470) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 846774590507466788) (lf 3162407) (lf 3162407))) (node (node (lf 270351) (lf 837769590141796368) (lf 270351) (lf 270351)) (node (lf 1053962173398212802) (lf 13825065024) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200723052) (lf 1062960575552520266) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3277139) (lf 8560181064089500958776) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13356032135) (lf 13086851088) (lf 13356032135) (lf 13356032135)) (node (lf 15906349197) (lf 1116976278525181976) (lf 15906349197) (lf 15906349197)) (node (lf 119311441666201) (lf 9298167939321234718810) (lf 119311441666201) (lf 119311441666201)) (node (lf 2072701) (lf 1044943972181000200) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 136352529055790) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 963856087936237596) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450662432) (lf 81370236092436) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3285391) (lf 8707908114877520871436) (lf 3285391) (lf 3285391))) (node (node (lf 3959660571) (lf 14631329882) (lf 3959660571) (lf 3959660571)) (node (lf 178127595208708) (lf 1008906378532192310) (lf 178127595208708) (lf 178127595208708)) (node (lf 13282196226605860028488) (lf 860290894866645042) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3277107) (lf 891816085010481188) (lf 3277107) (lf 3277107))) (node (node (lf 1826971) (lf 123151745286160) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339913230) (lf 136347495825472) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980582643) (lf 1062977062656868447) (lf 16980582643) (lf 16980582643)) (node (lf 3318163) (lf 7748542341442337062972) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10403029131) (lf 107212584632344) (lf 10403029131) (lf 10403029131)) (node (lf 12550856883) (lf 1134990677303197720) (lf 12550856883) (lf 12550856883)) (node (lf 138003542139091) (lf 91265840758792) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653533) (lf 7453151215494289850380) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537345173) (lf 1116999922186387510) (lf 10537345173) (lf 10537345173)) (node (lf 94905178124558541550600218) (lf 9298275991627431346204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 1044916484390510612) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 8707664924895688933396) (lf 3293453) (lf 3293453))) (node (node (lf 33537051025429) (lf 1117015863829921888) (lf 33537051025429) (lf 33537051025429)) (node (lf 7896134315035445444742) (lf 900822184887844922) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943819) (lf 909828286174543928) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 1062968266563715108) (lf 3350935) (lf 3350935))) (node (node (lf 6510092321) (lf 14630469648) (lf 6510092321) (lf 6510092321)) (node (lf 1522279352254513235) (lf 13825065036) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 16712130791) (lf 972858889278226440) (lf 16712130791) (lf 16712130791)) (node (lf 3539307) (lf 8707836089169320017990) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 8560262138778398425162) (lf 90119)) (node (lf 1335331) (lf 981902372551442448) (lf 1335331) (lf 1335331)) (node (lf 133605361377491) (lf 14362001484) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 93461307228168) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476885643) (lf 89620398735384) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 10201464856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410684874907) (lf 101161445556232) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513899808129212) (lf 747674506507878412) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3691192343) (lf 927843788759089210) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029098) (lf 102258876825646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 93464864047140) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 7305757411287486660628) (lf 3490065) (lf 3490065))) (node (node (lf 51131384569877) (lf 136352529055856) (lf 51131384569877) (lf 51131384569877)) (node (lf 5973286983) (lf 1116994970222854202) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023324234301610) (lf 1044940129259290680) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506497) (lf 7305739406784581795878) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 10200924184) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 135804116164807) (lf 138546787516492) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130777) (lf 972870983906312200) (lf 16712130777) (lf 16712130777))) (node (node (lf 10537246853) (lf 819744752848519196) (lf 10537246853) (lf 10537246853)) (node (lf 65424767508503) (lf 1116978477548290076) (lf 65424767508503) (lf 65424767508503)) (node (lf 68725987057693) (lf 860268902083624972) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 7453313345080875483148) (lf 2056431) (lf 2056431))) (node (node (lf 7896026202252887867526) (lf 123156241842240) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685107357) (lf 15033172014) (lf 12685107357) (lf 12685107357)) (node (lf 827429) (lf 120952655151140) (lf 827429) (lf 827429)) (node (lf 3408159) (lf 846767993437601828) (lf 3408159) (lf 3408159))) (node (node (lf 103914386137229) (lf 85766202163216) (lf 103914386137229) (lf 103914386137229)) (node (lf 50033081294923) (lf 13422362688) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960527) (lf 972886377539240006) (lf 7449960527) (lf 7449960527)) (node (lf 3244363) (lf 8560181060790966075442) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 89620666875920) (lf 1105927) (lf 1105927)) (node (lf 15772115115) (lf 837753101091291160) (lf 15772115115) (lf 15772115115)) (node (lf 53332287234073) (lf 15033303136) (lf 53332287234073) (lf 53332287234073)) (node (lf 8255135803) (lf 990893079265738760) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971768328) (lf 107212853608476) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35737953558553) (lf 927827290380304412) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 945860934504169484) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 7748542315054057996300) (lf 8657969217) (lf 8657969217))) (node (node (lf 119307817394325) (lf 10939662412) (lf 119307817394325) (lf 119307817394325)) (node (lf 11806492703664705601592) (lf 981884780365217846) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 1044926379995160614) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 990889780730806308) (lf 3244331) (lf 3244331))) (node (node (lf 188431) (lf 100063074762768) (lf 188431) (lf 188431)) (node (lf 6241755211) (lf 14630469696) (lf 6241755211) (lf 6241755211)) (node (lf 8255332403) (lf 1044950569250971730) (lf 8255332403) (lf 8255332403)) (node (lf 3178841) (lf 8560262128882793775160) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79791760533807327459983364) (lf 117660831105040) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11142328850567594852390) (lf 7896107267041817853976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 136903761928345) (lf 12818571300) (lf 136903761928345) (lf 136903761928345)) (node (lf 14020102025499227553884) (lf 1062960569982205960) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 7748434236364146507923) (lf 900827140072210486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 117658213859356) (lf 16711622809) (lf 16711622809)) (node (lf 15101304993) (lf 828743701672427540) (lf 15101304993) (lf 15101304993)) (node (lf 3383707) (lf 846758097832935444) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957988797898440714) (lf 16644595832) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12027736546106405347334) (lf 117659958689846) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16712016073) (lf 972882534818578482) (lf 16712016073) (lf 16712016073)) (node (lf 3506487) (lf 1062952873400696868) (lf 3506487) (lf 3506487))) (node (node (lf 8191210140627507527822) (lf 13422362640) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893165199) (lf 1008916274136842312) (lf 13893165199) (lf 13893165199)) (node (lf 2040037) (lf 846753699786227720) (lf 2040037) (lf 2040037)) (node (lf 3490145) (lf 8560235109484052758588) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 8707908148962381332554) (lf 1106053)) (node (lf 417827) (lf 702645107840745496) (lf 417827) (lf 417827)) (node (lf 1089988771729391762) (lf 16643981388) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 108856349065224) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 107212584878104) (lf 1155085) (lf 1155085)) (node (lf 1466517) (lf 9298122867041077215256) (lf 1466517) (lf 1466517)) (node (lf 9224371956933029675162) (lf 108858027065352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 891789696731217932) (lf 1056863) (lf 1056863))) (node (node (lf 3691175943) (lf 1008913531397734458) (lf 3691175943) (lf 3691175943)) (node (lf 1548349) (lf 524334) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 101161445556260) (lf 1990891) (lf 1990891)) (node (lf 3227925) (lf 8560136008302017871892) (lf 3227925) (lf 3227925))) (node (node (lf 85837127663781805736280084) (lf 83565970915344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 48933166964745) (lf 9298059835337991585850) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429788193594314408036) (lf 891816086688284732) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195205) (lf 7969885243834116915238) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 15503515783) (lf 1134990677302951960) (lf 15503515783) (lf 15503515783)) (node (lf 8191327264458147414166) (lf 13825343566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249018073) (lf 828760191729549320) (lf 17249018073) (lf 17249018073))) (node (node (lf 3154255887) (lf 89620667170844) (lf 3154255887) (lf 3154255887)) (node (lf 65424633159703) (lf 819740899189112860) (lf 65424633159703) (lf 65424633159703)) (node (lf 105181121531399715726917660) (lf 860278797688422412) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1958111) (lf 8707691942095406694412) (lf 1958111) (lf 1958111))) (node (node (lf 31337759285257) (lf 138549404860480) (lf 31337759285257) (lf 31337759285257)) (node (lf 2072765) (lf 1008923970718318638) (lf 2072765) (lf 2072765)) (node (lf 1892455) (lf 129755190755364) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 1062940778772611108) (lf 3522847) (lf 3522847))) (node (node (lf 6936696433977169445004) (lf 1008892084880637968) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175256455500821782538) (lf 1135017065582231616) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040911055) (lf 1062958376529264710) (lf 16040911055) (lf 16040911055)) (node (lf 3359055) (lf 7748479288848530505784) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764803079) (lf 107214597963792) (lf 4764803079) (lf 4764803079)) (node (lf 1400973) (lf 83567984508952) (lf 1400973) (lf 1400973)) (node (lf 12691792317210438467608) (lf 16912449648) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16980598971) (lf 909830483788398600) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422740499) (lf 109964249595950) (lf 3422740499) (lf 3422740499)) (node (lf 1405158271937331224) (lf 1116978477548437532) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827035) (lf 990896930777956364) (lf 1827035) (lf 1827035)) (node (lf 17249018081) (lf 8707773006888699510796) (lf 17249018081) (lf 17249018081))) (node (node (lf 7969822190145161576596) (lf 13826023502) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1630403) (lf 1135007169977516086) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 846770194809847850) (lf 1908841) (lf 1908841)) (node (lf 3440943) (lf 891813885987192868) (lf 3440943) (lf 3440943))) (node (node (lf 1319067) (lf 900822184887795728) (lf 1319067) (lf 1319067)) (node (lf 51132458688525) (lf 16912449600) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990867) (lf 1044953867785855064) (lf 1990867) (lf 1990867)) (node (lf 3359067) (lf 8707908139066776682552) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006739467) (lf 123158389325840) (lf 1006739467) (lf 1006739467)) (node (lf 32439284424723) (lf 9298059816646293913624) (lf 32439284424723) (lf 32439284424723)) (node (lf 1117012018962432152) (lf 105012755791880) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980599021) (lf 1062968266563715080) (lf 16980599021) (lf 16980599021))) (node (node (lf 10182728842672787832836) (lf 963877534855512118) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064487963) (lf 136349911810076) (lf 33539064487963) (lf 33539064487963)) (node (lf 843877) (lf 909832138022010900) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 972858889278357524) (lf 3293449) (lf 3293449))) (node (node (lf 14698127515) (lf 1008923975214694486) (lf 14698127515) (lf 14698127515)) (node (lf 127007486189767) (lf 138550679928886) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742763) (lf 1044932977064927282) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 972888576092618788) (lf 3391803) (lf 3391803))) (node (node (lf 4362346525) (lf 117653516156944) (lf 4362346525) (lf 4362346525)) (node (lf 15034073288) (lf 119860189937736) (lf 15034073288) (lf 15034073288)) (node (lf 8121147479) (lf 990868890009567240) (lf 8121147479) (lf 8121147479)) (node (lf 3228003) (lf 8560280145480326545468) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 8707908158857985982556) (lf 1597573)) (node (lf 160531180961796) (lf 7379400274593406222360) (lf 160531180961796) (lf 160531180961796)) (node (lf 48934106587207) (lf 117655261069388) (lf 48934106587207) (lf 48934106587207)) (node (lf 66527500640313) (lf 120952453365768) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 42332338626565) (lf 1008895936929988632) (lf 42332338626565) (lf 42332338626565)) (node (lf 1548437) (lf 1116976278525575192) (lf 1548437) (lf 1548437)) (node (lf 53332555817037) (lf 115455096930312) (lf 53332555817037) (lf 53332555817037)) (node (lf 974943) (lf 990868890009763852) (lf 974943) (lf 974943))) (node (node (lf 10268893319) (lf 1135009371618508858) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311901) (lf 138546787123246) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 108858027065380) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 8707754996888236507156) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 83567984181264) (lf 86322065875085) (lf 86322065875085)) (node (lf 7047028745) (lf 123157785346106) (lf 7047028745) (lf 7047028745)) (node (lf 13429788193594314358860) (lf 972880879981101116) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3342661) (lf 8117396148228301717546) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 1908921) (lf 7600878297068635340824) (lf 1908921) (lf 1908921)) (node (lf 1777753) (lf 119861129461846) (lf 1777753) (lf 1777753)) (node (lf 141303956185305) (lf 990889780730806280) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5301985295) (lf 927831143905607708) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418983) (lf 837755296893321244) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218653) (lf 801717705861644300) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067577) (lf 8560136003903971360780) (lf 8658067577) (lf 8658067577))) (node (node (lf 48932092846089) (lf 963880284506996808) (lf 48932092846089) (lf 48932092846089)) (node (lf 532543) (lf 837769590544482358) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 860288695038050342) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 909820588183601188) (lf 3260709) (lf 3260709))) (node (node (lf 8117414155484147122316) (lf 4295344144) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 129207314800843) (lf 7516815424) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242088) (lf 990902975072010314) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3539279) (lf 8707709980683172020280) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355835527) (lf 109962102112272) (lf 13355835527) (lf 13355835527)) (node (lf 1548429) (lf 981868287690801176) (lf 1548429) (lf 1548429)) (node (lf 136904298930391) (lf 9298167937122211463254) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846250171) (lf 1062952873400696840) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403094675) (lf 1597486) (lf 10403094675) (lf 10403094675)) (node (lf 1515703) (lf 9150485866255372320796) (lf 1515703) (lf 1515703)) (node (lf 12987084341976450695256) (lf 1062954524816015372) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3195139) (lf 8707836057283482812428) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1135020366734786638) (lf 1269787) (lf 1269787)) (node (lf 178125984563204) (lf 9150485880549023481910) (lf 178125984563204) (lf 178125984563204)) (node (lf 13282160193960349040712) (lf 972870984376451114) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162419) (lf 990893079265738788) (lf 3162419) (lf 3162419))) (node (node (lf 1269911) (lf 109955995140112) (lf 1269911) (lf 1269911)) (node (lf 7315496973) (lf 123152819290176) (lf 7315496973) (lf 7315496973)) (node (lf 16846315731) (lf 1044956066809110620) (lf 16846315731) (lf 16846315731)) (node (lf 3244381) (lf 8117459208518689669180) (lf 3244381) (lf 3244381)))) (node (node (node (lf 5033517067) (lf 138549404860432) (lf 5033517067) (lf 5033517067)) (node (lf 11289920813158002606098) (lf 1008889885857775640) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357961242) (lf 12818087944) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050861) (lf 666609713080860684) (lf 17249050861) (lf 17249050861))) (node (node (lf 1243008891927830532) (lf 100066497790006) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 32439015923739) (lf 9298167905236374257692) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 972858889748545556) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 6936723450620822208532) (lf 3178765) (lf 3178765))) (node (node (lf 14698111115) (lf 1117012567442522202) (lf 14698111115) (lf 14698111115)) (node (lf 118211393151111) (lf 9298167919530025418806) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846266603) (lf 891817741928415288) (lf 16846266603) (lf 16846266603)) (node (lf 3277117) (lf 972892974139195428) (lf 3277117) (lf 3277117))) (node (node (lf 6509830169) (lf 13825064976) (lf 6509830169) (lf 6509830169)) (node (lf 15034073288) (lf 138551887888456) (lf 15034073288) (lf 15034073288)) (node (lf 7986798647) (lf 828743699054886920) (lf 7986798647) (lf 7986798647)) (node (lf 3211625) (lf 8707773038774536716358) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 1315106069256880132) (lf 9150287705672744402968) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 135804250415315) (lf 123152819290188) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872496543862660726840) (lf 972868784883023880) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 9887797112474236461066) (lf 1116982327987077144) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 31339772796951) (lf 837755296490569756) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133398229021) (lf 127556167467016) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105591) (lf 8560036924712169029644) (lf 2105591) (lf 2105591))) (node (node (lf 14429642899) (lf 1335360) (lf 14429642899) (lf 14429642899)) (node (lf 1423205656265465884) (lf 136347495530542) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 860261) (lf 115455096930340) (lf 860261) (lf 860261)) (node (lf 3391773) (lf 8560262109091584475156) (lf 3391773) (lf 3391773))) (node (node (lf 88521223348365) (lf 1116976278524854288) (lf 88521223348365) (lf 88521223348365)) (node (lf 128107668906183) (lf 9298167921729048674362) (lf 128107668906183) (lf 128107668906183)) (node (lf 1957999) (lf 1062952873400983612) (lf 1957999) (lf 1957999)) (node (lf 3260743) (lf 7969822200036403380274) (lf 3260743) (lf 3260743)))) (node (node (node (lf 172037) (lf 107212852977692) (lf 172037) (lf 172037)) (node (lf 58827831861259) (lf 9297978751853001097240) (lf 58827831861259) (lf 58827831861259)) (node (lf 66526426882121) (lf 123159932829786) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615707) (lf 891813885987192840) (lf 8389615707) (lf 8389615707))) (node (node (lf 9346855575561) (lf 963877533110681628) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925142) (lf 837755300114546716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520860) (lf 891789698409218060) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034801) (lf 7969885229540465754124) (lf 8658034801) (lf 8658034801))) (node (node (lf 84628054252200188107210760) (lf 109964249923656) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564859) (lf 100060658925622) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 945860936248999974) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 891810587452260388) (lf 3211559) (lf 3211559))) (node (node (lf 778273) (lf 100059853537296) (lf 778273) (lf 778273)) (node (lf 981897982089117834) (lf 113257214492736) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200723048) (lf 1062960569982378058) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342675) (lf 7969903268128231079992) (lf 3342675) (lf 3342675)))) (node (node (node (lf 891803995751956615) (lf 113260637044752) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 129754989936780) (lf 1134990677303099416) (lf 129754989936780) (lf 129754989936780)) (node (lf 136903762043033) (lf 1117015860944175200) (lf 136903762043033) (lf 136903762043033)) (node (lf 68727732019293) (lf 1062958370958917640) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14161207443) (lf 837769597188259894) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 1008892084881031196) (lf 16711622839) (lf 16711622839)) (node (lf 15101305049) (lf 860278798225293332) (lf 15101305049) (lf 15101305049)) (node (lf 3293443) (lf 747678904554389524) (lf 3293443) (lf 3293443))) (node (node (lf 6107144219) (lf 15033983072) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 1116992771199696950) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 891817741525762098) (lf 16712016103) (lf 16712016103)) (node (lf 3309875) (lf 945859281344233508) (lf 3309875) (lf 3309875))) (node (node (lf 1237135) (lf 7516717072) (lf 1237135) (lf 1237135)) (node (lf 13893198023) (lf 138546787516480) (lf 13893198023) (lf 13893198023)) (node (lf 2040051) (lf 666609712007053320) (lf 2040051) (lf 2040051)) (node (lf 3375457) (lf 7969903270327254335548) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11476770955) (lf 819744752580083736) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 113259898847256) (lf 12282388627) (lf 12282388627)) (node (lf 121510733439131) (lf 105014769303560) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980484317) (lf 7969660049559096819724) (lf 16980484317) (lf 16980484317))) (node (node (lf 10268876933) (lf 1135007172595253302) (lf 10268876933) (lf 10268876933)) (node (lf 102816351084699) (lf 100059853537326) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 1062954525352886292) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 6936804515414115024916) (lf 3326221) (lf 3326221))) (node (node (lf 33537051025421) (lf 1117015865977405536) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486430125394151096454) (lf 927843783054721082) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 972882535221231672) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 1044956066809085988) (lf 3375425) (lf 3375425))) (node (node (lf 10805813401) (lf 15033171984) (lf 10805813401) (lf 10805813401)) (node (lf 1522266157846519826) (lf 963883575726948428) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 16712130775) (lf 990873288056143880) (lf 16712130775) (lf 16712130775)) (node (lf 3178861) (lf 8560280150977884684358) (lf 3178861) (lf 3178861)))))))
set_option maxRecDepth 524288 in
private def p30523 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x441e0fe9106a2070cfc8814637899e18da864c4d1219143d610990f4a1cb0cfc87250ef86a643ba88ec1fb2165420e3649082a18315c486050a186a24282851c351214542261a89088a237149410f509386a2424a829c33f20a540d625a903487d7134c1f5448b899e122a1e2c35107890efe1a883be877b0d441de42bd86820af2160c34105810b0e1a082c288170d4c205430d867e0c32183c33f060d0c1619f8304846308441185033842640ca209c353082510361a9840c87030d3c1c0443589a210d2219c4d1086510c6268843085770d0415d42bf86820afa143c215050d092e109824a87070d3c1c1437f869e0dfa1bdc34f06f50df61a7837c87830d441e043c386a20f0a208c353082110b6268842c885f134421744ed899a13b2249c4cf0925123e267848e891b133c2464491899e1242885c34f221544261709108a0bf134482f506586824192856d0ad01e9446609e87e30e2f207438b47278e4e073288bc03f06b5445601f80cd21f743ec07a47c58fd21f123b2c81d0ec9444e02a81e6a223080c2318152a21f05dc31b510d80ba0e8a885c05d0a960e0a324c2150c9e192414351098682180408c82bea20f131436484d8881f0d4c207510583de0c440ae818e8e471e2c39150f783fa43da881c64f060d137626284dca2030d0408c82baa1ff1f8c40dc81d103543f601f80f321f71fbc1ad440f8bb6103a87cc16b014a06ba207c0e5081d43de26286c909b242141a550f586a2161428c50f3899a118c10186cd09d90c2619f8308a1e3073c0eb814a8e971df43a550ef81b61042876c5490a8a1aca13bc20f04ed43ae0ff814aa1d32bbc5cd83111799439e1a980db081d43963278308a1c70d4c20750e18a6a013c2ac90df80d643763fc86ef8fba1bba827c34f073e15041bf474da09e1d3286dc0af04d50c2e19f830aa1b30cfc327830aa1af05b40da50d5896e0fe2869c51f0ab1434610680710485433e1d183e507053fee1cb838b1ff53b6e76d8137026239e276dcea9025e39fa765cecb219e0f2476d50cf878e3b2a866c3971d9f147c1ad4ecb9d9e0f4c76550cb8d4a1a7431d50c9823610c23d5c5710f564302863c03b217d43160e781d70299430e19f85cd0ba20c1a860c20d00ee090a85fc52306b91e563ee8794a17b073c0eb81528e271f7438947ef8f2e1c563be87148e8f0f4c1ea8df28e83141c284865a8e0b13fc280865a8beb07ec36284c50b4a0cf405782eb0fbe1f9441988110e4a1d344188705101e42ec13580c3018a16f42df823b0a6e0134038802f0ade147412187490e8e1f7440b86df0fde1d0400684fb0452042c2fa81cd0d36055c31e830aa177169419e80af04d142e635c863f0b1a127433685bd216f20a4415880aa16b1af41a450b3898a1b1426d501f814a407c02a802aa16300cc81150afa0961cc2856c7570e1542ae84b86cb0d651d5e412875682ab14642ee859c82a305440e8815485630cec15850a98dd61e3a853c43d14e5420e19b9082a14b00d41ac50a381020efa850c16f02d60efa84fc77f213b20cc3a6509b8fc21c7e415871ea133046c0a950978c96192428c50958afa16c2849c081078142462c083c1077a008c3288518a11f193425a8686a11b057c23c508b8b4a16fa844c0810785421e26281fd2106136c842c7870fcf1fa43f3508383fa0d320dcc4cf067e196435941b7836e073c0dc506f89f641bc2ca421d8a420872840c53b00a60da283fd02320fb01a483dc7330dd7209c3755071879641c283cc04f025201aa83bc3d907e541d64008734a0e71b543c6507184b63aa2837c7ff104a1fb210cc2090431087e1048039043d41b62b78590a0cf0d642ca90638f22200640b88008e8b418c3a2421b9eaa0104104851b20ce086a370c7950dc21ce4811506b835241a602180a8a0cf1ce437087951eaa01042958fc70a360d6c1cb8e44a0cb182c09282be8f4b1e94831c8250f19418601d820d0a4e086a82fc60b024a10c282ec1f1039a136439288330fbd416e39b8711900e1c4282cc6250c5a1aca82bc62120ab1c6c3f488208c6f19342474629874215a42cbc6290c6e1aca2c9c35120a913c62cb84f10b250f362b683cd0b2941562c2808b0781414e32b830681af035c06a81e6a03f065c0cf80a503ce035410880a90056065c0cf901ea0a3046416c814a8f431f743d0504f906620223ccc8250f491b5636a8798a09b096c7be4f378ade15b479b504b904a1d123dec11b03cd1b7636e87bc8fef14d41b346d98db21fda3aec6dd0eb91e6e36c879a8e7f1cfc41387588f570ec43d58748a09316543d288250ffd411e35c85bea08b209c39f47ab8dc21eaa39ec8250e79410e3ad9041902e1d1a81fc7e5207b2044382503b823e048c0155039824204740155037822e045401550358c9a05bc24746e7815e03121a5c33706951b962d286c5098e02bc0fd84db0fbe1f9437386e50f9e1c14407847901860f442de50338106092a818c1d103ae06d2817c3d507963f0260cca7b184210f460c502d83fe04640a9502b87960f5c7e150298422007c2858230a04f074c0ec81b4a04b0e241cb83931cb1408e104821aa043015480fc05903cd407680e901f005e00cc73b501fa03a37d401c8ddea03b00c401b803d1bc1406e80d8ed707aa404a80dc3d707a63b4a80cc1fd0691) (ReplayFast.packedGroup 6 0x489e2a08380a44b17240698400a44704cc07952218b9e43ba90fc5a50b7947c622191f0a43b0ce4320872ca4371b1c393c1f90e4d486602086e106a917562ec85d4a42f1904336521589be0fc2909c03d042d484604c81ed0321483e101811b09da1a7c219520d8bde10fc30c520b8a9e0e8a904c57b0b3945f605b917ca40f046c0a652058726434a901c06b20f6408a900c1790cb2123a8ffc6cf23f147f6892834c85f7057432082faa3f70ca486c51f9840213b28fbc6c923eb07ec26e51f38bf2044c15951f1821217bc20c513d895244f28f7c52706b544f618a913c98b7112421e8c5aa3db40e4015827f057d47ae16581070be20aca8f4c4431871476e8ed8a88a3cf049421a51e58bde1872806cecb07960f5c80651e3889230628f0c0e301be079a8efd00907963b5a8eec44717e9476e2228a64a3b3128c2528af0a3af05b419181aea3ab05b4185519780c6465a8dec11323791dbe3b78780a31f0cac8c7512383fa448a89dc6472275474e0b690e4a1af12dc10090d6a3a307e485d91cf8d8e42743bf834ca39b07b435c8099233546463969190a39740fc0615193a326030a41dc4c5087a042441d84dca3930134114413f80c604fa8b1c1f122c5471e31f866ca38b049421951c3823610ca8e0c35306a212328dfc16d036546f62fc82b08f6f1c743db51bb822617e441b51b98e4606428dbc5a50442204289ec15d0c8244f40c851b58e2e1bd28d9c11b106546c619c876d0de60bec082826d057d46be04e86ff0f2d46b636f8748a3571b643c751a98d521a1a8bdc33f22f5469e38b8783069946962a38380a34705bc25981b4a10f421c1ed51a18fa21f828cfc34b032246763908786a2af455c1ad519b8b1a45a217ec15d05f946660b4816b00550bf618a82fca32f041c09f51958b9e439a8c9d03d0e491ec63e887b0a32320242de518f82da43628c6c1650dcb191c372518b8d3e1a9434351898496097a8c3c6cd0c9e1a1a8c2c6bd06261c9a8c1c7af07b5460630186b2a2ff0e9c8bec5ab07b545ee32983090bab175435951798b5609a28bbc55922eb1b6439951738f0e1f9c26e5171807602828b7c583049545b632b830aa2d719342588686a2d302bc2d28834a2cf05741888190a26f0c5c89b5087a10e030a8b2c0af0185458e25386bb09b5451e18b9146a2c308ec85d42fd8c820bf23dec4d10f79457e22c9098a2bb018c06246f98142156436c86f8a23f07f488f515b8e2e1c0a8acc1c30e4d455e39d8796a2ab40fc26e5153a13a1c028a8c647074e11e28a7c20309d945361a4871b027d452e81c82c0a2931c24061514783de129c88f51458cb2124a8a1c119057d17de3ab84fb04ee17dc2d0872ca1c3168c870514181620f741c885bea27f02bc393c34b224a030a38fc71f0e4d44f633687238e4620ba89dc16508f144e608c82c0a26f1af41a5513582de1242899c5a307b544c62a58380a25f18fc23c512d8a4a446c83a8594a25705e432c84908b831aac21945bb8b821a342dd512983de449e363834aa24b1c1c3c351238d920d2a890c7e70ea5447e364834b210a136a870c0b107b5436e40385bea137064484d84daa19b193424850c78f12205238dc71b0f0d42d626d90918fce204a846c7090189421e3d78700a0ff16ac135505d8dba1e4a80fc63f08ed40660ef8152907b1cb43ef483b8de61f7a41cc6df0e5120de0e687ec906b030c2de87098e122052419c36d0865056e0ad86d28beb0cfc2fa48318086407a0aac52d02a920ae262905c8dcb125c372482987224382413c03320fd209619b9086903b0f5c8634817806a43323d5c0770f55204619e90da901f0cdc85a47e9898e423210ec20904391f761a8909084e7083c13942178412085a1a6c337069909a619e8268848308341204243841a090a373c1f90dcd136e26284da85670cec1594229841608a2113c20b044d09ae19e826a84cb0cf41324267867a099a13dc20f04f509e6107827884eb083c13a47d3866e40621a4c33706910d1e19b8346868b0cdc1a2478b807e0d5a23cc4c708f10f6e26583da8e3b1e2c38e40798f1601e23c4c78b0f111d563c587548e131e2c38441cd8fd20732390c7e90e411ed63f487b48efb1fa43e947078fd21c1a38dc7e90e3500363be800c8ef71df43bd473b8efa1cea37fc77d0dfd1bc63be86f08ec31df43b046df8fba1b7a37ec7dd0df91b8e40886e2900f204440747b390221eca3a8c8110ea11f0640e87c08ffb20ac41447d190561f423b7c82b0edd1cb6419872c8de720cc37947cf90661f3a3d7c8330f5d1db6419876c8ec720cc3b14167900e059a3ecc8070fb11f2e40387ca8eef201c3bb476b900e1daa3ebc8170fad1e9e40b87a68eeb205c3ba46fb902e1bea3e4c8270f911da6413876889f7209427d46d3904a1b4a3dcc8250f711a6e41c869a8fe720f434d47f1906a1a6a3f6c83b0d351cbe41b869a8e5b20c434d45738ffa15ca27dc7ed09f51cae3f984fa8e531fc427d41cd8e5a0732392c72b03991c7639781cc8deb1ca40e646f38e4a07320b3c71d02cd01e637a80788dc71bcc03c400d8dc6003236fc6df00191b6e36d800c8daf1b5c00646d38da6003217dc33905f50bf619c82fc88ef131c23b44198992106220dc4c908350f7626583dc89b3131426c44d7898a135a887c4cf221d)) (q (ReplayFast.packedGroup 6 0x34d22d9c335210e319c69787290b663462394c0350a6a0e44027820f079215b41ac878d0f2e1e3c36a84fb0de2495a2d9c03518ce14d41c8804f041e0cd492d8d050ade49743fc87290aae15642e185c90b8e171435f85b31a3a1fb43e2926306b21e343cb86d50de20da48f8806aa4c70d041e983d71a4a32ac930c47b010210441e1801b24bf141c118525d806a0e443ca835a8fef00d41c887390f2a42941eb83c90fed421e01986e1102d1fde29a8391009e1cc439c87330daa1bbc36c87f700d601a42ab81f3016216cc843525b867e49662c2808b0495495e36c87f706d217242e385c500d6155c2ac85a323e21afc3e287eca3c71cec60cc033043929d660c8c1523c629d292ac571076129ee53d9251a4a22d7a60cc415183210ec2218a76a4a30b1c1658bb8a4931b743cf51778a4245dc10e507ba0f601aa91ac44308922822505ca0b133e10f4506522b899602dc0e6504f8f361b5a4c8c9910592264a6a2c6df0e71350e1a08d418a9601741184d3f8af242221e6c525204641d41e64d03803202a205ac0b51a86340c1e983d524a1340e6818d3d808234ee29386e106b9337e39d902298f71cec10c43efa33a063a05acd030a4e010481187390f2a02d469d835b071631ea05acd030082149c81187390f2a31ec05a92351a8102d605a8cdf07de173c9154caf826e01aa1f7cd3f1a8a1aa40ed924907de413c1ef8d3d092632ba1f7cd3f1a8a0e7492484df0d52076c00c925509260f7c1f75255995e34f41ef83bea493340c6a08c7b248f00cc29383951a6932be05a8cdf1a06137c25d817b0352149c0208caf20460f2c91cc07324271ce437e80a09a7f340c290804120461ce43ca8d3e9a930f7c2c94d3f902e31ea69cc521008234de1c98d35a2ae408a699c53506c531a61f59214956f11ec84442a189be11b205acd3f1a0600f41508d43156e1ce438980f3016a34e434182931a6e04cc9098d40816b492469f8ab70e621d5c681803d0e721c4c07a80f31a66491c6a492390e6a200405a8c69067e0cd418883170b1e1b1c92a8d37051234d413985c70b8a041c15987651612169439752559a7e2adc681803d0e721c4c07980b5067e0d041638b3aa49334fc55b87310eae340c01e87390e2603d4079817b016a0cfc1a092491a720c440c18279195e34d42e88287249f004c01080a8a49302d4149828d1a6e34d41638276a48f340c01e8d3f0542350c55b87390e2603cc07a80b5067e19fc9098d41026634dc1498d39247b0c4418b8b9ca42734fc681803d0542350c55b87390e2603d40bd82f09a67149c68142a19a7e340c01e8c7b156e1ce438980f501e6061c09782a0956f484c68142a19a720a4c69b40b5854202d492342a19a060a846a28521249e00f481187390e2634fc92480f485e3137c26140b5a49e03a419f81d503b60c3c05a8d3524aa32bc0d78183156e0bb46998251016a34d492780e903aa076c1879255035e0cfc6578183156e0bb41788341155609c468182a11a8a148401e90230e6e1ddc18f8aa10e62082463483351a9248e433184fb0a6214cc91e5255816a34d492b82ed24a9495e19f8b80a4a70b8c52040b5816a494a92ac24f1a6502d668182a11a8a1484927803d20461ce43898d3f01ea340c1508d450a42493c01e90230e720c5405a5253867e0d042e882870042004c68182a11a8a1484927803d20461cdc3bb831902f6060c0548caea4a332bc12d8d48a49f337c14a82a10471493638380c48543340c29382a0a49332bc5d8809913b50a8668182a1007a408c39c9249016b1c4c69f8d03007a0824634833f066a0d0407980f503d62f3c5c08b0f168617940ae8107179a47ac3b381cd016a02cc36f52499a060a8401e90230e721c4c69f80f524920cfc1a08b8116860c541388d39051a34d2925c5cf0bd5492668182a1007a408c39c87130e621d5c69f80f301ea492465781831a720a4c1468d371a6a04cc13b8d41059618c45e65249867e2e0418a924784ae34e269fc0cd019634fc69a9245867e0d04921c0e50bb60a1a920c5790b390a8666f8297054148fe26f847085430a841478d34a47315bc91c8d328bef085c91b809c8b43000c0028243208609e2150cd0318f600cc69c82a1049e096c6998d4905da14942b790230e621cdc82587570eee43041218319063634f4005817b0cba199413c8d430b9234fc23d84c0854331ec69c8d0318d20cfc19a8341195e168459b8b072482352412f911b247208ec39b85f70eee0c6c3308663247e0a541508d36a4830cfc583854f0b122e142d289cd10221d342dd45f79a06446c39a88010a4a0f5c2c845a19a0600cc69c854f046e085c69b87370ed61684307863105aa04dc6a045a19a0600cc10b873510021cdc3b5873105da34cc17882ef068216842fb8aff97ba0b2c5a545f79a06094452d8d4901fa149491c858f062a2b322d0cd331a060824634833504a23524292923915fe0b5416786bf04e209bc27d85f70b4220242df523f8b4a48f613387550fe52bfe19a812d026a2bfc1658b15247a278257fc33506822bfc4df923d815e42ec3a88724a47701c40505239867e15ac2b6824b011634f2868c56f21a148de37d8734a46b0e541ad5233872214d4918c04f06d148be01e80f320b7416c811522d871214d4869522b883a439a914c04123dd) (ReplayFast.packedGroup 6 0x17ac27e84ff0a5634a429b87610b92347455b8d19079201dc86087ab0e920f643ca86df06b2011c029838506fe34523b0c2790ec21caa3bcc03f01961de2663c03f019649942968d050bd60bb43bcc5c3215a09e23b9c0cb0ef234bc932852d0cfe34142f582ed0b860c7413c87570ee51de63bc928d0ad615bc663477980f20f2468c84df24b611b42388d05082a0e141cd82ed1a2a0c7484087a10ef14a36291803f20ce0e1491f52838d86498e30e875f90461e241a6475b8d860d32200c0cb080213e427985c30b9234749318d1125060f4c1e48d251a3211ec92784108803344406586a91a0a0bb401f807904160cfc1a082790ebe1d6c3b087132082100407a90c11a3a061c68c8d2508f634fc8448b3b161234bc2b582250a461caa354d25b24ca31fc68c8d2f0ad60f24291928288033444354833f0d461e5c3df8401080611cc94685e521d24a3c69786870a460d6c21f84bb09be3482947c4730cfe34fc69284751a314a3693190bf07a61304692528b87a642fa944c25719554a1e6828c7f250b13fc28785eaa4df148c92d8c7f1a3215ac1e48594998f31fc6824c959a1201e414e8cab192a148c69792651a0a331c176825d1a21331e19f8341167532566848079053a0cfc1a08c9519b6331c5a18b3b059a2db414b85e51a220c4c5b74cc799b601e414e8cc6a30b02bc0fc9184998f0cfc1a08b4314722cec14b80fd1a220c445584c959a1201e414e82c5195603a4065803f198e347464a80f30e161c443ab879304ee0d742e1825b1a5e0f4c1e48d251a3211ec208924f035a0a62663c03f019601e414e85c904ee1d7c3898c9501e531be19f834118de331c655828f0ba20a3414392770026008412d8cdb1a22093c682803f1a5e15bc94183c907a63464692926f0e221e4c1ad8c77070a0e541c58d211a2a0f7c90a5283807e0cfc1ae87970f221c5440080f50b2a0c5c940c315170149be93780f4a4fb0f7c1f95273873a15a2931c25b1a5d350e39e8226998f31bc922833f06821744143828f0192347466d803f0a3e148c28d84f300f2082c2e88289051a34446948cab1a5e34349328d05198e1c2c3dc840308e634fc68c80770da6013463b4cc781e603d409981871a4249cc6924c6f8a4e4914931828f0082350c6638ca7019a0a2465c90230e721c4c079812f18dd350e93e92770082408c39c871301ea05ec9278d42a4ff14242808568a4fb33ec12b833f068217441438021002614ac639924719ea18c41d080a903aa076c0d990d50bd549ee39c92798f2a0d7293bc0c91a8549d616582cd168549ce33f86310bd549c6294856880cb01340978064a4df05ec0544a2385920b345114c7f867e31fa936c58d106949ae9338078a4d301340355267844208e2932c33f0af631fa931c54f00f208841448238900b337c40252618c2e15626acc56f0ada356492d8db8a4bb32cc92d8cc2a4af14d42ab46f78dee1e641d840b58b9e438a03cc0b5046a01e2916cb3d05962eb282ac50f049536ae31885689a870cfc1a08d3498f734249228d1c98cf42a41ad46e1835202a203cc0790b67147c2938d2880f302d403c85b30dc11bd63b286f48dc301046a186e11b551f0e283859c8f671ecc3e145b3816a319c2d9482998f61fea394c0d30da50bbe29682ee8c8b08cc14c45b3816a1ca403c40d9867e0d0406c82868b4f04248f28573a0aa04f21d5d21f0e9a204203ccd2900f21b543c683aa80f334a46a18d15071201e466d803f222e1e5c3788cdb1a86345463b9087025e08cc68640798b6601e469485730b4e0da469245a78b4e350c68a83890a6a16241a082950c8a34343cb86f118ee013c1b3922d0aae421c03486150b460b2c166813501622cfc1ea88348ff315e4849464586b6169e01a8c768ae734a43fc879507550da629683688757205c63b43698cfe0bbe2f5850f0b3908fe296867f0bd501e6172860f1a86345469485891a1a177c63b83890a6a00d40278829245a04bc3fa87f919b61b543ab86ef0f2a0a3c14b836706d201a41ac8d091a2202c420a820f21ce34742e480d309f609e436985a7047e0eac32282ef012601e42b951f188f6102a641c0411906408a843c04f00d5323601e812f2405320e39986d924591b8681187390f2a0d6c1c58c9e8b670cfc1a085b30dc2319c6418c8d003634d62e88286991b320c19f83410462142414380d90192323466d828921fa343464ac12f18ed323602091570439320e6a18d5f1a1235c4020821d0fee320a633cd4307120e5c64646e1867e0d046948ddb1ada01042e88287051e004c064802119f6408c39c87130f2a03d440e817b0152334a2d9cd430b6636ac6948ddb0082327c1c58c6719a60f5c3704c679a8636ac1c5804118ce36e41e486e18dc2429263fc07f0495319e6a18dab0716013c020834118fe408c007873104621b546334c7f8102350c6d5838b009e010411990231b0e1ce4377879500d6429409783d3015233ec0d48dd498cf141c297909307b20d9a3e2c4df07f116ce2d987c51946319c648925b192a15bc63f4c9598ce324469a85c30b9201046a18341191a32541c490230e721e541ac83d307ae326c9308c6e9a6b010469a820f19be1caa69acd430a6a3232633c3c90082350c81187390f2a0d641c48c8c8f8b31dc2d9cd430b66421c68a47298082))) (q (q (ReplayFast.packedGroup 6 0xf244ac1f50279224e44988950a3149be0f781f903ea26324b9c973087a25f27f0c3d307923f82932cb33015e283292ec585011612d41e151418b4602c43c387850e0e1ed440391410189494e2d68518a39702bc8e5911c904b1b2441252358162168c1ee522f8ba217aa911c08909060f0a8b3c1ef22cd2a4e16482c71525445e1c49116a40b105c91243a9819a48ba01ec03d0751333e6678aeaa3d300041ad51e78ef21e8439c50afa15e43028d5c03d2045467e06692228e1b1bac38651798de21e8a8acc033009a480a3b0c0d30b921d82869d1ab21a544c6026882684eb1d5c13a5119872e42926c8c17b1b21441e1e5839306b1436e0fe86c9069a42148834d9d9b3a0d623dbc7b707b5134e26684d307e911d623a8222a1af0bb4860436780a614ec1b350d59862110c61550ad8dba1b6a82dc44923d1412608481f7087a1aec88c84d89b3b1e5c37f80a0900716544018795217d36661e5835c8827143c2094d918cba12f26c6c3d506b935c615f82c1050235b611685189ad702dc8bc40ef8fde03ba6b1c44f0f931f243c74d5d86661a1a6a6c6c70b4607e46a5ccef06993476362911d19f742442df43478d8e0d1a677d0db0f0933a62bc83bc99c71b3425b91f899af12a404c81ed0d720c5c8ac919e999f2bc424c8ae8998f19640bc830a997b0c5c18a8a40996b13bc1ad4cb380ba44c2653c32521c932568d58556941748d4505422780a6089a385c54106fd100e07a84030f721c2a63fc64d091531b60c183a898d715e41e04c6594e611246054b9d8b0a0f0a5cac73b223505261728470828705240a181e6968712e40b784c2967705bc249482b8a6e013411343b180e615b41d847798a6a0e4402783668eeb14dc8e447738a6a0e442ac43b187a20ec23a4c58d17e51cae1c3871187ae0d62371c60b23cd1b7e00c83c08cc701cc2b683d120920ec2319c32b21ad168612281750609059e069827902ce408a139c5a109e60864398904b0eae09ca2d0c2750b421d7439b8216866b0cd465a45c7a0ba0d7219ac335052e32f22e2d0450e65170e2e7847b21dd09ce13a827309f2002c12143358082149c81187390f2a01e419f8341066a0bb459d8295053a32e219ac0410a4e0d74659925d0792094466b42538d860d24387861c82cf1d5c398405182ce100412b8ca718de32d40288cb324ba149c02090230e721e54129835d04c30f2466b405181963194293804100a20a4c65c405180f2082c19f833506820a7459d8b011686408c17b8261047a0cb419787390dbe2ac45b7805103de163e89b86f30efd13de0f7919e8753416c07a422381a6088a120c5270431088e2e4840282cf100463781671aba33a465e80410a4e032c81187390e261e541208d9d217e03cc1ad83d302520e146cc82991912088c1ca923f1b29090667480410a4e357406590230e621ce43ca8c8924ca353403c820b009a1b4c03680771b2215e41e0835b07160f7c6c64223808201e430786350c6636546cd8537043a45d49024167880231bc1208cb5194e010429380cb20461cc439c87370e6a1ccc39d87570e261e543bb88010db20a64111827909ee170c0b38cd70752183c31a86331996481466943a98a5a08fc2f58ccf0cba061c18e41678eae412c632816724ba0f241ae4223819603d4176925d1966032c1a08187062a0c4466783a919ae19fc5a78b1704e2088a1d4c3c90ada1652111c07904160cfc11282230e561b4c2b5806d049509062008c6f0751060614e82d282cf1ddc16280cb00f20cd4176856f030209e413982410486198c33085c50552098c13080750fda1b8c0e681eb02cd13ee098806a8303032c03c833505da15bc120824304f20c6c18e82730b1e098c13080750b8a171c3638181055220da1d4c0410a4e0a6481187310e721cd43ca880107521c441ad835d09f6096c6b844fb8e9215bc1e483d31ac635ac04084fb0ee617ac32e858f070a0cfc86a90e9046e154c6b6477389fe14ac1e08d6d07be0e246af44fb80f2082c2e1850f09f60f0429d83df1abd1d2631a86331ace0e4c6b647118082149c81187390f2a352c92d926506ba358c1e48d7082cf0bb43bb831903ea1af41a687870efe073439680d100ea18fc0b346e3867e03b418b92528753149c02087110e92408c065807904160cd41a087310e721c4c3ca80f501e60d6c1ae818102fa061c3b9831116862c3c1548271044a088c27d86d30ad60ea40598c7f0dc631ac39247738eae0b1403c820b067e0cd41a08b3b16122e0413c82a90556088c18b85c90b8e1b4c5ce80b305ca2e6c22586c30c3a20ac4108b970efa073423b8c6d09622e523a4c0cb058a149c0208079067e0d04176902316762e0439c82ab0e261e5407a80f306b60b940c08b9b08964a0a388c52700820cfc3888ce305da408c39c879506b60b9411b8b9b1732154c67d47118a4e010492d926519de33fc81183c924f51c3e3c48822880331bc6558c9525121002354c25b0d0d10066868401052a336a200cd111a1a34240ea81db01d2032c01f840102f606cc354812905ce03b438787750e911aa601f80cb0ee6348407a870b0e221d5c3c986a91a0a0bb413c84f306b60e5463b477590021dd432e867f1a5e49bc68282ed06391dce31a87730cba1d269438cc71a5e148c01f80cb00f2082c176856f0ef2) (ReplayFast.packedGroup 6 0x416c9938a8496eb0b5c3f88d7085030b5c3f8812525a60a046b64af78d8e16f255ec34f07451c8e3918313062e2af2391cb9f06222bda336c64102ba19b223bc63f02be128423b466d8e4619b257ecab5058e287a47eca9316e9228647e88a095832bf4189831715812bf657e831117452dee54d82c716f54abe35592aea6d70ccc8475369934a278a84dc1d703be023481b500d8afa0f841de470f83f61c3a765cecb07aa4032387c099094a426a30fd2c31cd908a6387861e80a7014c114513587b60e9489a49a5934a269c18a89cca42f163490b536783a213b29b2c36d086944d625991349f5b3edc1e48fac925b1b0c49653638952127c62249a586260c5c4d2536188b2053a9afc1f503d6269a9aec5750b394d6e190830aa6b307f426e53578b3614629a3c7fd0ccd444e35886af268e444c11851b388ba46ca9aac0e508214d4e07e90eaa6471a9c355832125ab09f499183089393014c96a49919392264416682cb137d27264f0899f058e27229a8c37700bd4abe1f292aea3bb04a48ed91dd08962fc2598c43d16612cbe2248443165d282e0948a0a86e30dc402f4d03801e340a9a7c32d01f606ba979c4cb25e54bc635386ab25e1284650a82c91421220644482c9110124b635b8bda91fb24b416388fca69b0c8413e85a09abb1a9c35084b71ab94d2e361834898b32b2c5c1831517b5315606d810295730c4c55c4a8d98b231545468a9098ab11242218c54951b10ec54647ab85da1eaa9a4c6c10d862f5a5bcc04f104d28f651e82c914b52bfe5bc8afea0fb00cc83e8216a68f01649944f8f809e01347c75345a41e47b27fcce6b07163fe29a1c1951cdd4c562649314a6830e4c1ca8e54a67f3fac1cb8e50a67b110c5f652c3a58611042258c3ca5874b0c544533b8afe092a99cc52b261d4cde2a1837aa66b0f247b7513d8b1a44f25c2cbdf159a0c545c24b558212041c5aa52f9a6064be2999cbc5179a10fc5d350cfa19e150c1d153318a524c3a997c4a90942306a996c523254d4ca635886a70d5e1a84994532b8afa0f027ffc38b1ffd0f7603e807b03cd0d862f7836107ba106a994d0ed04614c9e21d8a82a64b09f4653932383ae0afa8eed1dd18914c861cb8deca63f0084081531d88922f22472c8090b6d222644482cb11c94bfe16c92fea2a3142428785b08fa3132c8a886470fa14c6e08385f10ae54c660ae922aa62f0e6c21a53158bde48723b0c20f0ec14c4e0b68323262309f418447f18422085415e47d18fa21fc2987c53d0ad1494e2d79252850b0a14184481990323f92986cf13071637f2985cfc907ae3aa2984c55325514c1e0218102a60b10c4216812306fd4c0e1a9834f08594c062b3863a85030a0415f52a985924aa297fc28122854bf6323816508ed4bee1c58f6ca5f340ec219468b9dd60f2477a46239e420f5c73f461f8c461a2c30f52f782de06c297ac1f1134d4bce1d387b6a5cf10cc973842c8f6345443d8917ea5e3124c0eb84348e471c8c0c752ef896a44d22b9c5730c394bb613e90648587049416152eb809e48cc974d17900d1089e3d0822696f30b341638b78a5cf047c20852e584fa329a971c1d705854a6e083929a8daf1bac36b52e18922122c0b990e2a5bf1b1426e52dd8d8a135a7fdc4b109210f760e383dc9cdb3fec73645358a6a45da96dc43d18754b66020835ca5af035c0934b4d8aa62d328dad1b5027940ae8158eaf07923a9a96ac53b06d542fe1e490bea5a7049416052d188ae18ea6a1cd430e61400673a838b2001089e29d8226a59f403c1e58edc901f07bc18b880ea59b1f443c052cba3c210427fec1951cde06ee1c38e5e832b0e2c1ca8ffc8327064c0dd8194a59300041ac4c5998be2a5c21e8c58a58f31345e582c916d54b167c183971c354b0e21f8a829f9f3f3c1cb8e4aa29b07d48a652c19d360f2c7ba5025a04a313295fc17906194af60518f75078e3e0282bc5f120ae465a95dc04d254d40965438449188d39b68128e6ca3b747748ed52b98be2041c41b52b78d8207dc22484dca5574aac70552b5879242923d0c7430f424202959c3c91c214ab69568395070e383a958c3d107b54abe22c91c2a55b38541c58f68a5570e2c7a752a98be21882051c3c907a63dc204fc0a30006027a953c03500d24a9685490a4a1ff43fc26e4eb387923aca75cc3d707923a4240cc3cb1d711d8e2f8876310314a8e1f09092992b32541ac481990321872418c2111061059e2e481668b4f110c2d3483b83ee20ea833c52320cd0cd663783349b3300fc6cc51078076441a395c03b0e5531b601c8c6c8fef148c3fb43ab8b4a0eaa641c51f1905465e0f99196a27f07e489f52938a7a4a4a8e5c1fb23954a8601d8d98a22f147c88b4d8d80763632915c33d2455477622491dca2ff02dc8bf515182ca45428b2c1f922c94a3629392a0a41f048494651a388b2483a17dc31505f544de0f79136a2bf08048d150358406457a3e9c6c90fa5133e2679034a54301041ac48aba54222ac48b8311119122ae189831711554a86480892f062a22ba88cc51f22314a7e28f8218a38b182c8e2529d8a7a14fc359529b8be20ac294cc0210026068c054529782de123a285c50b0a0615a294ac1d703a206c2949c5750a521462948c54306fd4a3e02b81e6a51b08ac160528993ce111c4cc52878196)) (q (ReplayFast.packedGroup 6 0x423e0b784b5211e096c0da4cfb8c0218ea48dc5a50d8a33ec9e749198bb61b8a447c91b123200aa446c88f111a00aaa27d06508dd5136a23943ca7c7034c9f152d78af20f0a2b1c55f0ac61462655c6a506110cd619a8caaa46f4b5c0f3409b8072408c91b809aa89729cc6038443181d512628985050b39511e28885030b3913fe28384ff0ad1511630082bea88709fc15d5441a33206baa1fc46302a150f626f8ecaa8770f7c1cd9214a87300dc0c180a0a86f07d40fc899c8b2b15bc2ca543595b630442538c0a841b083403886d2a35f46bc8525433808200fc77152198a4e0e5490c417382e6039a8bac521183245d43b94d439a86408a842d3cf210a4b72a18c16f040212cc0d9542f815e464aa16c5ff085950ae2a0837aa82b173c864417782ee5052a14c11b03fe0532a0fd41f0cd11f5e3eb84aca37346e43355427a0ca176c82f5425849e331aa11d4090a320edc24852978b9a173c94b542182f21964184541f905e1e241a5541d8bfe116c419541b8a0a145c2f554198a5a1672a0bc52b0bd550061a8852d28011d265fb874917c550560b9802aa8270b9c0a8519da13a458282bc2cb20ad0d268ce8348a823077c21a540f83b2124aa06c64d092545160bc9144a817131c2628c3ea813194432a8518a80f00540138102a63f004498f54058a7e180c28c54038996131461640038996131c00147cd8e761f32a00c5790a314ffe12d8caca7fb00ec9f887a506b14fee26584c700ee15c41da43af8036040a001c79d0daa1e9c3c683af00060d629f8c4cb098e4fc29fcd05d06b54fde36a8364a7eb13242628131089e4fa43dc87c6875b132c263856d075934ce26584c91a654fce3e5844ea7e301cc1d753ef807e0d5c9f6d05d27d14fae0c284aca7d3131c26480cd07fd4f9e1d787990fa94f960278364a7c7172413b53e18c2e0e642ae440d88fe1044206860323850ea622f93c284eb02dc1d44273853a085c139873109f209d29efc5dd0bc6494a9eec3410c021aca82bc44b20ad2e760458b9ca7b701749ee5021a04208c297dd3db072e4bea9eec54b06fd4f6e70c83891c1d38d630384328baf38d41c38e328ba7175c2e986b2a7b3180c35985d708694f5e2e685cb0d6541fe18480e70cb2194c2054d83816e41fa6bfcd831afe079a8b9c6c903fa45ca2fdc5fd0bf61462845c6c70dce1c2484553d5869a071c3c18717027d469e0fc82c7234e465a9abc59926ad47f60fc91fca7a70464101910905c20a3c0a753d185c244e28fed1fd018904fe0f9813e8e371c6c96e53cf8d8a47d29e6c3b907d54f2e35f91f50fc61f9440d88070c324f2634a85bea78f0b3484153c58852016c1c053c38bfe10ca99bc37b266e4f062a386b2a77f4a742b44361887e0d829dec6cf08ca13b29ddc23302954ee60fc9388a76f16942d553b583f20d2a9d9c32d01fa06da8eec1f90d8e45041a5517d8b4a09ac3a685aa901b16942de874d04d516ae35f91dc875316ac8be83a904d50d862d186bf0aa616fc40688130f820d829d8c81b0e054ebe8fe80c2a75b04640a553ab83f208a29d4c23702950d863da8360a74f173c20553a58a1215a29d1c5a327114e86058921aa73f16041de43a98f6a1d4a07bc527075103c607b800501e14e76104804d1a8b351410b45b7874e168c35c858d093a18fc2db88130efa1ed423c938183860f6a62cc53d1b5530f61a78c3c95f70c4c57d47238e463162883c51f220d019601880648e57148c39545b18afe16c29bfc52727014d7e0d4937e925b1b04496534983e64d7a97fc6bf26913fee3268ffaa5370b2c94d52ef8c0a4bfa969c64d25dd4a8e30592d2a52315f495151d38656474a3dbc4cb0f6d433e55e90cea25344a496f4ed387ca4a4261ec5430a312e7e36084d892e73b4c1e590048bef00e42fb496f973e30f46244893912625cc44f48939126225c221896e9127112421d8892a73715f41de5399946a3d829cbc36d23894b6e96d8c46a72b0d7425587d78fae1e429c9c49f094a30fa9c8cb09161e0c44552538f887e30ea9c6c1ef27054b6e96d8a86918f244c18888c6a16b1b1485a85bca7074e0c96e538b84fa440a2d8c5450b614cfe9a0933ea7134e0c89353878bca11c29c2cde9071237c29c1d0c715ed495603b9254a21f443c6354f87809e3e1a8abc2410a4e01048ab4f29809a013c79450fd819a43f29c0c5230a3e3e0a9bfc04318a94df614a814ca6df0c449b74a37859228da9bdc5250a3a3dea84aceef025e3d521f4c3e921294d5681b81529f23013c0268f908bb7176c9aa45f780e217da9bcc52520454dde341829895274b0c5495375859a29da894c6c519f533be3638cef22514dce1d08238a6e3126c604536f82ba13da5a0c2cb16812bf6165931a9423284457e533d83ea0b3496e42298d8608a41a652cba3c21032508c2cd142147762a985be9527299499e8bf494771aac2a19305266d23f60fe81f5112d228654988fd059a28ea357c6b10d5e4b2a440c8811141476e8ed91dd15094b76363834c946b149c90c488985920b3451a488191020b344445091a5ba42442dd4b7396e60b1c5485173a2e6420a9b6c38b1d854c765e6931d14a54c9e16682c910fd498e0fe905b8d92137484291229ae304c477f4c3d987a10f45444d6da18e449a5d1c6c30c1e17c45499262973f) (ReplayFast.packedGroup 6 0x2234166894a8ebf0d3c1d188f90a9e08d43af88c707da0e144688f8f130e25ec83e498786a23dbc1e583c9209a3a524bdc6c70066085c39887390e7a1bbc03582cd11ba25542d285bf102620243da909d246a014c6c148f9869e0e8c11a82370ebe1b1c1c283511c8a3e247df8fb91eaa3e3c01a853b146a149c1e583c91a8644c40fc91688ebf0d3c1d1854f10e624843af889d0ace261c16693aa8ebf0d3c1d188c710e6153c49081f90ace332c4c388f90d860b243af92a891a30d4473083c9079639bc12d8dec918f24841a783a311a225ec2a786c926b21f8c3f5881b0f12448c84182c50ace08d44c392a9278e23e444e9101205a09f446348d192be1b14468935912412346362834f0746153c3f2903d100e16fc2dd859f0b4a0d3c1a883f507d6234442580ab03f60f5c06140538a76014aa44c33b067a232aa06c35106a65032a43c0af290b07ec0615483896231fa55ec5671579219e42786e310cd25fea41897f0d8a261aa41c6bf0d8225eaa40c8a90dc622fa63fc35106a631faa3bc11b085d064604c8190a77b17fc98145a78966169a98dc34f06a6046c22e842ea327080c9de48e58bfe115c981476383ae07440d945a782de470223cc8bb08f2257c3b187d30b4e05bc4ae84c702da242c323833903b2073c4b2904923264c6c44889650b120d3c8d193bd288e25644b390f30d7e17bc49a872d0aa6239298dc1f310c5464e43185a702ae05b4485833902de25742638763036e07644b290490fa616243549193290e03f44485193839a204c57b892088f311e44905049869e0d442cf85a307d6253a23cc5a703b2218c3b187d302de25740b6890b0c8e055c23c47d386a23b2c4a144798b121b240fd834f06a2250c4b2849708f2253c1f5859f21691d8e2d3816f12ba05b4485876312be51dc43147638b4e065c0e7834f10c624843b194871122468c4ac811320a223b23b1c15703f205b448583390d5205bc4ae84c7011e464a354c0af11ad169e49089432092169c4b586bd28fe22440fa808f10c625942c6916911ad169ea3f88910d52257c10081b301d2338c21b876303ea0d3c1a985e50b4e259a3b1c6c712c91aa6a3f88910fa62e7c354890b25ca329c476892126361b242f289670ec65202354c92123822574354849712851aa636491c112ba059419c947f11222e7c3e981f7290e4124263948509b21f7c37994830d421aa25cfc449087a2e7c4b385ff12b1521e1a78353020e0424a3c548582ca0ce40fb84c7069e0d4c35286a7173e13643ef94830de60414084843512b1520e1a7835101560fac4a7947b8162218a5cfc437087a4c0c4ac47d3a8fe22448e0895d0a2a0d3c4b5849928f6242c3e9896712420c4c87b8437087a25642ff92e68fa751ec48591c112ba25ac24c947f112207dc2248b9f0fd61e244908313059a1f4aa3dd47b12415206136827d253623b2a3dc96b28fe51ec448547f83fe03f40d9547ba382257424c8825263713541a78351058a0b34163896711da4c4c13e86a7288a077c1f583f4a09347044ae9031036e06d407480fd04022244490895f2636242ca3d896b0932412416282cd058e259c476947d84fa5112824c34f06a641244ac842f086e436aa3dc28f194d4c6e0da820112be218c8e0947712b9169e166931b0b4e51e647686e312b151de4a18965231a235aa3ac16901f606ca960c58d21693ae675c92c0a5ef07fc97b5473888a2f32a38c62f0da119f63598485224919d633e86750d65334e6ed83d719a536f624b84a515d12e861eb83cb1b7915d62ba85770d652e1619681b695f71b2c31d4abf970a2bec55f831717412bee1888afaa8df173c208546d810602142c3546b8d561a8431d5469823e10c2a33c5ff086151969178298a8c700fc1ac54618a3e14dc64a43558a460d52a2fc0a5263d42de33f94188f67046c2ff845f086110662f784430212168c05883db0f6610622dcc667216e16e2161c60b0585434e1cb90d322314fce23d85daa4c314dc93053db826e421a657c04d195d4f462a5823320ca08c293bc4e707f146062c08481078545e61ef93daa24b174c2084dd1a7e61e7a6e5c08507c60efa6e0d179210d36ce29585689b2b12049cf4d7f8906066425d4d6787be0dfa6aac09901e134862e7847b082133d623381509997080c08c82dd02a531b630093d08eaf449406046f5820e1bd494d427383da02648b44255858e4e0a0c8c15d062a06420b3d1811ba209646908c6d1ace010429391811ba2365412a8dcb19ea408c3988757209601c4176824302ce430427c8dc11b6609e42e7847b0192104212acd2118da359c6ca91811ba2010403c81e103ca07540ed8ccb00a209546aa82ed04e60a546bf4dcb9b9634841ea8d3c99eb09446aa4c6f8a521672636cc6f0a4e0a3c67a9277051a31b46ca545d87ae34f2a2dc5230431516604080a8a30351648c083d707920f4c6658db31b961b8602180810dc1516602883d7230334f469044d189a246022eac5d5050d49b635c926ca8af14042ce545587960d5a9e4c42b07052a5e57f8a968807149c6c640c789e6100a060c0c1037a031a310c6bf0f061e1440d88072792188238ec33b020e1c720a6c1d503c20532a29c1d70611468635e815f094213da23cc497074e136c8d08478a8a30e6c1f542858ca60a1290bc6b9242d)))) (q (q (q (ReplayFast.packedGroup 6 0x65621b81bb1b32255421b834f06a606ec21781d1032a4c0c34f84ed1b323b2444c41bb886e065435481bb209a1f223b3c6cf09d906ee4ac88ad0d520654012801703761f2487980a90ecd1f264af895908761f244b348ad915a256421b819523fe257c21c8abd126922b6354817b032a25640dd88ad12be11e443190f3061e25ac49083ed128625940fc894f0b1a4e8a3b3d4470fa51aa64ac8195086e1d9c77d8d4312ee1b3c1f6892109da49bc19b81cf03a647044488109117625944ae8863129e4124354894302be4bca3b3cefb032a10dc8ff8d42832b33d44c189590ece06544af4983832a257c21b8abd19ea22b44ac42b18d921af44c141bb926a10fc4b341958562009400b80a9128610dc67194471d260d3c4b2896b126a16340ca81ba9d27250c158808f086e009400b80a919c60fb44b2896b10c6253c2d180b1124207e49364e59862e468267ac43719ea3ad46718ebe99eb1d7c15842798b9209e2660c1ff035e2e7e0eb814e92ab2e7c44848ad8876259a3e4c7c90ece25623e4c4371579114e22987c906ad1ede1748cf4856339641588eb08ecf10e449a471f8d8e16fa342c5a511b50ac61588e59288e250c342834f06a625541e58ed1082e3b12158c2b129060fb44a1871f0ece218a38fc71f129d1d9e21b8ce3013222ea38fce590f6e0e9c4ae42b192860ac4431468587ae0f243db42b19cb20ac434288ad288e25ac1e58e928d0b1a1438f89348d0b1edc3b38511069e105c49a83c907263b14761868518dd1c7e1a78353070e3af2158ce59013207b4660871f056209b44ae815f126a132421f8967221223b4a4488d7022650ba660d4830b4e22ec4b588d7239a259238fc71f12ef224422089348e3f0fb438f88908f6f0d3c1a883531d76105c763471f8212132424a835106a6250c4b2897710c6253c0f680990162168c3db895d228a520c485896b0672057438f81908f6f057c1d38cc10f6d3bee4b384431121396672c89429d932e7c4af4e5992b23ad44ac8e59115a3afe21b93bd0a2a140c2f548ad886e22b272cc43712b24c0c1a78353085e1aac1a881df07d6075c35284931cb20cec0828ebf03d625744a7896502be0e9c824947b0f6d3afe21b8d9911213ad621b8d9911223ad4224895e9d6b10dc9de896692970e9c89942b18562252c4ac4d4392be10f4448494b9a86252c3b38eb1892a257c21c8935086e25941a788d710c616949058d1c8ecf10dc3b388ad99c622ea3b3c96b12861d9c1a883531d6213048a28921062622b2758ceb1086e0d3ca23886312ca24d446b86b90b1a065490f89210e121b9a758c5a707da511c749895d074e253a749c9551c4f16344b24955869e0d441a9895492ef10dc1a7835106a6110445d89350b4e338c4ae894307da25ac4b29447129e16341d38955a006105c7fb494b92ee3a4c21f89551c4e250a3b3c7670796252a749c2b112b125de158895912ee248418b89670bca25aa713c09910c525de6a1894b0ece0f2c1a98977082e0e1c8ab8f5e92ef0d3c69e8f5c92ab0d4c4aa841722ae3a4a4aac34f22ae3a3a4a5c34f06a63ac420b8eb487df0fbc9da48dd8132472a440c787226d1d9e1a7835106a63f4420b8fdc856310dc1a783530dc64ef46cc88811c4e10dc9de834f06a610bc0ef835126061aac1f5895503ae1a9424989770bda041472c82b10ece1ed44a5917f11b9389e21b93030bda0d3c1a986e3277a36642178881020a396415887650676389c1a7843706a610bc0ef835126061aac1f581d70d4a124c2f6895d129e25ac263863f0d6e1cbc750c5a312c9254e2d289529cb30d3c1a986e311d9389e21b834f06a610bc0eb835126061a942498d99277a1b8c47689671122257419d8b9f098e257c67188bb10c607ac0af86a90de9387e31f86bd0cd515c60398571048536661a7835328ed1dbe3b782fa9a870a5c149828d1a863664a1983871c3e455c7714e1f870e0d442e38f3b1d123d048cf87ef28a936661a783511f463cfc77d8ea11f3a50cc2938d990fde467a6a1c34f06a63d0c7d285c7870e455a0eec1dd0d6511d60208527078e171c23a4d3b8c020af23acc29d27c61d64822805284f3034c1768279208643024b9c16d060923a67ea83891fd5234629392a0880b132426384048303183c0c0488d853608c23afc025002e02a23a1d447005300a48ef450b8a1625ca2ebc3d907ed00a61e480288a170f1c1ea8ec880530f5c764401f869e40b4956801f1cb23afc0198d3a803f007c14d834f205a39b49568235046e145401483510a164d0c1c58e611c8a387c6a18527053a175c14382eb04a2408c8578e268a1740b41c5834f205a4ab42928d4311a249ec9bc401f803e2234816838b11a1007e1a7902d1cda1d7c11a850b003e0d3c816888d1cda4ab411a8e1f1a86149c02992790e8522361a7902d1cda1d7c11a850b1cb23afc00fc029003e009400b88e918da2234031885c9d7f0d3c1a88ff5205a0f241e5934304b63afa83dc27d057a0aec3529452a09b1b3c8a7502d8ebe24d26a1c035008238524c3c523256925ee839835a91f3076482448c7a54a01aa3afc921069e0e8c463897b11f20b14888811902520e142b38235130e1d7c4744987869e0b244a588d1130e3e3c019907b042d25ee1a783a30ace00a400f8025002e23e4440829b0ebe) (ReplayFast.packedGroup 6 0x24ba425c95719ae2472424c313276921162508e1e90830854109832712e520fe252911e907b03f417182988a0705e428147e1842a084c19291028f9311243b4475f8ebe47da3b4c5f1103618723a1c41d19651c6e22593088e1f189c31786b28d0b020483440ef807e03bc1ad4551a0d2481a28ac1f103de07b44ee4503842a084c32c830c86a707bc0f68854869f124c246864d098506563638d4a80970e2c1c48e54803f450496e40178a06257c0ca801f009611941a782e50c6208e41108353124214544b280171116233c42c81f50b4a473c408434f80960b940ca801f002e012c307834f1c7e382c64186311c9114562818195003e012c230886f1242065400f804b08ce118444c81f512ca1a1400b87e125ba1dfc84e856705ca08e4110826b11b514460fa871b1129140e4908017032a45ca23cce3f071239221a9c017069e0d461c583971f7904b623293d2802f259449081950d8e14540fe92df0fca201c096870f002e16fa096c515032a24840fe92df0fca201c81e905b061e1b1c28182c5009614441a78351002e16fc2dd859f0b4a1f242c483eb0156030c047812d11961804884825f20660c0496a412d924214540fe819525be1f9440386c7002e16fc3e4903d069e0d442cf83eb0156030c0ef804b06a6140c3d985a511b21f7c82d84c5066e0b1408986f326a605fc45240178e8604b42a8854f002e012c307834f20524bec14d84788e87153c2d3c2c5047114560ca801f0096140c232895e8a07005c448447984320b0609a82d2825b24d4025812d08ce2af2096c017108a24840ca8017025a226444e93cf0fca201c81e87df213a1b140fd905b061e21f490f90bb22ca1624158c23b03c7023c12f412d809611844c140179242005c0258195003e159c23082b1058a07d4096804b032a257c82d85e5062625aa096c19510a6243c36484dd0fbe42744668913236e08e2012c5a50e85005e0ca801f009618c41a7812911ae04b4025847906a61b8c1588195003e0b140f19445058218bc269828d0bca11ac01285110496012c28a8503002e167412f80a90b4e196c3b4859f27b920563cc925483c7078c0eb834f0252235c096804b08f20d4c37182b10a22065400f82c50a2a18bc2f2846b09be470432d93dd0b3e08e43b4c22112421da4439887910d6217485c831310a51da63739153102104d63b48732825b04b44258063119d04b60968063056221cc2d28853026a24843638815072e16fa40ac04b102a1e2489383130bca21e23f6c3971f3104b63f68221025a04d41a7835308f21b8c1588977120a216449b84c9127e02bc0ca85a504d61d4c3f381cd279e05940ae893b1272169c45847ed80960b140ca801f0fa718c411c447992420ac44bb82c711c2239c42788cb08f21b9c0fa804b032a1c0481e87e523ee23d447288ef09920424379816502ba23c42d388a88ebf40fc37342b192420b1c15888ec8daf163440642b190c61b5c49082c5009609f469d82210c024c940ca875f0562257c8fa87df213a360c46b475f8ebe235a3e8c6cf08c24c023afc04b04fa34ec110947d020a07d40ca8d830e9e1c5c00f895508c203a409d806312691d0e110826a8daf0b14025834f06a251f40ef86d7129d163e19b815f0b1d1b5e99183ea88f3232c057884e85831804160432b806a231a025c04b1285025e8178eaa8097259c4b286bf012e25ac025890b0dae235c195817b08f212dc4af8195092a135c42085f510c51b5e04b896b06a60d44025890b228a257445d849f06521b5c4af84bb03e21d0c3af8eca8e8725942c48251216a23e48fd46d7812e25ac36688bb12ca012c485864f12ce350c343858904a247ec9c581d911da412449082c92719025e1a983510096242c8a2895d0fda259c35b8e2712ca18fc26388d7067a1d0a025c04b1286389c02580970dae1fb44b386b71176169c4ae84c70c820ce446b89650e8716948c846d792ce012c35b864106721fb44af84c50dad1c3e750895311a51b5e0ca88d710c625949e785a510791aa619c86bf0fa1012e025896a812f025c4a186a900961d0a354c17b0ebd133e7f08fe5078e3fc204bc04b02f6140c0128511002e02a42ce804b02f6130c3e9404b8d5231fc24a940d02ae0d4c26794830672259c0ca870f1186212436081fb09b21fac4ac8097009604361c283f8812f13141a7835310761c74a40404b8e1e0d4c35484cf116221244ac9483118607ec0ca89670d8231fc24a84d90fca40f43ef88b5098a20fca068157067221ec98d88bf0de60314061804b0126025c08686d700d51c3e354940d02ae520c4b3895f1286218c360870f062224826ccc6bf0aa6415a354c9430d5236644c18025002e05ec054896706a250f42c4886311ae259435f82729b331aa445d84b7066611e24bfc1f525b91fb64b3834f06a61fb23e8c5a30fa11fb62f785f128f11f262d2884a8d53250c4b2895d12be191c263897f0672259c0ca849709ae1f9c35487ed0b4a235a354c5ef0be21aa48c687c89a87137c4c14cf59cb60e2473848e791ce018c4274983832a007a4a5c0b1129525de19c833d1199256605788a492ab0c8413e8298874f1ed43be83a7270244ba456c2211b05219e19191be8e8706541a8944d0e851f8605788da8f930d3c1a988668d530d3c1a988cb0dc623620ddd3470fc1)) (q (ReplayFast.packedGroup 6 0x240442a8929015e16942f987d304f6221c49582010d9a07cc35f908f124a131c0b2864725720bd447141e38a0a235410882f30be61f4c44f8875130a07cc2d281e30b4e4b72179c2f3086e14143618215042217cc2898353108607d416692dd0f06206c3b4884d0586479443243538a2608442d381f906a62352289c5f30d860844438889b03f20b341a687830ed223dc17ac2d704710bce0c5807519c6141446a821112c616942f9887d0fa609ec179887505ea25f2179c6c70fa617cc0c5807519c6085410991030a260bcc96e87830eca1c6c39f87c910851c6e38d88d48a2717cc0c5807519c60854109910311aa20bc486886d112e23cc166851305ae47441768f9e905f1cfc42182cd089245ca39fc8d50b4a084417ac1e30b4e420a13dc7d30be6085410980752206249c4808855110e24ac13d873f05ea238a3e9c5e500e91cfe22492b705961da43f142f5924e235405784c50b4a0cf410a82110586144c4458923279e24ac41d85ef05ea1f7a38dc90d10da225c8e882ed253517ce0c58215107914162a7818b00ea235410a85050a1a08dc14c85e501fa15a42e2887d0e7e1c6c28990250be616940ca471b91aa1c6c11482cd112e210c48d889a8e7f2354493885512524c7448d471b91aa25f443a891b130917ce99382f311f517161d08ce2831722e4430891f0316258a29cc6cd22d5062e0f6818b01a3449c06888d48317062c188891e8317085410980752206009c10880150a72237c16b818a8a7307b429c43538b4a0d4a29cc8d5042a084c03a9103120224442d285e5122a0b241a9c1e325b90ace88088868557448c84f826a84f71b24362892884c724040ae88ae83e316949c441c583e242ca0c5c2992202040a03ac8d503160b1403a892f131221dc2d286c703f2098a03ac18b123e01d40fc81f505c6210a03ac91f0d7a062c162821504260d3403a863d0d221904183891103c6214203ac18b05c601d2068c5a503c501d648f86bd03160b141a6877f11aa01d406881c50b4a0b14131c1e30699071616b88f681a3235410a821110e221342d282c310de222c4328851262a21d203ac91f0d7a062c162834d00ea1e0c40d878711aa03440e288711086041c915885f05ca21d438d876910ae11241f6886c838b0d340f188d5015e0d343c3833d1136041c0e6922b098a25444bc91fd07da018c49e40d191aa0cf434c85a510e2226c0578107039901d63c18765123e062c16288d5042a084c0e08157060a01d434a85a512220c4c0b0816305ae23dc15982631e6a22447114075842a084c0ab8305038a070c3bf909d123e1af40c5823711aa0cf413582690e5a14e403a82ab0bf217bc2f9827b01a21cfc17b8e31239217141a9473f91be222c48a40d1842a383479e91c90e7e034213dc31305ae237a068c2f701a209ea1a9c033042d0aae43281e312e101d63bf909d03862354134807504d608541098157060a0aac428831302c20bdc79e88911c610aae10a821105861dfc84e81c311aa09ac19e86bd038a1cb429c821302ae0c140f188f71222226c2f882ab06263cf47188fa10066018c8bb41e38f0a201c3c3870711aa084c57b81e322c9062e46a833d042a009c10980150532062c3e9892f10aa24a448080af0b4a1ae42818307060a21bc4208925244218f40ab88e3115e131c1a991bb1246040c3d9941a8fa7062c10a829911aa1f4c41788930b4a1b1c10a821311560c140ab83070c7a0a64281922110de235419e8027002a040ca0d88730f6621ec44c81ef062e21dc4ba80af2375226646a833d108e22f405781f92375224e462831713110abe3bf909d0f0e0cf405781f910220abc0e6487b8992131c4b6482f81d20854108884101fa21444888883283607e469d88df058e041c96e87830e2e04e403182390ace240a3e9c18b0fa6210448447d3831625a43e987810ffa22e442289090a06256a3e9c6bd276a44dc42342f3858e0b2444f418b842a0a6407488d504261f4c497898910ee169436381f905e64ed43c38721105e23240ae818b011e097c2c49388905f23543e98877131224bc363821505320bcc9da877f213a42ec11e85a5015e09ac3c1871703f203a410880fd1146506c69d88ff020e0b1c7cd8f4d027209bc44842f3925e07e446a80af05d60cf410a8211115603f4451941b1a7623fc08382c723a24b7417682f30f0e356c0e647d3923e085414c80e90d7a0c4c44987d3105e1e249da834b108e07d407e88428fa7085414c80e911260c4c35e864105d6084c33586690b12097c3e9808f11aa0c4c35e913f108d1f4e047849528361f4c35e88d5227e21ec251885a8fa708443e991fe91270c4c35e8641042607bc89b815d0f0e1e0439087fd0316078c334489180664e72439c21511fe0a6407e88729117085410882df1a7521f647e892703ee221a43dc8d5121a46144364879807648ea439c8e3062e229a437c2150422084c18383050d4a4b8a28bc58904bd078e2c481e28a27145c10a85050a26084428682c310de0b6416d889290df085410882c30a2e1414289850d220234ec44942f585ea1cb21d4c11b075121ae40382110b46218e2df854f0471217617c82a9055620da42cc0b123f9007e0fc86c7003d214e0fc92dc9097212c45b88c9115e1634427c1f92745212e04c81ed1096168c05893a124da) (ReplayFast.packedGroup 6 0x2bea478ccc70bb523be1db8655281e0faa476c6cd096213b2475d37d02a511fe213847d08fe1acc2698ed291cf080c08d936091cb149c96c48e387be442a470c39b0e85237e02c805503cd1bae7888e571fb6237c37587330a263d9a46fc04f072204bc018806a91bb4a8c20748db810e079a432c2d710c923661e083bf0b02123a46bc5ff08b618ea469c8d311ae04dc0988ee491af382c0998df491a7425470a48bfa74a17aa269c4d3117d226e269889a8e1f134c387457589a615d233ec4d30cf9233e26991248ceb134c33a48cd89a648da2cbc4d30b2d050e26981428bab134c2ea48cb89a64b2a464c4d327b1231e26993be87bb134c1ee45d389a6174a462c4d327ad230e2699336916f134c81048af89a64f72451c4d32539227626991e0911f134c8bd488789a643b2418c4d310612136269884c9107134c82c462989a618a206bc4d301ad1ace26986b283cf134c0f3487f82ba19048dc434983de0c441a4910490ef3d1414e8f2a90e3134c45f837e8e571b543c6872a902b2054398486b94a62a2c1898a4490d30e5c8ab4861870a455a42dc5610a31214666f87a2908f00cc8f790a9108d212e1eb8a34908f00cc9344839933a266c21d899e901715041c14771882e1c9492492248827104c1e24725882e4202161c2c315b11be628f803f06b9197e171896e8c871f9481e94848c230b1c5ae44998932302a253d0a7180d126660884991811126e24d84a7183916f69b88ada899b0cfc26686cd0c9e226a2c5c4a31049140e2d785ad04c50b0e55c8ac2855f32f450983131429098e2f385df0a31081e5138449165500be143828d198d007603a801d005e0cbc43b402f803a01d4196832f005e23244c482c3129900be03a832f125d009e3c288070d7216948a3921f005e16fa00ec65d040e098c1f68503003a009c1578978804f235435d81fb0946136c3f2880705f6162a00ec075004e00740118015128a0cb44599147111d098e2818075061e23541318947065a231449480990d7a44fa131c8d50b4a01d41878027003a008c108801504c616f4459888f126233bc2a7855312920b9411c45bd91aa169403a830f239a16349dc88ae8a0701d418788d510b621c42d286b90b1a42e42de88691016140c3fe8851242e12a419688468b1701d4187832d118623121b8c4a3223d0bee35c858d243d0b0e3638075061e235404c913e85671b142df42af91aa169403a830f130216349dc8926855b16349c140f3894203ca0c8c1ed09520642138c4a511b900be2c585a503f6227405786c5098a0cf43c3877f0fce1c1c84e93cf09b6031406190bb04d6197c017839900e214dc39686110df1081e156827112c6081c03a830f04c6212c45942ad840e01d41568333116d0ab646a8271015e258c10385a500ea0c3c46388af0d8e4ee490d93b50f0e1ed487083d1116509c6103884704c70cb403a420790c201d41978963119605ec1038901125e247413184cb0d7219040f688d5015e169419e8271110e0b8c43582b30ee21c9434d82ad05f509c626588d5015e169419e827111c60dc4083892b0e4a0b94435427189962354057833d042a084416182d7124621ac0848724840f01d40bd8963061e235442580af0b4a081c1088cef0d8e4ee490d93b50a9e147404880950f0e1dfc383909d0eda1b9c85d826b009a15bc29b823905ca0b5c1718643055e241c47582fb04de09c441c42af91aa02bc2d286c700ea0c3c9da877f213a09ac3c387070dce013485d87b52436025404893b903da081c26591dd246a0abc0ae8159235a4342157c8d5015e01d418793b50efe42741358787067a07344518883055e21fa451c10702121572321c1ed11aa02bc103891712ae41bc4c588ff11460574265864306e1232e1908074855f0abc90e48c7866601d2461c4a7223e24a245fc05b251d22f60bc865906424c4245dc1790cb2480420783089173128c85948b581861a348c18700916334fc1e185810d0d22ae0ff90f1035d22a605d802a914f091c2f48518914b029c052866681e7057c80f92cd101d0006000800901e5227e35c858d238d08261048d44913b128c96045ab83e6018c84685aa8f430ccc0db455d8f42014a2adc55d09de156a27dc03109f5226e2a193c0802f005c9ab4563802e158a44cc0172845225e00b94089127005ca024177802e05da448c017288121f600b91988bf7005c2fd487b802e452a43ac01727bd21ce00b935490df005c84d486d802e2dd2140c0170501219600b934490bf005c9294857802e4a4a42ac01723d920c600b8830909b005c8554155802e0552424c017212d211600b90389087005c81b4667802e40ea015c0170055146600b85188c7f154c90643a7893a168c2c686b90c7e0e9c41686668567085410882b311c5210610a821105b244020eec1db03b920f635c919a907707e41a6482f8d7a21223e9c31710891c7e2d2871e8f9301749e8473f87964ff238dc1fd210919b62958c588be71b249ac45a78a8e4f222a2c4631995144e29091aa8a0b07f4a1b411d823a510a192c32527150dc619d92b886a70c5433642f587224baa179c545222509ee0b4934e83c702ec1b840d18d864aa203ac861123e258c0fc807501a1062e0fc8701207a42743c288110d1a0d3203ac18b042a084c03a910311aa0cf4108850503c6))) (q (q (ReplayFast.packedGroup 6 0x253415e4067806a019a630c57f0b06220a62bc0dd050d1c36630844318ad03c638680f0a05b442c1d1502986da0fd2810c395070e38fa80fccc72111406674d81831de940265758bc906222e5a7fdd2dd069a4bfc62f4fdb9fb62e1c18a8be08e331d4438c4e8187ae3a0255dcffb15764a045e74fd99fb20e02801c98b049a5082800cba717ee0c5c56a4ffba47a2aea4fdc9fb1332110c5014fa589c23e942604ff7a7262baa7f2cfe517653fd65e28bcd0886294a7f2ca4f08862ee27efc45b27853f7636a8366980b30145ff844314e117ee2cc85fa9fb72b045674fd98e82226a764c1d71d913f560bb84929fa301d40d394069f8324642364ea1807e43ea06ec0dd1d413ef64b388489f4b225c3594ea78d5a1a8c31d4cfb8d9e33ea04bd02f012e0f1c7534fa3839e3fea4a9c95312af0f5c4ab4fa18afa0f0a464ca79182e110c6124581a2a223122bec57d0b01213620494668bc7178c42647c389fa1f0a2e0c5c111913e7e65c83d71b1525e61a089788bf7166c2fd42ff85fe41541434f9d8c021fc27ccd06527e61b8a7b8c47b274d389e0b68e269ebb2e74a1092589e8710cc216811f1a413cee18b8b7c9e6b103c14c45fb8d9617ea55dcabb15e20c4c5644f1d93b6436c4ff4f1583aa06ba77dcb1d181a2ec45ad825514e53b6e51a8f788c0717ac92586028c0b0af430285ea93e72b846138317176d27be2879456932f265c4f9844313dd3a4674883c707963a5a748ce9107aa3dc2768cf5107963a2a764c1d1035d3b1e1c793da9d8b074c80c458f83de163a12ac1f504a9224603a889091df14942ca449b894a126a44fc49d113d00be2e8802e8c7f1afc31f42818c160a022ecc5ad11dd0c0e2ec83028b4f016c2d34ebf803a00aa443c221110d0fbe0f683ee9d7b1ae42dc4855806a46ba2c7c4c70b1d1bd619d86f484ab169412a417182e241fa206c0e308191fc63f888549cb3389472c8aea952f2a5c10882ba9d77439c249487b8fe221ea301c603085928fe8ab8f54924f0b341648a3e914322844934b77952a0b1c5bb46118c2229da75ac2c716d13ace84992bc9d630f247e04ea181c2079a749c43b181539f61eb8e4a9cb703e40a74e598952312a71ecfdf07923fb271acc4b172e0c4c5e44e319d2a0f447b74e2ba8e62e9a711ce231ca537ce2878583160a1aca5c7c311171d37ae7158deb079237ca715c3d70796399a713c0870495389626a91d92869388e7f78f6322ea3f5a70fc89d119d38065568317167906ee35d81bb09b536f62518bce89a3134435945fb8bf619bc3594d7181120efa6adc47d0971352e35386869a8b03ec080802a91271a944494d4381fe03e4015488780f2221a69fc177091934ee43e88cc86070c0c070828699bf14b42f54335866a0142665c52d18b132f60108c6a992b035c0814c839762498c605497184fa25c263fcc0b0b7b36f42de4c658d864dba62cc8c50bd523264648e350a313076303854c92cf181c4b34bc198ca303a5bac4fd0a1217aa5b2c3d71d65108e269842303cd2d7e72b83971fe52d5e7db83d71d452d3e2528824960b14fc3064aff855e288256cc05f10f92af655c8a6d14660b245264ab9a45a0b1c1668b5694f729bc5268a171cb229a2444ca7b09c6222452744e389c6494254bc94d057d257e4a6914291ef257c47b4427884e1aca51eca2b165e2cca509c52b0ce6231a505c08107d5277e09780f6938f0f1c804499f8c1621924cdc6530cae158a449c5871125262e32c92be931317f411841278032049a4c2c4d30705260e2e990e29303134c1c0497d910e22da4bcc94d0d65129e2538c0a92ef4e141cb936c92eb142487149739cde0e5c80a497185b2450a4b6cbc71762125c5e4496b81ce00aa4b4c9db13320b1c4e144d189a2181c28c443d94a62f1421e8bc8925724ac5f0496786e615324b2c9db14060b244e149279692249c5ec41f783ee264a4b1c6570a3124a64948e03026639ba4afcedb1bbe04cc6f6495d9e460e5c701495b973a3b2a4acc89d21c523de76d8de489c723dc271495787963c724a9ce85079239f2271c2cb167d06960d284e3040925465e58a87058e2daa1bfc89b06fd253e4a78e0107163c524a7c397071237ea4a6c6090c0a146241cca0b107116062c086b29293134487a49478a1e183231cce15072e3dea2bdc57b0a31049e01081268c5718ac31c86b28cb7176432d492785962962492c927026e2492215c05b0855250e58282c7145924fe1c383931fb124f680083970712397a3f6c93d0fda389249ec389071638aa375c6eb1f6d245e0a0814703cd012e025891692774c8476a493992523f2249bc9c7058e277a49ac08918d524be2c9802892572d3c1658a5e925304dc0978f20924f37e40998e50924b04bc78549239c7a35c47d846eb8dd63fca490c34f0975247e0ec81d3036524760d1819b03cd245e7ec83971c99245633b88c48847108c1be49138a3e3252488cf65072e3832487c88704610f1644b83c4921b199c21a490b81ba049a484d213042d241e57f8a3d152d24165e082c716c9240e9009258920317fc98243c58b020f1247fc66509e10f3601c83cc82eb05d40b8802a885710ac8d248fd9ca20e2c7ea48fb81120f0a47cc529248123de16382cd16bd23d6223917291e70d0408c81e685c30b8430084670ace) (ReplayFast.packedGroup 6 0x2a5631786270aea50624d9c0971529125e24b84a31889222e4458262920b2d04482449b893626ca7edc211221d0bfe2c99084810f021c17f4f9d85b63e721b9c60706e516be2d790e29d77161483a4df189aa3fda42ec6cf1be1213632b8fda823f047c426457b892a3b2a109c2130af51da619c885c85970b2c3b44df3912e3aea449c6ab1125284e2bf8df2917f19ec50948b18a5622fa453c08111611f863f088a6a3bb14a442d51d9873a017a5a0c2cd1681250e4a18b14a25f075c0ef912e921300e448450c590fa06d206ac0d508692616832846c91230804448414d829a43141d192071309078e0f183f495b3409c8188ad90369473e8dc83f49063088403c8830a38f22a41fa46ad8d3e1ab28e0c3f523770e741f551b9845604840f151b783f64bd2558cab115de0b2456451af846a46b68868230929b0464436c94d10d9469615e82bb23431a7c9b3438387460fb41c14ec19d823b6474b91751bdd467e4c88099142128b611a92a293ab1584116823893674cbc516437386e610b24d2d369134a275418889b2a3372a6450e831714b520d60f680991069243e00d890e95cf080c903493f95ce0b0a474c93f11d13f5e27486d09c673f5c1c48fee98bb05dc2494b31840206ba597c3891c652b9e525844b119928f65738a1a945b308c24f8c5c889328f4597844914592cbe51e8b2f166146663378677118d46368ab8400a30b040433391409a7707641f540f181e201aa321c64309ad28a60808d3a889310ec2248a288c3b1b0430e518397c62fbc24f8ad4884f174c213517b86262e928b5c4e50aea16728b4d1571ddd454e9279306a29700d401f8df49d27303c7498c06a23f0294053802aa21f19bc33b85e122a1035e110807901ad437e659905f1a813ceea2883f483a707640e981ae98d7088403c4085810a31aa5c7ccc70b420f0a161c2c3171e3cec1758315058540b61f6902ca1730e5c7304ff7925a1aec3628c62915302e44544efb81ba175265ed399146a42e260ec1831de5187e2f8928284e70b9411b823306d214b412c807504a2096c14a82d705c606dc1398c1d267e187c2f590c31575187e8a583850cde178433b9153002e226c30f4c1d870a01d4177846f08e213a42f09153002e1ac47fb8c1c84e70da40db8075197a0bbc86f83690b1219bc2f08677002e13b40ea889b074609ca65ec2ef00ea0da486f852d0cde178400b8ff7197a11bc1f9885f183932f62c4845507da32f46748efb22ae3a42674d10f19d1437e88f82ef0bc20fe486f8016a23f11c4236839b05de14b42cc85e10cee0fd4356911ea2a714b42cc866f0bc2454c1f950e386ea307265ec40b21c632f4970515390be13428a8c887002d452e0b383950726327a84dd223213545163568430a28306840cc81e68ceb14fc33a4427a1de11f42138e68a267276c4d6831113a109ce56a8ba717e62f8c58d827313cd44c64ed8a05062e26b2897c08d0ccd449652e8a9b062e287a88fc01710be1532889c1831db143fe55d8e591c513ef63538fbca1f709047484e698ba6439a71bce53072e3fba714d1571ec509e67348e371ca638a413c8e629fef0e6c237837507e52e3e5c78bae98ff28d47b145bd8b7a3fdc63f50ed98222ec41898b90a1c31a7c87050eb97922bac18b8c4a9cb33964a1a50dfa1be0e8a870c6a50d56134286fc36f07e9436e19e942ea183026406050b99eee3ce47b782791e892b9e5738aee863f1ddc18f50b5801650e2356c6a50d561ab426848fb8af223ea478c8f1248542ae44d8518a0eb022c180824aa01f0f2c1eb900ea06709f44b886a5060d3f367e68590915741d44554493912e124a7d9d1731815155e02685370aad30f661e8fb295ff2f245b482c91891186636090ff0d821862447c88f15fe40ca853d0ab214d42ce1db84baa15f134c0f38871017200aa853c32d214d42ae07e9074a153253489c50a781fa22aa83ac0a7014a210c87548db8106236a819c88f206513c6278907528b537c62ff92d093fb24f41eb89768dbf0dec1be85070dbd24ee49d8395072637c223cc9ad13fa1284502435186a211e284fc0af23f92db65b682c71799423e20f867ca04340848478e44a1370f8c0f34bb597762d841638a7c8c2318445da4b59975e29bc1638b58a12f1af4a0f4b7796ee2f6a84ac57d21112aae0918aaa941701ec505508f87163ee2555c0bb26a127a64f482cd132928465088aab142a0b2c567508d97ea29941668ba6a0c7175414c4fcda0c60d62757ceaf07aa0f5c7e64eaf9d5e0f4c7555085a3aa331c9cf4fc3976a4dd46104eb19f860f4c7584fc39f9a0f1c7e14949a4b6252283fc0350082382a54aca351ead2a3e5478a9508762a6a2abd0df0aad41f6143924328d141be05380a510f5416e1ee80a8a0b32b6c82bcbb106222e4282ac8c5282d3f6e123935a987b0f4c7db4aff848e146206bc0fb106102f605e80d695831c8c52584491199292e1578aff14be0c4452548cd95823f6a139c6c704e50b566e58d71077e0064466413585aa04d48114ae788862b9a2e0c11b09a217043559415187910ae21583eaa09b1a0c26150498a820faa822c21318c2098a821c1d503c2054a81fc541130140ee51a8f54a073228c28c50058792401281bce1507223da2819d16d0a311836359889b0c190ebe00783aea05f)) (q (ReplayFast.packedGroup 6 0x22a40d0819901e20fac179823884f719fc0db41e39286288c58741699f923d547df8fc5079a3aa208ec99d14b228ac8e88a9081e303c4295833300ea2d1c2b0856715b205ac2f0825f0a3208dc11a824921ea1b9433c8169023a49bc8e7802a82d3097c2bf82470492078c509816900260404831416980ea199c0b481d3238105a60b4914083c701d40ea81e1114e09ec08081e300551b960788ad9066601d45a385610a56178412f8519049208d43d09027206203ec0808229a3b200aa078c23701e107de061948520e903c6078816b066601d456c8b4703ee462c8878229046a1b9483785670a9e11b44b7923d1142241c4c893cb1236250a372c197033e029c45281e702d303ec8e340f186660a6411a822915b20ccc0fb8d4b231602942958075168e15844248567070a05ac0bd85d10a32093c11b918f0b0e41bc147828724861d8c064816911b24d94236896f22d203bc7378fc91f2624a402680f081df03bc292803c81df234c29180ee8a0b00ac115828684530ccc5a380a5014e01d40ff8237074221ca0fbc0a5014e0ccc03a81a9034607dc42193a883ef093c8c78235046e12d424a808f168e159c2a7816b03ee17b434a906f1042141411486e5189a347450142299042141434a85f104522da468e89c284534094483822890431a5441085f1137e2d2468e8b4a904327845ee8d1d17b107de0b581f68dcb317c9328a0d1666030c384871e83ef3bec0fb8821181e2e6c6218a031656059462686e51891208616688209df72a1c4cc8a2723962a120fbcb0f263a2f2c5e481f71abb16948944821a5fe186c41088230fce1e246ae931d17962f249e789da9abb14141a64ce398be2f6450691d116652d1e0b583f895b30ccc0b5827907f1229e0ed8f148c8b19e433888c5207112de59b92fd168d0de67a883c91eb505ae0b584b706f21e822e2ca7317c6303c4f6912317610de62e2801d15b205ac67184eb0d9a12dc9b583331aba029c0d98687114e076443e83eb06f217a442445c587e60074671839b0d9a171456c816b09d612dc19885e910ce1d8c0d9910f0d0e462c6a5884903b2192c2a6886d1df619126afc3332315304e26484c718252b660b584b70666096c0db4633853a357a210c42103cd05ae2f280fd02024a040b58fdb066612dc67184eb00ea431456c839b24f505ae19984b719c613ac94081b502d618cc36686870c964622940c33319c613ac25b9475020203f42f280750d9a065c05280d70056096c6ae910f0d0e462c2f484d3109215342e2927b88de49e655583f295b301d456c5239807248e410f50c78b46431a215c1df08550ae615c8efaa4df04040224ccb8cfe332a2f1c46507f1084611080790422178a934c3951bd518863108852a4b708ec1108264827f0424220813ea4a707d422185ef059a4a0a8fec0af0b4a16aa156c5a30559448e0f9806308961b0c16693d523f9431e05881f3059a4cf482ad3830f0e1c1c3da92b101853b0e8408ec28e170e74385472b8e564202121c56f0485367644190549adb00ec6ce476f8ede44da661cd6d0e3d2e8638f90c7224509865d08261198524362ff890ca4a334f47aa524999720f546c2523d9f8a3f2487f8f549a971a846a55037a44e40da76bc3d507a63b5a6b3c541073a359a91bc89d1a4148b625991f8a40700cc90145d78bae0ec269dc631074222c246ec8dd11e10c165c78d3b060910ce1ba84329cbb0e5472e40f1806203c2073c1d901cd39761c38e5ca44b41a483591f8831b07b404c818ca42711c498b846ca41b25bc014406980d243743b95207942e0c5c5264ae9981e112c539449d893a4d8c57445439c3204c477943e98a860fa2210c42112b148060148deb0262254a519cb5514ce044c51951f78492097a8f7c23702a1396e08a8e5aa3db3d7412f440da3461034a3b51e191360e02244c39507263862033c04d00cd05c6141817083bb0fac044848903b9246648c906496df2f3c5b782c918a1477e5ad8c0f05922ec28eec21100ba00aa8d4c22100f24eb487888b6891312241e151518d5a10d2707d0531c1d443e35191a8a1ff0f4c69e406780ce00d463349c787a6271a87dd2b31c352d962418d7090332d9440c50e3a1c63b741e98ed8a1c70f5c1ea90168827038c0448487082540de65982388c43154c3104e0fa18614621c6d03707320e3470750ab83ce037404350858a0a07da83ac50520ea07cc4ee40e783be039c45450758a0a07dc52c5061890e0efa7fbcf2307ae3a0a79ac73b20c136f65e48dbd176107de0fd81f69d4f312c24e8c3e9be715d48554ccfa4de285251bca3714a130d626284c9099630d2622c25904f10d4e254835292bf19dc33785990a5a257c85485d122a12d0644382309367152c1d1496b90fa25aa414cb752496124a24dc49b199d062e0c591648bf7517c835427984e6007413c85991fb617848ee82388ab33f141ea8ea88a174c7c62a863725ad09e613c82ee85831484414855884f3159c5a08ea7003a51ac2fd90cb0c1e14b412d8251070a08e41d1854b1a82180467d85df25aa50041fa836d188a4b849d382c1051e450c13c42c1836e43fa13cc29b057e40c42de89b304f20b042538cbc8583142c87d81370581311625c84c316862cec6f98f34817b4c7c05e8102952b2a541774b41a6e63f6c177822100f2) (q (ReplayFast.packedGroup 6 0x60c91c403989be00e2032c1e50669014611b806500f20d046868c770bc601440b39043121e0e543748abd0daa1cf41ce8d1500a61c9414e8c7a80a3178c03282371a1a1004028900f07421f1493f8d1100f2078419f81d503b60d040da8d25031228449d480d91a120a745568ab31552268c54e8ab505da42ec3a693b68bc7178c2b3806518ee08dc68680511a220cfc31885e502ce04dc1ca8a43149a0c4c53745e3846e178c821440188020196807833500ca090439c87950a4e20744688d8d1946324464d86338af242da032c23700f2149c020834128ba408c39c852b0dde01946c5890f02ce18c41d085690a8236bc1c58ab922b1019629380790082403c81187390dde01940b3890f243249241e5867f11f235ea032d00f0c62149c02090230e621cf41d0927109fe49fc2a08633071635dc032924501b2368c4ef8cea8c6701e42938341146a456455c90b72491019603c852f0a8218cc8e44051852e0194028823700f2336c63b8d0d009a04bc12c8d2f0a460f5c1958385072a0e2c0b389431a29019612c852700a2087c39c86ef0e26403c11b8d3d00f23e7c1eb8ca319fe04bc6aa8064a01f023c0f2c1e500a1402e26f839b07f11fbe26f84690bc611aa3a2c6710cf2221a121c8a30c7502d620e80b481230f4c3f74061930e1d14030407787be424a030c2ed00ee090a006c09100c20032803d007030e061475b5007a2263fba802ce51030637b27fdc1ef0eb501a61c8804f00d120ce23d900d10653f362d2826a9f8b0cbc12f4f7389be06b48264ecd8a3221242ba8686929b0f244a68ecd0b12403a394c0930e513c6e92780b524ee154608d83dd0aa139962728679098531a622e83f8929b0f4c805894d200e137c3588f72929b253478d803f0a4639941ad87970e7609047b9494d808606a44a68c689ccb0e54732494d8352010c6dc89bf1cca401c9238f728adb01d42b6490f806a243a420c8411299103622c840c88571aac2154fa5858a02b2219c60708653e4e05c93cc81c341d426a908481130224830408781c2021a0fec1fd236d3d467d284c2945303f4514476985ee1da2613d0831ff52e3e84789829633148c7e6488f80ea223a4c4c075218919668298b8e82f305e432c935a91f71b3c31d8cfb1311216e16b89548acb159442d459b83d607b40f78992899b3b141f5427b988a096c139827b174a2fa44f286c70b1213349da8785100e487c58c427b865e02b407e827a899b094419780750b36416486191fb198e005c0ec88fb07e6217c1f584cd07f107ee0fd915503ed1446163851097772eec36386bd184d2eee5db86b917752ade865946b0b0d227655b847b0a1e372c208929911393cee8f187969e2b0e843e24efb809a00d42919119072e14dc3c69461254e0cac869873d0b6a07cc57e87749d630e6493090dd195d36ae09b92028ff30f7c3fc4b3b809e413c9194675a5e22cec1f586a5282114a629493310ad219d43e14d91844201e4681805500b2247262ec011010231724c5d053131606ac2604729841e1ca26acd30f209215a2090c121057531ae1d083f298d3517c05446b190c20fe20f2c29503c91a8e6ac8dda83cb1a8c635807904421ac40f282392086095c12d852b0c6215a44588541221e1b8463446a3a8be41aca2f8c6b00f20884351823904ae096c1fc9069221e47e431888b09a3b18c42384c6b811e0e148c64c43a4be092a5cdc6b90d8e0c6a5b4c22d21512d1e06587ef830e0d7601f80f50fde0d72511c52d2331284e0ff80fd0bc60ba40a781ff003a0c9c8eb90f9014e210a4f0c01d10e5178e23385e281bb037462b8505056a0f72185d14503c2134215cc1e706160ae4359456d82ea43621d9c1eb263100e688d87390dfa1cc43cc80390ada01cc1d9912d014211cc6c849c3a1c210b24dfc1470282416a4cfc3d7265925f63e48cb29287150448cc52b1b5510663b992570ef248cc20c9086921f0e5465748cf873645e237dc5210722013c90142db85b651122cac07120821bec40090d101420c542ca48a78a5618c4322941690673e8401088ce8eaf1d5c4294821873611c23d0c3df07451b9679d83f885ff401480942f3a24242ea0d1c43102d301d44528ec8815b02b40b480f115b21794199816b0bd2178433c867107f20a6411c8c6b00ea08e4179888708da14640d1825f24de0924123899f121e1412179c239221a221c118851907ea0adc2d686b2834708e405380a50336068c4cf897c81df029c93740ad82d22b642f2833300ea05ac8c587a10ec6178405380a510ca0a6405680ef05e648f44b78bc120fa20cc17f8eb085e7462c2f29213049e23c2077c47123b648f2056c0f115b217940b487a1014e0ccc03a80a5231621940b588a113220a649bf808f0bc21d8c0bd824f231e23c448383f907ea0a1c909838526ca03244b793cf22d21f9481e9485018202b464680ef1ef905a6078816901ae08e20b4cad905e60a3c8e98333231603ec2f2816b0cba40c412f82bf24b24b4c765946f17822224909816885e70404199807501f62084015816b01e20fe4372850707ea08e417991b9235d20861998ad9035247dc372c16b066603c41fc807507ea0bcc1d1836f079b17a42f0851885e712d40b5833315b217940d483f9073611b448c82f324ba097a179c33300ea040407d816b07ea) (ReplayFast.packedGroup 6 0xab451381f3003e0d241a287830f0e1e0438b87070ffa0d8436783ef1636018c09f8b2308ae030458e8099154a05ac9168b2d164a227c594436186c22c9a1a4c3490f0e1c1c3c1871713720ab451381f316520d84593849f07de2c6c03180c50eae071c047813901d2060c552820123ad0fbe1b08b2716520fb459083ef13710d8659483490f0e1f9c4dc82ad144e07cc00f85e5165a22e458e4349855a289c4bf8b288653158c86542ad961e007c1748b29137223542f290a7165a1884552401f961e2ca400f8b2b137231141948349144e0ab459385ab16420d8438d88250876125458e8b23094646cc6af8b2c8b5726e459483290692289c587836107df1d3458e436191aa0b1485342ad8692289c19489b9161e07e4594801f08c605ac5968b1d0b1a0fbc59080b10b460ab4427926d058a0c3c04786de86932c745958b29161e0b344dc8129107e2c9c1a4801e86532c3c59489b90b560ca40948361164e20fe103871a86c316ac5948b0f1372007c58e83498e9a0d82194ca27165216ac00f8b2b0d7e0b8c58789b9154a0d241948b2d0c43335c58e4329865218845938463287e42f414790e48c4326e442987870fce44742528b1c86932c3c5528b09272218845968349164e20fc58e4349a87e0d2487946219372214c3c3872103222c721a4c0e9092a0d222d5caa5003e2c3c59582c5059a0b245138b010a8a27545939147165a10fc9c89263086e10ec0a88b2308970a3c832443f865e4bbc3f0903287df0fb400f436187da2c8200fcb2b13722c6c1f78b210162007c51385ab1651007e00f8b2b16362c9c2228620803f0fbc5958b1b16422ca400f8361058a40d459143ef96562c6c1f7844b144e10fc5918445164e2c7420689b9161e2ca42a99035058a214c3c288070b7608dc4a6440d8236080c1ef83e3081a079a1f7cb1b16560fbc59386219652154c9e589b8893f2c3c5849391062605ac59643ef96522c3c4dc8b1b16561afc46a91230c42289c16282c904062c0408c935320a203fc07c88a911e60fbc115828f02410fbe0ab80ff11aa03a455289b902ea05dc9c88b2507de127c58e4c9b8b061c3a5a9c2c716a5325675a8a8499231de402792e8991313ac2114c1d8c9619cc8c4454da316153463b401f961e2ca4590801f1371154674c8c1d1ec900360068550906700344194c7b801a3c6a121c00d048531de0068ecc913b003444e4c57801a315a15cc00d057131ce0068c9481bb003406e4a23801a288a294c00d0a5126fe00689be91b7003446d4645801a1912630c00d1995229e00688a6938700344e14c59801a36725c7c00d23c12de6006923696db00346f94b51801a42aa54ac00d152902f600680bc957b00348c24ab9801a39a2514c00d14512ad6006916a884f00342134ab3801a2e3a554c00d21352a760069094923b003448e4a89801a42ba540c00d1fb1170600685c08c1b00343064983801a260a16ac00d05a92986006903e947300347a84a37801a41124d1c00d18c1267e0068fa092b300344ac457d801a15f22c0c00d0b0126060068e1e89a300342684963801a3162211c00d084522fe00688be922f00344c04915801a245a1bfc00d06fd18ae006862a921f003448a447f801a11fa46fc00d11bd21c6006887089a70034269489b801a226a387c00d0e1d15d600685748cfb003433e4597801a165a0a1c00d0285175600685d49197003446548c7801a231a1eec00d07b9174e00685d2918b003446248c3801a230a45bc00d116d1ef600687bc914700344514883801a220a359c00d0d65079e00681e68a2328cc5f48ba516a214445304421801a1082314c66d001a13a432688a30a5618a2482c00d032e35140cf84d291fb013c19548e9a0e648c2125c00d11b6092a468c1f322b916ae2d185aa90eb21d41fb474d83f2168c058905510a51b7e07e8cc08d4704bc0f2440984da4a6a0b9c40902e5187647484df1c65178e10190508b67216c9a68d428b370b9419081e088030f7c36f433f9a82417c885429191fa0e1c1ca8e4c84c341dc3bc41e59bf23b9c0f28f0f072e09847889247183228d478587f705223c1a0f2c1e5248e3c2a0f2c33f03c90d061c58a34867f098478883d31e2a3c3219ac38b16f10a461308f1107a60f24786943b1e1109861308f0f1dce21a46fc426184b64074773852704e63bfc6fc90230e721bbc73d8235188a3bdc0f2890f07aa3c2c3e28f0c843b00343188a231161079669e8ee683c301d4300907b25aa08b42f385df12c5076e5d88bcf0b1a2f2a0eaca05140216344f641b5a03e097a0b3c16724ea28e41648a5282cf2db454440d9801a19fc54a4079920a28dc54040658a4a4562028c59b2692333a01cc5f10c390036032800d007231dc12c945d1945003603280510b6600e40b380d900f20e5c02680350416093412c88691a5e34141eb899f00e244641958d6d0f2e0034075829119b5059e0478d2904b2334c69e403980a200e40da827304b634346c38cb90082087439c8795188a100c6c287c51a72059a0dac2c501b30144935403980a2036464f8ddb0d46366c19f80651a52023c1eb825f243244b492c81670cca36e401c8dd481b3014403c822104720194047833f04be496413082950a3e03641cb9119146a1e5c6888cdb1a321bfc039943881b331dc6448c731922)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74366866f121e14640aa888704710ab614785c312f20ab41f6840d0c660c2a206c4df011210346e18d231ad2251c069440d81120f5c26f840c861725e415684df07be34c46d885c71ba50ab626484c5187212044bc83df07c20ab42e1828f01d202240df868f098a3d0ca1694770d3e1a9414b8c6100ea0c2c1eb8a7716ba3084461cbc115f90c2e1f084c7098a24d4295830b076e30fa240cd7f12f20f8c1f082ad01d2245424080d91185120621b84c7037e1a3c2628c1b14ee2d742408afd0e1e3082461c97907be170c147808907ae36c46e48d7301a61eec3cd88c292f3500c14785c312f21fbc2c984df1e8650b42e5823f13930a5c12f497992f2402c04484cb098a0fc4601839d07ae18cc49a4979a0162d946ca80890996139c27284d306fe31146b38935127f0f5c5fe4935811200ec6e48d731ba63774069905d16010ab62e182ad0fde417ca1d86e28fdf132c2648c2a855b170c26384c907be1b8c49a8483055a30da241c4c9098a30e2156c3850b860f7c37184810fde120c1f183e109ce139425888f3115e4b0c15649358b860f7c37183e307c2022426384c9098a24d44bc8bf917f62f9414b848109060edc26f84e709ca12cc25883d7216e374c47988af127e367a4bcc5c307be1b8c26484c507da30e249ac5c307be1b8c14784c7099213144bc83ed126a12046294979898e13245fc8297284124d61478089099213141f68c151afe2824184809903562bd246ac08907ae0f546ec47a7800e4fda3cfc08900760e2446a43cf9a4e0f3c68d479d917e34ea0aac52b0af22c8c920862d02aa19bc45145c987be021449a8c8907e112be33f8b0e8957131c2648af3182602645034421898a302a0d8c4b302de08040d84405938650b4942429d898e13140c48665095d088e6998ab919410226656915701120e546384089999a022466c822307a633448058cbf18e200d4334838b0f461bc483c8ccd0112336411183d319a2137c14e8cd50742347214ec223199a022466c83d319a2402c65f8c710cd21e7c36e87a719521e74664828f196e034e2e480d30809088e66682231a76335414e8a3519590a761cb8c70844702243d38ca9098e13146058c09052e14e2044c52d0f4e32a426584c5044646542e7841f095619fc33786810cee0a7466886b300ea0f1c42f8cc5010a30b404484eb084112ae3d38ca9232a107465f84c51a76492c66a863510ba116c1c48bf0853b088c3d38ca9232a107465f84c7098a197433f8cd1095631c44e487d484471e9c65484c719920a74592878d0f72088c1478cb6853b14b43d38ca909922c9c662857901b22ca433786810cee33a403a83e112f2134448786b316ce0a3ca008549052a32dc658829d19752ca62969240964f0f1c06c8cd0964b23949ff4b238af2288c6374b0187263b3a573c3930a3e4fe49f447a7960233443d38ae719aa0e8469d86310cba288c66c84c7098a00fc29183d327292b9e5738b21197d2b9e63887a707362c04668839709962b9a3d3c4c9098a333401f87a719aa147c1c9835b0f261f2c227813118e12b9e5f18beb078e0f7c66247a7999a1e9c1ce8c7115d232fa3d3cccd01d213242628c71072a04c45f88bed15ce29923cec4df0b9e402c65f83891a661e743d380d919b20eb46628d2108f647c401084b9083e19e44cf4b01960231c2590c389163b1d5c88b4b1b9b2a13943594b0f916231bc584c57711052c0626484c5160232fc8058ccd072a04c422787cb0f2648a46564b01898a0e2c3348ae90daa33343c684df222e2fc41d08cd495d313242628131071e374455cc4cb09924f92552cc9d07a63292540c0430352289e4df915293931b5433449b9806a00fc63a4871870a0e541c38ca1191e0f7c2a08b6510e126ce44e8db493070eb43d290be92c7090468d440d899613246038be317fa0f7c206942d15d1251e5ca87be909f132c26489c8879f01cc26584c7079e4f9c42744139b62132c1ef8ca5072a2faa1bec41d07be0df461a841309d6134a46ac7570dbd230e3348ca49173131444f83ed1815227e2658bfc8ba7174c55c90ef083e11f4359484f898e13141e793ea907f0e6c20e84008eaf41cc6994741871234ca38dcf350f451c469f480cd21591c1601d86df8a461c42334c4cb0992013c1c58364875b0f241d643b189960ec45ca87ac8a03116486491c304061b3c23f91928277018c468915b027512366f083d71c35016602c822b16a1108e1eb8f5a86f728d470541158692137c9d9825701fa0294053801d022a0d2442184df03fe06cc48f887d2776017a193d0890a0e42244a38a9c829b09341278e27035d04561a484df0692118c22c81ff022a07641f3814c822b0d242318459080213a407e816b03fe0dec0f3842309a606cc08a83e5130612341938a8086f70d24274846308b205ac0b6816f0a020dec3a088c28a030d24274816b07ca11944b183e501fa075c0ff834909d211640b5816d02de052c23285010e0a0b74306462183f24eba2d5c9b30705128e19690f8893f3e44035436186c239b21f7c2591d5d0d861c98e5c869303f41718150868b2e7412f42ad96ea22c448b8e6c829b134c1be40c187da0e740a6401f803e0ab451380c1161e0b1c58085e5165a2ca436389b90b362c24189882f0c821e043fe86690b1a2c72060cb0f1372) (ReplayFast.packedGroup 6 0x207437c8357070a0ab42e48dad0c622c8a156c0931b620df46e44177886e024c0428ced073645e42e48ce11a0231d477d894319f9001e04483d5012602140bb800719fa0e843188b231a022074156878c800f02241ea84cb098e13242628185095a1f543ed87d90daa1bfc3c98d8d09de0dac0039170855f3274693808519f2149c8d5808519f2024c39886d50f7219a49f48da9107e3712156c6d503ab19a463a41778a3e022401d83890eae0d62049c08901260d040bb93f10f321e3404288e5079e33720bbc0930682021404484c7098a36dc6788185095a1f643c988e51a35024e04680850112137c049817719ee36d41e593f10f521b740ea93e91b85075604483cb27e21e643c6808d09be12c4272847d055a07546e742ad811a137c88c8c9883ab02242958c5926ba374c1d88d2282ef023404984b1092a02240bb83cb27e21e643c6910701120f2c01d86990d26260c6088ebd181905de0468093096202140d8849501121a4c26581bf03961a3c67881771b7e0f5c56d8bfd1822060c1f6866b0e9207544168395249905de2658c4502ee0c2c5f54177811a024c2588c450a5a137c0428cf109ce13241778273156a35f421585ff0266053c5414093811a022426384c9055a0f2c1eb8dbf0a5a19fc61b82ef0bfe2ad2046c4c7098a30fc2108089011a026426289fe811b023426289af011213140468adf07ae132c57288c109922bd40bb80850076024c1fc82af188a0db423d8d011b9236c4388804f19490a7620f86b282ef0234042808900761a6426484c507f20fd41c28c4511aa305456f8c1f17620db405d86df0f261f641298cf919da0a740bb425381121a640c281831b5205de3cf8cee817702140448d01030a3762046d403010a1a6434b84c7037e072c34784c9098a02340db9295061e02ec46a8c1b182a4bdc53b89f117620d2c3c387850e0e201c4688be7283a0db460f8c211f8616fc1298437241502ee042808d04b206da046c08d017331141fc408d87f2131c2628c3f28060e1424a817b01121a6434984c9098a12d404682af182a307c611836d017236fc75e851f0e7d02e6044803b0996132429186df0e7e1e346b687a71b41023625a9403070a12540bd8085011200ec26584c907be11ec046852307ae1b7c3c686d51ada001c1b28ced27de3692046c0850d321a4c34784c51a0236c458e8c470b72312a042c089010a05dc1e083cb07ae36fc0468c4507e102360bb808507820d0404483cb07ae36fc33f8b4309860d1424181ab00ea14b4046849306ea19d2046c67f0a5a06ac03a88290bfe173c23e885f01722af4359808d0492103205cc0bb017235121e0c17708410d160bb940a83931b7406941778112132c26381c9022a05dc1a289f915c6026460043458392080c1a285cf21ce0da622c8368868b02140e4817704060d1426f87ef06d3046c475434589161fbc3528459219105de1a283ed039202141b4817708b20f020bbc20307824abc24280db02ed10ce2ff850082ef046c219801d052a03fc2668a8906ee05da242c01d28ee43241bb86a501fe3f521e0c4c9180d0da61a2808501120f2c1eb83411b7e137c258852d216e0da46da935d0aee220c68d8d391b750d160e4811504060214044922109561ecc22c90c90d3e13b41b482ad07960f5c6df434181120f2c1ea8db6839302140e483ed113e0abe04483cb07ae31146df41c9810a02240e483cb07ae0f546df8db709be0a5c6da8d93055e0c2e1ca8c92855f19fc042828f1aca14b4264941924120da455a898b1aa617fc1768b8c83932f8c15681c9072a0c2c14b84b3051e5084157430b810a44ac1a282afa0b20a5c64541c9855a02140448699037e072453c82af22560d1414b8bb120b24e246c983b11a250abe26f8297096612c46cb8a7d051e508415741c981d206fc0e481cb027627b2156c4c71811021626382ad010a2354604830b06820d1614b915e86830ab404288d5068a0f7c1478297284241646c78d130682322a1a2c30b010a0a5414b83450a72457c3f78485206a4c7c1d78d6710ba4a141e04485810a0c2c14b834522be0ab404288d50616121414a8297051e132c29c94210fde419453f8bbd15762d8c1638d74890b132c26491a317fd0c2e26584c5185a0ab404288d506160a3c26384c507c20f8c1ef850b090a48843718b70890b0c2c0748697037e072434784c516ba1b8c8e29065090a121c21b870f122a0b14610857314ed142e1ef83e307c20ab404288d501d213142859221090a121c1db85c70d5a230c441890e8d5b13144a2830b23861ab4295890f8f420d845f348c3898a30840df868f118629da2e3c0e9037e1a3c26284370e1e24546108afd14ed142e1ef82ad010a235418580e9037e1a3c262850b086e502c2e384350bfe308457e8c6914ed171e156808511aa1314074830b0a1610dc14d81bf0d1e075c08d863714ee34ec57e8c2108b618d45f3861106a1142e26384c5085a10bc35281d7091e30fa240c42d234210ba185c4c9098a3052042c579081a14b4156830b0b9e439c9108297090a121c03a86ad09a22db41f0932b010a4d740088481122a470a240cad90a150c2e2bc840d188a0c2a206c52d0cee1672185c2ad081a0f8418584830af214b459486810cde01d4268440d8af214b4674859c861715e4296941904e6)) (q (ReplayFast.packedGroup 6 0x10dc26484c502a2339c09b861714ce29ac42e8a6c811b31d41ca801d000633b421b84cb098e14ac2a0839d23de08dc673813714d2298c44b83e51106016a005c00b19e626e463a808d072a33f40aa8137046e339a046c00b18ea26e4679839302aa021409b8ce6810b205c3c687b901a60a24672405b8a56016a005c08d0a56072405d8137072a021400184c9098a48a43c687930f321ee43e5844d0c1e002c6d2805b8a8249ca005c003000e132c26384c907fe0ff400584f9076a0a546bc8d7d0a820e7402d8d66811b072405d8137011a0a546c440bb811a02140018ca1191e0e740208003000e00746508c8f0a82016c6b38ed31926260c65280bb13de047a02dc01900b50726046843703960e141ca8c971942001c0ea808100fe324c64093fb051e1ea40e48c8483ab000c6478541003a14ac003804300b6359c913870b0cce519c1f38d5880b70074834805b0036010c0cb819f1511072e04281bf899213146b1922882ab13242628155089d021626484c51a3e31e401a839502aa113c09b808482ab131c26487c70f961ee43c983fd09e60d6a046c39302aa325c63c92290f1a1ee4069808c82ab0e4c28f84c9098a00d41ad87930f96113c09b8005010b0a5468740058a3e00d479d835a80070d7c002808500060d8411186d50f1a055464b88171b8d05560aa89b9000602141af836104461b543c68ecf000602146e78cfd15d232820aac003010a0d7c2e783a3000e439c0df8fd102aa517c003415581b6010c0aa9279005506fe042835f0b9e439c8e186a52442000c1d1800701fa0a543428c7b217a12420d8c1b10d0202ec03a8856836351243e1811e8177288c3378882800702ec2e780070362000c12e807510ae047c283853f0f86103433786b2823f215c295927116121462001c003194a000c08f41b180063114652811f8cd21e8c39d82411a6102ee0018005017503060038cf1113a33e2001c11f0182001400181bf03620f4c45c41bf8a4606fa08fc0c10a9e047c1e483d30a4600140d881bf806a03044bd86688363001c64b8c9d113a324a0bbc007136637320aac0db106241a208fc007011e1a640df81cb0d1e2fa44f291490b7d0306042838b070e3262049c5cf000e137c7b992150ce219e42348075012502160608085070a047c2c4808907120e2c65040899a76173c0038089065e493c208853907f1047e042838507120e2c650821d1949030604280050716325a001c4cb0992148c1e483ad00061e641b2878d259102ee003825b1b9102160028085192e00140428d1f0082149c42886688127217c14e408981e234ea042c09301760e841fc80850126030492583a1043a022400384df09d205ac55286690f461cec120924f26722acc95e40c18c6202ee11187a30e76090469540938e821e8c39d8093253e31e2049c7410daa1e3440b40898126147c04487408127024c36a878d251a34ac1d08be2812719a44278223046a31f2042c51b0a56021411180898daa1e3494690a518f10216042852b0a5a001c6ee894d07a622746eb40858a5a1d0436a878d010a48a469840858e821e8c39d83c907a6258c3a086d50f1a001c44e92291a4d001626584c7099202141c3808907fe0ff400281548113132c26487bb0dba1e6c3c9836306ca13bc8f4408581121e343cb86d50e760212044c4c7099202249f480d307fe0ff400284f306b60e2c63a808d851e3212044c7bf0f761cec3cd80858cd23264334808519420e24111408587420874652945b18f1001e042808d000e137c06080bb0126022467b93e90f761e6c3348c988113024c06080bb011200ec26584c709920e1c08f83ff07fa055600484f312f60d9208fc0c101760e1c044803b099613243dd86dd0f361e4c65a83628127030405d8093000e0234273811f09be02146798dc315d2325a060c093000e0234273811f09ca137c042808909960f7c5b28d9509a6226c1bf80c1188a05546798dc3192e372409883d714e10556046809307be001c6ca84e509ce2d94269837f188a0e1426f80850112055467b8dd307ae4fba0aac08d01260f7c0038d9509ca139c5b284d306fe311404280890996055449f8d0082ab023404983df000e365427284e716ca134c1bf8c45070a02249f793f507ae329205dc093000e0234273811f09be0214044803b19da369c05d8da515ce36b208fc47b1b962de205dc0bb011a0224295811f07da31146d883d7113d047e2638bef011a001c26f8093099212c423d8933080a2fb205dc093000e0234273839310e1001e04280bb02ee024c044800719fa0554680881d0f1a1b5408f81d519d9047e04280bb011233e41ea809307be227a003c089010a02ec67c83d5000e33dc0bb839317c502ee044817701760f5c04680070126131c1f983e107be06c424091a30b8a302436785ff023e19f20d8c08902ee02ec1eb808d176202142648c13182e06c41298adc82ef023426583ed188a23545fe40bb800e024c265817701760ab46e68dd707262c846d483df17d50ab60468007012615e420691f901120f540c28ada8177001c044803b098e131446a8dd91ba6377405d87d7160105de0038093098e13140aa88d51bb2374c05d84ad0fb21e4c3c583870825055600e8154800f024c044803b098e131415783d5000e05dc0c284ad0faa1f643dc879327d2) (ReplayFast.packedGroup 6 0x1048a544078fba35c41df939b28da079a200c70911a10ffe58f8b3513762a9c0c88b0a87fb1b0c35e8c62879f02648e6800302ba2e221e3cb15136e2c4c58b8b0d15422c1c35f809922790f0620a9194876b380c0c38e72876337c426e43ad9146226c1d1433b912610b219cc33b066e0ce459b437d875a37dc772837d0f8a491c78043ad9e060ec473c83d507590ec612d8f051e060f4c1d6cd3d1dc90e7e33b86b28713007427e850716d10df61c291571dc90dde312857d00090dd601d8035008237821b5c6710cf21aca090c22b02410d8e4cd90ca86bf0edc2c34341958a0d041abc2e908ca0fcc3e8856722220d162d383a286831b3c17491931166140c1a083a90f66109c473434187da2b4c4d58ae1154604b455786c703f22b742fc8113068a4ed4661878706821c1c1cc86e6868b0ba4187905908ca080c0a880ff13c20a3c2d043418f061e1c3c287c10e0e201c20d86e707221c7a185c1cf173d0bfe48a8c7285cf1b348a742af988a097a156d269005109768949263176d094e457862b168208e211fd42d0b9e4b9a111c2e7156e098a10ec395072639d2109c6b3112e267a0eace771dea0f4477541cba61a0e540e541238802359c1ef800f0036048c1f88b6509ce2a220e6c0a70089072e1c38dfa8393225c24784071131016602a8058837f080c47941a785022104237419f8c6219b427f927f114d06063a38dfe82ef13ac1024145866605120aac437272e476a0a2c28f051203da08fc0af03f5046e1dd83f481ef01d445580ac8007000c86d40e580061da2071c003106d036e001919081a7000c8da40c180061bd205dc0030e3902d6001921c8127000c8d8408d80061cba044c0030399021600186f280ff000c34d407d80061fca03dc0030e59015e33d86730d6500ae2f085e910bd002e0b58470800f271c17f40058a56231428c40038056000c002805b00fe001c0018005073a1504480942a800f01fc005802b00f63734002862d00ae220c338862500fa374c00380030a8214ac1ef8db5003a0f2444b8c13098206a40d681a280ff002c015807b1b9a00143168057110619c403e8dd30006132c2638d5b02ee11f427383c913020f9c6004057801600ac03d8dcd000600141ce8ed307ca015c1f8942b1476139c2e7847f0d5d01f6005802b00f637340018005073a14ac257867f26b901ee005802b000e01ec12d8dd280f7002c01590ff1a4500ae002800300270e7c4a140038006345c0018007000a002c6d38631074214ac0098da91502137c69d8ced08e2024c09480f71b49004e00180050016369c1d0821d002602246d240138006002c6d38005074208746d883d311ca1e343dc93e901a633b41478d60800b000c0098dad00f60e5c0028d16802701ec005807f002601f41cd900b005602346eb8dc7016a02146dd40b580f636244ef8cfd08ea0a3c6b7408d805621a403d4085a2f208e2015d00b0736004c03d80070996131c2648d2b1a3e0e5c0158cdd00862fac4998bed17de0ddc1ef8d3e802701f40058013010a348a009c5cf00f600d40058013011a373c6e6839702ee047c6e9852d047e183c12091770e6214bc3cc821327f6355a046c07d0109004e03e800b002602146c0401380f6002c00980b51b9e0e5c51a800b000e0f1c1e98db50ff2374a009c07b0016036c072824122ae1cdc1cb876b1b9e33f46b788e1002604bc0c08d46810b238411c407d80f6002c03e807f9b9e21a4691407d8996132431a839b20160a5403e8dd719fa01fc6e3841d016a30ac23780e307ce050a03fcd2b00f600d400393e90dba1e4c472928b078e37743fc8dba80fb0a5431a807b002601f4015808480fb01ec1cb91571a3d004e1cd8007083a02d4234846f0026008408a80a880f731e412087390f2a23940058c990006323c8058c9d000e2a941e387f9192500ae9f688168017002c01f807b072a13242628131089e1f2c3c9835b0a4600ac003825b1a6101ee63c802b80f600ac00584c9098a149c03f8ca100fa321c099805b0c1e46ac3e6845080fb01f403fc00b072a04c40df407d80f608dc650407b801601ec098803f160231e43cb873b0a2501ee005803f099213141c98d63160100ae0018c8f0006002c1ca8131037e345a005c4370006001c00585cf011a010c873802b017601f41ee807b023610a46c781a718a901f600380430176173c87382952132007402180bb26be315427689050d3e4be203dc0070b9e439c00184cb00f6020403e807f051e0f743de842926be35846d48d511b420f1c3d540bb8406080462a402b800e173c873801d01b64884021843701820a3c05d81cf033e31540a2829720ca50840aa802b010201fc0e487ad0e961cec1208d0b1a26346c86b8d068393001c03f808100da007400184cb098e13140e487230bd24334326867f0cf22d042e0856b0b0e0ed442f82390e1636820e4cd9327f6353a0aacd03000d0306003801d01b6010c45494028177001c02180bb00fa065c05440bb800e173c873801d0086079c3de945f0ccd02360058c75072a02346228d010176125408f80c08177023405d8c451a020fb467c83d3113d02ee04680bb188a340205dd403000633b426484c507be0db467883c91829023663a8395011a02ec2658beb000633b41ef8cf104e6340408fc9870f4a0eb205dccfd18ea))) (q (q (ReplayFast.packedGroup 6 0x3a401682bd05761aac30481df031e064c0bf8db304a249641c291bb1d7237ac405821707421ce449786ef026e3b1c657849f07ae3a720c9c54f000a0cbc1878051032607141668cc3131e283c66b8a2e838b0cbc02883c706a62b220c9c05103260f1c1a98ace832712043c3872119860ffa0c7c235058a0af430485ed2546014482c818f065e2eec5d884810efe07146128b1f18522e4c2d280b4831f512c1628db3070a4dcc9cc40d3864202ec11a854f00ae010c06980ff058a014483d899103c6241c8cf80af01861c04383909d102642ec2dd818d8476145a0bfc25f055e49c2069c0bb046a015c16280150022003c6a1907b111102ee07f80bb00ae084a05dc0ff02fe0b1411c80bb045a015c0218015001e034c2f081eb04be17a487a8519031a50f4147802920ca16ac549418d84be15fc7d285e121ea3b2c25d83f507f206341d185d9089e174a0c6c39b06da4832069c17f01760b1411c822100ae010c008926f031a22f4260928505de034a0c6c05101d2063c46689a514962afc35f82cd078e064c2d283ab102216343a98b8915a21c840ae818c831f063c0c9833507aa3ada0c9cac909522f3a0c7c2c501d2112c028818e82ff02ec16282390442015c02180e9002a0044007830f04b20cbc6a18d4506420a2c028906502fe084c13a818f873e0f3c24087870efe1c8484e8193031e441404c81c3136a3f344e944818696449c1fe43cf87862bc435e834b0f021e143fe8807242e0bec54f43c395f20b3450e439f80a20f1c1a98ad1134e2b3c56680af0d6e1b5a1a9c35314be2f7c5e889e302120f3a1a9cbcb06a647344e6427580a2088424a857b21c6238c1d289fd066a0f1c240827507da2dfc5638bc306a62efa19ac39f15de18541668a0f131a287419a8a20873f12a462882cd1515084e5d88c0f038b0b34539417f898611b44b7901b1f86389487b8bb081a70f0c76540bb80ae0054008800f1a86059a02bc2c5008603a400a8011001e034c21b8213090a08e411893291a8213f428385fd00ae167405d846108ca1b3c22b828f052e351412f91891eba06e4a1e8adb0a222ed4129861d062e120c5864057801e08e411885fd0a0e4ca402180110d960e7c02b8b410c9e462205dc2c5042612140698487001e08e4118850709fa3504994860f00860054008859d1a86351407089c9049a310c24583f908b622ec1e1849b1d961b947608adb0c222ed44f980ab062e05fc0e28a4f167e02ec3f5448b8c1e388c1fc85bd08b622ea243c00f047208c4021874524de130a242c63101a5094e2508c088427034c31880d3001e084c2428253008600442cd85e5052e4cec54a825e890b0b140698601047208b43538211152a010c008859b052e45bc12f4483949e27645d98ba503e602bc084813a89032eac4eb8baf0b1a11fe35c83aa866b16341d542138c5e034e2f282c508fe003c00a80111a8a350c0218239066a0fe41fa84c3052e0e1462287a107463b2c6a082130b36034a23fc5df052e010c00a85670362158c4d1825e866b23ec11c424796fa290c1638b38842740a425341eb8bc2005a0acc5270669042e1f0821281d7091c18340d3a0b24e6205fc60110f501ce02680350a3e082c03983cb1ada215488c832b03d602fc3c6873d0da61dd408580eb02b2034a23ec2b7047111ee8ab8e1a88eb17a463b43538d7216341a944698b2616145544451a33e138a227c62f0cf2492a1f4c6170a690f163a28b74873f19bc1cf4387870e481482e922886cf16ec38490c084c307f428a8aca8437086c72241b1836249fc2ee89ee843709847e3821b1eaa149c227825b1f9200748588a3f0e620e2c3cc8fb90a820d9c1f9812307b23efc1e49255049e3e521b3c21b04b648f210dc3e9188a09847e383e9046a3e247aa82410e621ce482586d50dfa086c7dc838b20ee0d9a10dc2591f6201d41288f951d52086c2288879078a05ec7df857105d641621f4d30b24a10f162a08569003a0f7c6b383e900320f1444144518a823aa42ac83cb02463efa130c261089f0e1451f4261872e09847e4844d1f123d5460c87390f2a1fdc4c38fb922f23efa130c3971eaa11347c48c45183240ec39886d520e23efc8bc82611f7111362a79266884f455c46943098ace0cbca0b42ab93322a1c5298d4d14fd03461f68b1a800b31345e582c5258e0b345438389000a311c2a28569046a440413e8b9904da0454576876f055500169638c4d17960b345438119058a28040fc86c3000a30ec976860b25462e6400f8221015e0342155c5e9189d00169638c4d17960b345438119058a28040fc86c3003e02bc002897122722e6411080d1a6a62bb4188815d276a0aac3bf86910125001662692c717960b141668a870712007434f86ab01a213fc00240d1989a10ec5e582cd150e4b1c08c82c526a62bb418480d1061e498a184c27d17320c4493140d1979631341668a87058a0a642b38c4d14022f2c0fc854f01a215148a19065188e17b461d843b0c3103465e58567189a1b0c500854f16d64b1c184843701a2208c3c4883a8613159c6268b6b0be24b1c5e586c3140207e42a790bd06122e6407e8aed06224d2c3c1881b0c350c2600e828f0612194c32b856488430fb4617441d83f202c445a87268837159c67d41afa1420804a1890a3035d104e4a68f22881b) (ReplayFast.packedGroup 6 0x2b2404c81ed01861c043d783db12960e945e38fa311d90d2e0588bcb0b4601ec5e781db0d7216dc8238835178e204c564922d0f6a1a7489a43419236007a19ac38517960fe40b58bcf03b61ae419a41ff870a0fe403181ff092223420ffc07b1796153c38087070f9e204c2dd81db02d62b240ff849509622f1c18683c90fd10c3634486910b7d07fe366858900f613b424481cf049e095c8fd853917022f1c1e483d32275065662388f517e50396526876f148502de1f58833086901ee4f68c0d004e0b145d888530f061b1c17182e505ae01ec5398c0f05962d6a03dcbb1004e0b144f681f905ca303c3ad87830eca1dfc3c386c305ae2d6c1718a73066e01ec5e04027803e2ec401389ed03f2303496e8785100e169436385bf13da009c60685a5176207e496e877f213a11344084027804e29cc5d880b701ca1e1c3bf87850fce1c1c84e88071762065460586c913da02bc60681ff0b4a4f3ca438fcd0dce487c2df8adb012a14747584195832a2f8c2a291df07da0d5a072c9ed03f2449c60640b7804e29cc5d88941061e128456d9059062e30442f2835323bd009e5d881f5016e302c364801f004e42743bf834b278e0d3460782c716b6179428d4027976202dc094819517c6009c1108d8317fa039421b84a717820db4145c567074503965d880b7181645cc5d880b7059a0b1c607828b16b5009e5d880b70252009c5ad92a3094e03941668c0f051717942cd90ed1905039609480b72546129c7d94027816e302c163908322e602dc6058129032a2f8c21b84a7178217fc606856715f6304401389ec816f07d419b819517c630343638341086e0a2c5ad82c7020e0d343c187870efe1d9484e807b0ace1b3c46b90cb13da301c8f991bd04da007c2d280af21760394044407ba13a1ed4083819517c6303460784430be24a6c8f583ed17fa168c03d863d016e089c91a89ec816f09b405b8d6b2456039611d80e502ae0c345c8428b868210dc0fa8129032a2f8c20d8c0f28960b343ad83ed25461dfc5fe828b003d0d060ca8be30682303c166821b08aa494c6034341832a2f8c2b3846119f6086c1638b5a83ff06545f183fd01fa07fc82891de832b0d046068c0f0aa62ec44f681f90a6a0b140ca85a5003d14d600f810d070a0d042e2811515b630346078553176227b40fc85a50996330c0ca8c1120b209d48ef4341981a27b45d8810d0a6a0ba42ac83408a6b0b945398bb113da303429a8adb0ab3007c26585e5182114d64f68063181a2ec4363810d02d630441728535234e2d6c1918b91105e1e1c38386e7003d14d617289ed00c62ec40868c0d0882301c42e854f2116007a28dc59b21d9145e3af801e8a27020c04583ea8a1742f448b438b87162cbc71c438b87160e5c7d34505988a06c2280c0fd02a1060680d8eaf026604dc0c0438f871e370439244fd814e02947ce44cd97922a141668c4889930b345de41899406266416689da804b059c4b2801d058a429c0128ab103124b1a012cbcd02ce259400e82c5214e2ac496384c916de458c3f28807058a007c05785a5004a185c82344c992ca4b1c5e686c1058a0cbc00f84cd015e1694012808f1c56185c15784c90b7d13364b2801f015e0b1426644f992ca007c05782c523be13e457f84fd099b4b1c36284cc89fb059c4b2801d058a02648538ab089f3477c963816712ca0454558809903da007c05782c50186034c35f86c7179913be05780d322c906268a38b6f065e0624047801f0d8e02bc266c0d3290d062636381f9003e02bc0c7817501a61f94a43818909b5132e18b818e8993467440444c783da026401642b1a13a0ac413444c5975a0c5c56b43298ca2195419443c387862b32259c92512450a766ad829c864b4d8c192445d88ba103a191c32320f64c4c1168657111512be11b8a2c81cf011407344ad846e0fcc9278a0b0baa41a414c44aba0362a7400341bfa17a3b140df44a181fa22aa24fc8570b2d063608a8bc882eb16943a888072176063457b4121864209f442d934d0242010c0ba8cab0fe112764818b9c89131d1c2444491815e007a245c3f5272e0fe2244cdef07ae39ca241c50f160a15f21ffc8f90b26097a1a9c35312e10d0608a834087fb03f43db414b822e052a121c5fd0485008e011848281bf037c1ff40eb8cae03aa1c4c6c707f90b7616e8388890f160428c42159c6e38a206ec21501b90c168298304817b0ebc05e4485842a14120eec1d903b9120e00c8c5c889f14ac322444b80ea383a21fc4890c7110a602189be880309f415d43ff885225d49e243cf879e0fc612b825b1fe50f3e75b82591db90e7e3a790ba86ff0bec41e8809011e42748b0825e86a7182421f4335803e02bc200921e864b1274578425395b6094c608428ba13a22b213ac5e1264a0c9430487e0842704c41be41c587be0fc45b28d9509ce1394269837e832702bc012c91b279e153c01287de831f02bc0fc86c7276a330c3bf854f004b4274012823881a716943808707213a204c0698fcc81b7159c157925b0471034e1108862802b010c9378014817707e40f98a5a80af0cf42d2802d03f207cc5208a5f14ba295432086b70b1a17bc06d402d8b4a02bc41e80c30e0e204c38f85bf0d7e2f8200ac057002a00440078d4302ce0a3c16280bb046a4a8c00780150022350c06980570086)) (q (ReplayFast.packedGroup 6 0x21462682e5010a31342f28025010a313454380db18762bb45008c4f101e1e0c38b813f02322fca042ca87066e009457680cf0f061e1c3b280950126021462740db866e009457680f3150e036c62680cf0f061e1c3b28109012a0212084c0db189a033c3c187650f0e03cc5438337189e024c04aca01004a2bb40f6809505ae0422049ca871402009457681ed012a0cbc049810996d6041c05a808881b703cc18685ff0cba036c623810905ca1f42084c2e5150e28045f980630cba036c62384570d9e0094576880f0f021ff435e85ff003a21742ef85630fa6310419486b30b5a216461740f3804a2bb408482e90f6617fc1fd85e5189e036c0798c47188204463e88432821328040128aed03da313436180cf0f0e1f9c08882030212311a088cc4d019e1e1c1b48c4d0d861f9c6238a01004a2bb40f6810989b6129403d40cf804a3fec5764025819e2f2c500811117e6018c0128c47088e145a012cbcb02222fcc5008063004a313c35e813905ca058461d8441021205941918b9906260b848a6416582222fcc2208bcb1402009462786bd234e2daa0b0cbcb02721b3c100811117e628040318129004a313c35e801d08ae17fc91685df0bce08fc1f9885f07ce260482f801f12a2427a09ccbcb02222fcc5009123189900960888bf302d617946238c4d088a2f2c8b99263058a0094187809282230444067ca87022a033c62341198ace00f2088c01f019e311c0b5807b1796313c35e8a0103e602bc19681ff0c420d34047878722be1ed4620917f0841033e03d8bcb03fe45cc2c580cf189d043e2f98c4681b7313c2c5807a819f135406785e52049033e07e8437282650a4626843b1875024e5e5801f067a28040fc80af01b62a1c2f28c4d059a1d6c3c380ad15da033c049808881b70b745e58a0103f20b6432e801d06a607ac5cc85e5189a0014361875b0f0e1c84250801f15da0d2c0678311046a3edc7a6913909e2462c24a9210819f055c0ae92e51731024e62682cd03ea071c0e0810918764a8c976860b0442007c5cc831126961dfc84e80930d2209aa05ac491140102163c187650f0e0c5c50081f9066e02540428b6b092202240848c3b25da182c14f8b98810b1dfc0fc8337020e1244042409582ba057c5cc8c41064222f4a10840916d500f6500801f015e0cf430785e51796313c0fc80cf01b61af45cc834d0626046401e87870efe2dac54387070eda02d41968aed0ede057417e916504da09bc044823d012a043c08982a9041230ec79287c9075102d67da8f4d253e148439986d90aaa14cc29880b481b7033c50081f90bca313c35e834d0f0e1c1c307801f015e166c1908b6b01b62bb418b8fb51e9a04e494f8521150e1ccc08886d91f0a08942aa40db8b362dac19080cf140207e400e85e5189e1af41a6877f213a1e0c3b28717003e02bc5098a8702c22fcc1a08c2f01b630ec93391f281b70db47ef88a501b505861c2813f032a217461d41399f6a3d3494f87330db223442ad403d83f2179462786bd069a1e0c38b877f0c1e0cdc189811916d6041c042816102ba2bb41968fb51e9a4a7c2908733007a1b6444a81390732156a08cc641062607e435e834d0efe1804049920f02ba05940b18aed18820cb427e915f1e9a3a8c62383711211033e500801f015e07e416281ff000a2bb42f28c4f062e033c89b89510efe18042cd8b990c82057404940cf9402007c05782c5000a033c5b581ef173208e4088d1370efe427400f8b6b0442350413283a9047630ec0bc81130b1e3102067ca01053631b410880cf003d00160ff8aed058a313400292c7059a0b243618a870232280400f834b189e033c880840104da0cd2067cc4f226e1dfc84e87870e0e1c8418b80af03f20cdc4b0822104ca09ac11d86910b520d5c1908b990ede05740c8823d0126022430580cf187604448b28095041a1b6c3ff875d04ee13cc2c8909686af313c89b87870e4240cc5cc819100f50d2e05792ef05ba07e400e832f06a6005c5cc831102ba4ed43c3877f0e42427411c822104ca09ac11d869104be024c047918b092a459a1a0d2671b050cd63b78b9885c30b84248834085c30b1408c9353066a2bb2108c12d18da08b4300801d04220b8443a4341858a254454382cd189a18040ff859b15da2e640ae8311061a0a7e0fc8641105e024c3bf41efa26e1dfc0f783370ede057414f8084866b166c8848b9904da1dbc186c5e5189d07fe5e5832d003a0b140ff84a112a107fe1968a01003e02bc0ff8b9903f2007416284a1150e3e941668c4f189a0c3441786410c021dfc907809309fa0594620915f188e0dc403d41ff865a07fa186c30f062e0c4c5768b9903ff07fc07e8a1310b64b1a0ffc2c512a22a1c0f082cd189906364ed8bcb0a9e01ec1a084d507b607fc529818d15920d9c1ab81da83ff0d041a58ba707b601ec5e5854f066a07fc56490c106ce1c0438381db0f9e204c314830d178e0f241e987e8868301ec5e5854f07f22f241d0856707fa4c741a043fd846e054407e8ac904e2007a1edc07b179613541a58ba700c6294c0c68ac906ae2f3c8e6801e86af08dc81a8bc506962e9c5e5835708ca2f3431f881f100e4edc00f435789aa063456481ed00f60264101815311da04145e3815f0006007a1a5c07b1796153c1d083ed177a168c058834b02d6) (ReplayFast.packedGroup 6 0x10427385050ace0254494945b0e721c4c2af801d04c61794312862d02f60cb40e684a304be12cc14c80bf07e6066c46e8503109a068c2ea89170192048c07a81ca82472d64123858d22f504662b383f882170cb412f4095846e002c04a40e7803a157c08c40ab800a02ac26a802301ce03842a78023131e16942b392892251039e0558505004608dc2a7801f0d8a169405782b301a62024a43909d011e42ec11d825f061e2e8452940ab804602ac073830f046e2a4452c899d031e28aa073c25701ce042c2b383f28217157c282862d00460074539810b1d960f841bb410b80461a0c53985670a0a08dc00584c10652220c1f082ad14c9039e2b3862d001648b48ff8201051a0a5c0ce81ad07e600742b38045046e189411a82bd0abe008c0738a3702460f9c530912f03cd039e312862d001614ac11f93a701ce079c093810b0a060faa055c55f046a159c2828625004608dc0058075007a001409f85e50bbe098c4d1815723fe08041f9850311060d8c12f808f035241bc14c8c5701560f9c435921b052229320abc62d0c4a157c03a82630afa268c2f285050046002c0b08767039e055c8b68a4a82c317942b38237001605761f984c10a060ca444141578046139c2678a72827f008c4cc4139815e20ec31082b10efd025604a82130435034610d837d02620aaa011c23700160544011813901fa034400e82370016157c09f815711060ca491087b31a060e0209fc13f02af04e4011801d0a060fca09fc1390046157c11b800b003a3b14316837707d60fca09cc0230a5603f4068801d046e002c27f930f11623b1422782e707ee1a146ac40d18046034409c85e5267104e601180d1027213fc3258882827303440058023003a113c17383f881a3008c06841199346098a068c00b046e0544458855f0a0a28dc4e44023827203fc01185e1051e055c2b380fd046e002c29590bd046a3b14653815d023203441fa82372202002c7628203001a0e744ac84f9027d034600582371d8a14ac07e8119220214141c2812907ea034482c839d09f208dc04083790a4e45647c3920282bb0074011800b046e3b142f08565046a141409c80ff01f2055c12f8249108608a20abc2970271008e09c8297046e14ac09c8567001642f407e8023092a17ac92585cd091e01961928252804704e42b38157046a14141c2812900ca08dc00581390ace03f400e852b01fe492c261820310e6130411b800b217a158400e852b0926008c1dc83fe80cb394c7c58ff100ca3d8a0abc237001642f407e852b0bd60a1455d413f84363ebc7cd8fab070e3d3209cc2370016054208cc01d10be51648dd4113a4961012088c99711923f946a683ed1809043e27c8f4c8213034c06140f39322241c8cf805703c5002e1d086310f3a0e8448c853d0a1a18c427f8509114e14fc4a180f300160fe427484eb18d607740d9400b81fa002c5ba40f3874224643188b7518d60e8448c8631144614f428684ff0a12229c4a1852b034e0fe48c386cd118e12b460e851304bd034628290a32126143c94283090a71033e15b9376816b48bc3024081812a0e8404a8c451c9602d473e83d3079237947238e4101024a448c08883019e034435980db8cf21b42067c095188a02d41ce8e3f043639f46f28e4b07a6391c1e48e41113a390c06792910102460444185cb160a036c15b8e2f070e382a06dc095188a02d473e8de51c960f24720929107a6391c04091811106172c0678b0505360e7471f821b113a390c20b83850aba3872067c095188a02d410d8e7d1bca392c1e98e470792390444e8e43252202048c0839d1c7e0e142958f430d3e14fc4a4842f03ae07440ef82351c3a1dc4717828d057102d604a838506f5025604a80b5019e036c04a81b11c96148c2a08a371c420fcc70583d907be010481188151c81036e04a80b500b6033e810837a812b02d40d88e4b07a60f2472380951c8102d6318891909fe1424286853d0a0a229c7258e4707a634f47054095812a07148104095838a38fc3198e4b046a387404a8de507ae1c14498878d033e1b5410d90810e4a10547b88e42812b14ac948808107f246042728883118d02165298a450622286a006c20308b2003201ec5e5007a2e5c0028bc913fe312c042882e8127163403d403d807a2f2400285e51896024c042c08500f5024e094897f0b363252042c785100e0bec00f403d800a007c5428bc90d8e284c57589ff0642179462590eb226e44fc3c2808f02e900165e5802515da02141628005012600f461d85e5189e22042f28c4f0f660fec2ff802515da1f9c3be8477188204440128aed22c6311a049c085000a28041708950807b02140028a01007a311c36480950f0e1f9c05a809317e502d621c91f4807b021400283371402009457681ed025a2dac08980b50bbe00f40448787012b0214002802515da44dc186403d810a0014162802515da00740ab815d173221342b1803c810b280406d8c3b012a313406787870fce03cc248808481e7311c21d810e810b025462680cf0f061d943c380db1876021419b8a01004a2bb40f680f3271e2fcc2a28b6b022646f4044826d02ba057c5cc9003188103ce04a8c4d0d86033c3c1881b01b6479461d4095810a036c61d82e901262fcc01e855f012a311c10184650a16408204ac43922e5024e1748118810b)))) (q (q (q (ReplayFast.packedGroup 6 0x311463780570a5227bca2485770796127c0298e4080b700b433f88f880af3794016867f188a31bc29489ef11f251242bb849f00a7086c9238ed0806b07143e29020805b3abc6228eaf012e09441f983d907be008c01683d51d163a947568de523ce0902016ceab1f763f2c7cb8f571c8e1c6c3bc402380462184064402381e60204072806700ae014c282802d00ea025402d8237001614ac08985e1006a170c0558022806b03cc04080e501921414016800b0a560dcc87a825e804703cc11b8095046a0394951841500ae008c2e18889006903ce040850501e33ae403d408181ca020402b8505005a01d404a805b0046002c2958043049e1a1462a833a81cb0204033805700a614140118095046e454c07240e78d8e13ba072d44b091a04dc05ac4231d1502ae24681371d5d0206033805700a60324282802d0046025402d852b046a08dc005854f015625bc05a8053019214141c2809500b608d411b841501023c947ad8f4f0e563a2a040c52b012a00b403a805b0046002c04040b58a9e14ac00582370046025411a805b005a0324282805300ae019c0558075035225bc20a803501033e940894035819214141c2809500b608d411b80811e4a3d6c7a78f57006a4204839928a815705ac1f680ab051e492c05a81a9032e469405288d9257a138c08840b582d6457c942944b077a3ae2033c0c90ac2015c0298505005a01d40118095046a08dc0058067016a0a3c98f83cd01d603944b792a3010a043a072c5390d9a0fb41df9225017f3ae453940b580ce008c04a852b046a08dc2a780bf016a28440f189071322131c53940bf80ae02541478053005a008c02d8235046e02047928f4f1e9a00d41c78a4b1ea65084910406781e2015c02980c90a0a00b403a809500b614ac11a8023046e002c2f59285016a044c4b780bf07da08042728a73257a4a5c16a405780a603242828385005a025402d823500ce015c7068f291ece079427d80350a46319a033c053019214141c2809500b608d411b854f01020df409880311e4a3d6c7a7852306b6019c002818d0f1a35347ee4057846e002c4698023046e00b404a852b28ca3e9411a816720f60212029c0c90a0a0e1404a805b046a08dc005821b00ae039c7c780f31ed23cac7be852301ea03944698eef0e7a0cac87e805307923ddc43b93f31edd03d6795828f1e8a21dc3ac855d07823dda079c0c9070a002c28282370436025411a805b01ce00cc7c782410e721bbc0358795146a03d4494898701e503d606485610016015c282802d012a008c14785fb02fe3d7401440f381920e140058237043614ac04a823500b600b4282805701ce28d40198f8f04821ce4377806b025e1cc439e86d500ea3be43118f1928ca3c4c0299291089e19e4840829b082a120a073d1571c29039637487310482234c01a806a80af002c0648505070a00b402b8e511fda3fa41e98523214a1e5c39d945b1ec1015e0058237043600b404a823500ae41ec27c405780ae002c11b821b00463e9404a818d21d20b340424057846e14ac04a8235016a14ac00582370046025411a802d01921414072821b0ac203cc073852b00160254016807500b6044c11b821b0046241c2a7808f1322078c02b888881e70a3c10d907b0896093c073d01b1111039611b852b012a00b4a3240c9801608dc064821b012a008c84680950a564c3c016807509fe22c4227800b0192141402d92ad1ffa43fc7fc40c981920254282852b0ad214fc93f802d00b6008c00588b1152614e497340d181ca29ba064c0950046476a016c095046e08d406492a30046002c068821b120e00b445085050a9e222412b830f24c6406c76b86832122163449540d1804602540168bc1005a008c04a931d005a02540119025005a008c0708237012a08d406492a30a0a0c3c2a786c7224e330c3c187851036201c2dd85bf0b1a1a540f182570c363abc3418b34819300b4011809512de00b41fa80d1012a14ac14680c90a0a00b4187802300b608d411b801d01c2039c93188a1052e0af415d902f0d56077c1f5811b108a095c02240e7805a008c00580e717ae296414b89290b1a0cbc5ed40e7812a0a3411a82370a9e039c5ee91290b4a2c52073c6190bda17bc2f882bd16890346064802d061e0254011854f14ea03847e1825d24c61a5430c8bb8819300b41878095004608dc005854f04364c7454683470f0a201c38f8448805b0a5c01640ab82d6180a016c0ab012a016c005852b003a00b40b58112805b095c12c801d046e14ac04a823501564a8c187805b0046002c2a780c907da01440688a7301ce0fbc7658907132201e48cf83a5065e0c8420e802c81cf1a0c08940d18046025411b800b11ee114410d82130101032604a88bf116102fe29583ed0ac2121a055c0950a5608d411b832f016a0cbc190832d012a008c2a780ab01e62222055c32f01560fb401182370016153c0688080811302243a98fcc81570254458402d805a0f1a04ac005012a039c14b801d0a0a097c05581a902c102ae04a829701ce0a3c295855f0896159c2f280ab0016153c05f801f15764d24661818c817f47fc1fc40958abe007413185e501ce02ac11a8023046e002c08c809523fe1d9c0e7884d017e2aec25940bf8156141412b800b046e060401340958016159c11b85e5003a057411b800b11a6) (ReplayFast.packedGroup 6 0x98607e8428807700ec7a5425d8722106208fc4d5023d07ee26a81fa84ab15e4203413b83e604ea129c66f183908fe18a887e82ab05544b74225872232420f0c2df03c107f6291809083e3326c0dd41e78b1a296a044c33d054a0a9c04441d981fe011201cc51503fa00e413041c982ee079a0d6c203035a054a0e3c25b005906064ee89c5058e267208cd26313b50416142884d033d023669c894d1a79015e1c184d30745003600385e5001a0094171846c807307e44d74025800e179400682e308de178412b8273046e17a4119839b0d9a137c6a58224800f0094366825704e614e42f2800d000e0b5c193400784ae09cc012853902d602341f68237001a17a42f085e51a060b8c549800706c2460c01c8289011e0fac0ec90e503e1001e1f683df00ae001c03d408d85c600940b5800d0bc2095c13985390816340c36682890bca08dc16283f321460e141d183831136151c338824f030212ac65e4039a19e00ac1f9402585c600342f085e9046e0fe41fa87a10746069c1b781a300f609cc2f2896f0bc2001c33c82d70c190036006816b07ea003411985e9046e16bc01284b502de0722012c00d02d60fe42f085e9001a08cc11b81a715560b8c0b580e105ae0a5414491d30bca095c13982c506da282c1d18437020a247c3b1918b044a0fac21a86b5074a0fec0128119011a135c3f187df10361f3c25b8039170e44ec5ea408d86722f5c5e98b8316922f6452c8b110c8e17c416585a50119046613982c5104a046459981c718bd00960708273058a25b48b9802502322ccc0e3ca0d037b169409c4119858a45cc139928317461a544e28139160504161b58425083e073411f400d823219c424a85e1249e095c13981bd0a721044006824f04aa17a40e3819f04ba11541f690a30b0e1aac2cf8431020a095c131800500a201ec00f8253178e1ec45c0426380a2001400f8253177909762f085e9046e093c0de924f04ae09cc29c8411023219c40e3819f04aa179404783f30b5a161c24a84df038a0d840f8cb8b174e2b546328bf4838f1b34283889b09be07c208cc5e104ae09cc0de82371a96046411985af12ce0fca0dec25704e6093c2f48209037a462c0e341bd8ce219e425d81bd0b0e0edc1fa420980560fd20e3c27304ae352c127823304aa08dc2f085e9011e0b141fc83f5070a259c0e3836d033e08241d185870d6a10dc1db85bd003e3c7471480af0c86402212ac28904ae193c127830684a709cc16286c725ba04e43c389ad13ee26641d989d0848f0f4c7784175929a405200ec01d02e9046600e8118847f00744b5423d803a0f32090c01d0241088e00e8222839300740e44229803a447a112c01d0a99087e00e84a0805700740154211803a3512104c01d18ed07fe00e8d4283eb00748a841f1803a270a0f7c01d121907ae00e895e83bf007443641dd803a22a20e5c01d1451071e00e8fbc8383007451c41bd803a13420ddc01d04c506ce00e8502802f007400b41b1803a225a0d7c01d10f906b600e886e8353007443241a7803a217a0d1c01d1091067e00e8518833b2014477419b826237820cbc30f284a0b0a0cac5ad06bd064661884c914fd063610d896f15260fb40c0c9fb28963fd4002874d21aa29fa0bfc4971d4d048e70680d9831a008c08d817f0e721e546f380d90806394a06cc02301b24cfc8ab40d9831a008c08d817f0e76379c26f80d91cae212c09183850302012a0c6c02302360634728839322ae38320c6ce0d10c2096c72b8e0d0f8a43fc7294181838a393a0bfc5211832087c6f34175894202b20b3c5210a3a3d9a0b2c6c3227d0586011885c82bb057462282730b1216941d5880d13ae26540de81f104aa4e0c4e089e903c217944e7831313d5057662286c70d721afc5d785e5175904fe011823881a3034450b412787da06ba08dc1271fd6046c7da829503ca3d9472a93410262211c1198f8c824f046c7da812704e63fcc03d83d31fde50ec02591571ec9049e08d8fb504e63fcc4a6807a82471e5c3d68705070a175a08dc123024e046c0f283d707a6253475b8fef1eca22747f389df1ca9049e7f9812307e23adc09383cb0c663f8a093cfef0236079475b9007036e0f5456d411b9eca049c08d813f0481049e12d8ff3024e3d9487f8fee827f1ce43ca813e82af04c40f2413f9eca149c75b813f1b1a3fba09fcf650a4e3adc33f852d24824a847f14127823606a47b28ff30a4a086439c879511ca1a144a640f58f8a03d2091cd3d1ec9046e75b8f6528ba3fca066cb1909ea244a063c0cd018e3a8208cc01723161b3423a4067851e17a403341138456038e00e85b280fb02bc03e80e30eaa0a8c408411199ea043e1cb8ffe8207272c4f182c7134101c63e4910a80b709cc11c403b8076008c7a4403b8206094400e8f31188a0fcc12d83d91d1200ec038810f13de1f0c12c8f3d0a5a5064a00844b0ad63d0437b805a821f040c13d83971c11040e081825b1d11040e1ea83cb1e8e18cc7a040f5870a07141b040f39f020f5c74b40e5951e316c38640d58b1a06ea064d0df085a417c217860703ae22da055ca6516a62e9a050cf8107aa3a6a04bc02319f502564a692ce8103040c62a80d508d90126024921a80eb45bc3594067857e2a5c16d918b2509016e82b80a080af17ac33c8671171d014e016867f00b6)) (q (ReplayFast.packedGroup 6 0x179c1858e5b00f251ac0b58243111d07d60028969031e2e9a0e5c2c12002046a07bc33101ed0686942924b03e904ce8e58722824b46b411c401180220064122856c81fb297450f8a9b0ede292206dc58d17ed02b609b8212810307fc0a84075875e4c7c14a8239092a08ec21b80ad04623504621854901020bac25d8075002a04ca056c29505420494089407582520a8414a8239075e4c7c03a84e101b501d603a82312652310c2a481b880eb4bb430580748107137c14a87c504722a0415781990342237c10882490106236c0e580fd015a11b409281e396ea08c20e5c1990342237c22d81cb13aa222a0e8c92d071237c45ec4075a67601d20e7c8fd1ed5009e01383f8832313e401a418d88ae11841728cb3027d062698f80431f3a08c2086c10d02eb008c1019051004a2dd41718239029608c20b5cd350531057e17993ce829f409498e91d1040d04ee97f931d17ae2c44165839e8267038408e917304d5045e2308cfa821300941fc40df843a25ca067c025270d025606784c2811701541184089a0be208437140798046432a02bc0af0275009603c829500f2009426f84e70d9a19c40448027217a0eb484c802300ad022601284b100f2488406785e5002e137c27385fb011204fc0648a93005201ea044c079004a137c258922107da04fc19f81ce80f301e401284df000e08dc067807b04e64dfc80e8eb9005234dc04a4079811250fc012808b0bca137c0c684f90bca022c01284df031a01e4044937702d6009403d83ed0d06033c2f2867f09be12c424a827d000a06440c480df02663fd451e808501324e8206fc189000a008c71e8175010a43a430990c717021aa45e3408b8112009426f84b100f6022ca1382a481170e14067867f22ae0de2044c5e10bd200943388683019e179433f84df09ce1b341f988c700560dac215814f00f602243058607054613e4127902a8113063414c847d09f101e62f085e9004a1a0c06785e50cfe137c273816b06fa079403c83f300560dac215814f01162a4c7908f190792022482c408b86fa182c30388890546093c4a940798bca0df4012868303ca022c1f6816b09be008c2f08671019e19fc258895712a6340c927841328de1a2c94f87370eee054403c905f004a137c36683ad070501e60288299249e241c143899100f20bac0588b9b0212078a045c16b20b250fc044c2751111016e0af8002804b0cbc00b805b0d9a1a1c8c3802504a6097c045828480b70cbc00b91870d9a1a1c0b5805b04de022498f906904a5022619780170a7202247e28b9d05090226366805b065e005c343816b249e192c2f482990502192202dc32f0d9a005c343864b02d6016c04480df249e17a414c88410c91037e02d801721e61b3419786870c96461c6a5825f07e6080c125916f022e40dc289405b865e005c8c386cd0d0e05ac02d931f20d2307202dc32f002e461c366868702d6016c14c86490042493c129405b865e005c36686870c96016c2f2846f13aa08f202dc4ed03a217a40ef40178cde0cbc13c82a7002e179436680df110e016a153c5990a1208f2152c5e509f109561e980f2811343cc013407d8b4a02bc19e808900f9075e495892716f5072605a837907a61b847ab4145846204fa0a1c1b30b61037e29588c6819f051406784b1173a1a0c0128262819f033c1fc81d726e6075c06f83f507c60a941b585e502860954236842503910956341867f24ba003412f41d787ea0f7c1fc81cf80460e8a0a2c0cf027d037e06f8683039e075c234867f04bd037e91181d707ea0f8c48e82a6819f19e43388887047a033c0a2816b07ea0eec06f823326ed037e6bf81a101bd033e33c8671110e08f4153825507760a9446286830cfe0dac2f490f504be340c834800d019e08c212ac4df09ce12c4152836b0bd208d433c8671110e08f41f9834504a90a9e85983f4854b0f8480684b107e9076e03d80051866076c3a68a04818302bc0f980c08547068c2c3819e853f08048df41e783ce297a148c523100507260a181c884f73d7c87e81e484c30dac26141eba57a01ea0e3d475045106ae24a8e5902fe05bca3f41a5913a385a0c2cde107a238420a9c1ab122a069417f4115a4ae1fd43fd86d50e7648cc84090231c09044e14782db1309014e0c187130dfa42d40764039807214040704037830a00dc91d4035806a392c08980b909be086c7058d3d22ae0e4c724825b00a5044e01a8e4b1c16071c69e40359c16455c69e90ff070a0f2472380351c8100b6016836081bf237c10840678b5a161a013c2e301be137c01380df04c205042328203052e13e408a8067051e4a14880825f0226092a08ac0df08ca009c27c81eb05dd009e06f8261004d037e07f9035040604547628153217a06fc4f0827b23260b9c8a783f30d3a1a8427c821b2666037c24780651c8e0e54002807b17ee2b5466b89e681bf232c06f8f9284f7080c07f89e1022a40d414886cf04f6179426083f303663e4a148c023037e42f41018239078a22da142cecb00f509ee28585410a8e18ea13bc55f0bfa18ea137c459229d00b64fe894f12ee137c56d81850221009e0168026801f003c00c83af040627820dec6c7037909ae52d8a59132628944428a410d8a17d426d410586420412131c27304bd048616b812082ff05fc24c41eb84e607aa00ec3330039) (ReplayFast.packedGroup 6 0x14c1398e03002238ec29382e305ca0e1491f83b5250d018e0298273046e018c06f915680c70a5411b806322ad01be13980b71d95018e149852700a609cc0088397127a25745af8fa920164a1c0c3901680a70a5416b82e305ca10349bc805300de08dc1498123001a018c69e915707920e1404f808d129a42e43e28e62813f0e141f9809f07be0442037c23710d201bc03d894d22ae027e1c280f480df08dc87f88691a7a25348ab838524fa043a031c73510021ce43ca83d30cca23fc9468a7313ea2d846cc8c2880a708dc029843722ae517449d405385ca0b8c20693790e720a4c11b8063020a43fc06c86fd0e621b542928233021a0f5c42581832872014c1c2809f00de03141b08e6b038a0392062c385046e0b5c17182e5058a052401280c5247e39c2062c1f3018a1c0c81e87170f0a465c04d8b4d169504366f68def1bc6137c91f846d070a0e6c20a90811bd10416a2e8dde80c70a4c11b840d26f21ce43ca86fd0466041408683d71096446408d818300a6018c04f410d846e04344348ed4821b43fc11b93790e621b5417182e510d23a7c76c84df247e11b41c2839b082a3b0a082d45d10d23a0a07ec3d31d0103de0088e3b1cce435c71640e59bfa39848029238816f3d741314093800a024c0ed40b3800201aa032c06514e902765cd85a506fe04e418d409b87120d32045c0af01660272036c15702450196072883906fe2a32010c25f0286097c38781f10602160c1169189004205aa02cc5a505a21b1c240877f213a3f344088267038626c42fb84f680af033c161401185120a3c008402f932222840c98906803729cc4f680570a2100461468023027e00440e6801b00b200bc13f822b00ca08a444880b880cb0a34008821f039a04fc0bd827f04fa08ac1098229112201b412f925900ca05541fa4065a6fe090439c87950052242473f893b28c5016600d828d027e008c00880f70bce51ac02c80b9188a096c1f981611966074c92083ea80b30044146813f039a179c025802f9a8200ba025c2b700b1006e2e8801101ee019466f806500220734146813f01ee02dc02580a500360804043828302da237c75f4087840217440b58c5728ea0f14045401b802203dc032828d016e012c052824f039a04fc2e8801b090a3afc8ea816d109a06d402a86a70dc9006e00d81e280970a3409f8d4100464dfc21b8011043e090439b87770e621b54110817b003e097c0db81d31d9208ec0438b51092a0f149428b3103d208c4238846d03a2011c00c8385082a012c8c482eb063203f41328d6b015e02cc1b2809b104e37a207ec753213a1f9c3bf84d91142309a05bc437051a004410f81cd027e088407b801f04fe09f415a822b056e084c0d7822909462cc412f81b703a607a4a38847108da074411d849507360fd405b859f04ce1d4c3f384d91c6a13345ab807a80cb004407b8a95051a179c0088627039a04fc011805900ca093c05288f101fa080423081050506219c6c88ebe820b05ac3e2947481fb0a3409f8011039a189c2f380591a82183c07e80f7043e019405281ef086e103400f80e108d60e141fa81b30e1e0c0c033852f045e45dc11482831c6a35740024065851a073431385e700b2097c0e9808702862cc43878ebb0dc9016615a81a903be02948fb4011851e008c032813f1a820044017c36122ad004609f805900220094101846516ea46a2008c28d00ca04fc02c90f1017200bc2f285e9021a019c1e2822f146a0414141801121b23afc12781d8820b490c0b58637249e04b2033c231020a006c0b5402f804602e49bf8065027e350402c8129003e00bc5ba8231008e04349018190805f0a34a3890f1086e04fc307862708ce179c22f840f01fa07040178105097a126c2978111039501661468065027e35042e8801f0d6200940338b7519be08c4681825f02ee0162025c2410246079408d804b0dd632343fb8faa80cf0094146802304821cdc3bb813f0c1e11840b0840f00ce400407ec12303ca046c8ba8fab13be3f4a033c62f0c4e0094025894f09be04440c38abb04420bac017831d08f22bb4332847e805f0a0c01781430371019609f822d0046019407e80251fb617a411e81a302ca0814127806682cb009410e83f881fb0a340a8805104fa007c136816519f60bbc94281b10412023c108811b096601ec07e8e3d0c2e3eb2104c07b1032480452541b182a2014400f925904be023c84982110f424cfc25980d082cb0a340b2406583620192102c04504863f12033c06707e906c643085e307f1059672c84c30429019609f82b500ca093c022821302ee236a032c065051a04fc15a85d102ca084c0d880251fb63f1410283dc8363337c0d8825e82cb019400f828d027e0adc116827d0ba2011412d8165004a4e1c2f4823d0412352c15183f508da0db41db8fc084130094104826082cb023c02882410e6e1dac14d82110246079403d82f1187a04bc4cc82d302ca0b3a108cabf119a08444d241c1957e26940c9872280cb04fc1168065028607c2032c28d027e08b415b827d00c906c60bb83dc80cb008c03283f508c20fca032c1bb0c5e15f42ba85e70bca06cc03381c10362019410acabb0429090e1248212843b1e841fa4213856e06a2108c0af01861afc0694207919a269455f91fd149504b64ad825e80f3080c3678465025a))) (q (q (ReplayFast.packedGroup 6 0x10fc024402985ca014401c400b800e0b8c16b82e5058a0a4c12f823b0016002412f807b005a3dec7be8e95005200aa016c0090a86004470d8185005301246a4838c802300241cc813100923bd2005c009003e26645398033005a009404c8e8d00120cf44cc802d224a466c2a890190b6a16948e890bb14be28c43a886610be201fa003c29305c6007c1198011006e093c003800907ea0144172803900520e140058f7d008301ec00487a12669002e004800b158205e425f849b1c2d00e604782c5000e005a01bc00905260abc11d801105c60b1401980371d2a066c73b403780120a4c16282e300220abc11d803307ea0f6417280410a8600dc32e80431c36147433180391c21010e004854307b204c477a851d0cc600e47754041805600e61448f5c806f0fd400f805100ca0db41d14033803e2664539811d005a09c45a78a5a805b266450a91d11439004614982e3003e08cc1628011049e00240478025070a007c1728051058a005c014802d1c3638646fa8e071c0a15bc28e85370512382403d80cb05da1d8470990fb03fa0692016c0090052002c7958f7b1efa3bbc79c853726f615bc1448f4501960bb43b08f7700c207f47b7889d1ef1002e004854302623bd476f8ee10ade147429b82891dc60bb43b08eed00c23bac44e865900164162014c00900da3d8200bc99914e602bc061903d0f0a026c52f837f14b5004600482af047600941f6859300223a546f08e8d1d36005c8cd899914e647440f3401180120044015806d002e386c6fa8185005100ae0048f7d1ec23bbc718802983062b6a00bc0090262075403d4011933229cc04c8a15143a1d3450c400b8012091c77a40098016096c00b8053027e00ac014854b00ba008c005808f0012004412b824f0462007c3e48299024604844718383219e035c027803900b20842014c017004600ac1d1401780a604fc008897d00a604fc0058011002e0a64021802901ae5162014c00b002e093c0048123004600ac1b0802926fe0864398904b009203da015c053027e002c008801700560a62014c3611469005e12b800b804600a46228053047200444be80290a5a002c00b402980a608e40048011005a090439c879500520e1403883df1bd64a32014c02d00a600a411c402d805a01041208361074600cc39c879500924a32019c053001200d473a8e5f07d239ba016c02d00a6002401a8011002a01ec2448deb09be35fc1fa83e302a647b2016c01100a60a64004832d005a00dc26f8032806f00440298299065a00b41978009098600ce2448a34805b0e1401683f880130024282800904b6014c11c8009002231144be8009006614b400bc361000a02e400b924100a6094411c82210172004412c8299006e057400f403781fe06b2019c009001702e400b8a948013002c004809f22ad00a6008897c801300240298011006e04fc0058029011e010c06b8033008e02a4a2c8d03049e008c2d0801f00920e8c2a587c900e20f94816803900b201f410884c31fc101f60118223031101662f085e9054501260848058808f002c51a803380a604fc11a80488053002c0298011006e04fc01993790e6e1dac292825f0046012403d8f5d005240ac4a68617026e36ac8bb82d3008e14bc446400b80a604fc004800b0057010c06b8a26801700240088053006e002c09f825f00f63d74765943d0106402c1788e6509760fd42f085e900561d142e985d9033d016606d800480930e140298011047225f41b04037852e0026019805300220a64187813f042e1ce438986ef006e054402480591332023404f806b001201f405680ed013208d41e740ad80a6012409f808d046a3c8a04fc02301bd02360298037009201640198011027e085c39c86ef0e260a642a786fb01be01ac046825700023c5c4a983df00e1023601982170e721e5488c407d80a600dc024807d00b302b449c40498022014c14c803702a2012402c808d13320c3c029832d06420cbc0f38051003e063c50e8a99148e026425486bd047d023602980370092016403ec15114e50166056812f0435013e55b81ba80930124027801100a6095c14c404f806e013c029813f046a3fda027c053027e08d490c8f1e8093014c008829904ae00dc03d805306fa14940a880330022085c39986d90532188c07e80ad07324f849bb899900921634196809914410126029837d02a200cc00882170e661b6414c830f1cfe23dc30b93e11b5626640248134806f014c09f800b006e013c8ab83851f9e0e5c02c893c809f014c008813f0066085c39c8795006e01f400587330db21bbc39882991e46095c0088efd0a4e1b540198e8512a60f2c4678f1702b2013c394825c80fb002c9469119070a3f3c49e895d00b31d0c4ef9010806f455c01b83d300160e5c04f894c806f002c01982170e721e54946838500a6004409f803312fa253c01b860f070a14940298033002204fc10b873510020a641878257049a007c4be897706a21fb42fb812f20da063c09a4037870a14940298011027e085c39a88010e6e1dac39c86fd0e62412c1108299061e095c196824d065e007c4be835112ee0e2c3f6808b0bee434491d803720da0be417b819d22fa07b402c86b900f9018e0c9811880a70a54029827304821ce43ca80410a4e018c1ad823701bd018e031805304e611ec03182930246) (ReplayFast.packedGroup 6 0x2c00b82af09f2010c06b80a7014a084c14c40438012048404780030472088400f804122a6234a020c051133202bc0618701213a20447e6868d0786296c5238311227d00ae004801f0016005c001802b0082002421b8f5b1eb200d4157808f20fe0e6c7a78043003a011c1fa80e103a20f6411280af023e030c31080d317ad010e004907f1eb63ccc2b7838500921974012804320cd012600484371e9a011c0e08cc70986126c7ab404787da024a015c0090006005c005802b0083093c05a807a805700247ad82390442007c157808f0056007406b88d3133229cc0c581e6805700247ad82af1e9a08e41d18d41024200ac0e49058805700247a688d30109002e00180410472005c00580470282051c01583dd03fe08ac27c402ba6fe03e407f8147028208e410f8463055e236c0ff91dd00aa08bc01585e10bd208f487a857f0dc900ae2318129070a00aa023c01f0006010400b821f08c610dc0058129070a0a6422e802909f2216c002913303264022020c0090006002c1c2823909f206fc88690bd02a2140404080410d0a122c8ca834f124216f495e8e931db5010600480e3002e0e14157925904923ae442085e9098641640d58c7e801700240018017043e04a41c28f4d1eb64dfc02084630736002c021c37907a602547ab4041801208e47ad8151074644340e48d4101c6416200bc32f002d00ee21e818f25b500e601e8063000900de3e881170bfa049200bc017065a095c019c2f1006301ec016c00904aa0282015c0090986396407981cf1c2d005e00482970006234c0a8828d0472095c1d187c911c602fa006c0150179002e004803511fa3d3a003c00901e1000e00382e5001a0b8c91f82e500060a54005800d046600243b1891f036e0fe41f98201038e017c1ef81ea801b00241c282e5000605ec9bf8289052a003401d8ef501963a82006c2c5000e0b9400182d705c60a54144839b070a002c11984370056125426f846d01de10540b4801707ea247400684b902e6077200bc009003e0384206937f04be08ec01680311bc23a1c7478017022a157417a91d1239604ec5ec402d80123a6470c8f2d1eda1c1429d88e88057001c172800305c60a54144937f07360e140058233007206dc48f876300be00ac00480e1052a1d8c48f805f036e023c206828905ca10dc1628229001a4a14236817302fe422470b92bd008100ae10081c680170b941968003801200dc003803326fe00ac17182d704660b143e28289052a000c962891125f600e40678009081a1f14127801f040e03ac03b92bd1e6e0e5c14886651c2d000e004840d26fe023c028801f001600b408d8f670092000a016c24f011e014402b910302f200b453d40038012048c7938359009a4aec3c68003065500de12b803380560b8c0038289052648fc037807a80570024019937f052600ac1c280431ece0a2414a803700763bd47c080cb030e3a82021c009000e0e6c019937f011e0a4c015838505c601441198437058a0a2414a840d006e00e40218041024637d47048b471c2d010e0048289011e0f4c05183f5001a3d8c948824f060a2afc4d28133003d01060048f29214a0cac99680cd0f1a1e3c2da86d50db2000c0208f6b1e7e2d1c77440418ef248cc3b980b123ca4ec40fb400380121cf40f28f3d1e4e04ac10780cb1056000c0ad835c80730024779811b1e923dfc0658090806f0034261403380120a4c015838505c60b5c1198007086e0b14144829500663e0c74d8e1b1a5a3cbc03991ed1ee900ce004839b06ea4dfc1c28051086e00e401980371bc23a1c7448e771d1e082c065846d082a157491982f5022a089c59d82a90f461b5400181630ef61e3404e90a4806f01441eb8705006e1e42019c0090246079479e80331d1a3ca406583590f1a0834018403980123a642a883d715b500de2ca8031803e0f5c38280cd0f2e16942da86ff011609a43a78753213a1f9c3bf84dd184e338c08e82cb169100ae003802b004a4a1400484df07da3acc03d402b8526001c12f82890012137c7ae81ea8053002408d816704f5001e14a8006802f007c08e855702be2662008d2072336154c8924007800e004400b83f900123df402083f4802f005c0048f7d005601ea00bc0091efa0cb40938f6f079201ea008c0170052004403d402985ca010c003801700120cb4093807b005204c43454029801243ea00bc009000e0d2400f82e504660cb41628999006e023c539803100523df41fc8025002e07e40f34029865a00e40148016807326640fc8a52806300240038349058a08cc5398999003e0cb40bd838500723cac7bd8f7d1c2a3d84777937b009a00c403585570dda16340de831e80730b1411982e5006e00e40128043874640a432f4039811e007c172832d06920b1401c80e1002d00e6047801f05ca0cb41a482c5286229cc4cc83ed002e07e405d8a5f14a20e9c52b4037970a042c1a48a73008600dc1fc80090692042c11d8b8514e6010c01b811d203a266400f838500723cac7bd8f7d1c2a4dec0af85568087002492e8eb88073042c11d8349133200dc0a7811c806f0804942814c806700247b383d71d1900b60478bf7032e0c5c4eb8b3d1752041c02d4029804a476a005c005135206f45614007800e0b8c00f800b04ae00a4004807b002200ac7be40118012150c0088e1b0057)) (q (ReplayFast.packedGroup 5 0xc016804d0026005a016c00b000e00b4001800d08de00e411c8045006e137c8bc825b009e01ea01cc4af09f100de0038003001a008c11c804509be45e4021807a805b0034001800702c2008c11c8cb30089009e006825904ae01ec010c4df0059005e01a83970065002e0058007004d002e001800b0046005c03c800c802f05d4006400b8006002c00f832d065e054421b8465006d002e005800d800e0fe2005c32f0006080c0a585e316ea0512001c273046e000a003c023001a31140018239002e002c003845b08c2465401080d70106097c8138143093a1b92010cc450006002c01c8007801a31140018239002e002c00380fb0202035c12f83a30a96477412481ba800f00340058c4500060a3c11c8059075e0e8c2a5807107be0624003400d988a005c00182990ba208e400f800b0bca01641c285e7001a10dc22d84610042103c070808f081a00ec0bd80a700960fd40d3870f0c7a0c0c0338507045e242c11481710cb611cc014803d00b601ec6de805d00be018408180d503010186070883d03262dda02fc93717be2f5c05786bb03f501764cc8a5b107a297a02dc34300b6266408182c7062626f202dc0e7023e2dca01ec37d018e00aa014c029005d00ee0068c450016000c01cc461086e007c2f280378072001401e8193226100360058c45002e000c2f38299047200341d181cd00963502006c059188a000c02389990016005c00f8037047217941d18d4110b6292c006848b00750166005805908ce3114001828b027e3504147910880b3002c2338c450006054202ac91f04020a7c06e400b988a002a004c0090169014e004843e809f0024748404d80124aaa023c00911a5011600492fa8087002495e404180123d3a019c0091eb100c60048f56805f00247a6402b80123d4a00ec0091eb500360048f608017000c00b800b0056010c00682390442007c1cd80ef00620abc11d801d010640c40168889045626241008112803b002400e8fd7086e2e1426f846d01c200bc0448f99053a3ae47e1859f076244841334031886e007c06b80a50532084c01784df053e021a006c0330082093c0bb800d00ea00c2006c3ed001900ce020824f003e00cc1278045053210dc11c80250bd200bc236821304920a02020c2af00820024540868503d501061578437003e0a6402080250bd211b401782810c960e6c1fa81951f81010611c82210082007a014c12303ca04bc0144041811e0144023812104220104024c6a30245011e48389911422075c8e6807a8087000c021824f0056011c004800304720e8c14787c911c603c2023c00909f2093c4aa925901e1010e01580030472) (q (ReplayFast.packedGroup 4 0x2fdc0058003002a00440138021005e001423788b1027e005c04180d71a8200c4818852d034100160748437000a2fdc35c8051098a481c00b8afd1c01008600a801b8026002c00cc0072119005e147944e8023005421b8013001a000c0138299004609b400b8033005e0df428f801102f650c42ed911500550046001837d000e0034012801317ee007c005805105861314008895500320c5c0be89d701822cf200ccac30c3e2ab200bc003002a001c013802304720a641368013001a009400584f912aa005c10080ef0946084a00bc2c30092034200ac0230052003400b818d01d2000c0b0860f086e007c0038013000a16940128bf7001608e411086270032014400a8035006600bc020907f0a3e015c903806903c22d5409e87191021006611080e90d9e10dc00380050402020c07780d722be262400c822b133e28cc0ae943d0035005600b800b263e41a400b800b001a4c7c1d78003003e00a411c822102c2004c0748437000e00140ae8021002a3e742884029852e005e00180170bbe04fc011800d02c20a642078013004a001c016825b005200dc80080ef00a900de26f800c802f00340018013003e095c00b4031805e00c4332801c805b000c0068013003e005e003802517ee001426f8b8513ce2e9c2658ad48027004c01180528027) (ReplayFast.packedGroup 3 0x700260034012800b000600140008011001e002410d801504022a4c1478b7520ca04fc45b80c902de488200ac02f000e4002007c011000a003400186cf012e09dc00791ff0402066445b813e801f0044002800d0006008c09f800f11f5004600280130006008c004821b06fa00cc01f8b010f2e1c543788047016600d2004c003000a004c006800b000e006404b80aa80030a5c12c8257000a004c001801106fa002400e83550a461e5c38a8047006a000419540118036095c80e8259061e0014003800d0026135400f800b0006183c04b81f5043600242138452800b001c009800d004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30523 : (runProg 6 (evenMask 217) (s30523,get4 s30523 0) p30523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h34 h42 h68 h82 h84 h86 h88 h90 h102 h104 h106 h122
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s30523 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,Z7794,(R u1 Z3 1)⟩,⟨(R u79 Z788 79),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z5791 u102 102),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u127 Z3051 127),(R Z6745 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4072,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1265 90),Z5034,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2329,(R Z5971 u68 68),Z2329,Z2329⟩,⟨(R u122 Z3221 122),Z6897,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4470 u96 96),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1491,(R (R (R Z5436 u42 42) u87 87) u106 106),Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z6163,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,Z7113,Z3392,Z3392⟩⟩,⟨⟨Z683,Z4718,Z683,Z683⟩,⟨Z1815,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1815,Z1815⟩,⟨(R u113 Z2743 113),Z6475,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3615,(R Z7288 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,Z4920,Z917,Z917⟩,⟨Z2219,(R Z5812 u102 102),Z2219,Z2219⟩,⟨Z3096,(R Z6781 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R Z272 u22 22),Z4116,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1345,(R (R Z5091 u87 87) u96 96),Z1345,Z1345⟩,⟨Z2358,(R Z6019 u68 68),Z2358,Z2358⟩,⟨(R u127 Z3250 127),Z6962,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4528 u42 42) u96 96) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R (R Z5481 u42 42) u87 87) u106 106),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2545 49),(R Z6214 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,Z7165,Z3456,Z3456⟩⟩,⟨⟨Z710,(R Z4750 u72 72),Z710,Z710⟩,⟨(R u104 Z1861 104),(R Z5706 u120 120),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u63 Z2811 63),Z6571,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3649,Z7585,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z3946 u42 42) u106 106),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1045 u22 22),(R Z4991 u96 96),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2251,(R (R (R Z5844 u42 42) u106 106) u120 120),Z2251,Z2251⟩,⟨(R u63 Z3128 63),(R Z6821 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4173,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1392,Z5136,Z1392,Z1392⟩,⟨(R (R Z2399 u102 102) u106 106),Z6069,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3270 63),Z7005,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z595,(R (R (R Z4594 u42 42) u102 102) u106 106),Z595,Z595⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5600 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),Z6274,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3501,(R Z7219 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z731 15),(R Z4828 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1920 u102 102),(R Z5730 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6654,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3719,Z7663,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z146,(R (R (R Z4022 u42 42) u72 72) u106 106),Z146,Z146⟩,⟨Z1141,(R Z5012 u102 102),Z1141,Z1141⟩,⟨Z2285,Z5871,Z2285,Z2285⟩,⟨Z3186,(R Z6858 u68 68),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z449 65),Z4424,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1430,(R (R Z5162 u102 102) u120 120),Z1430,Z1430⟩,⟨Z2492,Z6107,Z2492,Z2492⟩,⟨Z3326,(R Z7038 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4661 u42 42) u106 106) u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1770,(R Z5624 u102 102),Z1770,Z1770⟩,⟨(R u84 Z2683 84),Z6415,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3561,(R Z7243 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4857 u72 72) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2006 104),(R Z5752 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u122 (R u90 Z2998 90) 122),(R (R Z6714 u68 68) u82 82),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩,⟨Z3759,Z7708,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3826,Z7810,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4890 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2122,(R (R (R Z5797 u42 42) u102 102) u106 106),Z2122,Z2122⟩,⟨(R u127 Z3062 127),(R (R Z6751 u68 68) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4080 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R (R Z5040 u42 42) u106 106),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2341,(R Z5986 u68 68),Z2341,Z2341⟩,⟨(R u63 Z3232 63),(R Z6904 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4486 u42 42) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1496,(R (R (R Z5447 u42 42) u87 87) u106 106),Z1496,Z1496⟩,⟨(R u113 Z2531 113),(R Z6182 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3399,Z7120,Z3399,Z3399⟩⟩,⟨⟨Z691,(R Z4726 u120 120),Z691,Z691⟩,⟨(R u34 Z1821 34),(R Z5662 u96 96),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2753,Z6483,Z2753,Z2753⟩,⟨Z3619,Z7338,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z941 u20 20),(R Z4960 u87 87),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2230,(R Z5816 u102 102),Z2230,Z2230⟩,⟨Z3105,(R Z6789 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4140,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1355,Z5115,Z1355,Z1355⟩,⟨Z2368,Z6031,Z2368,Z2368⟩,⟨(R u127 Z3256 127),Z6977,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z565,(R (R Z4542 u96 96) u120 120),Z565,Z565⟩,⟨(R u86 Z1535 86),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2568 113),(R Z6222 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3463,(R Z7179 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z715,(R Z4758 u72 72),Z715,Z715⟩,⟨Z1881,(R Z5712 u96 96),Z1881,Z1881⟩,⟨(R u63 Z2821 63),Z6587,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3666,Z7630,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3980 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1059 86),Z5000,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2261,(R (R Z5848 u42 42) u106 106),Z2261,Z2261⟩,⟨(R u127 Z3151 127),(R Z6826 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z406,Z4186,Z406,Z406⟩,⟨Z1401,(R (R (R Z5141 u42 42) u96 96) u106 106),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6079,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),Z7011,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z610,(R Z4614 u102 102),Z610,Z610⟩,⟨Z1629,(R Z5604 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2635 113),Z6286,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,(R Z7224 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z737 15),(R Z4836 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u34 Z1930 34),(R (R (R Z5734 u42 42) u96 96) u106 106),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u49 Z2932 49),Z6667,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3726,Z7680,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4030 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1153 u24 24),Z5016,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2289 u106 106),Z5891,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3199 u58 58),(R Z6870 u68 68),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z459,(R Z4436 u102 102),Z459,Z459⟩,⟨(R u84 Z1440 84),(R (R Z5173 u42 42) u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u104 Z2497 104),Z6126,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3351,(R Z7044 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4670 u42 42) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1789 u33 33),(R (R Z5634 u42 42) u106 106),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2694 u120 120),Z6431,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3582,(R Z7260 u82 82),Z3582,Z3582⟩⟩,⟨⟨Z758,(R Z4866 u72 72),Z758,Z758⟩,⟨Z2015,(R (R Z5758 u102 102) u120 120),Z2015,Z2015⟩,⟨(R u122 (R u90 Z3009 90) 122),(R Z6722 u68 68),(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩,⟨Z3763,Z7723,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,Z7840,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4908,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2134 u106 106),(R (R (R Z5801 u42 42) u102 102) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3079,(R (R Z6756 u68 68) u82 82),Z3079,Z3079⟩⟩,⟨⟨Z249,(R (R Z4096 u42 42) u106 106),Z249,Z249⟩,⟨(R u90 Z1326 90),(R Z5051 u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2345,(R Z5998 u68 68),Z2345,Z2345⟩,⟨(R u63 Z3238 63),(R Z6909 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4502 u120 120),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1503,(R (R Z5460 u87 87) u96 96),Z1503,Z1503⟩,⟨(R u113 Z2535 113),(R Z6190 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,Z7126,Z3417,Z3417⟩⟩,⟨⟨Z695,(R Z4738 u72 72),Z695,Z695⟩,⟨Z1828,(R (R (R Z5673 u42 42) u102 102) u106 106),Z1828,Z1828⟩,⟨(R Z2776 u22 22),Z6502,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3635,Z7368,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z969 u87 87),(R Z4980 u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2238,(R (R Z5821 u42 42) u106 106),Z2238,Z2238⟩,⟨(R u122 Z3111 122),(R Z6807 u68 68),(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨(R u15 Z309 15),Z4152,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,(R (R Z5120 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2377,Z6039,Z2377,Z2377⟩,⟨(R u127 Z3261 127),Z6983,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z580,(R Z4554 u102 102),Z580,Z580⟩,⟨(R u90 Z1545 90),(R Z5497 u87 87),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2595 49),(R Z6227 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3488,(R Z7189 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z719,(R Z4766 u72 72),Z719,Z719⟩,⟨(R Z1894 u33 33),(R (R (R (R Z5718 u42 42) u96 96) u102 102) u106 106),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6595,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3682,Z7638,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4002 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5004 u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2265 u42 42),(R (R Z5852 u42 42) u106 106),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u127 Z3162 127),(R Z6834 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4336 u87 87) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5147 u96 96),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6087,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7025,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R Z615 u68 68),(R Z4638 u120 120),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5608 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2659,Z6315,Z2659,Z2659⟩,⟨Z3540,(R Z7230 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4842 u42 42) u72 72) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1934,(R Z5742 u96 96),Z1934,Z1934⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6682,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,⟨Z3735,Z7697,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4038 u72 72) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1248,(R Z5021 u102 102),Z1248,Z1248⟩,⟨(R Z2294 u106 106),(R Z5955 u68 68),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u122 Z3209 122),(R Z6878 u68 68),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4452,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1454,(R (R Z5177 u42 42) u106 106),Z1454,Z1454⟩,⟨(R u49 Z2510 49),Z6139,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3359,(R Z7049 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z656 79),(R Z4682 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1798,Z5643,Z1798,Z1798⟩,⟨(R u49 Z2719 49),Z6442,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3594,(R Z7268 u82 82),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4872 u72 72) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R (R Z5770 u42 42) u106 106),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u63 Z3025 63),(R Z6728 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3773,Z7728,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4913,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2212,(R Z5805 u102 102),Z2212,Z2212⟩,⟨(R Z3092 u58 58),(R (R Z6761 u68 68) u82 82),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z262,Z4108,Z262,Z262⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5055 u120 120),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2351,(R Z6011 u68 68),Z2351,Z2351⟩,⟨(R u63 Z3244 63),(R Z6914 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4518 u96 96) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5464 u87 87) u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2540 113),(R Z6202 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3436,Z7147,Z3436,Z3436⟩⟩,⟨⟨Z704,(R (R (R Z4744 u42 42) u72 72) u106 106),Z704,Z704⟩,⟨Z1838,(R (R (R Z5690 u42 42) u106 106) u120 120),Z1838,Z1838⟩,⟨(R u86 Z2788 86),Z6518,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3642,Z7458,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R (R Z4984 u42 42) u106 106),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z2247,(R (R Z5839 u42 42) u106 106),Z2247,Z2247⟩,⟨Z3116,(R Z6815 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4162 u42 42) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1383,Z5128,Z1383,Z1383⟩,⟨(R (R Z2395 u102 102) u106 106),Z6054,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3266 63),Z6990,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z586,Z4572,Z586,Z586⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5588,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2609 49),Z6250,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3495,(R Z7197 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z723,(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),Z723,Z723⟩,⟨Z1912,(R (R Z5723 u96 96) u102 102),Z1912,Z1912⟩,⟨(R Z2881 u24 24),Z6618,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3697,Z7655,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4012 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5008 u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2275,(R Z5860 u120 120),Z2275,Z2275⟩,⟨(R u127 Z3166 127),(R Z6851 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4348 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1423 90),Z5156,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2477,Z6095,Z2477,Z2477⟩,⟨Z3320,Z7031,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4652 u42 42) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5616,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R Z2671 u20 20),Z6338,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3555,(R Z7235 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,(R Z5748 u96 96),Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z6695,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3746,Z7702,Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z218,(R Z4048 u72 72),Z218,Z218⟩,⟨(R Z1260 u26 26),(R (R Z5026 u102 102) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2319,(R (R Z5963 u68 68) u82 82),Z2319,Z2319⟩,⟨(R u122 Z3215 122),Z6889,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4460 u120 120),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1465,(R Z5190 u120 120),Z1465,Z1465⟩,⟨(R u49 Z2518 49),Z6155,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3373,Z7063,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z660 79),(R Z4710 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1810,(R Z5650 u120 120),Z1810,Z1810⟩,⟨(R u113 Z2732 113),Z6459,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3603,(R Z7283 u82 82),Z3603,Z3603⟩⟩,⟨⟨(R u15 Z766 15),(R Z4878 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),Z5774,(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R u63 Z3037 63),(R Z6737 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3799,Z7787,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3816,Z7806,(R u1 Z4 1)⟩,⟨(R u79 Z791 79),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z5792 u102 102),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u127 Z3056 127),(R Z6746 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4074,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1267 90),(R (R Z5036 u42 42) u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2330,(R Z5978 u68 68),Z2330,Z2330⟩,⟨(R u122 Z3222 122),Z6898,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R Z507 u106 106),Z4474,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1492,(R Z5439 u87 87),Z1492,Z1492⟩,⟨(R u113 Z2528 113),(R Z6170 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3394,Z7114,Z3394,Z3394⟩⟩,⟨⟨Z688,Z4720,Z688,Z688⟩,⟨Z1817,(R Z5659 u96 96),Z1817,Z1817⟩,⟨(R u113 Z2744 113),Z6476,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3616,(R Z7290 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z934,(R Z4953 u87 87),Z934,Z934⟩,⟨Z2224,(R Z5813 u102 102),Z2224,Z2224⟩,⟨(R Z3097 u58 58),(R Z6782 u68 68),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R Z273 u22 22),Z4118,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1349,(R (R Z5093 u87 87) u102 102),Z1349,Z1349⟩,⟨Z2362,(R Z6022 u68 68),Z2362,Z2362⟩,⟨(R u127 Z3252 127),Z6971,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4530 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1532 90),(R (R (R Z5488 u42 42) u87 87) u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6215 u82 82),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3458,Z7170,Z3458,Z3458⟩⟩,⟨⟨Z712,(R Z4755 u72 72),Z712,Z712⟩,⟨(R (R Z1868 u68 68) u98 98),Z5707,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u63 Z2814 63),Z6578,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,Z7597,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3974 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1048 u22 22),Z4992,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2252,(R (R Z5845 u42 42) u106 106),Z2252,Z2252⟩,⟨(R u63 Z3137 63),(R Z6823 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4176,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1393,(R Z5138 u96 96),Z1393,Z1393⟩,⟨(R (R Z2400 u102 102) u106 106),Z6070,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),Z7006,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z601,(R (R (R Z4596 u42 42) u102 102) u106 106),Z601,Z601⟩,⟨Z1619,(R (R (R Z5601 u42 42) u96 96) u106 106),Z1619,Z1619⟩,⟨(R u113 Z2632 113),Z6278,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,(R Z7221 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1922 u102 102),(R Z5731 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2912,Z6655,Z2912,Z2912⟩,⟨Z3721,Z7665,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z4024 u42 42) u72 72) u106 106),Z159,Z159⟩,⟨Z1142,Z5013,Z1142,Z1142⟩,⟨Z2286,(R Z5872 u120 120),Z2286,Z2286⟩,⟨Z3192,(R Z6859 u68 68),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z450 65),(R Z4426 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5167,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2493,Z6110,Z2493,Z2493⟩,⟨Z3327,(R Z7040 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4662 u42 42) u106 106) u120 120),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1786 u33 33),(R (R Z5625 u42 42) u106 106),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u84 Z2688 84),Z6418,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3572,(R Z7244 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4858 u72 72) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2007 104),(R (R (R Z5754 u42 42) u102 102) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u122 Z3002 122),(R Z6715 u68 68),(R u122 Z3002 122),(R u122 Z3002 122)⟩,⟨Z3760,Z7709,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3827,Z7812,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4892 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2130 u106 106),(R (R (R Z5798 u42 42) u102 102) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),(R (R Z6752 u68 68) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4084,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1320 90),(R (R Z5041 u42 42) u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2342,(R Z5987 u68 68),Z2342,Z2342⟩,⟨(R u63 Z3233 63),(R Z6905 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4488 u42 42) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1497,(R Z5452 u87 87),Z1497,Z1497⟩,⟨(R u113 Z2532 113),(R Z6183 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,Z7123,Z3412,Z3412⟩⟩,⟨⟨Z692,Z4730,Z692,Z692⟩,⟨(R u34 Z1822 34),(R (R Z5665 u42 42) u106 106),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2764,Z6486,Z2764,Z2764⟩,⟨Z3620,Z7349,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z951 84),(R Z4962 u87 87),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2235,(R (R Z5817 u42 42) u106 106),Z2235,Z2235⟩,⟨Z3107,(R Z6790 u68 68),Z3107,Z3107⟩⟩,⟨⟨Z300,Z4142,Z300,Z300⟩,⟨Z1356,(R Z5116 u96 96),Z1356,Z1356⟩,⟨(R Z2369 u42 42),(R Z6034 u82 82),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3257 127),Z6978,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z567,(R Z4546 u96 96),Z567,Z567⟩,⟨Z1536,(R (R (R Z5492 u42 42) u87 87) u106 106),Z1536,Z1536⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z6223 u82 82),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3464,(R Z7183 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z716,(R (R Z4759 u72 72) u102 102),Z716,Z716⟩,⟨Z1887,(R (R Z5714 u96 96) u120 120),Z1887,Z1887⟩,⟨(R u63 Z2826 63),Z6590,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3668,Z7634,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3992 u72 72) u87 87),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1075 u87 87),Z5001,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2262,(R (R Z5849 u42 42) u106 106),Z2262,Z2262⟩,⟨(R u127 Z3152 127),(R Z6827 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4320 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R Z5144 u96 96),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6082,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),Z7012,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4616 u102 102),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1630 u24 24),(R (R Z5605 u96 96) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),Z6298,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,(R Z7225 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z739 15),(R Z4837 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u34 Z1931 34),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6674,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,⟨Z3729,Z7682,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4032 u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1154 u24 24),Z5017,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2290 u106 106),Z5895,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3200 u58 58),(R Z6874 u68 68),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z460,Z4438,Z460,Z460⟩,⟨Z1447,(R (R Z5174 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u104 Z2498 104),Z6134,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3352,(R Z7045 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4672 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1791 u33 33),(R (R (R Z5635 u42 42) u106 106) u120 120),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2700,Z6434,Z2700,Z2700⟩,⟨Z3585,(R Z7261 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z759 15),(R Z4867 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2029,(R (R Z5761 u42 42) u106 106),Z2029,Z2029⟩,⟨(R u122 (R Z3012 u106 106) 122),(R Z6723 u68 68),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩,⟨Z3764,Z7724,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,Z7844,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4909,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2135,(R Z5802 u102 102),Z2135,Z2135⟩,⟨Z3080,(R (R Z6758 u68 68) u82 82),Z3080,Z3080⟩⟩,⟨⟨Z251,Z4098,Z251,Z251⟩,⟨(R u122 (R u90 Z1327 90) 122),Z5052,(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2347,(R Z5999 u68 68),Z2347,Z2347⟩,⟨(R u63 Z3239 63),(R Z6911 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4504 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1504,Z1504⟩,⟨(R u113 Z2536 113),(R Z6191 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,Z7140,Z3418,Z3418⟩⟩,⟨⟨Z696,(R (R Z4740 u72 72) u96 96),Z696,Z696⟩,⟨(R u34 Z1832 34),(R Z5678 u102 102),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R Z2777 u22 22),Z6503,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3637,Z7390,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4981,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2240,(R (R Z5822 u42 42) u106 106),Z2240,Z2240⟩,⟨(R u122 Z3112 122),(R Z6809 u68 68),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4154 u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1366,(R Z5124 u120 120),Z1366,Z1366⟩,⟨Z2378,Z6042,Z2378,Z2378⟩,⟨(R u127 Z3263 127),Z6984,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z581,(R (R Z4562 u42 42) u106 106),Z581,Z581⟩,⟨(R u86 Z1546 86),(R Z5504 u87 87),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2596 49),Z6234,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3489,(R Z7190 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z720,(R Z4767 u72 72),Z720,Z720⟩,⟨(R Z1896 u33 33),(R (R Z5719 u96 96) u102 102),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2860,Z6610,Z2860,Z2860⟩,⟨Z3684,Z7639,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4004 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1111 86),(R (R (R Z5005 u42 42) u96 96) u106 106),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2268 u42 42),Z5853,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u127 Z3163 127),(R Z6835 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4340 u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5148 u102 102),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6090,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z7027,Z3317,Z3317⟩⟩,⟨⟨(R Z616 u68 68),(R Z4640 u120 120),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5610 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,Z6319,Z2664,Z2664⟩,⟨Z3542,(R Z7232 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4846 u72 72) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u34 Z1941 34),(R Z5743 u96 96),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u113 Z2952 113),Z6683,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3739,Z7699,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4040 u72 72) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1256 u26 26),(R (R (R Z5022 u42 42) u102 102) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2295,(R Z5958 u68 68),Z2295,Z2295⟩,⟨(R u122 Z3210 122),(R Z6879 u68 68),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4454,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1455,Z5178,Z1455,Z1455⟩,⟨(R u49 Z2511 49),Z6147,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3366,(R Z7050 u82 82),Z3366,Z3366⟩⟩,⟨⟨(R u79 Z657 79),Z4686,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1799,(R Z5647 u120 120),Z1799,Z1799⟩,⟨Z2724,Z6443,Z2724,Z2724⟩,⟨Z3598,(R Z7269 u82 82),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4874 u72 72) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R (R Z5771 u42 42) u106 106) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨(R u63 Z3030 63),(R Z6729 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3774,Z7730,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4914 u42 42) u106 106),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2214,(R Z5807 u102 102),Z2214,Z2214⟩,⟨(R Z3093 u58 58),(R (R Z6762 u68 68) u82 82),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4110 u120 120),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1341,Z5056,Z1341,Z1341⟩,⟨Z2352,(R Z6014 u68 68),Z2352,Z2352⟩,⟨(R u63 Z3247 63),(R Z6915 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4520 u96 96) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R (R Z5466 u42 42) u87 87) u106 106),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2541,(R Z6203 u82 82),Z2541,Z2541⟩,⟨Z3437,Z7149,Z3437,Z3437⟩⟩,⟨⟨Z706,(R Z4745 u72 72),Z706,Z706⟩,⟨(R u104 Z1849 104),(R (R Z5691 u42 42) u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u86 Z2797 86),Z6522,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3644,Z7567,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3885,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1023,Z4987,Z1023,Z1023⟩,⟨Z2248,(R (R (R Z5840 u42 42) u106 106) u120 120),Z2248,Z2248⟩,⟨Z3122,(R Z6816 u68 68),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4164 u42 42) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,(R (R Z5131 u42 42) u106 106),Z1388,Z1388⟩,⟨(R (R Z2396 u102 102) u106 106),Z6055,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3267 63),Z7001,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z587,Z4576,Z587,Z587⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5591 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z6258,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,(R Z7215 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4811 u72 72) u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1913,(R (R Z5724 u96 96) u102 102),Z1913,Z1913⟩,⟨(R (R Z2882 u24 24) u40 40),Z6619,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3699,Z7656,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4014 u72 72) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5009 u96 96) u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2276,Z5862,Z2276,Z2276⟩,⟨Z3175,(R Z6852 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z441 65),(R Z4356 u87 87),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1424 90),(R (R (R Z5158 u42 42) u102 102) u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2478 u40 40),(R Z6102 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3323,Z7032,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4654 u42 42) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R (R Z5618 u42 42) u102 102) u106 106),(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,⟨(R Z2672 u20 20),Z6403,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3557,(R Z7236 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2001 u40 40),(R Z5749 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2958 113),Z6702,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3749,Z7703,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4052,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1261,(R Z5027 u102 102),Z1261,Z1261⟩,⟨Z2326,(R Z5966 u68 68),Z2326,Z2326⟩,⟨(R u122 Z3216 122),Z6890,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u90 Z491 90),Z4462,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1470,(R Z5191 u120 120),Z1470,Z1470⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6158,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3375,Z7098,Z3375,Z3375⟩⟩,⟨⟨Z671,(R Z4712 u120 120),Z671,Z671⟩,⟨Z1812,Z5652,Z1812,Z1812⟩,⟨(R u113 Z2733 113),Z6462,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3604,(R Z7284 u82 82),Z3604,Z3604⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4883 u42 42) u72 72) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2083,Z5775,Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R Z6739 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3800,Z7788,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,Z7808,(R u1 Z5 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R (R Z4888 u42 42) u72 72) u106 106),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R Z2109 u33 33),(R Z5794 u102 102),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z3057 127),(R (R Z6748 u68 68) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4077 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1268 90),(R (R Z5038 u42 42) u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2338,(R Z5979 u68 68),Z2338,Z2338⟩,⟨Z3223,Z6899,Z3223,Z3223⟩⟩,⟨⟨Z512,Z4476,Z512,Z512⟩,⟨Z1494,(R Z5441 u87 87),Z1494,Z1494⟩,⟨(R u113 Z2529 113),(R Z6174 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,Z7116,Z3395,Z3395⟩⟩,⟨⟨Z689,(R Z4722 u120 120),Z689,Z689⟩,⟨Z1818,(R (R Z5660 u96 96) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2745 113),Z6478,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3617,Z7332,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R (R Z4955 u87 87) u96 96),Z935,Z935⟩,⟨Z2225,(R (R Z5814 u102 102) u120 120),Z2225,Z2225⟩,⟨(R u122 Z3099 122),(R Z6784 u68 68),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4132 u87 87),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1350,(R (R (R Z5095 u42 42) u87 87) u106 106),Z1350,Z1350⟩,⟨Z2363,(R Z6023 u68 68),Z2363,Z2363⟩,⟨(R u127 Z3253 127),Z6973,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4534 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1533 90),(R (R (R Z5489 u42 42) u87 87) u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2548 49),(R Z6218 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3460,(R Z7176 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z713,(R Z4756 u72 72),Z713,Z713⟩,⟨Z1871,(R (R Z5708 u96 96) u102 102),Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z6579,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,Z7599,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),(R Z3976 u72 72),(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨(R u86 Z1057 86),(R (R Z4995 u42 42) u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2259,(R (R Z5846 u42 42) u106 106),Z2259,Z2259⟩,⟨(R u63 Z3139 63),(R Z6824 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4178 u120 120),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1394,(R (R Z5139 u96 96) u102 102),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6071,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),Z7007,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z603,(R Z4606 u102 102),Z603,Z603⟩,⟨(R Z1627 u24 24),(R Z5602 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2633 113),Z6282,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,(R Z7222 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z734 15),(R Z4834 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1923,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1923,Z1923⟩,⟨(R u49 Z2927 49),Z6659,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3722,Z7678,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4026 u72 72),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1150 u24 24),(R (R Z5014 u42 42) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2287,Z5879,Z2287,Z2287⟩,⟨Z3197,(R Z6860 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z452 65),(R Z4428 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5168,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u104 Z2494 104),Z6119,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3335,(R Z7041 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1787 u33 33),Z5630,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u84 Z2689 84),Z6419,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3575,(R Z7245 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4859 u72 72) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2009 104),(R Z5755 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u122 (R u90 Z3004 90) 122),(R Z6719 u68 68),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩,⟨Z3761,Z7710,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3828,Z7813,(R (R u1 Z18 1) u33 33)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4899 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2131 u106 106),(R (R (R (R Z5799 u42 42) u102 102) u106 106) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3068,(R (R Z6753 u68 68) u82 82),Z3068,Z3068⟩⟩,⟨⟨Z244,(R Z4086 u102 102),Z244,Z244⟩,⟨(R u122 (R u90 Z1321 90) 122),(R Z5044 u120 120),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2343,(R Z5994 u68 68),Z2343,Z2343⟩,⟨(R u63 Z3234 63),(R Z6906 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4498,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1499,(R (R (R Z5455 u87 87) u96 96) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2533 113),(R Z6186 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3413,Z7124,Z3413,Z3413⟩⟩,⟨⟨Z693,(R Z4733 u72 72),Z693,Z693⟩,⟨Z1826,Z5666,Z1826,Z1826⟩,⟨Z2767,Z6498,Z2767,Z2767⟩,⟨Z3632,Z7350,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨(R u84 Z952 84),(R Z4964 u87 87),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2236,(R (R Z5819 u42 42) u106 106),Z2236,Z2236⟩,⟨(R u122 Z3108 122),(R Z6791 u68 68),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u15 Z305 15),Z4144,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1357,Z5117,Z1357,Z1357⟩,⟨(R Z2370 u42 42),(R Z6035 u82 82),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3259 127),Z6979,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z573,(R Z4548 u96 96),Z573,Z573⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R (R Z5493 u42 42) u87 87) u106 106),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6225 u82 82),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3465,(R Z7185 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z717,(R (R (R Z4761 u42 42) u72 72) u106 106),Z717,Z717⟩,⟨(R Z1892 u33 33),(R Z5715 u96 96),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u127 Z2846 127),Z6591,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3670,Z7635,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3998 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5002 u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2263 u42 42),(R (R (R Z5850 u42 42) u106 106) u120 120),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3153 127),(R Z6830 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4324 u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1413,(R (R Z5145 u96 96) u120 120),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6083,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),Z7013,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z613 u68 68),(R Z4618 u102 102),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R Z1631 u24 24),(R Z5606 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2645,Z6306,Z2645,Z2645⟩,⟨Z3536,(R Z7227 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4838 u72 72) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1932,(R (R (R Z5736 u42 42) u96 96) u106 106),Z1932,Z1932⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6675,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,⟨Z3732,Z7683,Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z194,(R Z4034 u72 72),Z194,Z194⟩,⟨Z1235,Z5019,Z1235,Z1235⟩,⟨(R Z2291 u106 106),Z5939,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3201,(R Z6875 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4444 u42 42) u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1452,(R (R (R Z5175 u42 42) u106 106) u120 120),Z1452,Z1452⟩,⟨Z2503,Z6135,Z2503,Z2503⟩,⟨Z3355,(R Z7047 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z647 79),Z4674,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1796,(R (R Z5636 u42 42) u106 106),Z1796,Z1796⟩,⟨(R u49 Z2706 49),Z6438,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R Z7262 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R (R Z4869 u42 42) u72 72) u102 102) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2061 104),(R (R Z5768 u42 42) u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3018,(R Z6726 u68 68),Z3018,Z3018⟩,⟨Z3765,Z7725,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,Z7846,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4910 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2189,(R Z5803 u102 102),Z2189,Z2189⟩,⟨Z3089,(R (R Z6759 u68 68) u82 82),Z3089,Z3089⟩⟩,⟨⟨Z258,Z4100,Z258,Z258⟩,⟨(R u122 (R u90 Z1330 90) 122),Z5053,(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2348,(R Z6006 u68 68),Z2348,Z2348⟩,⟨(R u63 Z3241 63),(R Z6912 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4506,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1510,(R (R Z5462 u87 87) u96 96),Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R Z6198 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,Z7142,Z3420,Z3420⟩⟩,⟨⟨Z697,(R Z4741 u72 72),Z697,Z697⟩,⟨(R u34 Z1833 34),(R (R Z5688 u42 42) u106 106),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R Z2778 u22 22),Z6514,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3639,Z7429,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3882,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4982 u102 102),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2241,Z5824,Z2241,Z2241⟩,⟨(R u122 Z3113 122),(R Z6813 u68 68),(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4156 u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1381,Z5125,Z1381,Z1381⟩,⟨Z2384,Z6050,Z2384,Z2384⟩,⟨Z3264,Z6986,Z3264,Z3264⟩⟩,⟨⟨Z582,(R (R Z4564 u42 42) u106 106),Z582,Z582⟩,⟨Z1553,(R Z5508 u87 87),Z1553,Z1553⟩,⟨(R u49 Z2597 49),Z6242,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,(R Z7191 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z721,(R (R Z4801 u72 72) u87 87),Z721,Z721⟩,⟨(R Z1897 u33 33),(R (R Z5721 u96 96) u102 102),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2870,Z6611,Z2870,Z2870⟩,⟨Z3686,Z7640,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4006 u72 72) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1112 86),(R Z5006 u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2273,(R Z5857 u120 120),Z2273,Z2273⟩,⟨(R u127 Z3164 127),(R Z6836 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4342 u42 42) u87 87) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5150 u42 42) u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2454,Z6091,Z2454,Z2454⟩,⟨Z3318,Z7028,Z3318,Z3318⟩⟩,⟨⟨(R Z617 u68 68),Z4644,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u42 42),Z5611,(R (R u34 (R Z1733 u33 33) 34) u42 42),(R (R u34 (R Z1733 u33 33) 34) u42 42)⟩,⟨(R Z2669 u20 20),Z6330,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3543,(R Z7233 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z745 79),(R Z4848 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u34 Z1942 34),(R Z5745 u96 96),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u113 Z2953 113),Z6690,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3742,Z7700,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4042 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1257 u26 26),(R Z5023 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2300,(R Z5959 u68 68),Z2300,Z2300⟩,⟨Z3211,(R Z6881 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4456,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1457,Z5179,Z1457,Z1457⟩,⟨(R u49 Z2514 49),Z6150,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3370,(R Z7051 u82 82),Z3370,Z3370⟩⟩,⟨⟨(R u79 Z658 79),Z4690,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1808,Z5648,Z1808,Z1808⟩,⟨(R u113 Z2727 113),Z6451,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3601,(R Z7270 u82 82),Z3601,Z3601⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4875 u72 72) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R Z5772 u42 42) u106 106),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨(R u63 Z3031 63),(R (R Z6731 u68 68) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3793,Z7771,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4918 u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2217,(R Z5810 u102 102),Z2217,Z2217⟩,⟨(R Z3094 u58 58),(R Z6767 u68 68),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4112 u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1343,(R Z5089 u87 87),Z1343,Z1343⟩,⟨Z2356,(R Z6015 u68 68),Z2356,Z2356⟩,⟨(R u127 Z3248 127),Z6923,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4522 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R (R Z5474 u42 42) u87 87) u102 102) u106 106),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2542 49),(R Z6210 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3446,Z7150,Z3446,Z3446⟩⟩,⟨⟨Z707,(R Z4747 u72 72),Z707,Z707⟩,⟨(R u104 Z1850 104),(R (R Z5692 u42 42) u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6526,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3645,Z7569,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1037,(R Z4988 u120 120),Z1037,Z1037⟩,⟨Z2249,(R (R Z5841 u42 42) u106 106),Z2249,Z2249⟩,⟨Z3124,(R Z6818 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4166,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1389,Z5134,Z1389,Z1389⟩,⟨(R Z2397 u106 106),Z6058,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3268 63),Z7003,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z588,(R Z4578 u120 120),Z588,Z588⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5598 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),Z6262,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,(R Z7216 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z728 15),(R Z4826 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1918 u102 102),(R (R (R Z5725 u42 42) u96 96) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6622,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3703,Z7657,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4016 u72 72) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1122 86),(R Z5010 u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2277,Z5865,Z2277,Z2277⟩,⟨Z3177,(R Z6853 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),(R Z4364 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1428 84),(R Z5159 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2479 u40 40),(R Z6103 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3324,Z7034,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4656 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u42 42),(R Z5621 u102 102),(R (R u34 (R Z1737 u33 33) 34) u42 42),(R (R u34 (R Z1737 u33 33) 34) u42 42)⟩,⟨(R Z2673 u20 20),Z6406,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3559,(R Z7239 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4855 u72 72) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2002 u40 40),(R (R Z5750 u96 96) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u122 Z2992 122),Z6703,(R u122 Z2992 122),(R u122 Z2992 122)⟩,⟨Z3756,Z7706,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4064 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1262 90),(R Z5028 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2327,(R Z5967 u68 68),Z2327,Z2327⟩,⟨Z3217,Z6893,Z3217,Z3217⟩⟩,⟨⟨(R u90 Z497 90),Z4464,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1471,Z5192,Z1471,Z1471⟩,⟨(R u113 Z2525 113),Z6159,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,Z7105,Z3378,Z3378⟩⟩,⟨⟨Z677,Z4714,Z677,Z677⟩,⟨Z1813,(R Z5653 u96 96),Z1813,Z1813⟩,⟨(R u113 Z2738 113),Z6463,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3613,(R Z7285 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4884 u42 42) u72 72) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2104 u33 33) u42 42),(R (R (R Z5789 u42 42) u102 102) u106 106),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u127 Z3049 127),(R Z6743 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3809,Z7789,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,Z7809,(R u1 Z8 1)⟩,⟨Z811,(R Z4889 u72 72),Z811,Z811⟩,⟨Z2121,(R (R (R Z5796 u42 42) u102 102) u106 106),Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R (R Z6749 u68 68) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4078 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1287,(R (R (R Z5039 u42 42) u106 106) u120 120),Z1287,Z1287⟩,⟨Z2339,(R Z5983 u68 68),Z2339,Z2339⟩,⟨Z3227,(R Z6901 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z518 15),Z4482,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1495,(R (R Z5443 u87 87) u96 96),Z1495,Z1495⟩,⟨(R u113 Z2530 113),(R Z6175 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,Z7119,Z3397,Z3397⟩⟩,⟨⟨Z690,(R Z4724 u120 120),Z690,Z690⟩,⟨(R u34 Z1820 34),(R Z5661 u96 96),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2750,Z6482,Z2750,Z2750⟩,⟨Z3618,Z7334,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4959 u42 42) u87 87) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2229,(R (R Z5815 u102 102) u120 120),Z2229,Z2229⟩,⟨(R u122 Z3100 122),(R Z6788 u68 68),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u86 Z290 86),Z4138,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1351,(R Z5100 u87 87),Z1351,Z1351⟩,⟨Z2364,Z6030,Z2364,Z2364⟩,⟨(R u127 Z3254 127),Z6974,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z562,(R Z4538 u96 96),Z562,Z562⟩,⟨(R u86 Z1534 86),(R (R (R Z5490 u42 42) u87 87) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6219 u82 82),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3462,(R Z7177 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z714,(R (R Z4757 u72 72) u96 96),Z714,Z714⟩,⟨Z1873,(R (R (R Z5710 u42 42) u96 96) u106 106),Z1873,Z1873⟩,⟨(R u63 Z2820 63),Z6583,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3665,Z7602,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,(R Z3978 u72 72),Z88,Z88⟩,⟨(R u86 Z1058 86),(R Z4999 u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2260,(R (R (R Z5847 u42 42) u106 106) u120 120),Z2260,Z2260⟩,⟨(R u63 Z3140 63),(R Z6825 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4180 u120 120),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1400,(R Z5140 u96 96),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6078,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),Z7010,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z604,(R (R Z4610 u102 102) u120 120),Z604,Z604⟩,⟨(R Z1628 u24 24),(R Z5603 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),Z6283,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3521,(R Z7223 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4835 u72 72) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u34 Z1929 34),(R (R (R Z5733 u42 42) u96 96) u106 106),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u49 Z2930 49),Z6663,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3725,Z7679,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z163,(R Z4028 u72 72),Z163,Z163⟩,⟨(R Z1151 u24 24),Z5015,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2288,(R Z5887 u82 82),Z2288,Z2288⟩,⟨(R Z3198 u58 58),(R Z6861 u68 68),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z455,Z4432,Z455,Z455⟩,⟨(R u90 Z1436 90),(R (R Z5172 u42 42) u106 106),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u104 Z2495 104),Z6123,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3341,(R Z7042 u82 82),Z3341,Z3341⟩⟩,⟨⟨Z643,(R (R Z4668 u42 42) u106 106),Z643,Z643⟩,⟨(R Z1788 u33 33),(R (R Z5632 u42 42) u106 106),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u84 Z2693 84),Z6430,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3578,(R Z7246 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4861 u42 42) u72 72) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2010 104),(R Z5757 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u122 (R u90 Z3006 90) 122),(R Z6720 u68 68),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩,⟨Z3762,Z7720,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,Z7815,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4906 u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2133 u106 106),(R (R (R Z5800 u42 42) u102 102) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3071,(R (R Z6755 u68 68) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z247,(R Z4088 u102 102),Z247,Z247⟩,⟨(R u122 (R u90 Z1324 90) 122),Z5046,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2344,(R Z5995 u68 68),Z2344,Z2344⟩,⟨(R u63 Z3235 63),(R Z6908 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4500,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1500,(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2534 113),(R Z6187 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3415,Z7125,Z3415,Z3415⟩⟩,⟨⟨Z694,(R (R Z4736 u72 72) u87 87),Z694,Z694⟩,⟨Z1827,Z5671,Z1827,Z1827⟩,⟨(R Z2775 u22 22),Z6499,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3633,Z7365,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z953 84),(R Z4965 u87 87),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2237,(R (R (R Z5820 u42 42) u106 106) u120 120),Z2237,Z2237⟩,⟨(R u122 Z3109 122),(R Z6806 u68 68),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4146 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1361,(R Z5118 u102 102),Z1361,Z1361⟩,⟨Z2372,Z6038,Z2372,Z2372⟩,⟨(R u127 Z3260 127),Z6980,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z579,(R Z4550 u96 96),Z579,Z579⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5495 u87 87),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2594,(R Z6226 u82 82),Z2594,Z2594⟩,⟨Z3467,(R Z7186 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z718,(R Z4764 u72 72),Z718,Z718⟩,⟨(R Z1893 u33 33),(R Z5716 u96 96),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u127 Z2849 127),Z6594,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3680,Z7637,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4000 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5003 u96 96) u102 102),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2264 u42 42),(R (R (R Z5851 u42 42) u106 106) u120 120),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 Z3154 127),(R Z6831 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4332 u87 87),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5146 u96 96),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6086,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3296 127),Z7014,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z614,(R (R Z4624 u42 42) u106 106),Z614,Z614⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5607 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,Z6307,Z2647,Z2647⟩,⟨Z3539,(R Z7229 u82 82),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z742 79),(R Z4839 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1933,(R (R (R Z5737 u42 42) u96 96) u106 106),Z1933,Z1933⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6679,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,⟨Z3733,Z7685,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4036 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1247,Z5020,Z1247,Z1247⟩,⟨(R Z2292 u106 106),(R Z5954 u68 68),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u122 Z3208 122),(R Z6876 u68 68),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R Z481 u42 42),Z4448,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1453,(R (R Z5176 u42 42) u106 106),Z1453,Z1453⟩,⟨(R u49 Z2509 49),Z6138,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,(R Z7048 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z648 79),Z4678,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1797,(R (R Z5637 u42 42) u106 106),Z1797,Z1797⟩,⟨(R u49 Z2707 49),Z6439,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,(R Z7267 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4870 u72 72) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R Z5769 u42 42) u106 106),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u63 Z3024 63),(R Z6727 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3769,Z7727,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,Z7849,(R u65 Z23 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4911,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2191,(R (R Z5804 u102 102) u120 120),Z2191,Z2191⟩,⟨Z3091,(R (R Z6760 u68 68) u82 82),Z3091,Z3091⟩⟩,⟨⟨Z260,Z4106,Z260,Z260⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z5054 u120 120),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2350,(R Z6007 u68 68),Z2350,Z2350⟩,⟨(R u63 Z3242 63),(R Z6913 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4510,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1516,(R (R Z5463 u87 87) u96 96),Z1516,Z1516⟩,⟨(R u113 Z2538 113),(R Z6199 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,Z7143,Z3434,Z3434⟩⟩,⟨⟨Z702,(R (R Z4742 u72 72) u102 102),Z702,Z702⟩,⟨(R u34 Z1834 34),(R (R Z5689 u42 42) u106 106),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R Z2779 u22 22),Z6515,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3641,Z7430,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4983,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2242,(R (R Z5838 u42 42) u106 106),Z2242,Z2242⟩,⟨Z3114,(R Z6814 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z320 15),Z4158,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1382,(R Z5127 u96 96),Z1382,Z1382⟩,⟨Z2390,Z6051,Z2390,Z2390⟩,⟨(R u63 Z3265 63),Z6989,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z585,Z4568,Z585,Z585⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5587 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z6246,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,(R Z7194 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z722,(R (R (R Z4802 u72 72) u87 87) u96 96),Z722,Z722⟩,⟨Z1911,(R (R (R Z5722 u96 96) u102 102) u120 120),Z1911,Z1911⟩,⟨(R Z2880 u40 40),Z6615,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3688,Z7641,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4010 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5007 u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2274,Z5859,Z2274,Z2274⟩,⟨(R u127 Z3165 127),(R Z6837 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4344 u42 42) u87 87) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5155,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R Z2475 u40 40),Z6094,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3319,Z7029,Z3319,Z3319⟩⟩,⟨⟨Z618,Z4646,Z618,Z618⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u42 42),Z5615,(R (R u34 (R Z1734 u33 33) 34) u42 42),(R (R u34 (R Z1734 u33 33) 34) u42 42)⟩,⟨(R Z2670 u20 20),Z6331,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3553,(R Z7234 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4849 u72 72) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u34 Z1943 34),(R (R Z5747 u96 96) u120 120),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2955 113),Z6691,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3745,Z7701,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4046 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1259 u26 26),(R Z5025 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2318,(R (R Z5962 u68 68) u82 82),Z2318,Z2318⟩,⟨(R u122 Z3214 122),(R Z6884 u82 82),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4458 u120 120),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1464,Z5189,Z1464,Z1464⟩,⟨(R u49 Z2515 49),Z6151,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,Z7057,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z659 79),Z4704,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1809,Z5649,Z1809,Z1809⟩,⟨(R u113 Z2731 113),Z6458,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3602,(R Z7278 u82 82),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4876 u42 42) u72 72) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R Z5773 u42 42) u106 106),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u63 Z3036 63),(R Z6736 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3794,Z7774,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4919,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2218,(R (R Z5811 u102 102) u120 120),Z2218,Z2218⟩,⟨(R Z3095 u58 58),(R Z6774 u68 68),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R Z271 u22 22),Z4114,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1344,(R Z5090 u87 87),Z1344,Z1344⟩,⟨Z2357,(R Z6018 u68 68),Z2357,Z2357⟩,⟨(R u127 Z3249 127),Z6929,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4526 u42 42) u96 96) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5479 u87 87) u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6211 u82 82),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3452,Z7164,Z3452,Z3452⟩⟩,⟨⟨Z708,(R Z4749 u72 72),Z708,Z708⟩,⟨Z1852,Z5704,Z1852,Z1852⟩,⟨Z2806,Z6527,Z2806,Z2806⟩,⟨Z3647,Z7573,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3902,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1043,Z4990,Z1043,Z1043⟩,⟨Z2250,(R (R Z5843 u42 42) u106 106),Z2250,Z2250⟩,⟨(R u63 Z3127 63),(R Z6820 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z354,Z4168,Z354,Z354⟩,⟨Z1390,(R Z5135 u120 120),Z1390,Z1390⟩,⟨(R Z2398 u102 102),Z6067,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3269 63),Z7004,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z590,(R Z4580 u120 120),Z590,Z590⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5599 u96 96) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),Z6270,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,(R Z7218 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4827 u72 72) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1919 u102 102),(R (R Z5729 u96 96) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6623,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3706,Z7662,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4018 u72 72),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5011 u96 96),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2278,(R Z5869 u120 120),Z2278,Z2278⟩,⟨Z3185,(R Z6854 u68 68),Z3185,Z3185⟩⟩,⟨⟨(R u65 Z447 65),Z4422,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1429 84),(R Z5161 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u104 Z2491 104),Z6106,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3325,(R Z7037 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4660 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,(R Z5623 u102 102),Z1765,Z1765⟩,⟨(R u84 Z2682 84),Z6414,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3560,(R Z7242 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2004 104),(R (R Z5751 u96 96) u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u122 (R u90 Z2995 90) 122),(R Z6713 u68 68),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩,⟨Z3758,Z7707,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4070,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1264 90),(R (R Z5029 u42 42) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2328,(R Z5970 u68 68),Z2328,Z2328⟩,⟨(R u122 Z3220 122),Z6896,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u90 Z499 90),Z4466,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1490,(R (R Z5432 u87 87) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z6162,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,Z7107,Z3380,Z3380⟩⟩,⟨⟨Z679,Z4716,Z679,Z679⟩,⟨Z1814,(R Z5655 u96 96),Z1814,Z1814⟩,⟨(R u113 Z2739 113),Z6474,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3614,(R Z7287 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z785 79),(R (R (R Z4885 u42 42) u72 72) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2105 u33 33) u42 42),(R Z5790 u102 102),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u127 Z3050 127),(R Z6744 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3810,Z7791,Z3810,Z3810⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30523 ok30523)
