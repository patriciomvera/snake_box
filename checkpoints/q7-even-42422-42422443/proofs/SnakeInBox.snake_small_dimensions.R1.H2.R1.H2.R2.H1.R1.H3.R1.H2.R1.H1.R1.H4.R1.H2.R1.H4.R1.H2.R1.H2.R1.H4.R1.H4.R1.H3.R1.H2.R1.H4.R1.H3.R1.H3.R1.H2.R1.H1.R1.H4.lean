import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s33274 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490127) (lf 882786895388819476) (lf 90117)) (node (lf 3691372583) (lf 927820693310603280) (lf 3691372583) (lf 3691372583)) (node (lf 12322848423038629232654) (lf 8265060184905422045248) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727597867123) (lf 1004413779926663224) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1138699) (lf 3506557) (lf 882796793678037030) (lf 1138699)) (node (lf 33538661834773) (lf 8855301930079440338968) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711868569) (lf 9298140911126400680014) (lf 16711868569) (lf 16711868569)) (node (lf 8389615675) (lf 115462680338514) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 963877534721294388) (lf 7305793459875714990136) (lf 14161240211)) (node (lf 1116994424628740248) (lf 1135002771931070510) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990891) (lf 122607492284428) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 8560090965708674318344) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 981886983751221386) (lf 1008923977362178134) (lf 1098986069003436100) (lf 981886983751221386)) (node (lf 56630687883271) (lf 9297996782744185028662) (lf 56630687883271) (lf 56630687883271)) (node (lf 7181262891) (lf 105014500868134) (lf 7181262891) (lf 7181262891)) (node (lf 3375401) (lf 1044926379994693644) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1089541) (lf 3490139) (lf 882786895388966932) (lf 1089541)) (node (lf 162734700544008) (lf 8855446040869469945872) (lf 162734700544008) (lf 162734700544008)) (node (lf 123709085573265) (lf 8855446067257749012544) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980582645) (lf 13959159868) (lf 16980582645) (lf 16980582645))) (node (node (lf 1140973579) (lf 878297594512916496) (lf 127550328635434) (lf 1140973579)) (node (lf 1098979476296319124) (lf 8265069170114444247064) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 999919527894007962) (lf 12818571276) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727732084829) (lf 127558314950748) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1677910035) (lf 1135014320695902262) (lf 1044936275599786040) (lf 1677910035)) (node (lf 68723839311931) (lf 9298276001523035996206) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 122609640030220) (lf 1892455) (lf 1892455)) (node (lf 17249018049) (lf 1044909887320457224) (lf 17249018049) (lf 17249018049))) (node (node (lf 270359) (lf 6715299469142098378768) (lf 1098989367538319434) (lf 270359)) (node (lf 57729259970569) (lf 8265060179407863906358) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211023) (lf 122606687453222) (lf 7584211023) (lf 7584211023)) (node (lf 3162419) (lf 882806686598234124) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 8560181044298291658772) (lf 4764803079)) (node (lf 1071961176664227982) (lf 9297942723055982067736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470404365078690807826) (lf 1117005965339246664) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130803) (lf 891820491177246788) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 878301993096364056) (lf 828760191998033970) (lf 7600842263877932630150)) (node (lf 35737953558581) (lf 7084360467899201519662) (lf 35737953558581) (lf 35737953558581)) (node (lf 794719) (lf 860285394489851912) (lf 794719) (lf 794719)) (node (lf 140754468946164) (lf 74772964802568) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1044946171204288572) (lf 1253401)) (node (lf 1564847) (lf 8043645206227906461748) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 860285395295158292) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 9002902895471056437256) (lf 3178765) (lf 3178765))) (node (node (lf 1269903) (lf 8264925050528321617936) (lf 1269903) (lf 1269903)) (node (lf 129207314784459) (lf 7896071256936496496698) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856946281) (lf 12818546730) (lf 62129856946281) (lf 62129856946281)) (node (lf 3350935) (lf 909834881834975244) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1140924423) (lf 3228021) (lf 6789203551122010554406) (lf 1140924423)) (node (lf 92487031319406406334308386) (lf 8264961083723387158552) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 134154513055892) (lf 9150512914241415659596) (lf 134154513055892) (lf 134154513055892)) (node (lf 13872528070710259417144) (lf 108864469696582) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1204243) (lf 107214061240366) (lf 9002902918560800620594) (lf 1204243)) (node (lf 4362543129) (lf 7600896323561772761134) (lf 4362543129) (lf 4362543129)) (node (lf 843877) (lf 1004418174752014344) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 936839991085285384) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268876937) (lf 131948912115779) (lf 891820484533469252) (lf 10268876937)) (node (lf 1614019) (lf 9150512901047276126260) (lf 1614019) (lf 1614019)) (node (lf 8121032777) (lf 1004413777510744084) (lf 8121032777) (lf 8121032777)) (node (lf 3424537) (lf 801722100888010764) (lf 3424537) (lf 3424537))) (node (node (lf 4362346513) (lf 9150404794865009737744) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710733) (lf 8855446063959214129210) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679251) (lf 114362028539954) (lf 7852679251) (lf 7852679251)) (node (lf 3260743) (lf 127557308317708) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 1044916484390076436) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1080943082922901520) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405666967755) (lf 8265069192104676802624) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727597867061) (lf 1004418177973239864) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5033271307) (lf 3408255) (lf 1044926379995136038) (lf 5033271307)) (node (lf 64325524332597) (lf 927825091357114392) (lf 64325524332597) (lf 64325524332597)) (node (lf 16711950489) (lf 9298140915524447191126) (lf 16711950489) (lf 16711950489)) (node (lf 16980599027) (lf 14966980700) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677893651) (lf 1116999922052169780) (lf 882806689282687032) (lf 1677893651)) (node (lf 33539064487979) (lf 9150503890549486485550) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 6375833612) (lf 1876069) (lf 1876069)) (node (lf 8658067521) (lf 7305739390291907379208) (lf 8658067521) (lf 8658067521))) (node (node (lf 4093911061) (lf 1008926176385433690) (lf 1044949476047650886) (lf 4093911061)) (node (lf 98531217821732469624815622) (lf 7896071254737473241142) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930667) (lf 1004403883113906214) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522857) (lf 111055640805388) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 81370034962452) (lf 1409392645)) (node (lf 58827831894059) (lf 9298239956233342550032) (lf 58827831894059) (lf 58827831894059)) (node (lf 132505178579089) (lf 9298239982621621616704) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712114357) (lf 122609640030268) (lf 16712114357) (lf 16712114357))) (node (node (lf 5301723147) (lf 878307490117713936) (lf 1044942872669356074) (lf 5301723147)) (node (lf 93696104730989123407757334) (lf 8265105198911463276568) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817037) (lf 107764958093380) (lf 53332555817037) (lf 53332555817037)) (node (lf 70926889558109) (lf 134155384815708) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5838659603) (lf 981891933633462330) (lf 9003056044246666379320) (lf 5838659603)) (node (lf 4362575925) (lf 7527091336166825705524) (lf 4362575925) (lf 4362575925)) (node (lf 7047274535) (lf 127556167467020) (lf 7047274535) (lf 7047274535)) (node (lf 9482761497348356702400) (lf 7453367386077380771848) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 221207) (lf 7526956208386795044880) (lf 134154378182748) (lf 221207)) (node (lf 1477237857281687560) (lf 9150512902146787754038) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7449731119) (lf 105015708942378) (lf 7449731119) (lf 7449731119)) (node (lf 3326259) (lf 1044936275599491084) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9597689991) (lf 3260781) (lf 1044949472692207636) (lf 9597689991)) (node (lf 12953444497) (lf 810731500642664472) (lf 12953444497) (lf 12953444497)) (node (lf 16309215443) (lf 1080981565829988424) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 114362363404356) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035172900632860393480) (lf 918841536568459288) (lf 882803388063383602) (lf 10035172900632860393480)) (node (lf 4362543159) (lf 8855247898978539700270) (lf 4362543159) (lf 4362543159)) (node (lf 1843423) (lf 74771019038728) (lf 1843423) (lf 1843423)) (node (lf 16980590836) (lf 6789068426640514777096) (lf 16980590836) (lf 16980590836))) (node (node (lf 31337759285257) (lf 1116998268757737507) (lf 127557308317756) (lf 31337759285257)) (node (lf 11806208975238779568160) (lf 9298023803242437673012) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642343) (lf 81368088805396) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375377) (lf 114358336847880) (lf 3375377) (lf 3375377))) (node (node (lf 1564823) (lf 7084360451406527102992) (lf 1564823) (lf 1564823)) (node (lf 120410416439435) (lf 9150449853951027707962) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723052) (lf 14966161450) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3473729) (lf 107759387836428) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 936849888703348774) (lf 40133852274697)) (node (lf 100617462112403) (lf 7084387477402337886232) (lf 100617462112403) (lf 100617462112403)) (node (lf 65426781003799) (lf 9150548943038434689100) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130745) (lf 108864469827654) (lf 16712130745) (lf 16712130745))) (node (node (lf 5570207763) (lf 1008913530592428078) (lf 97863783383090) (lf 5570207763)) (node (lf 106115288719541) (lf 7527136368864564609070) (lf 106115288719541) (lf 106115288719541)) (node (lf 843843) (lf 105012488142856) (lf 843843) (lf 843843)) (node (lf 2105567) (lf 9002758780282980319240) (lf 2105567) (lf 2105567))) (node (node (lf 6789122479188201341064) (lf 963882483530252364) (lf 909834883042984004) (lf 6789122479188201341064)) (node (lf 1613893) (lf 9298122882434240004148) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465828) (lf 1004418175557320724) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375389) (lf 909808493555515404) (lf 3375389) (lf 3375389))) (node (node (lf 12953329817) (lf 8855274904083629555728) (lf 12953329817) (lf 12953329817)) (node (lf 59929625468941) (lf 9298239979323086733370) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255332403) (lf 122607492628530) (lf 8255332403) (lf 8255332403)) (node (lf 3424585) (lf 127550328897548) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 7748434233061047418900) (lf 1597573)) (node (lf 126455515504774) (lf 7896125277042280857616) (lf 126455515504774) (lf 126455515504774)) (node (lf 8191291231262545068174) (lf 8265105220901695832128) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936103172250681396) (lf 122607895412792) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13624270987) (lf 107212584542232) (lf 1098976173398310954) (lf 13624270987)) (node (lf 12416622771) (lf 1134990677303164952) (lf 12416622771) (lf 12416622771)) (node (lf 67626206978123) (lf 9150593986731289870426) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 115455097012306) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182836929063844724740) (lf 107214598111286) (lf 909828285973217336) (lf 10182836929063844724740)) (node (lf 94905178124558541550600218) (lf 9298086850338686091310) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852630117) (lf 122608700391436) (lf 7852630117) (lf 7852630117)) (node (lf 8657969249) (lf 8560117987306438590472) (lf 8657969249) (lf 8657969249))) (node (node (lf 4093812749) (lf 1080987068958376032) (lf 1044943972181180486) (lf 4093812749)) (node (lf 1035945575865442498) (lf 9150449851752004452406) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408036) (lf 1004410480183771174) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309867) (lf 97860561813516) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122437) (lf 3490145) (lf 7305793440084505690132) (lf 1122437)) (node (lf 1433647) (lf 7084333434206809341976) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670224) (lf 981896874993221704) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023543) (lf 14966030396) (lf 2023543) (lf 2023543))) (node (node (lf 9731956875) (lf 963877532305375248) (lf 1044946171204288554) (lf 9731956875)) (node (lf 101717107859607) (lf 9298140881439586730008) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869901) (lf 122604673400840) (lf 6241869901) (lf 6241869901)) (node (lf 68727329366109) (lf 666607512983797768) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268893319) (lf 918839882200670272) (lf 114362363183164) (lf 10268893319)) (node (lf 1564735) (lf 837768491569725492) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 14966161420) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 882780301003620360) (lf 3227907) (lf 3227907))) (node (node (lf 778255) (lf 8264825971336519286800) (lf 127550597431388) (lf 778255)) (node (lf 58829979639883) (lf 9298140897932261146678) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 107764957872170) (lf 16175194319) (lf 16175194319)) (node (lf 3424567) (lf 111055640952844) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 81371108966420) (lf 11208351879)) (node (lf 1974417) (lf 8264952076524132401176) (lf 1974417) (lf 1974417)) (node (lf 2007251) (lf 1135026961187029064) (lf 2007251) (lf 2007251)) (node (lf 2039929) (lf 1044942878508122180) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784712) (lf 1008913529116033048) (lf 97863783120946) (lf 1224996691971784712)) (node (lf 8120639543) (lf 7084369475098456277038) (lf 8120639543) (lf 8120639543)) (node (lf 1843297) (lf 882810539452432392) (lf 1843297) (lf 1843297)) (node (lf 1056879) (lf 936830095480487944) (lf 1056879) (lf 1056879))) (node (node (lf 10330428896601853558792) (lf 112163272884296) (lf 127550328897596) (lf 10330428896601853558792)) (node (lf 12953526433) (lf 1116991671688036404) (lf 12953526433) (lf 12953526433)) (node (lf 7047274569) (lf 882810540257738772) (lf 7047274569) (lf 7047274569)) (node (lf 3490065) (lf 8560235080896750436360) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 8043591143241168617488) (lf 1318945) (lf 1318945)) (node (lf 8634058123378647646346) (lf 1008908577555415098) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194321) (lf 1004403883919212594) (lf 16175194321) (lf 16175194321)) (node (lf 3178821) (lf 1044943972181000204) (lf 3178821) (lf 3178821)))) (node (node (node (lf 84122371432583) (lf 3506553) (lf 882796790993616934) (lf 84122371432583)) (node (lf 1089973376620331187) (lf 9150422813661565763608) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14430134471) (lf 8855446073854818779212) (lf 14430134471) (lf 14430134471)) (node (lf 17249018089) (lf 945866978798223434) (lf 17249018089) (lf 17249018089))) (node (node (lf 5570256915) (lf 878301994975412276) (lf 1098976173398786098) (lf 5570256915)) (node (lf 136902151184567) (lf 9150449847353957941294) (lf 136902151184567) (lf 136902151184567)) (node (lf 106994141370981130044981282) (lf 105013292728332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 891787497708011528) (lf 2056415) (lf 2056415))) (node (node (lf 745499) (lf 1135019269370642508) (lf 114362363379780) (lf 745499)) (node (lf 11953940559313576148996) (lf 9150593965840568942644) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136355549880550) (lf 122605479362580) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490077) (lf 1098959680723648524) (lf 3490077) (lf 3490077))) (node (node (lf 15101075617) (lf 7527136352371890192400) (lf 15101075617) (lf 15101075617)) (node (lf 114362968260804) (lf 963875879145504832) (lf 114362968260804) (lf 114362968260804)) (node (lf 16443662515) (lf 1099000916571226162) (lf 16443662515) (lf 16443662515)) (node (lf 3162443) (lf 1099005860212703244) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 936849887495389204) (lf 1204363)) (node (lf 7046897703) (lf 9298077826646756917264) (lf 7046897703) (lf 7046897703)) (node (lf 123709085573325) (lf 8265123235300205346880) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104933028083) (lf 122608700391484) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140957189) (lf 136352529055779) (lf 1044936275599491114) (lf 1140957189)) (node (lf 134702322573461) (lf 8265060162915189489688) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407855819) (lf 9150666047623862812768) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 1098993770618060882) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268876933) (lf 981891933365026870) (lf 1044949475108126776) (lf 10268876933)) (node (lf 1126004372998078618) (lf 9150593962542034059310) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638241477) (lf 122609103093772) (lf 15638241477) (lf 15638241477)) (node (lf 17249050865) (lf 909801896486076424) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478020867438598586380) (lf 1135039060579942512) (lf 114362766164042) (lf 10478020867438598586380)) (node (lf 8486466157489704943750) (lf 1008906378532159542) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314358860) (lf 91265841201190) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3440943) (lf 97862709297164) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1105927) (lf 3195235) (lf 8560172037099036901396) (lf 1105927)) (node (lf 11142112669538808283150) (lf 7895990173451506008088) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033618214931) (lf 1135019264605519944) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 14966161468) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 1116999919636250640) (lf 127557308317738) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 9150666008041444212760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 860278797419986952) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658419804) (lf 882780298318807048) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159239) (lf 981890277923381312) (lf 1098986069003108412) (lf 12282159239)) (node (lf 516143) (lf 864790089333997620) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 747678908379611156) (lf 15638257831) (lf 15638257831)) (node (lf 3293443) (lf 7748524298456525225992) (lf 3293443) (lf 3293443))) (node (node (lf 1319055) (lf 6641611572038928285712) (lf 1319055) (lf 1319055)) (node (lf 99740291233316286277107722) (lf 9298239977124063477814) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911023) (lf 111055640977450) (lf 16040911023) (lf 16040911023)) (node (lf 3391803) (lf 127550328635404) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 91263491981350) (lf 13356032135)) (node (lf 32439284441139) (lf 7084369463003828371480) (lf 32439284441139) (lf 32439284441139)) (node (lf 2007237) (lf 1117024657037197384) (lf 2007237) (lf 2007237)) (node (lf 13872528070710259515496) (lf 1098986074036666436) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10805715081) (lf 1135014318682636312) (lf 882803389674061874) (lf 10805715081)) (node (lf 66524816023605) (lf 9150404811357684154414) (lf 66524816023605) (lf 66524816023605)) (node (lf 12987084341976450695200) (lf 1004413776705437704) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007711) (lf 6789149491433807593480) (lf 1007711) (lf 1007711))) (node (node (lf 10268893321) (lf 123151745351715) (lf 1099005860212703292) (lf 10268893321)) (node (lf 565315) (lf 8855355988668131672116) (lf 565315) (lf 565315)) (node (lf 8121032805) (lf 891794096455729172) (lf 8121032805) (lf 8121032805)) (node (lf 3277077) (lf 1044909887589253128) (lf 3277077) (lf 3277077))) (node (node (lf 794657) (lf 9297969740255699828752) (lf 794657) (lf 794657)) (node (lf 59928551710789) (lf 8265060181606887161914) (lf 59928551710789) (lf 59928551710789)) (node (lf 1153054011731804368) (lf 1004410480989077554) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3293509) (lf 111057922768908) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79174032212100) (lf 3375485) (lf 91266713354278) (lf 79174032212100)) (node (lf 1482805) (lf 7600923333064909127704) (lf 1482805) (lf 1482805)) (node (lf 2040023) (lf 9298239989218691383372) (lf 2040023) (lf 2040023)) (node (lf 2056315) (lf 1044946177043005514) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 878307492533633076) (lf 101161244262456) (lf 12013707411)) (node (lf 136901614280857) (lf 963865983540854830) (lf 136901614280857) (lf 136901614280857)) (node (lf 1876163) (lf 122606686879756) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 1044909887320309768) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 1080977173353726030) (lf 1044942872669552708) (lf 14698111123)) (node (lf 1026932878448541828) (lf 9298276004821570879540) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742795) (lf 81371108990996) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 891803990382395404) (lf 3440927) (lf 3440927))) (node (node (lf 1482885) (lf 8855301925681393827856) (lf 1482885) (lf 1482885)) (node (lf 1695823) (lf 1116998268757803072) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 1004410481391730744) (lf 16846315699) (lf 16846315699)) (node (lf 3391821) (lf 936839991890591764) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155653) (lf 3539279) (lf 909808493555695636) (lf 155653)) (node (lf 6912598055) (lf 963849490866438160) (lf 6912598055) (lf 6912598055)) (node (lf 12322920488879339945998) (lf 8855355995265201438784) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528306159669) (lf 114362028589112) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1006739467) (lf 3539325) (lf 8560181054193896308774) (lf 1006739467)) (node (lf 64325524299827) (lf 9150449835259330035736) (lf 64325524299827) (lf 64325524299827)) (node (lf 2040033) (lf 8855446074954330406990) (lf 2040033) (lf 2040033)) (node (lf 8255332443) (lf 122609641062482) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161436819) (lf 981891933230809140) (lf 936856486981173304) (lf 14161436819)) (node (lf 1116998273120780440) (lf 7600977388355065577518) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925315) (lf 105015708942348) (lf 1925315) (lf 1925315)) (node (lf 8658067577) (lf 9002812823478508863496) (lf 8658067577) (lf 8658067577))) (node (node (lf 1812111373) (lf 1080981571400237142) (lf 909835982554611782) (lf 1812111373)) (node (lf 98531217821735768226848834) (lf 864791188845625398) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943819) (lf 860285396503117862) (lf 16040943819) (lf 16040943819)) (node (lf 3424553) (lf 91266713174028) (lf 3424553) (lf 3424553)))) (node (node (node (lf 872488965) (lf 3244381) (lf 891794094777925652) (lf 872488965)) (node (lf 1333122668064718856) (lf 9150593946049359642640) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 132505178595473) (lf 9150593972437638709312) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104933028021) (lf 13960208444) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1140973575) (lf 878300893047848976) (lf 891820483057057834) (lf 1140973575)) (node (lf 1499191) (lf 8855364980474223640600) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868826) (lf 122605479125012) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727732019293) (lf 7248535644) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1677910023) (lf 107214866546746) (lf 101162318266424) (lf 1677910023)) (node (lf 4094124085) (lf 6863008549512073887796) (lf 4094124085) (lf 4094124085)) (node (lf 7449944167) (lf 12818546700) (lf 7449944167) (lf 7449944167)) (node (lf 17248952545) (lf 74774038937608) (lf 17248952545) (lf 17248952545))) (node (node (lf 270351) (lf 6862873421732043227152) (lf 1044950576230367314) (lf 270351)) (node (lf 1477237857281687620) (lf 8855355989767643299894) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7584210991) (lf 1098983323579875366) (lf 7584210991) (lf 7584210991)) (node (lf 3227955) (lf 909828284765110284) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 909808494763917332) (lf 2617368583)) (node (lf 1581231) (lf 6715425574329711493144) (lf 1581231) (lf 1581231)) (node (lf 12470512451469747699730) (lf 1135020364117164104) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130791) (lf 1004411581708681284) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 878304192119652376) (lf 936849889508655154) (lf 1187857)) (node (lf 3825655861) (lf 810743595270570030) (lf 3825655861) (lf 3825655861)) (node (lf 778331) (lf 1004400582565707784) (lf 778331) (lf 778331)) (node (lf 140754468946164) (lf 1044909887320064008) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 13745439023113) (lf 1080969471201902627) (lf 111057922768956) (lf 13745439023113)) (node (lf 1581121) (lf 8265006135112823734324) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 1004400583371014164) (lf 15503777959) (lf 15503777959)) (node (lf 3260685) (lf 909801897694150664) (lf 3260685) (lf 3260685))) (node (node (lf 1564827) (lf 8855220860888101011472) (lf 1564827) (lf 1564827)) (node (lf 120410282221707) (lf 8043645209526441345082) (lf 120410282221707) (lf 120410282221707)) (node (lf 70926084186217) (lf 14966030378) (lf 70926084186217) (lf 70926084186217)) (node (lf 3375425) (lf 114362363183116) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852209159) (lf 3277173) (lf 9002812839971183280166) (lf 40133852209159)) (node (lf 92487031301390908245950482) (lf 8855256894083166552088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 9298086866831360507980) (lf 1761367) (lf 1761367)) (node (lf 13872528070710125199416) (lf 108858027245638) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1543675923) (lf 918841538044854318) (lf 114361155420210) (lf 1543675923)) (node (lf 8120705081) (lf 8264979110216524578862) (lf 8120705081) (lf 8120705081)) (node (lf 876645) (lf 74773166784520) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 747672311108517896) (lf 2105595) (lf 2105595))) (node (node (lf 12416393365) (lf 131954482479176) (lf 891820485607211076) (lf 12416393365)) (node (lf 1630403) (lf 9298086853637220974644) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820872) (lf 114359142178836) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473689) (lf 828743699054886924) (lf 3473689) (lf 3473689))) (node (node (lf 6509830161) (lf 7084387473004291375120) (lf 6509830161) (lf 6509830161)) (node (lf 59929625468997) (lf 9150593969139103825978) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679219) (lf 945860937054306354) (lf 7852679219) (lf 7852679219)) (node (lf 3293511) (lf 13959528460) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 6789203541226405904404) (lf 1106053)) (node (lf 127005875298439) (lf 1116971880478736400) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405666967751) (lf 8855365002464456196160) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528306044981) (lf 105015709237304) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 2885804043) (lf 3441023) (lf 1044926380263669798) (lf 2885804043)) (node (lf 64325255864341) (lf 1008889885857742872) (lf 64325255864341) (lf 64325255864341)) (node (lf 136354475983000) (lf 8855446079352376918102) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980599019) (lf 13960208492) (lf 16980599019) (lf 16980599019))) (node (node (lf 3556941843) (lf 1135014320561684532) (lf 936857586492817464) (lf 3556941843)) (node (lf 32439015923739) (lf 9298077843139431333934) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 14965768204) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 7453313342881852227592) (lf 8658034801) (lf 8658034801))) (node (node (lf 4093911053) (lf 1080983770423492698) (lf 114362497728582) (lf 4093911053)) (node (lf 98531217821735768159698950) (lf 8043645207327418089526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930661) (lf 105014501015590) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162411) (lf 13958987788) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 1044916484390223892) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 9298275985030361579536) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132506252353681) (lf 9298276011418640646208) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980549861) (lf 6174531644) (lf 16980549861) (lf 16980549861))) (node (node (lf 3154239495) (lf 107212047974416) (lf 909835981346619434) (lf 3154239495)) (node (lf 101717107957927) (lf 8855401009271242670104) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 122608834625599) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558077) (lf 127556167499880) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 5838659591) (lf 1008913531397734458) (lf 1098979471933669432) (lf 5838659591)) (node (lf 68723839311925) (lf 9150404814656219037748) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449927751) (lf 127558314950668) (lf 7449927751) (lf 7449927751)) (node (lf 3162371) (lf 936856483759947784) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 7600743184681767469072) (lf 127557308350568) (lf 221199)) (node (lf 1477237857281671176) (lf 8265105215404137693238) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 110620845065368920025317422) (lf 122607894986794) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3424565) (lf 101162317971468) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 114359142285332) (lf 10134560903)) (node (lf 16174669969) (lf 7527082313574408159256) (lf 16174669969) (lf 16174669969)) (node (lf 14430134419) (lf 1135024762163740744) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 1004418178778546244) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035172900632860393480) (lf 927848735823216664) (lf 114361155158066) (lf 10035172900632860393480)) (node (lf 35737953558553) (lf 9150395804158429397038) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 105012487749640) (lf 1827035) (lf 1827035)) (node (lf 17181942004) (lf 666607515668217864) (lf 17181942004) (lf 17181942004))) (node (node (lf 84626873552489231146975240) (lf 1116999922857476160) (lf 13959528508) (lf 84626873552489231146975240)) (node (lf 96718788228421268288241696) (lf 918833285130944564) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129454243913) (lf 105013293056020) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408145) (lf 1044949471886901256) (lf 3408145) (lf 3408145))) (node (node (lf 1826967) (lf 810727102596153360) (lf 1826967) (lf 1826967)) (node (lf 8634058124478226456770) (lf 9298023806540972556346) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1657395039200723048) (lf 134153237332010) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3506497) (lf 1098986069003108364) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4899086345) (lf 3424633) (lf 8560118003799113007142) (lf 4899086345)) (node (lf 133602945179827) (lf 837753098406936600) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104422856248672326) (lf 9298122895628379537484) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018101) (lf 122608834936902) (lf 17249018101) (lf 17249018101))) (node (node (lf 3422740499) (lf 1080971124630487086) (lf 1098976173398655026) (lf 3422740499)) (node (lf 101717107974297) (lf 7896071250339426730030) (lf 101717107974297) (lf 101717107974297)) (node (lf 843811) (lf 122604674187272) (lf 843811) (lf 843811)) (node (lf 2105535) (lf 828737101985300488) (lf 2105535) (lf 2105535))) (node (node (lf 1269787) (lf 1008918479804039244) (lf 8560199085085080240196) (lf 1269787)) (node (lf 11953940561512800755778) (lf 9150566944242804670516) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1117024664621465828) (lf 81370034987028) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391773) (lf 114359141564428) (lf 3391773) (lf 3391773))) (node (node (lf 15100813465) (lf 9150422809263519252496) (lf 15100813465) (lf 15100813465)) (node (lf 12249052438445024641036) (lf 9298276008120105762874) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7718199347) (lf 1044940128856637490) (lf 7718199347) (lf 7718199347)) (node (lf 3457353) (lf 7248510988) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 801722103706828820) (lf 1138823)) (node (lf 126456052375686) (lf 8265060158517142978576) (lf 126456052375686) (lf 126456052375686)) (node (lf 8781650092566125297806) (lf 8855401031261475225664) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724918087124272316468) (lf 1098983324787834936) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13624369291) (lf 107214061027363) (lf 101159096746026) (lf 13624369291)) (node (lf 134702591025331) (lf 7600977376260437671960) (lf 134702591025331) (lf 134702591025331)) (node (lf 67626072694859) (lf 9150666044325327929434) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315707) (lf 122609640112210) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516071190675) (lf 918841538581725238) (lf 8560199078488010473528) (lf 99516071190675)) (node (lf 138001260109979) (lf 9150548926545760272430) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693637) (lf 108864469516300) (lf 7315693637) (lf 7315693637)) (node (lf 8657969217) (lf 828737105475076104) (lf 8657969217) (lf 8657969217))) (node (node (lf 6241296397) (lf 1117015865977405536) (lf 1044943972449714246) (lf 6241296397)) (node (lf 963883583311200390) (lf 9298023804341949300790) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429734148749317144652) (lf 1004411579695415334) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3326251) (lf 882803388063301644) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 7453367392674450538516) (lf 13221568645)) (node (lf 25841409253391) (lf 783709902878392344) (lf 25841409253391) (lf 25841409253391)) (node (lf 1080987069898653840) (lf 1008918473160097864) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121147507) (lf 127556167467068) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956871) (lf 981891930814890000) (lf 111057922768938) (lf 9731956871)) (node (lf 135802102669479) (lf 8855446045267516456984) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369947) (lf 860268901815189512) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366077) (lf 747672307484426248) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282175639) (lf 918841539252813888) (lf 107758314094652) (lf 12282175639)) (node (lf 532543) (lf 7527109350565335220276) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 134153237331980) (lf 16040927463) (lf 16040927463)) (node (lf 3252619) (lf 9002893888271801679880) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614215221262) (lf 8855121781696298680336) (lf 1099005860212736104) (lf 86441664369572614215221262)) (node (lf 99740291233317385855918146) (lf 8855446061760190873654) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943823) (lf 107758515421226) (lf 16040943823) (lf 16040943823)) (node (lf 3473719) (lf 13959135244) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 1098959680724238356) (lf 13355835527)) (node (lf 16174817425) (lf 8855247886883911794712) (lf 16174817425) (lf 16174817425)) (node (lf 1728661) (lf 1080987063388209224) (lf 1728661) (lf 1728661)) (node (lf 66528440393833) (lf 107764958199876) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1224996691971768328) (lf 1080947480969371672) (lf 1098976173398392882) (lf 1224996691971768328)) (node (lf 66524279136281) (lf 819750794525327406) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585337444088922204) (lf 1004410478170505224) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1056863) (lf 666607517815701512) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345598984) (lf 113262784528456) (lf 7248511036) (lf 10330428900450345598984)) (node (lf 17248559289) (lf 1135006070465953844) (lf 17248559289) (lf 17248559289)) (node (lf 62129454227529) (lf 882786897200971796) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522833) (lf 1044909887320719368) (lf 3522833) (lf 3522833))) (node (node (lf 270361) (lf 8264952072126085890064) (lf 270361) (lf 270361)) (node (lf 8634058124478159274122) (lf 1080966172667084858) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952553) (lf 105015306321970) (lf 17248952553) (lf 17248952553)) (node (lf 3195205) (lf 114362765885452) (lf 3195205) (lf 3195205)))) (node (node (node (lf 84122371432581) (lf 3539321) (lf 114360349851686) (lf 84122371432581)) (node (lf 1089971177462849682) (lf 9297996766251510611992) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14430036119) (lf 9150593979034708475980) (lf 14430036119) (lf 14430036119)) (node (lf 17249018041) (lf 1004418179181199434) (lf 17249018041) (lf 17249018041))) (node (node (lf 5570453523) (lf 878304193998700596) (lf 882806686598266936) (lf 5570453523)) (node (lf 136901614297241) (lf 9298023799943902789678) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892581) (lf 81370235961356) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 909801896485928968) (lf 2056383) (lf 2056383))) (node (node (lf 3959644179) (lf 963883583041880142) (lf 1044949475913433156) (lf 3959644179)) (node (lf 11953940561512599404548) (lf 9298167918430513791028) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136355549880548) (lf 1044940126843371540) (lf 136355549880548) (lf 136355549880548)) (node (lf 3522845) (lf 828753594659684364) (lf 3522845) (lf 3522845))) (node (node (lf 319523) (lf 7600923328666862616592) (lf 319523) (lf 319523)) (node (lf 13960323274) (lf 981890277923422272) (lf 13960323274) (lf 13960323274)) (node (lf 16577880275) (lf 105015708975160) (lf 16577880275) (lf 16577880275)) (node (lf 3244363) (lf 134148204101644) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597579) (lf 3391835) (lf 828743701471100948) (lf 1597579)) (node (lf 7046750217) (lf 8855401004873196158992) (lf 7046750217) (lf 7046750217)) (node (lf 132505178595533) (lf 8855419045659984740416) (lf 132505178595533) (lf 132505178595533)) (node (lf 136905641320629) (lf 108864469516348) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5167521805) (lf 684626310546522128) (lf 111055640952874) (lf 5167521805)) (node (lf 12416622741) (lf 8855355973274968883224) (lf 12416622741) (lf 12416622741)) (node (lf 120410684874907) (lf 9298240000213807661152) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 1099000918718709842) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12147957909) (lf 1008913531129298998) (lf 114361558204472) (lf 12147957909)) (node (lf 137451705688218) (lf 9298167915131978907694) (lf 137451705688218) (lf 137451705688218)) (node (lf 1908965) (lf 13960208396) (lf 1908965) (lf 1908965)) (node (lf 17249050849) (lf 114358336585736) (lf 17249050849) (lf 17249050849))) (node (node (lf 10478164982626674442252) (lf 1135043458626453624) (lf 1044946171204436042) (lf 10478164982626674442252)) (node (lf 57729259987013) (lf 1080963973643829302) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 122606687322150) (lf 1957999) (lf 1957999)) (node (lf 3457327) (lf 1044932977064558604) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 882786898073387028) (lf 1006706695)) (node (lf 11142328850567594852390) (lf 8264925054926368129048) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63227757748243) (lf 981897974504865864) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896983) (lf 134153237332028) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745222791) (lf 1135014318145765392) (lf 13959528490) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 9298239960631389061144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 1004393985495842824) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658288700) (lf 891787497707765768) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642887) (lf 981891934036115520) (lf 114362497417276) (lf 14429642887)) (node (lf 1581247) (lf 7527136372163099492404) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 1004393986301149204) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 891787499184635912) (lf 3318163) (lf 3318163))) (node (node (lf 1564833) (lf 7084333429808762830864) (lf 1564833) (lf 1564833)) (node (lf 120410416455883) (lf 864793387868880954) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040714415) (lf 111057050353706) (lf 16040714415) (lf 16040714415)) (node (lf 3440955) (lf 7248248844) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 909818389160345638) (lf 7305658333200028598407)) (node (lf 63225610002451) (lf 819738699897421848) (lf 63225610002451) (lf 63225610002451)) (node (lf 1613973) (lf 1135039055815114824) (lf 1613973) (lf 1613973)) (node (lf 113643749955258445950943288) (lf 1099000917779185732) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14026940553) (lf 878300895061114926) (lf 8560172053591711318066) (lf 14026940553)) (node (lf 3825639449) (lf 9297978763947629002798) (lf 3825639449) (lf 3825639449)) (node (lf 1585337444088922144) (lf 114362028195848) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 974959) (lf 747672308961034248) (lf 974959) (lf 974959))) (node (node (lf 12416393367) (lf 123151745351747) (lf 7453376426261984362564) (lf 12416393367)) (node (lf 581699) (lf 9150503893848021368884) (lf 581699) (lf 581699)) (node (lf 66528037642313) (lf 1004411578487455764) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293461) (lf 9003056017858387312648) (lf 3293461) (lf 3293461))) (node (node (lf 2214797329) (lf 7084369458605781860368) (lf 2214797329) (lf 2214797329)) (node (lf 42336231399437) (lf 9298077849736501100602) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 891817741525762098) (lf 1990771) (lf 1990771)) (node (lf 3342661) (lf 1098989367538040844) (lf 3342661) (lf 3342661)))) (node (node (node (lf 83572078723204) (lf 3391869) (lf 7305793449980110340134) (lf 83572078723204)) (node (lf 33538930286643) (lf 7896071238244798824472) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761433) (lf 9298276018015710412876) (lf 1761433) (lf 1761433)) (node (lf 8389615731) (lf 122609103372362) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013723795) (lf 107214463893556) (lf 1044936275599523896) (lf 12013723795)) (node (lf 136902151184537) (lf 1008901980485648430) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925351) (lf 12818137100) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 801715504489578504) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 1117005970372755534) (lf 107759388033092) (lf 12550627467)) (node (lf 1630279) (lf 7084387493895012302902) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 122605479493652) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 114360349671436) (lf 3473695) (lf 3473695))) (node (node (lf 1876149) (lf 9150449830861283524624) (lf 1876149) (lf 1876149)) (node (lf 61028197556295) (lf 1135012667535720512) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 891817741928415288) (lf 16309182643) (lf 16309182643)) (node (lf 3359055) (lf 747678908178284564) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 155659) (lf 3162451) (lf 114359141744660) (lf 155659)) (node (lf 6912663591) (lf 981863889644355600) (lf 6912663591) (lf 6912663591)) (node (lf 12322920488879339913230) (lf 9150503900445091135552) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727329415221) (lf 122609506648120) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1812045835) (lf 3359103) (lf 1044949473900167206) (lf 1812045835)) (node (lf 64324987412501) (lf 9298023787849274884120) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843353) (lf 9150593980134220103758) (lf 1843353) (lf 1843353)) (node (lf 8255266907) (lf 13960208476) (lf 8255266907) (lf 8255266907))) (node (node (lf 7748434236364146507923) (lf 1008913530995081268) (lf 882806688208945208) (lf 7748434236364146507923)) (node (lf 1116998273120764056) (lf 8265060175009817395246) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1990851) (lf 122607894986764) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 828737102253850632) (lf 8658067569) (lf 8658067569))) (node (node (lf 4093861909) (lf 1117010368419266646) (lf 8560199086184591867974) (lf 4093861909)) (node (lf 98530627489893313900199942) (lf 7527136373262611120182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250187) (lf 1004400584578973734) (lf 16846250187) (lf 16846250187)) (node (lf 3457321) (lf 4026875916) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409359877) (lf 3277149) (lf 909808493555843092) (lf 1409359877)) (node (lf 162734700691464) (lf 9298167898639304491024) (lf 162734700691464) (lf 162734700691464)) (node (lf 132506252353741) (lf 9298167925027583557696) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712114405) (lf 14966980668) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154255887) (lf 878301992559493136) (lf 909834881834975274) (lf 3154255887)) (node (lf 31339772796967) (lf 9150512885654113337368) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126021967331803290) (lf 122606687084582) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727732019261) (lf 14966161500) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3691192343) (lf 927848738104918074) (lf 1098979471933538360) (lf 3691192343)) (node (lf 68723570860085) (lf 7084369478396991160372) (lf 68723570860085) (lf 68723570860085)) (node (lf 7986815079) (lf 6376095756) (lf 7986815079) (lf 7986815079)) (node (lf 17248952513) (lf 1098953083654209544) (lf 17248952513) (lf 17248952513))) (node (node (lf 516129) (lf 7084234350616960499728) (lf 127557308317788) (lf 516129)) (node (lf 1477220814650114056) (lf 9150503894947532996662) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7449960527) (lf 1099000915765919782) (lf 7449960527) (lf 7449960527)) (node (lf 3277107) (lf 114361557778444) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764917767) (lf 3178861) (lf 909808495837659156) (lf 4764917767)) (node (lf 1433745) (lf 6862999526919656341528) (lf 1433745) (lf 1433745)) (node (lf 12470512453668770955282) (lf 981902372551442504) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130775) (lf 909834889686761540) (lf 16712130775) (lf 16712130775))) (node (node (lf 9346855575561) (lf 878307490654584856) (lf 8560118010396182773810) (lf 9346855575561)) (node (lf 31339772813337) (lf 7527082325669036064814) (lf 31339772813337) (lf 31339772813337)) (node (lf 778327) (lf 860288693024784392) (lf 778327) (lf 778327)) (node (lf 140754468946164) (lf 74774038544392) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 31337759301653) (lf 1080969471201927232) (lf 1098989367538040892) (lf 31337759301653)) (node (lf 35738222010401) (lf 8855301945472603127860) (lf 35738222010401) (lf 35738222010401)) (node (lf 9076870068535266164902) (lf 860288693830090772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 8560199052099731406856) (lf 3293453) (lf 3293453))) (node (node (lf 1826971) (lf 9150368766067990708240) (lf 1826971) (lf 1826971)) (node (lf 129206375243915) (lf 8265006138411358617658) (lf 129206375243915) (lf 129206375243915)) (node (lf 13577380161132323242088) (lf 127556167467050) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408193) (lf 107758314094604) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1140924421) (lf 3309941) (lf 828753594928267302) (lf 1140924421)) (node (lf 92487031319405306755432466) (lf 9150404799263056248856) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 65426781003847) (lf 8265105227498765598796) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130805) (lf 122608834805830) (lf 16712130805) (lf 16712130805))) (node (node (lf 1812111379) (lf 963877534318641198) (lf 1098992670234017842) (lf 1812111379)) (node (lf 66524816023577) (lf 9297996778346138517550) (lf 66524816023577) (lf 66524816023577)) (node (lf 942181) (lf 122604674056200) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 8560036922513145774088) (lf 2105591) (lf 2105591))) (node (node (lf 10805780617) (lf 136352529055816) (lf 9002902928456405270596) (lf 10805780617)) (node (lf 1663171) (lf 8855401024664405458996) (lf 1663171) (lf 1663171)) (node (lf 136905372803303) (lf 122609506353172) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490073) (lf 81367887151116) (lf 3490073) (lf 3490073))) (node (node (lf 6510092321) (lf 837748700360425488) (lf 6510092321) (lf 6510092321)) (node (lf 51132458639373) (lf 9298167921729048674362) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986896947) (lf 1004418177570586674) (lf 7986896947) (lf 7986896947)) (node (lf 3375433) (lf 134154378182668) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 801722101559345172) (lf 1138821)) (node (lf 100067236438150) (lf 1134986279256653840) (lf 100067236438150) (lf 100067236438150)) (node (lf 114912858267791) (lf 9150512907644345892928) (lf 114912858267791) (lf 114912858267791)) (node (lf 13724936103172250681444) (lf 1044940129259290680) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 2885902347) (lf 3506559) (lf 9003056034351061729318) (lf 2885902347)) (node (lf 64325524299797) (lf 1080947480969412632) (lf 64325524299797) (lf 64325524299797)) (node (lf 1794139) (lf 9150666042126304673878) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 13959528543) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677893637) (lf 878304194132918326) (lf 891813887463702584) (lf 1677893637)) (node (lf 67623924949035) (lf 8265069182209072152622) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852597349) (lf 107764957872140) (lf 7852597349) (lf 7852597349)) (node (lf 8658034785) (lf 936849886690082824) (lf 8658034785) (lf 8658034785))) (node (node (lf 6241394701) (lf 1117012567442522202) (lf 1098992671576195142) (lf 6241394701)) (node (lf 127008023109831) (lf 8265006136212335362102) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722662989) (lf 122606687060006) (lf 62129722662989) (lf 62129722662989)) (node (lf 3244331) (lf 6174359564) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 81371108704276) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 6641611576436974796824) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1080987069898670284) (lf 927853678659469384) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16980549813) (lf 12818546748) (lf 16980549813) (lf 16980549813))) (node (node (lf 5301723143) (lf 918841536031588368) (lf 1044943972181000234) (lf 5301723143)) (node (lf 101717107957911) (lf 9298122867041077215256) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321755) (lf 122609103093823) (lf 6510321755) (lf 6510321755)) (node (lf 70926889492573) (lf 1099005865245966440) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 5838921751) (lf 1116999922454822970) (lf 891820483057057852) (lf 5838921751)) (node (lf 8389140541) (lf 9297978767246163886132) (lf 8389140541) (lf 8389140541)) (node (lf 7449927719) (lf 12818677772) (lf 7449927719) (lf 7449927719)) (node (lf 3187075) (lf 882780299929878536) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 7895891089861657165840) (lf 1099005866386817128) (lf 188431)) (node (lf 1663051) (lf 8855401025763917086774) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 12818284586) (lf 16175194347) (lf 16175194347)) (node (lf 3359031) (lf 107756703416332) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3342701) (lf 945837291782946836) (lf 11208302727)) (node (lf 1581201) (lf 7600869289869380583448) (lf 1581201) (lf 1581201)) (node (lf 8929206034056095482002) (lf 1008926169741606984) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 107758515617860) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224988445433233416) (lf 963877532842246168) (lf 97862709379122) (lf 1224988445433233416)) (node (lf 66524816023607) (lf 9297969756748374245422) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 74773166522376) (lf 1827031) (lf 1827031)) (node (lf 1056891) (lf 7231790284410349322248) (lf 1056891) (lf 1056891))) (node (node (lf 10330320810210796666888) (lf 1135012667535654947) (lf 134154378182716) (lf 10330320810210796666888)) (node (lf 11806492703664705601568) (lf 1008905279020531764) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584161895) (lf 81370236289044) (lf 7584161895) (lf 7584161895)) (node (lf 3440913) (lf 114358336978952) (lf 3440913) (lf 3440913))) (node (node (lf 1564815) (lf 7527082309176361648144) (lf 1564815) (lf 1564815)) (node (lf 8043708269824413548682) (lf 918836583665827898) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657395039200706664) (lf 134155384815658) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3522881) (lf 114362497417228) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4899151881) (lf 3449251) (lf 828753598149492774) (lf 4899151881)) (node (lf 133603213615283) (lf 7527109335172172431384) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104422856248672278) (lf 8265123241897275113548) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114409) (lf 1098987173548294214) (lf 16712114409) (lf 16712114409))) (node (node (lf 5570224147) (lf 1116999921649516590) (lf 1044932977333436466) (lf 5570224147)) (node (lf 136901614297269) (lf 8265006131814288850990) (lf 136901614297269) (lf 136901614297269)) (node (lf 942187) (lf 1098983321566609416) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 74770817564680) (lf 2056439) (lf 2056439))) (node (node (lf 221203) (lf 1080976073842098252) (lf 909834884116725828) (lf 221203)) (node (lf 11953832472922519257092) (lf 9298140896832749518900) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131957033582820) (lf 105013293318164) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440925) (lf 1044916484389896204) (lf 3440925) (lf 3440925))) (node (node (lf 12953329809) (lf 9297996761853464100880) (lf 12953329809) (lf 12953329809)) (node (lf 114912724082885) (lf 918839882200711232) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577896691) (lf 122607492759602) (lf 16577896691) (lf 16577896691)) (node (lf 3490121) (lf 134148203970572) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 9002812830075578630164) (lf 1204359)) (node (lf 1035927981531652230) (lf 8855355968876922372112) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8781650092566125265038) (lf 9150548936441364922432) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936101522781798452) (lf 1099000916973879352) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 111061010333835) (lf 119859854393379) (lf 909828284765110314) (lf 111061010333835)) (node (lf 12148170901) (lf 7896125281440327368728) (lf 12148170901) (lf 12148170901)) (node (lf 104576584825608357357961242) (lf 9298239996915272777818) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 115455969452114) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268876947) (lf 927848737836482614) (lf 909828287046959160) (lf 10268876947)) (node (lf 104466155454618) (lf 9150566940944269787182) (lf 104466155454618) (lf 104466155454618)) (node (lf 7852564549) (lf 122608834625548) (lf 7852564549) (lf 7852564549)) (node (lf 8657838145) (lf 882780298319200264) (lf 8657838145) (lf 8657838145))) (node (node (lf 6241624085) (lf 1135030264486920288) (lf 9003056051943247773766) (lf 6241624085)) (node (lf 1035941177349128326) (lf 918834384642572342) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314408012) (lf 1004413778718703654) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3359023) (lf 114361155076108) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1220741) (lf 3539297) (lf 936856484565254164) (lf 1220741)) (node (lf 61026049810471) (lf 7527055291976643887128) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 1080976068271767624) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 127558314950716) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892722831) (lf 1008913528579162128) (lf 1098989367538040874) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 9150593950447406153752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057741) (lf 666607518017028104) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329235005) (lf 828737101985054728) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429659287) (lf 927848738507571264) (lf 1044942872669356092) (lf 14429659287)) (node (lf 516155) (lf 9150422829054728552500) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 134148203995148) (lf 16577798375) (lf 16577798375)) (node (lf 3260675) (lf 7453376393276635529224) (lf 3260675) (lf 3260675))) (node (node (lf 1319067) (lf 9150269686876188377104) (lf 1319067) (lf 1319067)) (node (lf 99739700883462732043010058) (lf 9150593966940080570422) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943791) (lf 122608700391466) (lf 16040943791) (lf 16040943791)) (node (lf 3506487) (lf 115454224334860) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 3441009) (lf 1044916484659019796) (lf 11208417415)) (node (lf 131954281660560) (lf 9150395792063801491480) (lf 131954281660560) (lf 131954281660560)) (node (lf 16443400389) (lf 1117015860944044104) (lf 16443400389) (lf 16443400389)) (node (lf 70926621122665) (lf 107759388057668) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9731956873) (lf 1080971123154092056) (lf 7305793456577180106802) (lf 9731956873)) (node (lf 4362543157) (lf 8264961095818015064110) (lf 4362543157) (lf 4362543157)) (node (lf 1585320401457348640) (lf 891817738707189768) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1007735) (lf 8559955857719852957704) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345582600) (lf 117660831105096) (lf 134148203970620) (lf 10330428900450345582600)) (node (lf 1153027620231119008) (lf 7896125296833490157620) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584161893) (lf 1004410478975811604) (lf 7584161893) (lf 7584161893)) (node (lf 3178773) (lf 74774039199752) (lf 3178773) (lf 3178773))) (node (node (lf 270353) (lf 8855247882485865283600) (lf 270353) (lf 270353)) (node (lf 1679437) (lf 1116994970222919738) (lf 1679437) (lf 1679437)) (node (lf 16175145169) (lf 122607492366386) (lf 16175145169) (lf 16175145169)) (node (lf 3227973) (lf 111056849027084) (lf 3227973) (lf 3227973)))) (node (node (node (lf 684626317392527492) (lf 3187075) (lf 91265639612454) (lf 684626317392527492)) (node (lf 1089973376486105234) (lf 864774696171208728) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 9076798001593970114710) (lf 9298167931624653324364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712016057) (lf 111057050501194) (lf 16712016057) (lf 16712016057))) (node (node (lf 10134659219) (lf 864790088797028387) (lf 891813885987225656) (lf 10134659219)) (node (lf 106115288703129) (lf 918829986596061230) (lf 106115288703129) (lf 106115288703129)) (node (lf 1925349) (lf 122605478772748) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 114358336438280) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 981897981551394894) (lf 114362363510852) (lf 6107389979)) (node (lf 15369609413) (lf 9150666023434607001652) (lf 15369609413) (lf 15369609413)) (node (lf 1925227) (lf 1044916484390510612) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 91263491948556) (lf 3359007) (lf 3359007))) (node (node (lf 352291) (lf 8043645186436697161744) (lf 352291) (lf 352291)) (node (lf 13758972100) (lf 1008911876090298432) (lf 13758972100) (lf 13758972100)) (node (lf 16577880243) (lf 122607895019576) (lf 16577880243) (lf 16577880243)) (node (lf 3260747) (lf 747678906030800916) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597587) (lf 3440987) (lf 8560117993903508357140) (lf 1597587)) (node (lf 7046897673) (lf 8265123208911926280208) (lf 7046897673) (lf 7046897673)) (node (lf 114912858316945) (lf 9150566950839874437184) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980549875) (lf 122608834625596) (lf 16980549875) (lf 16980549875))) (node (node (lf 9887797105876965343236) (lf 684626312694005776) (lf 13959135274) (lf 9887797105876965343236)) (node (lf 16443187381) (lf 9150503878454858579992) (lf 16443187381) (lf 16443187381)) (node (lf 138003407790235) (lf 9298276029010826690656) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 127556167467100) (lf 2072701) (lf 2072701))) (node (node (lf 810731505810817156) (lf 1080971125167358006) (lf 1098992670636671032) (lf 810731505810817156)) (node (lf 35738222026805) (lf 9150666020136072118318) (lf 35738222026805) (lf 35738222026805)) (node (lf 2007269) (lf 13959421964) (lf 2007269) (lf 2007269)) (node (lf 17249050817) (lf 945830694041911304) (lf 17249050817) (lf 17249050817))) (node (node (lf 10478164998020239933460) (lf 6420151563962208682000) (lf 111057922916426) (lf 10478164998020239933460)) (node (lf 40136939708425) (lf 1116992771199664182) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211051) (lf 1044940128051331110) (lf 7584211051) (lf 7584211051)) (node (lf 3506479) (lf 1098976173398310924) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543577607) (lf 3260771) (lf 936857584076898324) (lf 1543577607)) (node (lf 11142328850567594852366) (lf 8855220865286147522584) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026183699) (lf 1008919572671742024) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986798647) (lf 134148203995196) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706439) (lf 878297595049787416) (lf 134154378182698) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 9298275989428408090648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861196) (lf 105012487602184) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 114852675792889672121417788) (lf 909801896485683208) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429905047) (lf 1008911876090232867) (lf 1044943972181000252) (lf 14429905047)) (node (lf 1564859) (lf 7600923348458071916596) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 105013292908564) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 8560181037701221892104) (lf 3326211) (lf 3326211))) (node (node (lf 1826977) (lf 783705504831881232) (lf 1826977) (lf 1826977)) (node (lf 129206509478091) (lf 7527136375461634375738) (lf 129206509478091) (lf 129206509478091)) (node (lf 8855513644349823500462) (lf 122609103093802) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506491) (lf 134148203708428) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3539313) (lf 114360349704230) (lf 1122313)) (node (lf 63225878437907) (lf 7527091320773662916632) (lf 63225878437907) (lf 63225878437907)) (node (lf 2007189) (lf 1135043453861691464) (lf 2007189) (lf 2007189)) (node (lf 13872528070710259515448) (lf 1004413780866187334) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14027071633) (lf 878301994572759086) (lf 9002893911361545863218) (lf 14027071633)) (node (lf 8120639541) (lf 7084387489496965791790) (lf 8120639541) (lf 8120639541)) (node (lf 15101206689) (lf 122609506254856) (lf 15101206689) (lf 15101206689)) (node (lf 909407) (lf 7231871349203642138632) (lf 909407) (lf 909407))) (node (node (lf 10805780629) (lf 123158389325896) (lf 936857587298123844) (lf 10805780629)) (node (lf 614467) (lf 9298077846437966217268) (lf 614467) (lf 614467)) (node (lf 8121098345) (lf 909832138022010900) (lf 8121098345) (lf 8121098345)) (node (lf 3326229) (lf 747678904554258444) (lf 3326229) (lf 3326229))) (node (node (lf 4362346521) (lf 8264961079325340647440) (lf 4362346521) (lf 4362346521)) (node (lf 59929625469003) (lf 8265069188806141919290) (lf 59929625469003) (lf 59929625469003)) (node (lf 7986913395) (lf 1004411580500721714) (lf 7986913395) (lf 7986913395)) (node (lf 3162439) (lf 115462680231948) (lf 3162439) (lf 3162439)))) (node (node (node (lf 83572548509830) (lf 3416479) (lf 882796792604295206) (lf 83572548509830)) (node (lf 31339638579221) (lf 8043645190834743672856) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711950551) (lf 8265105228598277226574) (lf 16711950551) (lf 16711950551)) (node (lf 8389615723) (lf 1099000918181838922) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161207443) (lf 918841538447507508) (lf 101162318004280) (lf 14161207443)) (node (lf 864792845495992472) (lf 1080959575597318190) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1990887) (lf 14965620748) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 7231925392399170682888) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 1135020368882270286) (lf 1044942872938086468) (lf 14698111115)) (node (lf 47834058006599) (lf 837769591081353270) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960523) (lf 1098983322371915796) (lf 7449960523) (lf 7449960523)) (node (lf 3490079) (lf 945847186716147724) (lf 3490079) (lf 3490079))) (node (node (lf 15302295684) (lf 9298023783451228373008) (lf 15302295684) (lf 15302295684)) (node (lf 43435743043599) (lf 7600977398250670227520) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224480056519836713138) (lf 1004411580903374904) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3440975) (lf 747678909252026388) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 286739) (lf 3227987) (lf 81370034814996) (lf 286739)) (node (lf 100617059360903) (lf 1008885487811231760) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858300615) (lf 9298077853035035983936) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867109) (lf 945860937456959544) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 2885787659) (lf 3383707) (lf 114360350244902) (lf 2885787659)) (node (lf 33538930286613) (lf 918817891968155672) (lf 33538930286613) (lf 33538930286613)) (node (lf 2039961) (lf 8265123247394833252438) (lf 2039961) (lf 2039961)) (node (lf 8255135803) (lf 13959422044) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 1080971125033140276) (lf 8560172056890246201400) (lf 1220629)) (node (lf 1531963) (lf 8855355985369596788782) (lf 1531963) (lf 1531963)) (node (lf 1089999768121016514) (lf 12818284556) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8658067553) (lf 7231952413996934955016) (lf 8658067553) (lf 8658067553))) (node (node (lf 2214764557) (lf 1135024766928781398) (lf 909835983628353606) (lf 2214764557)) (node (lf 98531217785703672605851654) (lf 7600923349557583544374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 137454927306954) (lf 860288695038050342) (lf 137454927306954) (lf 137454927306954)) (node (lf 3506473) (lf 107756703268876) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 114359141892116) (lf 4630585349)) (node (lf 32438747488267) (lf 9150666003643397701648) (lf 32438747488267) (lf 32438747488267)) (node (lf 123709085556881) (lf 9150666030031676768320) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905641205941) (lf 115461539381308) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5301739535) (lf 864770297789153296) (lf 114362363183146) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 9298086838244058185752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 122608700391487) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558125) (lf 134148203995228) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5838675991) (lf 963877535123947578) (lf 1044936275868319800) (lf 5838675991)) (node (lf 8389107771) (lf 819754093060210740) (lf 8389107771) (lf 8389107771)) (node (lf 7047274567) (lf 14966030348) (lf 7047274567) (lf 7047274567)) (node (lf 17248821441) (lf 7305793433487435923464) (lf 17248821441) (lf 17248821441))) (node (node (lf 778273) (lf 684626313029550096) (lf 13959528540) (lf 778273)) (node (lf 12101532526851584983048) (lf 9298077847537477845046) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7449927727) (lf 105015306240042) (lf 7449927727) (lf 7449927727)) (node (lf 3309875) (lf 101161244229644) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 114359142154260) (lf 4765048839)) (node (lf 1974447) (lf 7084360455804573614104) (lf 1974447) (lf 1974447)) (node (lf 14698602707) (lf 1008923970718318664) (lf 14698602707) (lf 14698602707)) (node (lf 16712130743) (lf 1004413780731969604) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143082815497) (lf 107212584845336) (lf 9002839868166017318962) (lf 18143082815497)) (node (lf 66524279136309) (lf 8264952088618760306734) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 1004403881100640264) (lf 778319) (lf 778319)) (node (lf 17181942010) (lf 1098953083653816328) (lf 17181942010) (lf 17181942010))) (node (node (lf 18143619751945) (lf 1080971125838446656) (lf 13959397436) (lf 18143619751945)) (node (lf 70922862567481) (lf 9150449850652492824628) (lf 70922862567481) (lf 70922862567481)) (node (lf 1908841) (lf 1004403881905946644) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 909801898767892488) (lf 3326221) (lf 3326221))) (node (node (lf 1237135) (lf 9297942718657935556624) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 8855301948771138011194) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792662171752) (lf 12818677802) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3440961) (lf 1044942872669356044) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1677860873) (lf 3252619) (lf 7231952430489609371686) (lf 1677860873)) (node (lf 102816619602099) (lf 9297978751853001097240) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 8855401037858544992332) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130793) (lf 1044943978019749958) (lf 16712130793) (lf 16712130793))) (node (node (lf 3422724115) (lf 981891932828155950) (lf 1044932977064902706) (lf 3422724115)) (node (lf 8120639513) (lf 864786790799114286) (lf 8120639513) (lf 8120639513)) (node (lf 942183) (lf 1044940126038065160) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 747672312182259720) (lf 2105583) (lf 2105583))) (node (node (lf 12416393353) (lf 138551552344136) (lf 936859786321412164) (lf 12416393353)) (node (lf 1728707) (lf 9150548929844295155764) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 945837291984273428) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522841) (lf 882786895388639244) (lf 3522841) (lf 3522841))) (node (node (lf 10805780625) (lf 8264979093723850162192) (lf 10805780625) (lf 10805780625)) (node (lf 59928551661581) (lf 9150666026733141884986) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332435) (lf 105015306584114) (lf 8255332435) (lf 8255332435)) (node (lf 3408201) (lf 115454895603724) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 7231925398996240449556) (lf 1204357)) (node (lf 126456052433063) (lf 7600977371862391160848) (lf 126456052433063) (lf 126456052433063)) (node (lf 8781650092566125297862) (lf 9298086860234290741312) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 112434676557187077582389300) (lf 105015709368376) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5033517067) (lf 3539327) (lf 909824986230177834) (lf 5033517067)) (node (lf 11363716799950966136852) (lf 1116976278525247512) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 51133398278219) (lf 8855446081551400173658) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 134154378797172) (lf 16980598971) (lf 16980598971))) (node (node (lf 3556974613) (lf 878307492667850806) (lf 8560181064089500958776) (lf 3556974613)) (node (lf 94905178124558541550665754) (lf 9150512897748741242926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 107758515421196) (lf 7047258181) (lf 7047258181)) (node (lf 8658034753) (lf 828737104401334280) (lf 8658034753) (lf 8658034753))) (node (node (lf 6241624097) (lf 1135026965952036954) (lf 8560235114981610897478) (lf 6241624097)) (node (lf 118211393151111) (lf 8855301946572114755638) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930637) (lf 882810541465698342) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260715) (lf 127550328487948) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 1098959680723976212) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 6715398552731947221016) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1008921229322190992) (lf 963882476215304264) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9298276040563618513076) (lf 6376095804) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5301985295) (lf 927848735286345744) (lf 114362765885482) (lf 5301985295)) (node (lf 135802102669491) (lf 8265123213309972791320) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605901) (lf 105012487356424) (lf 68725718605901) (lf 68725718605901)) (node (lf 70926889492541) (lf 134155384815724) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10268893331) (lf 107215269199936) (lf 909834881834975292) (lf 10268893331)) (node (lf 8389107765) (lf 7084387492795500675124) (lf 8389107765) (lf 8389107765)) (node (lf 7986798663) (lf 7248535564) (lf 7986798663) (lf 7986798663)) (node (lf 3219847) (lf 8560172030501967134728) (lf 3219847) (lf 3219847))) (node (node (lf 778263) (lf 8043465042451602014224) (lf 134154378182764) (lf 778263)) (node (lf 50033081294923) (lf 9298122883533751631926) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 14965768234) (lf 16175194343) (lf 16175194343)) (node (lf 3408183) (lf 108856349261836) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355786375) (lf 3211631) (lf 1044916484390486036) (lf 13355786375)) (node (lf 1974465) (lf 8043591147639215128600) (lf 1974465) (lf 1974465)) (node (lf 1728709) (lf 1080983764853276744) (lf 1728709) (lf 1728709)) (node (lf 16577650871) (lf 122608700588100) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971784716) (lf 981891931351760920) (lf 1044932977064640562) (lf 1224996691971784716)) (node (lf 3825655833) (lf 6863008546213539004462) (lf 3825655833) (lf 3825655833)) (node (lf 1827023) (lf 122604673794056) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 7305577260705321746440) (lf 1056887) (lf 1056887))) (node (node (lf 10330428900450345598996) (lf 1135014321366990912) (lf 115454895603772) (lf 10330428900450345598996)) (node (lf 11806492703664705568800) (lf 1080962874132201524) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121032807) (lf 122605479100436) (lf 8121032807) (lf 8121032807)) (node (lf 3457297) (lf 1098992667415445512) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627507527822) (lf 7600869285471334072336) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634004080183119200394) (lf 927843783054786618) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194345) (lf 860288695843356722) (lf 16175194345) (lf 16175194345)) (node (lf 3547567) (lf 108857825738764) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760533807327459983364) (lf 3473785) (lf 9002839861568947552294) (lf 79791760533807327459983364)) (node (lf 837769598330101906) (lf 8264979098121896673304) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 12618104422856248573974) (lf 9298140910026889052236) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114361) (lf 1099000917913403462) (lf 16712114361) (lf 16712114361))) (node (node (lf 3422773267) (lf 1135014320159031342) (lf 9003056040948131495986) (lf 3422773267)) (node (lf 106115288719513) (lf 8855301942174068244526) (lf 106115288719513) (lf 106115288719513)) (node (lf 876579) (lf 1099000913752653832) (lf 876579) (lf 876579)) (node (lf 2056431) (lf 882780298319052808) (lf 2056431) (lf 2056431))) (node (node (lf 483355) (lf 1117004870861127756) (lf 9002920942854914785348) (lf 483355)) (node (lf 97926681079912863791333380) (lf 8855446060660679245876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080093924) (lf 81370236551188) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473693) (lf 81371108376588) (lf 3473693) (lf 3473693))) (node (node (lf 15100813457) (lf 864770298124697616) (lf 15100813457) (lf 15100813457)) (node (lf 114362968260804) (lf 927847081589669952) (lf 114362968260804) (lf 114362968260804)) (node (lf 16846332147) (lf 1098983324385181746) (lf 16846332147) (lf 16846332147)) (node (lf 3539273) (lf 127550597431308) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 828743699323617300) (lf 1597575)) (node (lf 3825524745) (lf 9150503874056812068880) (lf 3825524745) (lf 3825524745)) (node (lf 8781650092016033906830) (lf 9298122889031309770816) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250566708) (lf 107764957872188) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1140957195) (lf 123158389325859) (lf 114361557778474) (lf 1140957195)) (node (lf 16443154611) (lf 8043699234030272217112) (lf 16443154611) (lf 16443154611)) (node (lf 104576584825608357357895706) (lf 9298276025712291807322) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 122609640243282) (lf 16846250171) (lf 16846250171))) (node (node (lf 99516071190661) (lf 963877534855512118) (lf 114361558073400) (lf 99516071190661)) (node (lf 137451705688242) (lf 8855446057362144362542) (lf 137451705688242) (lf 137451705688242)) (node (lf 16443580645) (lf 111057050353676) (lf 16443580645) (lf 16443580645)) (node (lf 17249050873) (lf 891787497708158984) (lf 17249050873) (lf 17249050873))) (node (node (lf 6241624077) (lf 1117024662070427760) (lf 1044949476316086346) (lf 6241624077)) (node (lf 1035945575395639430) (lf 963870381587365942) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788191944845590604) (lf 1004418176765280294) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3408175) (lf 945853783786012684) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1613957) (lf 3162467) (lf 882786896999645204) (lf 1613957)) (node (lf 61026049777679) (lf 7600842268271616311320) (lf 61026049777679) (lf 61026049777679)) (node (lf 63228026216531) (lf 1117004865827602504) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 12818677820) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 1080971122617221136) (lf 13959397418) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 9298167903037351002136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 1004384089891045384) (lf 6510321741) (lf 6510321741)) (node (lf 68726792364093) (lf 74770817318920) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159251) (lf 981890277923356707) (lf 107759387836476) (lf 12282159251)) (node (lf 516151) (lf 9297996781644673400884) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 860278798225293332) (lf 15638257863) (lf 15638257863)) (node (lf 3285391) (lf 936857583271591944) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 9297843639466133225488) (lf 1319063) (lf 1319063)) (node (lf 99740291179273090748661770) (lf 9150666024534118629430) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 108864469516330) (lf 16040911055) (lf 16040911055)) (node (lf 3359035) (lf 6174507020) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 828753594659717158) (lf 13355901063)) (node (lf 1466419) (lf 9297969744653746339864) (lf 1466419) (lf 1466419)) (node (lf 14161584277) (lf 1135030259721961544) (lf 14161584277) (lf 14161584277)) (node (lf 66528306077753) (lf 122608700719172) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14026940559) (lf 1116999920173121560) (lf 936856486578520114) (lf 14026940559)) (node (lf 35737953542169) (lf 8855256906177794457646) (lf 35737953542169) (lf 35737953542169)) (node (lf 12987084341976450695200) (lf 1004411577682149384) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007727) (lf 747672307753074696) (lf 1007727) (lf 1007727))) (node (node (lf 10268893333) (lf 119859854393416) (lf 127550597431356) (lf 10268893333)) (node (lf 1597507) (lf 8265060178308352278580) (lf 1597507) (lf 1597507)) (node (lf 66527500738633) (lf 891817739512496148) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227925) (lf 1098953083654471688) (lf 3227925) (lf 3227925))) (node (node (lf 532513) (lf 9150395787665754980368) (lf 532513) (lf 532513)) (node (lf 51132458688581) (lf 1135009369000837178) (lf 51132458688581) (lf 51132458688581)) (node (lf 17248952529) (lf 882810542271004722) (lf 17248952529) (lf 17248952529)) (node (lf 3260741) (lf 1044946171204288524) (lf 3260741) (lf 3260741)))) (node (node (node (lf 684626317392527492) (lf 3219847) (lf 1044926379994873894) (lf 684626317392527492)) (node (lf 1089973376620322962) (lf 7527136356769936703512) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1843415) (lf 9150666036628746534988) (lf 1843415) (lf 1843415)) (node (lf 9445854497302812360888) (lf 122609103241290) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10403094675) (lf 864790088998453300) (lf 114361557811256) (lf 10403094675)) (node (lf 136902151184565) (lf 927837185985019950) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990885) (lf 105014500835340) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 74772965048328) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 1008919579315667022) (lf 1098992671441977412) (lf 12550627475)) (node (lf 13758931077) (lf 9298239976024551850036) (lf 13758931077) (lf 13758931077)) (node (lf 7449976939) (lf 105013293449236) (lf 7449976939) (lf 7449976939)) (node (lf 3408159) (lf 882796790993436684) (lf 3408159) (lf 3408159))) (node (node (lf 417827) (lf 8265006115321614434320) (lf 417827) (lf 417827)) (node (lf 13960323268) (lf 1080969471201968192) (lf 13960323268) (lf 13960323268)) (node (lf 16846315731) (lf 882810542673657912) (lf 16846315731) (lf 16846315731)) (node (lf 3293515) (lf 7231871355800711905300) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 873778601320824964) (lf 3473755) (lf 9002839851673342902292) (lf 873778601320824964)) (node (lf 162734700691494) (lf 9298140877041540218896) (lf 162734700691494) (lf 162734700691494)) (node (lf 132506252353743) (lf 9298140903429819285568) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104933028069) (lf 122609103093820) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171471) (lf 878285499884830736) (lf 6174507050) (lf 1171471)) (node (lf 16443154581) (lf 9298077831044803428376) (lf 16443154581) (lf 16443154581)) (node (lf 1126021967331868874) (lf 9298276037806919712880) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732084845) (lf 127550328922204) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237015) (lf 1116999922186387510) (lf 8560235107285029503032) (lf 1237015)) (node (lf 4362575931) (lf 9298239972726016966702) (lf 4362575931) (lf 4362575931)) (node (lf 1876165) (lf 115455096930316) (lf 1876165) (lf 1876165)) (node (lf 17249018097) (lf 74772965195784) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478164998020239933452) (lf 6641512492847125954576) (lf 1044946171472969802) (lf 10478164998020239933452)) (node (lf 57729259986953) (lf 1135007169977581622) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211047) (lf 105014501408806) (lf 7584211047) (lf 7584211047)) (node (lf 3522863) (lf 101159096745996) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 891794096254402580) (lf 2617319431)) (node (lf 11142328850567594819598) (lf 9150368770466037219352) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668972421186) (lf 1080977167783411784) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986667575) (lf 134155384815676) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 878300893584719896) (lf 127550597431338) (lf 13892968591)) (node (lf 1515577) (lf 6715425586424339398702) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 122604673646600) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 114358336192520) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7896026202252887867526) (lf 1008911876090257472) (lf 111056849027132) (lf 7896026202252887867526)) (node (lf 1564855) (lf 7896071253637961613364) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 122605478952980) (lf 16577781959) (lf 16577781959)) (node (lf 3211529) (lf 891787500258377736) (lf 3211529) (lf 3211529))) (node (node (lf 1269911) (lf 7527055287578597376016) (lf 1269911) (lf 1269911)) (node (lf 113813212455051) (lf 7600923351756606799930) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974385) (lf 122609640030250) (lf 1974385) (lf 1974385)) (node (lf 3522875) (lf 891820483057057804) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13745036271623) (lf 3178869) (lf 1044926379994726438) (lf 13745036271623)) (node (lf 92484965266054652776169490) (lf 7600878297068635340824) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16443285653) (lf 8855365009061525962828) (lf 16443285653) (lf 16443285653)) (node (lf 13872496543863466164280) (lf 1004418178912763974) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 936836693155233928) (lf 878304193596047406) (lf 8560181060790966075442) (lf 936836693155233928)) (node (lf 66524279119897) (lf 837765193034842158) (lf 66524279119897) (lf 66524279119897)) (node (lf 1153045214564843680) (lf 945860934235734024) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 909375) (lf 7305658325498614562824) (lf 909375) (lf 909375))) (node (node (lf 101715094446217) (lf 131948912115747) (lf 7748524331441874059332) (lf 101715094446217)) (node (lf 680003) (lf 8265069185507607035956) (lf 680003) (lf 680003)) (node (lf 7584161865) (lf 909808494965243924) (lf 7584161865) (lf 7584161865)) (node (lf 3375385) (lf 81366679191564) (lf 3375385) (lf 3375385))) (node (node (lf 6509830169) (lf 8855256889685120040976) (lf 6509830169) (lf 6509830169)) (node (lf 51132458688525) (lf 9298140900131284402234) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255348851) (lf 909832140035276850) (lf 8255348851) (lf 8255348851)) (node (lf 3211591) (lf 13959397388) (lf 3211591) (lf 3211591)))) (node (node (node (lf 83572548509828) (lf 3473789) (lf 8560172046994641551398) (lf 83572548509828)) (node (lf 64325255864371) (lf 8265006119719660945432) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101255833) (lf 8265123242996786741326) (lf 15101255833) (lf 15101255833)) (node (lf 8389615707) (lf 115462681124946) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 927848737702264884) (lf 1098979471933276216) (lf 12013756563)) (node (lf 1116998273120780468) (lf 1116988373153153070) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892547) (lf 105015306240012) (lf 1892547) (lf 1892547)) (node (lf 1827007) (lf 7305712368694143107080) (lf 1827007) (lf 1827007))) (node (node (lf 14698373275) (lf 981902379597906006) (lf 9003056050843736145988) (lf 14698373275)) (node (lf 47834057990151) (lf 7527109351664846848054) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449960491) (lf 1099000914557960212) (lf 7449960491) (lf 7449960491)) (node (lf 3522847) (lf 91265639432204) (lf 3522847) (lf 3522847))) (node (node (lf 1368103) (lf 918813493921644560) (lf 1368103) (lf 1368103)) (node (lf 61028197523471) (lf 7896125303430559924288) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007157) (lf 909832140437930040) (lf 2007157) (lf 2007157)) (node (lf 3457359) (lf 81367887331348) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p33274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd8c1c8439386c60e4a1e7c365079d0f461b283d0894f132c25344a38996128a250c4cb0941129626584a489bf132426f52c986c64b2292fc51d24bd47b619f91eca5c7053c970c82d0ec321b43b047778eee06ca96fc02d06e14b76074926ca5b713f4317478390da1e0a40ac83310291ec643687b0a5b3083410792d780164b5627981fca5a7184c1b892d18fb22192967c0e724d93e0e0c88f828f0349143c052cd8eb62192965c5410a7219da964c0590a860e6205dc0bb016e007a1b8c35906e14b1e27f801704214b0e260871509ad46e60bd91b8a51f4b0c170928ea58b1a3436252c394ea0b3c5c152c183ae0c7c95fc16f03391dce3e78772a57b079495052bb83ce05a226dc4c109b54ae629c856ea56f16bc2d68506a56b0cfc09982b4a56720b4435c86d10d54ac617382d105c62962957c2e705c62312956cf211d86064476a52aba5563b4e7698195032e3ac2769ced303223b022b5c5390ad54aae7658eb703263c7a7edc3d907ce3f6a94dc6e50dda1b02936c359005a0444936837094cb4a6c53252a991ae019c45c52a7951e4a960338a0aa547252c17088d6a543130438a84d724520b1a7fdc94b063e24b27bfcffb1efe064483a4319867a0c6294fc1b5037e05a294ec57b010e13c411588410f271f043c9529b85c20b3c5c85299837a072c0b44a6594ca0b2454152978022005c03a5295809a084a949c5410a7a1c02131c1f704c54a463478318a43b1c6490e43558e3a0d52947ca5b059229d2946c2bb026604e403d528b8a72083a8e9c33b03d20d523cac0a5066e168c38892310b96474c3ca5289814a08fa18dc33d06354a1e19e868f06354a1638186090d7549fe93f8fc0a50316e42da85069f8307d4043822c87af3f041eb8fc507b23faa1ebcfc125020f5c7e452838742143c1b8528187ba3f027ecc3d107a610241fb4fc19fb23f541f18fc0a4ff473c3a042c1858249fc9408b2505ca2caa940c2cb05a62d1a93fc2c114aa290c1668a46a4fb00d408e527b8e0a1aea8e6c35d0b02473493a517b87be0f6c8bd527980560dca93bc33d0bde17c418b527583ea023c11643738a260dca396c3e70a2615ec1ac81f5010e00ac39647d9904e1f62939c51f006e07f2938c51d0c5d1d6e413875aa4df0b9c309526d8fb61d763e0875c8d3713ec27e869aa4d713d427b869aa37f150c8df526986761c9c0f88354a4cf1c7436352658b460ce4052823ca4c71c241a5526189821c4426c525f853e4952902c511240949763d08754a4b71a2438b8700a4b30d8c26784cd07311e8643a87a0a4af0a6c92ac03503f9494e0f39251816a037a927d24f22ea14548d7524f8a22144c8bb473f82061132153c337054d01be013836f00de1cfc3e9524d804e008c7e1522586664892925c02706dd49261998711244e48c4923c7c3248b221c3ca52438376073406f5241898213640cd923f905648d643e876aa44718e491151998e2213042d084050b96474c3fd46898d161a242835167a33245d491a9166a33346641ed83d91fc546668cc83e71fa548f619d8354a47706ac06752398d1a1b1a91bc171092d48d61f083d91f8548ce2d185caa463168c100823e8827133c05f8412a45f3cac7a683e71d7d48b6916917507ca3f8a916c3e307d23f0a8b8cfdf234e0f9c8b8522b8982079491284d924531f2c418c8331061489e19b82c9244b07941a75223866e08042d1823f035a0aa2910c68702ea0c3a90fc33d0d2e48762d68700a437132c19e86990e01486631086c4a42f17ec0818272a40313c49008596a42b0b841678b84a42714c402383888e7f21dc39f52118fa20dc2907c68f0e01483638c86c0a417203c443875ea4131ac41f48596a40f1f743e8436b86b20daa902c6b30b2d480e2789201908a21d441b51ff8d6218528fec5790b2547ee1ac8372a3f315ec2c951f78d66138a8fac36f23e7165c8f8c7d5108f219c42351eb8d6618523c5d1eb0f1547be42285928e6f1cdc43186148e5b08b43c5872d0fa20dca8f6c64f027a0ae23f8c7f123d721d43e851e98a2a00b41b951e78bf21a6413a51e583b206cc26b8775110e20a28f1c35f0bc203a4222475990a21d628f0c7f110ea1d028efc1270c6e054c330807f8eca20cc438407d80fe002c03e45998cce19c438045958a720ac402a821289c716642718594a3bb15e41ee8596a3b71a5c18b40f781ee03d40e744138b76104a365c4cf0b76105a364c6c90dc61b2a8ecc13305d605a28ebc4cf08251f8e41387e2a38f471c3c551d58dc2172c44291d3910e214a8e8c8750fe11f7639687dca39f21d43c548098e6e2022421c527070d1cbe39788428f4b1cdc3d247df8e5e1f7a8e6c3b70e761e428e5c59723931fc48e3c8751089218638285ca8fef17542b6473b8e761fda399c8470e66218430a47a38f461e36433878ca38b034c8e1c82f0e9f21643a74131827204dc00f412f826204bc00f51c1814a03428dfc05904250d363db888710f10b1e199834c858b0b5416e82c317210b0616082c505be0b1c52c42c585822e441628a8285830b6416082d714c946f637486e706c60d9420b50cba19646f48618283223946f6144827b21c9432e86590f704fe45328ddd1bb1f760f948a951bb87ce0f8c7db51b98dd61b8c18d51b785ae0b6446b436d86b20db28dac1e50695) (ReplayFast.packedGroup 6 0x204423753a788422d449928b60a74b01a406853a3a63a17229d0c1e300d24e7e26d92e102a54e7638d9356a7371d843a65399838e05a29cbc687075e125a9cac34b27274c6c0a9539182620aea9c7c0af08094de60eb9378894f1a64253416d82da06729c6c68102de0cd425c870703b21304414882b0f6e48d44288311061e06740cf86bd0d7647fc043857b0bc6039c04d8593108a473c3d0877f0456098c31e85a710754e2e09982b8a7130eb499bc5a1266d4e1e163933f019d4e162d19382a5d34e0c3e286d725d14e0e9a393230b911dde91a8776a7031af43b9c77311054dfe0358b50a6fb106c5a88b6126f701ac911537989724a829bbc221044a07fc15f82e105922954595937582660aea9b9c04d042148ee91d819ea6e314e4108536f82ce01f29b6c12702a54dae38482c6a6d311dc5b3536783b2136a9b2c5a108054d8e03580d0a6c3150c1cb535f8382037a9aecb47268e1f2442b8b510abe48cc1228acaa6b705c425993598cfe125a9a6c5a1269a2b2a9abc1ef084e137a9aac2c726a71f2c9a8c83109b54d3e1df8094a69b2d849a5c3bb08254d2621389d703aa01ac98a46d1877617360bf86990949171e2e686d10b8d4d1e0eb93458e260b1a9a1c06714a94d0635e86d70b914c4620e931116a14cfe3a887caa67b11fc5b3533b806207f299cc8310f394cde0538402a66b029c98fd31f01a14cce3a780d0a66311641fb532f8a2e15ba996c8570b954cae0cf9329a47e135a993c419084a2d845ba80a7264b16841be8404a6471f3442e532180624a8a98fc74f105e136a98ed30b09b54c6e3b287caa6330df41d45317a51a01e298ac0d101a6029c04d8b6108322d6a989c42b08422dd4988cb61261f157c2d085caa61b135c985c83110b54c260358243049e2b2c5ba80a50e0a157c9199307a4c60342982c24d00f94c0e06d807ca60309441228b7515964bfe2af9232a5fb091c56552fb8b5208fa97cc53925294bde06892f5a4c6172a979c8090fad4bc633f8494a5df135c35e92ed90a220aa975d26123860342974c8510d7948260939208a5cf1f643bd47938f261df2957c0352547146c0fe529d8e7a20a2946c0490096073a944c7390ef547168e29260a50706cc41f5279819e1724931c75310b9492e2d88414a483090c56552378a2a4b4a916c84f09e148ae2d885d8a44f19fc42c5223814e034290ec7070972135a90cc8570b911efe3df8834a423040c2fd8274a4131d840a951ff8d76144435e51f58a2a48428f2c1f525393f661b28fd8a39b13048f251c186b247d28dac33f251945ee0ec924080df0d64037517185a2488a532c51123fd223e2889208911b0ccc915488ba45a45c2444c3e122f5221e1f39278910b009c941487d8d16487243dc08f239921de95792a290eb0ce4944486da5622992433c33324c50dce1ac837290c70d649254859898648da421c35b108520ce38a9226904f1c5c90c425f83ee097a1a7c333069d08f619c823c845b07d4116422f83ea08ba115c1f5045520860f091c087070d6c1c1438986b60e22154c337055108fe19c823e84730ce411c43b786ba0eda11dc339047509960fb826484c307dc13047cf866646d21a5c33306950d26199834886df0d641b7436d805a0db2221c35f08850e161ad8384870f0d6c1c3438b86b60e2a21fc35f087d11061af8440892f130c24b4403898e100a3bac7cf0ee91f363e787cc8f7f1f3c3df479f8f9e1e7a3c4c7cf0f111d9e3e787668ea71f3c3a941b3906606ca3b8c8330ee1200641988008fdb20cc410475190661d423e0c8330fd91d96419876480131f0400447478f821d1a3d4c7c10f511ce641387388e8b209c3a2480b904e202a42bc85910ad1ffe42c87fe8fd721643f5479b90b21e6a3c2c8590f091eae43687aa902321b440847e990da1fa2428c87d10f5206e43e881a8ff321f43fc47b990fa1ee241dc88710751cf6443873c9033221c40c480f910e203a3fdc8870ff51ede44387b68f5b221c3d6484f90a2218a412c8511049208e43388228fe7219c3f945ab90ee16aa3bfc8750efd1cae43a872a900b21d440246e1911e1b82420c8890dc120fe44686e0907b222c370483b910a1b822d5c84f0b5513c641e84f0907320ec2784837907213c23bfc83709e11df642084f08ef720fc27841b38efa06ca3bcc77b03651dd63bf81b28ed71de40d9473d8eea06ca004c73d00111ce639c80088e6b1cd400447318e620022395c72b001113660ec84c109b220ac43e876b02de067443d86810d7620a444387b7050a0c3e19a830e86230cd4188449589861252235c4c508d511b6262846c88df13142374401898e1002202c4c708090ed61ae83b487730d741dc43b386ba0eca222c35f0889135e26084d689a7130426944d589821352961c1e525850d5619d8354a5230cf494852e585ea474a930c1e324c1489638a9224a4eb160493a473f8bf61cfa8f4c35923d1488619a9220a4270d6c90951db867a476a120c3410481105e267841686f30d841bc449f8996127a1e9c36507a50f361b283cc87970d941e54411899e1042207c4cf081d10562678414856f0cfc15b42bb867e0aea15ec33f05790c5e19e8316862b0cf418a444d86ce11321cbc363072d11d62668474856b0cfc15a42b9867e0ae21ccc36307310e561b183948723)) (q (ReplayFast.packedGroup 6 0x21a40b783270d02177a9fec13d08e94bbe33f92eea7f7077c0a953f98c6e19728cec12527e545a61eb888922d20f9c8ce40fd820203f40e753f78abe0ea29fac4b9096e2a7a9f9c70d273f077c9cf53f185ea05a29f7c06927b94fb62dd80bf08294fae968860ca69f02e49a75381825a4e029ecc31124331ee43e245df8f6e0c422eec4bb0b1e1c140ec921d24324bba2b9c51506d61f5c3ea884f108e183427685dd0bbe165c41d93d88ae315c42798572a77b168c05287690ede49143a78857277948ee0ea87510ee248ea9f3c09b27cd4fa61e983f4a7cf075490e93e5a386033a08ac1150232007a3bcc779019d4f8e0f1931ea7ab0754087806927aa055294ec4c1024e4a7426d53e180d2054a9efc10f03a606729edc1d924394f4e33f86bca77316849dac4030fff1ffc41753a981f209ba976c4d725da1aea977c70725dd4e9e1b3836509414e0e0d680d0a70318fc1535377802a04729a1c3bb26854d769d487fca69b1dd440153438dc61b9c25281c123ad4cf60b786812702067a998c7610ed51dde3bb819ca43320bc36b9218a60308742e544d98972136293cc4050806149c93c83b896eb07fc1114b71813a2d6e3a387da82db1ce43c8410b821605b25a8d393069d2d1e34b831a95974bb426b4a558ec209263e3834e834b07c49804123834a09345a3825116ea09145658a5516b62d445b88249024606940f78b798e36137a5a8c1d7096e2d4252ac1a504924e745b881d9024609341228251168e2b2c5ba8a5516a2065c0ca83f70d92117c7b54b518e2a135c41788572466157c5a8424984922de2989c09f0e7909260d29313065a0922989c1a5049a09445a38b750e124d72988c81110594c2640d882aa6031c9c26f524183b62dae03380d096cf0b1c59ac19f13af1dc43e54909814e033a446c71b0d8d06960d28b4712122de45b38b5b111a2dc438d812313ae026c7d9831f166922364eb809b034a2d1c0ea8715111a12dc9208b7496cf24245bc812316552d8638c86c696574cc43644a5582463ecc95081930d920fdc22f9026921306945a389d703aa048c9b587cb10621d4490e8b7112122dd412387231596137c41081eb268524264eb8709065a048c7d9809b16b6451c259819316d6409c4849383270a4d32484d1470d620fdc22f914c834b048c127824316ea2b2c0d28b790e3a24245b881f109bd24264eb81d50e224efc9dc9260834b275c0ea930916a104d6407882909b5048e484825112122dd409a8b51034a2d1c3898a5502461fec429931294ab2dd40d28b470e260ccc484813508422d842d08b51048a2b2c057855f2626215442d885310ba1e0c40092450f9a4e9c11f9231069e2d9c10b8b2b0c9e4dda091c1a5168e077452a81a316ea242409a93a726790486091812104c61e9439a519982de4ed209acb71121204d40f28249849a2d1a09ac13516b62dd45b88711121212dc26b882f10ae4c045a841a5849a242209acb7116ea4f6c0d181a503ca077c5a38a55121210745b085a116a21c441248acb0abe4c448cc885306fa49145b39231047e04d459581ff05de4f4a9edd3db16e14ed619393b4a7bb04940a953db96ea2424388931d2621482603392088ef31d3c3bc53d990a617229ebc55f00d64bda9ead39b01a14f4e32782baa7a3136c9708154a79f4d4c1a753cd8dca1bb436353cb8b2e21363a3884ca793497c36453c78e364f129e1c48500f94ede38c9238a71b0ebc9bfc5a908054bf62fa8700847b16a411e52798e761dea484c9d712122d6c9c692790bae107c5b092fd03aa026c05380cf0e9e1f243a487fb0b52100c1d78b6b049e2d1c9b5923916f149e69c6890916b649e425d84b116f22dac98ac71b247149e69c689d712122d6c04d927916f24f0c1218b470e36075498a874b246a4eda98ac1d526fe4c529e1d38d121249e45bc871b13ae2d6c04d81d515960294067874b246a4f0c5a393b7a76e2cd659a93c58d1e1b1a9e1cacb16ea275c4848b5b271a49a415f81d5013602940678749248a1d343c1833924622cac1778a5500ce2d442af8224a5d31a3c933527996ea275c5ad809b03aa1c142c792791596090c5a3832d25d24daa93cc0a50b4649e29dbc16f063e067a9b5c32d26d54e364eb890916b6026c0ea8b71096e22345ba824f168e1c54920c4d7105e091c9c6488d896e026c0ea871124c24714415882f00ba48d43a7923b019e06ac8bd810724822d1c9dd888d063e2de415f8149166a295494f9286a483075404d84b724c220bc3a780cf014a49029c6cacb26fb1d3c9935369905a1fa41d45349864e4e32993c0a5019d24264eb890916a24d243a487fb264e4da2484c9d703aa2dc49e18b791212175c9be93b90e9e20bc26a490993ae2dc49e18b7912122dd438893c5168e09549db831f166a4a1c0da81bf038205fc0bb817b16d612b444682bf05c20b2452a8b2b278e007c10382bb0dea09029e3c031006a05a29e2cb7513ae4f0c5bc871d27721c440ea84d7277e49029e1c1d50e0e4874417874f26fa2dd49dd93bf24822d1a9e0c70709ad4efe41788570e9e20a492280a50b464ef69198875043603429ddc32d26f14ee625686c70d1a2daa9dbc9d716ea2dc438a81d526a64d129dac68106214ece38493b1858e1af442887c4a75f1fac41753ad900220fa9d5c83d2753) (ReplayFast.packedGroup 6 0x2c8c19f820f0a420854a198cd50a1e096c1ea836f0fa61cbc2b1865125b2514c3e891cf0fbe08746f78ce9195e511c66547df96460d0419f820f09e6514c12d83d506de1f448e787df106e210c92b8dcf1be6511c70748439aee352ca238d40906f33c492b8d028fbf07d45918341067e083401c945304b60f541b787db06b220dc0738009010e340c1a0833f25b209e419d87df060520de67f81911ba510ee1848db084b72c8c6cf8da31646394412d94612866085419f8341041a083c96c94530072004c27984fb0a4209e421d8cd1198a330466a925728c632cc676802d01ce355c3efc14124d910ee1a0833f041e13ec106801325b209e429084f30072514c728825b28c2085421d8e411bee375c6d8835b073e495ca3181f71aa2396470b80e70bc60c246d382651c8a51443d3443b86820cfc10784fb041a004c29084fd002a00e4a2992d91ca2096ca309433042a3354013843b0fbe210c6ab8d5d0bd635b46fd88371c0d35b61a0833f041e13ec10680130a4213f400a8039042a518c7368e99106f20dc37981c3070e0e241fc8463079e39e26aec1f706b20d0419f820f09f6083400992d904f2148401c821506e21f443ee87a10efe3574a318d7d1b9638ec073943c9abb37ec6d483870b020fe41e78dfe8fc71f8c3bd4d57908609e419f833b0bc6355c181865125a5355e2ff82a0908707dc1ac829b24be37ec6d48e131be6178c1848da71bfe0f3c1fc8843106f1f743f0c7d106e11f7e0fb8215286633541ac8341067e083c27d820d0026148401c81c903761f846fd8da902d2497c7098df30bc60c246d38dff079e0fe442187df106e15ec70747e182820854a198cd506820cfc96c8279041e13cc10680130072495ca3187e1259e355a3f0c1f706b213ec29094571a7a352c6be83090bc6369c6ae83cf07f235b442186b50e6e1f826d3c5810f2649d221dc027042a50cc12d8cd506b20d0419f820f09f60834009852109fa005401c945328c21bcc0e18ddb1b4e07d41b887d10fba0e1c1c483f908c60f3c6ef8581011e1dfc395843b1bc639e6252844c9ca3096ca309433042a39e4a299467043a33026f7c2bf039206ec19f833b0cae4ac47288deea8cf335410e8cbd195e00ac6748ccb07ce511ca32c78b06dd39e612d9433043a3342728c29f02d133561cd83a119a9096e75594611ca2371410a8e672866339c1ce8041004e0cfc1a0820d041e514c00984fb0a4237ac12d8e79079e0fe41c387dd0fa20dbc1f18e9ca8c3518472885131d55518e19f8341053a4b62a30c50b0a1e394aa2fc12727f2517603f814ea8b71bac37c94598c5219daa2bc141259d5156280862ea87f0cfc19d943ea8a31f8ca2883cea8a70cf419f8341041a005413b84fd041d51461fc838696ff021c04e425b8af60d640fb833d067e0f64047836f0fa21dfc395825d04b62dfa6d1cb231b460d0419f84f3041d513e2bd877ea89b367c591544b8b020eda9a8c4fb079d39869ff93510f69344e6898d57032639826d1cb231b460de2937c4c7015e06ca6d1c33f0682002c10644a38de6070c22784a2842b0cfc1a0854300b208526cfc33f06824a2a6c5c69d0c290e0e29383829b0f013c1cb4d8382c60c0a2fdc1030bf609da6c0c03306f134de0008003045a1e8c132479f90a6172a370c79f0dc133de2f180e719ee098c3d387a10eb6217c937811099ef0b3c1688111259a184a591cb231a6e33dc0c88d8a96472c8c379833d0dd60cfc19d829f05360a546d18d871b06362c6cf86c31b021acc1848b8105922f2a59bc31f166d511e18494438af63f02a1ec30904c936761cf852700820e226c7c5eb01e6110a65cc84f0c252c8e65c833d067e50d46c18d8f287a2c8c6c583091b01363ea1a8d8324e6363ca238cb9067e0cec6d18d9d1a6e510c016944b164a178c13187a70f421d6c42f81110c26050417282fd1b0d512ea1a82851b0536766d1833d067e0cec9d480351b3a360c0fe827f0a36361ca1fd43f05fd511e9398d8f0a26367aa22c5e30c25510e19e833f01c2039c1378d82a8830d0419d80db0baa095265cd443288207240dd833b288e497c28e8d3703fa00c465c866f288a361aa23d443067e0ceca239449890e0bf2a23d4411b3a34dca2181c90dd606ec37c833b1b0e19dc28d81fd006232e4a22c16902920b245235443a8820cfc19d812305fe0b446c34d9d9b460cfc19d803503fa146c6ce943f02460bfc32b8d86a87f1bac19f86f9067650fc33b5441a86a360c19f833b287a368c142827f1a6e361ca1fc16305f950f6a1a8d83067e0cec92f8d3704fa361ca1dc66f05fd50e601894378a3a07f2a1ac33d067e09c413784f7001e07f2a19c33f068250c6026820ca85f168c2e4524b8846492aa16c32b10cd50ae19a8681107550a63d687c2a70f07849c3542796a60c9c59852fd8bf24bf2a12c6810d79508e39181ef0856137aa10c6370cb1507e057937ea76b078c05393b509b550760ef941b829e1d8441684daa83305fc34c84a2a5db1c1c976541780e601c400f533fa67e0d3aa0ac16f0d020c3aa09c64d0579504638a940ca81f078c484540d83c6136aa05c63f025a0aa2a04c4b9033d501e093863708d9501625d933d864e4cf2a01c131003e09a415c540183b205c4256932aa33b0b4c8ce53ff85a6049431c82a88bbf))) (q (q (ReplayFast.packedGroup 6 0x1324266816118623a8472e839b07ea4eac25594830c19526e4008402a75713246194c3187ca00ac28791fb0fae213c3e88805088a038461845818ac615e42c08eae9c8f0b7ca2f4ca7814e4f8a2c0c4ed0ac6525c35083e50056119c28791fb0fa22014247844501c21f5c4278581186300bc0b08c310c2609e408e4c3182c2132426694828b03158ca4b86a107ca119c2478581099632fc1d083f518611a8623384c9099a391c72d86a10ca2195ca4d8df8800f123c1ae85730fea1cec404877b000e1112354c4cd099e14a42938d912592390a350ce5b08a6392c233850d091e17841ae8ca7097e528421f8445000e04a4a5185730fea1cec427877b0c1a148c29285270d421aa49d554a38af2395aa50c80510be183435a8e188e6b0d74a4780f30e69527e026807a9b4b13342678da5259239baa4ec0f904e9525e73b85630112119c754949708b6393c1ed850d23f61f6c3a383f50992133c744842f01860272a4dc1630915526626484cd0742122c0b08ce4a92f00ac22d8e4ea92b133426785290a4e524e6cd92c91cc9524601c84cd099e0e4a2b1c45d1ae235842b18d7aa91f123c6bb456381120f7c233850b0af2523c6b484551aaa00ac8fd87d10faa47442b1548f8af20d742b991d10fa2221c22c8d54a91b17c407c829904e9522e435883c8e6b202439a47318e621fcc6ff5489a5661982a43c8110ed54b8e09381df0e0e4b8c26b548585ce477aa41c651091552061ec8579100e20243f987d7077200041b9547f809e4962750c4cd099e4ec239bc7370fad38d61ed91fa9bdf14042264d2b9bde1f6a233cd2b1d42065c71a44658be209d21fdc46708ca0ff41fd9282815b02a4056872aa8fb13242658aaea8f71334265944ca8f3133426584cf07220e4c27d801307a551de28e9256a8eb0f948fd52cd82224b3430a54738de21ba43634aafa8e62abc25c8ab0a8e712b42598ab6847b02bc11e54718de21ba4a37c62d0d8951b60ec946ba8ae135aa34c715279f07949e7546783ae0d3aa31d32d069d5186388926128af4c2c2e554538342136a996d32d0f91514607c927c9b4f178c07383710fa21f5c3d08da6a89b0d9c39f543d849a0c12a19cd15259233e29d8c04f07254ea638386bea6c311bc1cf8660a6bf1a640bf831aa5630cb41938a68a4bb1c2433f93b0a49315e45bec51316f9483e95984d6a3d701649b051cb8e32483a74ec0e70bc60a14088925d04c93a660da935e9cf319d42b7457381120f7c2b94e6d84ca1e8ca21475989da11122f3c5e70bd60c3a3a1c7590e85399e40587a69cb31bd42ec4e518d1a127a722c08907c202726ffc0890af237fa720c527073e01041c343b78af20eda709c2ab0425381e34786c29bff0f841db4dfb855609ca6f7c75d0221379e1f3836e9bc7024c18d4ddf8c9e4ff26e9c4f509e6101c1ca8dcf80260f3a6e3c0890af20f848e583b69b8305ec18a4da7909e368e13283270c29367e6ab865c9afb4dac39e87c296cf075c5b34d7781e617ac2224d6d87b215e42cb4d5d800a09926abc7cd10e52f7e5ef84ad17c9352e39992049a83213c424477d84ca1ea43be4d3d83ba0d3a69bc70f0cba21cc3e6834e9a471c3c1a7404387c60dca004c1f30116010c0044d13891e1112678c0e7005a044492e826299ab058403e460f90be183a668ccc119e2341c0ca8d2299430cf419f8ca099830cf419f8295275132862f8829704e12f3e27e84f70add2df68fd91f10b252c8e1938b7a95bf0cfc19d81670cea0c0a421c5e123d520de128856c8ac7211c2b147df8af6223a2b9c48f0771158e1dc825d8966477212dc57b1b890856a268b23042a096c69494330046339a12dcb23286608542b1851f04b600940118cf124ae0874681425b842a158c28f825d00422c8c65780291966514c0fe825b24be330413c857b19da178c66583091a6d097610a8b23286609722b1c563004e008c686456399a200ac657425d9a5a008c67442158ac6085412dcdad19f6065c6e04215964650cc10a825b0ae60974668839f1c810976591943304ba08543ef845b1a251f7e1cf845b1da50976a268b23042a38cc665839f1c35096e0fa8b2306820cfc1078521041a00e4a29944d04b60f5410a86fd0dd615cc3ef85bf04a21764212841b108620dc1848e371c36341c285857b06b6021c2c9825d108920de19e833f06820cec4f28bbb16fa2b7c5e88bcf0b5221d492388328fbf2c8ca29943304b60d0419d82550186490c20e84270fbe20dc421ccff1ba6065c6f3483783ea0d04591833f041e1484106803904b60f5410a83091c6e386c683850b0af60d6c0438b7f0e820976395825d0efd1f7e19e833f06820cec5dd8b7d15be2f445e98bcf0e5f02bc9244573a89a34a4a268e33032e3a722b1d44d04b60f54591821506d250cc2b18e6719ce0e74a30886328a61f446e28deb1d5638cc69491cf288d158e591943304b60f5410a833f06820cec2878cd506de1f6c3a3820f09e6158c2df825501861cbc5bf8d2d0b82170c657821d0682096c1ea836f0fb61d1c19d85bf04aa030c5bf8d071a5a1f7c3288d0319422c8c12d83d50662518c69986b30ae51cbe67d8cbd1b5a08740c88da924ae34f22b1cb230a1e096c1ea8215286633541b787d5108e158c65e8dc71b5a08742718da90d66518c6e545638682) (ReplayFast.packedGroup 6 0x116c076414782ce00cca4f40a99b1200b42938529102e0afc652852509c2139c27484eb0a42133425f84cf0aa236943378d8d06e21f444028d952592496475080391862365c6c2947b052632ec0748445088649b43958171024e11bc0a38cad0152521a6cacd89005a138440b85270a5215446d2866f1b1a0dc43e887a1057e149427385211b26365494a8c311b2e37742f8829304e600541094d97805a0dc43e888050f42039c936826302860aa43da8451102a32ec23784429b2b0a8c1558ddd01ce098a6c6c5270a52205c1d0818d186115466c4802d0aa132ae01683710fa21e84073826327fe49b2652c4cd099e32ac9648ca48aa3138427385509b13151c2b145518aa2153c9694d3b9c3a4b246c64cd79bba4b246c24cbb899a133c6cb92c91cbd205e29485270fc2205c10e8c30902f205c6518c3a995b13242678b5f095a5252651c5290a4e52540c9877c992b147414b933a902f058440b4c45820e158a618c4cd099e335c9648cba902f11742a386e90992133437b867709151f8626684cf1bfa4b246c4477d899a133ca1946ad83c64712351c1f50a16513a2b1c6f10dd21b1c00c85631a4e34c435b8d0a8d433abc75486b71c7d158e0768019006a1bc426481c50996349c18d8cfd1a162f7c1848d0101f303e414a827509ee07f22a4c2d706ff053c98d834a81db006467a404581e617ac3be4019803234fc1bf84671ae20fa42bd8c3b0a1601146bf84591aaa00ac07691c10d6e353a022c3e90af607d42be86b11aaa113c6b4835f0a9100661bf804508b6119c28580190ac6370c6da835908a636fc44387d7109e1a842f086528d43497c6e646538d6218322b1c45b08ce114c2b1865308ba396a329c46708b6114c2b186a10a16194c2ed845d1d3617ac3968df1060e03e414a82748d43119c294852708ba3692329c3590af607d432945638af607d4285856306b215f4a4a8e930bc2194e97388868ac715ec0fa850b1c961aa42b18e4e8033116c233850b08a6117400c8db51c961aa47278e5b03ea15ec2b1c35f07d21ac42a4c5e124010066328850b075a00ac1f386a106de1f5442385491b86373432b8dab0536058c26584cf111e15d41e9801924f915261f3802b0ca615242b146a1899213341cd83a128f2122c0b08cd68a9315ec04383e70056142c26484bf0996133c8e0854906de1ab435186330fa21f6c3ea91cf0e8e211ca21822b16fe164c19a84b3097202942e08c7f275a4dfa2b1c6511d52526414f85628ca70f9c01584530ca215f474994990bc215222bec3590fbe47c444345638af6194428591c10a921a742ed92708a9315ec0fa850b06b20dbc3e887d50efe211c2a4859288bf0c245ef437f88ce35ec1bf850f0a1a117c72b437f88ce01146bd84531d2e37242be837f0996133c2b183cb0aea205c72b802b0fc207d432945639af61a8401585628d430f5423380451af615f4350836f0ac5205e7528dc90de21ba426481c50996497c9398eaf0d820a5418d8e391bda1cfe18486b517bd117e22f8eae8d431f5c4278d7b08a63a5c39f86a124be3abc2f086128d43117475786a10cae0a6c708473f9af609e4350925f1d5d1a863e884531d2e0d7c6e481f506fe132c26785e10efe15d41e98019006a04740b0816319d60874708465584f207f21bfc4cd099e14a4293837e8ca70d7c8e7877f1f8217ac2f083071bda5234757457da8f239ac1cd856388b6395a277c3ed1ac903b6076839b1ab512463ed874716fd11ae64a84ad19350ff68e88dfe87630e84431437f9cd64b246d0425d83ca1c541a792292585063626484cd02ce122a076c4cd099e0e841c9804f196d011623384cd099e158c0768d711ac209740228d5b25923a8469d821b196d01166bf8d711aaa143401594750fa247441ef8089008a0ee427784ed076a0d7426684cb07360ff41d88c450a1a00aca3a87d106fe063439543b1886a11820c6c1290a1a00aca3a87d7109e328c26684bf099635a41b3873f1a8603bc0c686370d4106362368817031a1dd2022cc3b0a1a00aca3a87d7109e1f443ee835d1946133425f84cb091e12446b483670e7e350c0fb85e31862194c32a877f0afa0ec441f8815195a11ac236839b008a0e1a656c4c9099a133c2568c7c9877133426785290a4e34ec9648d5a9863178c350c60d0b4b1ad46a7425d9afe09742334581895a315212ec50d089e35a42f085811ab6149c12e4581899a133c1c8852104bb001c2bc8d7a81db116ca4b856308ce114c35083590a1e00ac1f280ed04ba39cc73e85e123f61f442c0877f03ea36f22c0c4cd099e14a42938d952592397212ec3e508ce143c1ac8453011216942c088850fa21f548e888470772097474b45a587ca00ac2b987f123f516062298ce102c24c0c74140ed88a603b473985791d2d03c63af815281db13b4a4b85630d420f9401584670a1e12fc8fd87d10fb620143a38581195a39f46188cd907424eac222800501da03c461d85a5031a4d34062809ca69b4d342014c3b8996133c61d53ab87ca00ac28791fb0fa21f7426684cf2756390472e92c9043636529d5c3a1195a0f9425f93ab09920fd461953ab8b4a1a141f2802b0a1e47ec3eb884f09da12ac30686530caa20ec41f88292936068c26d4c318ac6160473e94970d420f9401584670a1e47ec3eb884f09da)) (q (ReplayFast.packedGroup 6 0xdfaa88c55b0d9d0dfe087832906fd1b3e16693d08cc709ac9c5465f8cc61b3c32f51859e6a46141d0915aaa1b1c1ca86550f85a24f42a86c4b509a5542e416882b10d6214432e86d5250937960928de4a6bb02bc096935c95972b2ca12535d86fa18fc9ae54fda9fa122aa84cd9320fd541e383939eaa0b4464885839b2205540e1959352aa03113c23a54ff8ac20eaaa7ec4471bbd5176a2e865ca9f71d443de54f98e1a136aa7bc26723d953d685c83a1214d53ce09e82bca9e3043c19793db097220b44158761246a05340d48c30a753074c38184b915964ea2a77c2f10ced53b67f086571fc953ae75f8fe107423f0aa74c04f08214d769ae8404a417482c0a947c189720cb4a0445c58e16156c2e287c12631539e09282d329964f42a72c10708c14e5e38593969b4b36948bb54e3824a4e7aa70c12729b5537e1339290a9bb049415354db86fa536631b846e9cc3077c73054d78e22136aa6ac71109a54e162ad9384a9a71ec4154413f835a101207bc0f7027d534631c82d30cc14e16388938509b54cc6998814ea99f1c549cf54cd81fe073aa65c07f02a55326388939ea24b1adc3599124a98f3d647a283e11d8553161949408a98714c41c554c187b20dcaa5fc13d05751f063e0885aa3273d648be839d2325032e8e180caa97b440c786839d221552ee3d682a8a973467c7f783db22f952de0eb94b5865a219aa59c81b0f8952c633a857082ab043c0a5415182aa06840a854af8352067226cc70709b152b63879394a957178c67854a985ce2a02a53d1271e260e848844aa395560df4551539583ba4e52025c04b08e9529638693eea947016410854a18cde0c12a14c70f03ba50a2a4fc34b2937355c3304f41824e04945d64f339e823d6c1cd8f32a933077c31c81250e1a136c41687610f6221ac153814f050a1972a4bc7030c121972a4ac00d002601eaa46c639024a4a0aa45c04d00960af2a44c70d290f077c26d5483a3e20dcaa3fc37d263211bc40787e4a8534ffca14834aa75f4ebc26d54798fa21f741c454758fd621baa27c1e527dd50fe31f943386fa11ba9a9c1e526a5505607b811ca2c70e7c1d09162a8134b0c91487cea6a71c549a987cea7fb120c21853f181fa11329f7d48909b54f4631c8660a75b4acc26d53aba91619829cbc5c50cc24e364358854a70b20bc42b85c4a3430f6c7dd4ff3a30246841ed8ff2a6ff178c91b536b824e4e7a9a6c5e301ce0992977c6b51ea94b96073877ca3eb0d648fa404586be011239ac1f70e6933de1458cf6a5a7077c9e8529d83be4a727ecc5831fb1470628991c09b2f07846cb46538a22194a421c28d108549261ec9248a54312ac977529583b25022937c1db27dd4966389938489b30c9426c4d8981fe362267ec1d919f930ee2568c3a9c6b00ac71a51cb867a472a925c02b28e935b62898d6ca48f0ce4937523183d24fc28e2c0af271946b60ba9396a31b0784993515d83c64a82897c3392461363614d8d8c9a03193c6805083864e505279bc1d726d5221e1ac8886910b0d6444247cf8e2a1f3a656c41919593cae05a924a9e4f1c7497243b18a1e0ec2115c0870af608aa741c3bf0172104273ec5170cda4ae2739c5330a6a1c0272ec5191b010a9e31c82a69c97135c3ff84049bcb01b416793fa9b7f13fc27c85689b7b015c1c94db58a760e526d7c053039d365e1a4924710e936566d78d951b2e0e7c8b94d959b2a3caa6d7cdaf1b2a3c9a6d7cd9722b936ae176820e9b4b46341cd91ac9b2f0e841ce91889b2b3d2c1cd8f369b270e841ce90829b1b497c92b851b287d36260e281c31b0b4bf413a4d3b899e02d40e74d1383ba053a680c45127f933f625684d6919b23342834cf99046201a66bccd707c60f6489f4cd7a2660f748974cbb9632029451145b38b66141a656c3bb2686137c0da81b9094a1bbc8eb4ca5814e16842024ca38b42518261dc171102d30c60ec819c902f07640cf47e18e1a4fe23bec5e304c51d6626484cb189a12e462841358e1a077c09a94068d5312ac54f458181d2344a149c0e901ce3792076c5f10c5d006600c85470ac6116468881911c3100663548019043a13a41cd850f0a8e158c01683710fa21e840768293192a1d646ea4293999e064465840ed81d217ac13e926d059e098a00cc54700321174076802d09d20e6c28783710fa21aa42c0835b05261e84054877d1baa38e46d785eb0d451df607487590bd60a041328309032233f23acc1911a0100662a38d05003206446fa46a988a234842a38019032238a2306c51d053a07f2149c2930de207142f882ab063609c22c0c5470aa3154400c8cf88ae7123c3ac85728aa3366c0c98cf8800f15e400344eb8c522d32274c5470ac613a40c8877c89d313342678d3a89cf00c4026816700f512fe14e94388153151c29085290a4e12fc618947f0ac614a429384bf186202a413c8521267650e427b8da505160a143f084eb1b2613861558273002a384a25fc5470ac6149c29484e91b4a12fc35483a1004e02a427084e7050a0dc43e887d7100a213c275947b197603a4222854f0c1a12cca4a44eb899a133c66b44e98a52149c2288cbb292a139c274845d187603a425f86a90742009c27083710fa22014222866f0992153c2c044e98a4e14a410e87e0897f151c25f40a98a8e02a435484bf9946) (q (ReplayFast.packedGroup 6 0x4cfc0675623826605a2b10c419082540f681e9048ac3f200409f561d8ab61982b0dc0790092013c20a5619a71a172ab0bc04f00f1526ea4d834eac2b16141e556138c421b22acdc70b2b3558460f48354ac1f18b4364560d8c461b22b05c70f279d4b0608392c0ac13159c2b28688ac0f20043ce40198032119ab02c5370ad951b6388946ca07b40d41cd903c97cb0b841648a60977f2efc1938c0e978b2f945e256038e221c1c6145601984a12cc60c55ff991e12cc64d55fd98ae0cb45fa555f8abe171a421c5111085550e386955e8be30a5c2f854dd8e16550aa28c29528a152fe16994dc8cc7192433154a38c9e52fa5d2c54329450fee26383fa82430494090404b809e012a5c2cba5170a30125d2c2c905c62e925c2c2d117095686ad094d6973b2e7416882e317052e765ce82c917f136d62058db4abf715742b095f998a612b462755f1abf257c460255f985c60b9c53b55f7a236440e7d283e7220557d638684d6abe707bc26f449189220dba970c1df25c157c61708a9cabdf003c00a807aabdb088c3c187c69d3b0c2474e55eb895a2fcaaf4c1532bcf4c6c1a455e5809a56daaf1c4bd2bc3208c3ea55df8126126c0c042cd8ac20b32aeec2e31569517e385945eab97075cae1525183de10849284bb5ab960b241718bb48a7b14f41074b89824e2e22aedcb8d059e29faaeccb8f059e2a02986c711261a1722ae1d5c32ac1575e29995d58a3615b2845c06d15013b5e77c82191dad3ace76182191d653b9e8458f5904323b9a845c21d042e422aae9c3e7279557467829065a0ca086c87d55cfab864d12ae6ceb507423e82ae5cc2305a22e32ae4c06d02a5571e75d839b1d8546561d0839d232957162b0855f1571570e9919596a897023ca2555c183da0d52adfc047251156f609792baab77145493655b9909e1e3aadbc53d042156d642795b38bc21852ad8c3031bbe122aad7c2e317d951ae388946aa0d341a410e8217210941a688c821b20d156b65f682e1150d56ae88c906904363c32ad4d1031e1a0e8488c55a78ac2157c63b54f5a9ea3bd2ad2cf1b22920e848984735811e1cd2678c2a519e148de0169236a4a7107492955a38a2649b29e5c57b010e4f2c04e553183ae54c2ad0c71128ad4cb6389932d268d567e3ff941eab3b046c94f5501aa02122aa98c1d92a61355e3878d57069d566ea6b855b28ad252e2ad85ca921f243c4a5559982e212b461855618e260d3a487d56105ca243aacbc7130b914c2e98585c69fa30e747e853a38e224e8a9aac1e50e2a4d52acac6230ced564e9919344ab2306dc0e380de97cb0cb418f8be48897112c245558f8cfe05c42598494ab1b13dc13a47bfa7b61efc8cc494b9296235a5f5c32d063e2faa6cfcd9f2729562e38693ad0fc14caeabe89fca2db06fc0e38095025d22260f1932a87af0f5c8b4888907d20f948b65589864a2ef2995c09b096e4caaac3c42507ed355e6ab865eab0b27f419789c8a53b05c494e558380d20542a65c12729964fe2a3fc0690ab618dc093947eab03131431b9282aaff041c0a7557d865a0c9c4f1557b8b1e5092aafc70f2abd1dce1978772aaf3182438181e105b250b46ab93f8aaef10640d2557585b24e52ab9c1e509b5032e06584d6aae31c3431b93eeaac7558c53a556faade55c44fd82df134955c616b82d9136955be09189c905ca267aab6c83b0d3e1962a92c6ef0dea527e133952506310b3631c82cd293d530e02394c29c971c1c725556b83c65292a27c70f289d55a6196832913b10e3e1c7805aaacf542c62d556583ae0ca4a4f556385be2ce2ab0c90f059a2302aafc7031849252e4a582cb123d55761f28fd6aab70c8c5e4555986462eea565c4b91595555e1338dc0aaa7554c893555586fa2ffaaa9cfa907ce441a9d7d3af07514e162c79384aaa31c3c1a54bc5978a0c9c612554f8f820c7c5ed554d8dde1b9ca37554b8f822aea1ccc53b073155261ed903aaa8f163c9505545816a1042aa1c70d0e1e3082aa0c4ad1839527e387949eaa7f02cc02d553d97ee31641728a8caa7718dc31c8bacaa7314ec1c85537816604e402d552989e654a2a9ac281218d54ce6148327178d430687f9017050a4302224c6f508ea11241b385b2a36f12b460f4b97824e04945cb48f991f246dc09182e5117d23e647c894b05be2312a98c1d314fd0dfe093837eaa5f0b9416c8a48aa5b1bbc37386c6aa571c3c3898c58aa5313d42de5277a4ee49c24ebc1d706524e544eb8198a8a7156c7a99191a3220e748bc45f18be249c23fec37d080a1ff43fd88111052514ca19413f8c6e0df409f846eaa4f04b49944a3986fa28e2a92c1bf0571219e17288668ee719fc25981710ee54ca6256817123994a5625c93292529548e9c6865e8893112423a490f918a0b4c48755219aae1f3aa8fc20128154e3e1be938f09b55476299856ca71f1ffc9c754c584023b929cac1d706520d2a331c2eb0cc54d8616c94c490cf049c31b81dd0e1e0cb443393950f8e204443593608ee706743b99284aa370b5c091551985720adc09c8210a95f1c1c08784b9295d542e381950aaa2f041c0cd550b83b2542aa8ac2670631544e959865eaa170cbca8554af83a6135c416882b0ec248d4a57814eaa1712e4304950b09ad16ce2db85b2a5c34b840a651a1a286468489b437f83ba) (ReplayFast.packedGroup 6 0x4fea5f4d533063e0cb45f4461f89ea515230cc6190c3e141a192ca85064a29a25e5c32f1795381e38e8e06887710ec7f04b71910e00ac5b8520b805a0dba03ac03100e935761848d5d0459475e093920b29b10e662d88398884702d42d8842323ad4c9605393250ffe58eaa54c2d116494da69b494d6a7ef535c41687e927ed4c762af87112639524e0f194f8a923193ca79545783d2588a9f7c51b24ad4f76009800d00f14f662038dbca6bb10bc128842ca1b30f9c98483e921b14d462038058a68f3a8412a532f8baa15c26e9cdd3080e0de4005800d26a20e52985c40707294c261ea969ea3a7191cb1f51c78c6e587235fc32f0c121afa8b9c31f268d3aa62cb91c724e93a960b78327033d3a8639091d29d270b2c9ee465586121cb20d1c51b0ca9034e97e8276819b03340d180d29d131c2c3e387c910d6215cb1986609cef0cdc09287748c0f181c2c586b89ccb06fc18c4b678e1205c42598b669ca7135c98484969c9f0c7c9a3816f27b138c638695269c2f085c10d86609bef1c14abd4de9a61649826ebc783044936c617192249b1b168c6a8c71128ae58ea686c4fb0a0209d4a8c4ca985b60b9c09148c99192007a5bdc55d0445295652a951b1539295616c82e514951e960a881dd14a91e3e47d812311fe5384480426381e6098a21dd17307ce46aa1a3c6f52bca0aea07bc0f7039d0d16289850f0a2a46ca198c2e3295109ee55c82e1184d098619f8137299a097e32382b8846b37a46eb8d8d1952085419e8331067e0cec6a88df7054a343421d8e171ca636c45bd827b288e0d141a3823504661e3c3d2825f04c203bc07585e90bca4a0a6c6ce311aa3385c6c68d5103223432718ce311bd2375c21dc43b1c2d37a66688de91c2d38c66fb833d067e0d0419d8acf05922b726f4ccc1032235426e1c3271779366e336932e9b1307740f089b09a4f04cc19f870126ea0af417583131b1133962d4935c853f1c342b082d104024f449f78869034252ea114c57b0b2d02067448d9b1c9e0a7c23380812d1e3a8467240819d12366c727829f0ac600b423380a90a1e0d641b882290fa2020400c8ea91d26370c3518ea481030f546cd8e4f0996133c6f48081079a39dc1ed8d2684533a246cd8e4f053e119c2878563005a0dbc3e887d5108e08a26f4cd9b1c9e0a7c2b1802d1bd20d640f9872b2922011c7324229a39e366c727829f08ce143c6e18d271d4a510c11582290b2e0c9c7184d7183ea021c395429f9b36393c14f932119ca009cb4794930a360d646e18d271d4a07d404383e70a26218c3e8872b1bd249546b8429f9b36393c6e18d271d4a0f9c28988870af65a843ea8d71108e0a7c2cb8ea90d6638c26cdd69f07aa0fb46938e771d4a0d7404485792d46119c6cd80292d29366eb4b96991cca144474996a51b3614c4adf8de92d295a96288851f0a724ae4939856d0ca209e42df86131a82164a3a1c743022156fe0f995bead47349c2a385632d430644718569f8a3e5a7601b8378ad3709e49395699899a133c0be4ea187363a84732569788b23aa2b4ac45b1ae15a4e0068378ad232dc44315493899a133c01f804129255a3e26684cf07420e74233817d1cc937a607480e71bd13a4e2f185e11bd337a4a3d8e92ad1b1784222568b897207649765229ac7648a4ab04779814a1de20bec537072105e60be8178ad132a2c0878b4cad0f0ba4934568582fe1a6418c51d385f6474a441c8830f9a0b1ab41c5371b0d5a0615f923cacff0bec12a417982f2007ab3ec245161959ee2d8951cacf3103c20886f50d2b071c23a44a782fe129a348c6910d2a141a925c515249559de05a8414aceb09145d25673889e347a405c80b10c959c638f85d8acdf013c03d566d8066585a8fac3830fba47d2b35c4531af10ed626384c3076959a668f845319e5599e018807aa3df15e48f756658bc2130c262843e99f3130c26285e1097a33e421f44bd8986130425e52f3898613142f092f306e512f635884bca5e74bcc21f43b3898e130c2bc83b28707131c2628382876b02241da4173898613140748440811b473c046822d02e61caa131c5eb04c5598e2bc83b8a623535c988846e8b231acc2888590ac0f02bcb035661a67613cc9b9565f8062013403c565d84024f4410f878910e5521619f86470e01150e0ed80672909016602c8542acb7159c2b28506acb3191433b56578e4616c426f81b90829428e85190a9073e3bbab2aca4900ce272a2a1c5430729594e036806b133d17de27d84f50add17ce2fb85f30e0159460e981d513510d36381868123320d3435d45ef950e019c4ff45ed8bde17b4380536383c24d8a97dc0af25f5593e1969598ac9b252c36d8660ac971c4c9e756498c8619042835647869e06b43e396458ec24f82b21c37b27d94cfe0f0933ea71b4e344a5564185f215c2b1fc2f326e9478672291e11bfd58f60f08067267f4cfc06854d9824e536298ed31d24654f860ed93e0a6374c6cab0563b8e225032b1cc68d2c6f1c5c36056358e165034416882f10d6215c32c96338db6172ab18c42907e558be2d180a527ad58b61c895390a7e1c02b15c55b2a46252ab14c0530725589e2d1894aac33156c2d196192841252e385894aac0f16a4a0f9607047d1b8626383390b521b8411f561f8b421c2c2ad85cb10aa216c408961eac4b))))) (q (q (q (ReplayFast.packedGroup 6 0x4acb2796fe8257235c095832d2dfd04ae38381d9252a00a4044812a88870d841b28367094e230c230832702de041c0ce438189721c1c0ec84d7105648d4414881904f219fc0b89227092a35ac04c80970256593c4018933117a4efc12788d48257224425c870703b2135c415885106ae03a40c881112d161af48ff87550eae18042bc88050efe1cac42384430c6a04ac1c0931123f935ae25c870703b2135c415923502e21234a00819b065a200c6b58932a08712e438381d909ae20ac91a836106ca0d9c821889f125e026c46184a7119e05c4a8b8460a08707641b1904311965a5c79588bd118e23542d19384a08712e438381d909ae20ac4289235105220643fd836506ce5b9446784a711860c9c75293651bee0f8446a941f049622f281fc761105a5222803d4e5029d24d646c81851336077c022836106ce11840839489105a1d8435cc2e7029d06161b18367024e0494b634045808a266c46c85ff0d7221c417381848d7320c4a4441858e1a0d8c1b3865d0fc218e4b6340458bfe0114401818506ca0d9c19687c12d160b9433c867f093e233a0c2c36506ce0cb4b4586790cfe127c4c64045808a17fc268836506ce1ae424f8935030a24cc0ec92c3105620d442887cd200e263419696e0a00f0cb4a5a96e105ca233a222c36306ce23746ef88e4830b0d9c1b2849f0bfe11146b58707030a093494b900703be135c4168761207e23b445082e700ce054a81fc33903be135c416886b0bfe4a5c80391cd013e029405788b9115e0b9c32f968f0aba22da803c10702864aaa6b5c707119e22f467e81d903220934417937d113d1ae638385ff09a219e435c93a7126a5a2c6b588cf117a33f40ec832d032220bc499874f049a4c9c44f4d6b8bfe19e4b45870703be135c417874f065a06444998d6b11da093495488b9014a03226b5c2e7053a3e9a35cc1b50dc619e42ff968b0d720cb449946b9853a48f2297c315062e06d4371923c888b0d841b283672d1619e433f867b093e263446793a9021244cc89f914f29021112295c97f1bbe2462022c45d008a12e481440458bfe1344a2e8935200e0c1c1b1903f06ca410c1b0903706ce413438385ff0982076426b882d105220ac4358851008a1ae436a867f131a197417388ce808b35ac13c86a50af2144c14b901303ee0114295852f1075401e1b084d1126a40dc38385ff2d02230c49481df02e233f4415923510a2401c0cd872d2df15a062688935200e0c242f89012a8bb0d8c1b28367094e4e9c24f81b5037e1bb43718475064e1c1c49688c3124e18dc09381df065a5174b408932ae03200c45e56b5926607a440188ed2a3e5ad448f551f8586547ab7fc24d12652d9e1968b6681e717ac07956fd86c60d94b7dc42d086602d605a8416adf31ae4b7bc6810cfe24a2b7ac3330672200c47456f39312129c49556f18e26172ab77c5a10b465bb64bb969711d15bae17a9268add30d8cb1f8f2b083622d404d896aadcf200c4998ea111d95b961d79226adbb0afcb6e56e383ae05c40ce56e18cfe1c2435d56df86660ce440188daa433486484148f1838a1c023d1c8f11bbe240215bc647056d03ce079830904ca1e8c93a4e35a3a21f4471a55b5ab6a2122b6ed23d121d5b6e1278932966f0cb459b56d98e0e4ca2b6bc57907b2164a732c267056e0ad43768e64adab07743878b50ada709444b156d18b4616844bd96cfad2e23b2b66c5130b2647c4431494789f200444a381fcad9707741709560ad93377c4c256c79242377c4c356c5917a467446e56c3866e0ce446e46958d2a105ab60c1e3019d58fe1b183652c7d4f960f193e509ad5afe20e9544ad7b0d841b283d6881f0d8c1b285b1083e103a4c7c4212a8924d649a898e9007091440156bb86c20d941fa493386c20d941fa83d712654bde38592f6ad731d3c41784d6a5ef029c2d0855d25ed5ade0f496b585de0d52491c36506ce248c2538956ad670d8c1b38125024e5ac648d96af9bbe2602b56c83f0c7218dc4528ddf11615aae0da923cad4f5a9c4c98711132d5a9e385870d13215a864cc897d133623644c3947f12cd200e1218802931f2654256898ea84b557c0359306929f1d44068494785ee49a24a0c70b0aba150a49dd3db09b24d2249ac4b309722622497c09b1d49200e1238802918b1094454c36106ca0fba401d697126a251c2d088a9014e200c4a7870512765a844a088c527ae24ba9b2c327284924ee9b288a89007200c728893a90075a9c454880326cb01ac4974803928e5a5c49a80a72d4a2504b55936510061d4c06888c583b6121446256ab928e13e427f8367125e15b42af8f532d53123c7a856a7802e004403c56a583c603443a7882f2c7539461b283671ca15a8e04d86acad2f16ecb4b56a1814e078c068874f105e4f6ab4bc36306ca02fc20b5695a2420e84787568f86c60d942d88416ac7f16c42075633a2f23cb48b0c39f22c1587619092bc85334a4434782990d891b2e05f86caabcb099c12f52cb8c8e0adc9659518ab7f05bc0ec870d19fa20b4414882b10d61edc91a9221033a09f414293f8aaf7163c9864b3786522cdaa99c2e705c62a12a93c66b0e5151d6a3a83a8aa370b649a954f98a7e193c6c3429f8c720a7aa79c7110ab64ebaa66c561275d52ee04983d29ba70fb46e9449989321182a2ac12505a6) (ReplayFast.packedGroup 6 0x6843d1c50509f2011431788ba83431e3c23d84850f4623bc0d088032a1623a20d0c6090e060cac0d0969711ca23a4a9093f88343540c449898112ba25dca4b887110e620543e694db034250b2477c8ed1326540c40147a385ba23b416a88028f1f011409196df0e061e8c477878f08f612144808905098a23cc46d9697100623fc0f284db105220ec2d08247120d23ce23d8901098a23ec242890511de1e8c38196df06c60d9425c81d9121a135c47f88291076166c2d18897082e241c451809f0eae4f9c47e478f808a048c38188bf0f1e200c49988db117e23ec126824f1146241c0ed962e91df0d941b386810cfe23cc2538902912f0d8c2d185a9120e3cac47f47a386c60d9c31b86390f451e3e022812305ca1e3c3e089048f1f011409182e50e06141427c862f08ee23ec48088970ebe1d9440788710f1e471c2078906912f0d841b3846108ee041c44b8900917700741b0801106ce04742304897824e344a2e2c50509f2140c27f836306ce18dc31c88cd1bbe23021a3cca911ae0b7445f4045808a121444b8967112e266c022847b130e18dc2e2870d023615840ec88e3057e0b8c16888031266248447781e90266515c45d834712fa24362d4938e91c70764ab848bb8ac2005c00888bb00f255ac8ec82d112410d1e1b183652d2e108c4339545068e5bf246cc55f2da2172a44bc5c50e0e011423d81d90972135c4168829105e1ec4435924510ae225c196880312664b1c0f482f5247a1b9439293751006236447188e111ca23ac46e82d1238d238e471896322e22442471c5612466543c48e48d992ca5b9c97f8996912f011423d85c5112e0d8408d88c386ce118244bc4b90e0e076426b882d10d60d941b385ff25da19e4340867f093e248c4bf898d0ac250823f5c2e30f811716022847b1302265408d895d098a264c44987032dea13e427f856f0ac2225c4c896ef118622d446c805d11c625dc98c85c50fca1fac437956c91c70d8c1b280db2a8923660f396ef0ac2224c381836106c636548ec891b025a0b448e3939710e2163c40a896b29b610744bb48c3adde07541c093d6912f25742b08363112e230c45a806b1e7a0df44bb96e91d85230e1b281e7084647644bb891b19ca092c474489792ba158400b801106c60d940b38079084625dc1be910f05c62256129893291270d8c1b386370c725ac2409c8b912f60294b67452b86c20d8c1b3852b0dbe0df4409883f112a01a445b8893117122561b0836306ce235c46a88938ab6514c247918e907f0d8c1b38f3b091e3ce2409c8b31316233ca3f898c8dbf141427c850306c213fc1b18367119a2614458898312fe01a42ad96a928a514ae28284f90a0613fc1b2822706fa23344c288b1130601a42ad8f44844f0d841b183652309061603480a703b6049ca6d9333102501160228227132a23640e981852d7a25c20c2c99b11b214ac45d88c5030a106423b96a0830b14ac4628999117606140d2893305ca55843e3964512cd14ae21388a8844f0114b5e822711a2264c4b5883f116a1b7c474886712ee02bc2d4852a90cf0d8c1b296be8dbf20fc45a870303a65acc44b835706c60d941b39697100625dc19682e50dbe131c3e387cb0f861f143b087710fda21446898109021a092c4c896ef0a5606ac056874110ce2624253849f12564e9c376942b037e11d431b898090cf12cc91393d31c8a067a41fd6b3070214acb7789910eae25dc2d488e910060cb417294ad00d225723abc41b2c7d1b7e17294b68a571c0c0e996b32dea0d8c1b283670a5626249d3849f02d606fc376867908ea56044c0452b8e06074cb5996f506c60d9c261867f02e206cca46883f123618dcb574381814e0294b764227ad7a0d841b2847707ea007400b801b002225bc464895112d21c0c0e98867100624cc471824d049e22b4b17896c82570d0c40188df05d2243410093fe808b04ac49a804507021b7c401893309721c1c0ec84d710521edc260827906ae1d5c4c6889511ce0ce42958107021a224cb7b8929064e420c8cc816f2d16178c11381210e7a093405288b2912712e438381d909ae20b443587b10ec2224c48c93ff28aa086ca68489385d2099c150452b89721c1c0ec84d7105a1d841b1836705ce053c97181250a55224619392be8eaf12e438381d909ae20ac91a836106c60d941b384a708c24e9c24f810702d606d40df86ed0dc6067423a8327124e48f415f92e28dbf12e438381d909ae20ac91a836106ca0d9c3e082e5131a129c49692c108c10e061b0836729ca0e02221c24d117110e60ec84d7106a13041b18367239a39dc09396c9123d0e0625c870703b2135c41592352c9e200c499838111da093445c93bf049e265a1c0c4b90e0e076426b882b246a593c49988030cfe20b43b083810872110c09282d3029d110e0ec84d711ba4efc127891c88731c1c25c817103b2135c41592352c9e200c33f89330702066c04c88291032489c044849510a220b4408876106ae0d8c1b382a31bbe093c221812729b210dc21c814d00be03148e683390dbe224c4759461261a1ce430385270af21dea221c983277e11121c0c381049a093c45b43818e0e135c41884c106c60d9c12688a10672168cb56412b926a12e438381d909ae20ac91a88291032011413c88d72086110c467867f02e2489c1c08495113e)) (q (ReplayFast.packedGroup 6 0x1dc462897300d225a41d78f431e520f8c7a3414f8a0613fc07b8045090a13e42828477119a2554728897f130636fc2ad814f16f205ac00b836100220d9403b939d084225a44b983af233655748b5416b808a121423b89551b7e053c5bc8e5112fe0d841b2816b273a10844b48973075e089c7a2839d22d505ae1b288b10dbe01a47a2414f802e0d84008836303de13743ab413f81ee01141b18367112626046ef847b12362344169813f02d65a9c4c8814f0eca21c42ae8660829f11ec46881d306c60d9c6ef891b024a01141b0814f020e043c482862d08c105ae0b581dd112905ae1b2842312ee0b4c0928e511312130cb7a816b049623a4057818582e21cf20b5c7c30f4624ac1298933063e554209fc47b11a20d8c1b38ddf12360b4c0928e51131222d40ed813f0ebe49bc4ae413f89860a6207bc0f7027e12141b0836507ea0f5c4b5413f86c20d941fa813f02d6011472888b306c20d9445684a922d105aeb5d81e3008a03dc0d0836106ca0f5c47e878f05b20afcb088932827f03dc242813f12ba04fc02280f7090a0d841b396ff02d60614482416b85b218dc2b09564827f03dc02281a1068e5bfc3869573106a1f34728813f2aea240a09fc70d2ae620a43fd882d102212b49b0835511b65a5c47f813f02d616841d7890711fa10a4454435583ca1c341b18897121a23fc795959b120d0d2e19184ad2b7d0d1e0d08e5111f6255c25693612dfd05ae41487fb105a20440b541a186c20d9c0c2c62d023611820b5d4db06fa06b420040b586c60d9405a40f788c603dc2454135848a22f207bc46301ee011400e801700360d84008836506960f5c464412b8e1a33f207bc04506c20d9c09381850c5a074c07b875f08c2041c35c40f7808a394407b81d3030a049c26287ad101e04ac09a89752d2e239c19c873d02d605bc49494df2522246412b82d3054d04d60938e5129b6255a095c04501ee061404f8e5106c60d944ab94e112ea553420b40f7808a061431681270c6e13141b18365026a04ac0d081d301ee0ccc38782e5295a054c8eb875f0ec20a6438d954d0d8a19e4347883d02e21cf404f83ff082e0c7c49240f783a618b4093836106ce03dc3af94e5029903de499871d0676200c0e9862d024e13142318e51003a005c00d836106ce1eb407b8299adea22d40b883810e790686095804503425bfc09396d4825704d40c2804505321d7c3b087c702560684b7f870f1a7904ae0e9812b0e1e0b941a7412b83a61eb43168127098a118c728801d002e006c1b08367100624cc19d871d06aa03de26481f124d2118436282e90d1e5b0c0c0812b01ee05d49894299826a01140c2862d024e0d841b3834703a60a64499835524d2118415f957e853318b41b0836705ca0a621aac06711690d1e02281850c5a049c1b0836703425bfc14cd4e51a2504d602281850c5a049c1b0836703be04d481f900703430afc17295c1126504d60c2804503be1c34316812706c60d940d08107291204d4a0d882d10520afc1728761102220640b884ad22f6200c499814d29b21c741aa81b503721b1414c86790dde216420b834726520fec06288ae868f0cd419c88de834318b41b088c2830b0684008801d023a061448283470f9d0616022836106ca0d9c38d8e51120611842ff88fb030a228ca11939d2be6241c6df88fd0842156c25888ff075e466a0c2c18511fe5a5c20788db0a96241a3e7c12706c20d9c38681df2b16506c2ff94e48f1f562c295c5ff0d9109261be83af22b6460c1f19186834306840228279003a0d840088367023a11842ff82488697231c728801706c200441b1939d118a01dc6df852b0f1e3652124c8c70492234472888cf0c6e118c00e801700360d840088365069612c4464939d118a01dc6df852b07de1e3e20c88ca869709e41a3834b12661c3c6cf434b918e005c27c836109fe00441b1824d00ee093c2b7945311a9092672888cf04f21c3467e882d10d60d1c3f041a1824e0b7c31b81a112661c3c0ee834b0f1e09223d1c71927891e3e16f876110d6053c146865c8697077438782df06c20d9c1a585490f8e041c43584a7894e19723abc0771b29152e38596188343043c13c8011003a04740d044a78bfe11820d0c24d03a60d0c40182df06c20d9c12784610bfe517c47588b712c602949ea40458a0a13e4022862f117601140d0890b13360b7423d8987090a26544b3856111c506863c781a104621e8c23d848511de152c3188757130a18fc48f84a7131a12ac3e7893306564af23abc63108f618dc31c891727b620d43e6875712661f3e17792c726e91d5e19582d90f9d152e3c781a10f4611ec24288ef0a96240443885c990624f6a2a5c78f03421e8c23d848511de1c1c4c289650a9616a405787fc8a971e3c0d087a308f61214477896527b620bc42b874f1132248c38384c106ae25ec2e488b91026078c2a589970eae4f9c4b744a786ca0d9c25384d91259152e92283390b464994919942f107650ac06794430af6154c2a5867b0f2517261b183652a8a219c795896f2dfa265c2c7859b0b91248e3c781a10f4611ec24288ef10524f6a479c9110ab62472477c339132626044498703098a23cc477886912030b74a4b48f393260d8cb7785a9132225dc79588b52af25b6a477c36506ce20eca15867f2de5205603d8d948343) (q (ReplayFast.packedGroup 6 0xd8c783854b1e11140e4638955024e154a224d29706c60d9c6ef81350a0a13e428184ff023e071cb478553119a227c46588c700d611222a9c1dd0aa6155e03680671155154e09a836106c63c1c78481530ec61d3c2a58953244622aa2a5c39b1e1a175478844d380da533a253c4831169124e09a94ce88930df478444459e120e6c7884443826a0d8c211c39d0742443a0d0c01b12661c8440181a087ff06dc91e41358036121c222844307fe0afc00d801709f20d8427f801106c601ec16a82c9117e230432383fb0c5211242b68423026a19dc6ca80d72379112622283ff07f6234438a81e50a0613fc27c850506c60d9c16488c11bbe233422184492c7e232c123890d1179112600d83ff088a0b24460864705aa22fc31482bf0e3e175433b4445adb624cc00d8439049a251c211444387fe231c21cc487003510be45581e10e2a136c99a882f12a61d3cb4b882111c1108e1ff88d1113e2354b1d81e30e2220bc9df8857117a5a5c46593350b424c0209ac3ff11a2232c46a871503ca1684a6b8829105e491442b85cb04324bec09a440f8e4207b491e44018e2e56521ffc3ff258e0afc00d82e112661c8412782cf128e48f40e981b7030a2374488891b263a24721ffc2e110050fee241801a86ab0e84856434789062572199d1c3104109261b18365131d089e19692bc83df0ccc0b88d7c834348f40db92c7030b191c15d414f8ab6363209fcff31fb645bc1f08fca80ef335c8d0404583ba558200ecf2d1e760e6c7a9401b808a394400d898d0986007446b814f1172076c03b880311da0ce4052813f132611dc4b2898500d2049c06881850e9104fe268813f2d4e01dcb6d413f8036007446b814f1172076c26d801b029e22e4417874f2d7625bc04d801b029e22e403b880311da029400e88d703b6033a03bc01b029e22e400e88d7008a39444c683330342264c38a807712f6029c09f4077803606844c98715003a235c0a788b903b65a5c47684db0036053c45c81a113261c54022807703de1a3c1a1801d11ae076c41a93bf0f9a265c912920d0c5a23e20d0c04500ee4f1c0f740778036007446b814f1172076c03b897b2d2e23b40d08993081e265c4b2934500d21f2c3a888208343053c00d80771026068203bc01b029e22e405380770342264a03bc01b029e22e400e88d7008a39444c6801700220d8c1b28477130a259403b806906fa20fc79a41a186660d0c00d801d11ae0114728898d06c60d9c38a9353121e377c94e8984829f006c0d0814f132507be1a1801b1ff5068600d80451ca226341b0836306ca1c6c9ce95f3084211dc4b7896512f609244c2414f849a24cc38a9573106a1f3400e8877244904fe0b884ad087103de0879598803b006c00e89330886006c00e880311da029402284851326078c4998f270246259423d89852d6a01ac4a787b4803b006c242899312ca1c54ab9882f0e9e007445c80f700d6091c41088ec81ef006c00e88b9008a12144c989650e2a55cc41788570e9e079423d89850d3a265c6df96d1264a565c2e588130aa603440678dc700ba0e7c113401d803612144c9871512ca55cc417885711b209444cb401b803611ec0a7813f01ee011400e81a11162524c41a87cd1b625adc49941a1829e04fcb7f816b85c6582a00ec0f7029e04fc00d847b12aa245c31c8561053e0b44472944f1005006e0a7813f01ee0114728869d06c60d941b3816b1bbe068400e801b291220a43fd834707f6108c21481ef06aa5224416886b0f621c341b0836306ce0b4c31c949929a252fc32e8557073e0e842f1861522be217c4028d8e87f75224416886b06c60d9c6ef870d06c20fec09282d3283a041c31c84a687f7244403488a4868f011407b814f027e0d8c1b3816b1bbe068400e801b291220bc3a7919d068e22941fd96972d8a2084b6d43fb86c20d941fa842e868f39448ce8919291220a43fd8365084610a41a3435592320d1e48a8913238a0914222401b808a39440a7813f06c60d9c0b58ddf0342007400d889f0b8a230446382998ac20b44ab5401b86ca108c214801b0ac207ba00ec4f909fe15bc14c401b8e1a007400b801b0022233c46088cb119212a4269882d105221ac3fd86cf238a5c0214cc14f06c605ac1b38ddf027e005c1b0801106c620540f7c8c703de52220d0c36306ce05ac6ef814f027e01141b28dbf034259e43868e51003a005c00d80110532522426988cf095222a446442998e1a1304728836106c60d941b3882d10521d840f78d9500ba0a6446788c10b8a235446583370ab616848d19197092620ea14cce5106ca0d9ca2a891911e6468c8cb848f234907be416886b0e1a231c48886391cc2385c8ce41a186c60d9c0b58ddf029e04fc3868045053224cc38e81a108620d1c1aa83fb105a21ac0f785ff0d8a0d8c1b283670dda1bbc34a43fba912524c44f43558e3a5b721a3c4f906c60d940db81b90892105a14cc36306ce05ac6ef814f027e0d0c487836306ce377c38683612ae620b443581ef0bfe1184083829911822354a8888c6853307941b183671bbe1c34a0d811f024a11d44798631289d07be32e865f0c7223ca0d0c36306ce05ac6ef814f027e1c341268933121e4f3a0b5c48b029f03dc0228e510a0a005c27c850306c213fc0088365090a11dc4bf8955119a053ca11840f1162) (ReplayFast.packedGroup 6 0x132426588d118ea12cc63648d1895a12e463746fb899e132c37d83cb11a91bee37d86f111a2161a46ac8d51a620f7c73d48d587d20f7468c48d189ea132c26783cd2d26234472b83e91a2123461f183e51a61233e15d82bd05d609d2202c70727410ffe1748405293e0ae437183fe8c4f1c841ff825e8c37189c30d8506919b178c28886b30af6185442f91cf0f423572465c0b9017a0452464c51507c61ac439b83728a93049c2a4465d82e21972463c7110b9523160ea84bb125d230e2d1801a80af015c6d748c1813648ea45fc17f0d32545245ec1ff252614e400c48bb8e3a48e245cc0bd003d22de0b881d91ca51f8e0f192ea81db03b43448b60870f1f8c1c348b58a7214dc02d801e916730245768b8d19ca3042458c6f50dce19da457c4b52af522b60ed8069260e252a30cc5390ad9004600886188d2300443484179802205e2455c0112c1122a60089648914b00449c848a3802256f2450c01122d916ce00885b2913f0044a0b48998022500a08ac0110229225e0089280912b004495b48938022496a344c0110d1104c60088130825f0044097401f8022007a283c0110a0d21de35884e28ca71f7c6a0865290e34d249ed4867824e205241fc55d1d1120f6289806e9067126c230481583ba57a2409c1c311e11ae60ec86b886cf0b8c1b348038b465bc214cc63905311ff638591c68fef077c98e47e183ca48a23e7c0a726c50dfe387837e8f6b0bb4af2478f8e2a55ca3c0c2ef28ad1d960f28d888eaf107cb2b46df8e2a580a05dc01101751b3e19b948c8197078c06546b98e0e2b2a34bc1d929e104860fb812086ff0b941bf4695865e52ba165c2cb285119ae86c8f928193019c064465d89664f7a322c1e30b8b1c449df963a8b6b080489787810445155e2ae85ca8aa71c442d092f5281d152e0b788888a0b029c99f45038abe13fe0ee82e1003513e60538438894f0784ab0449385c6157400d448185c258f223ac10f00ce0542224c7cb10625032221c5b5048110e6387933e86cf15741b3442f83a6420c25c87bd10624f02202c6ed0dca5aac18c43fb86fa1fec40784050db650ca199c33328210e0623891ea86cf07941b2c5a100350d8e332866b0e010d8662b84b318990d5e8f594f926e90d1e321854484a700cc03c424b80221a4c34b965a84930c9c5a442059f66451c0c99026834307640eb81d513ed04d625c86bc816b075c1a4401b8e26518a00bc0171e2a0e7c89a4017873a0e6c79040118022006c1a3801b0906068400b8011026a02d446881dd2d6655843e387612b9102d605a801112ee094c48284ff09f2081409a801b06c20d8c24082f913020df48859101106e036c2218f08816b081400b801104a6068409a8249016a219c48296ef2a9a25ac4ca858f2b9508160d080170e26004409a801b07f6257445a8381267e01a424388d0802f5bfc49980110036092c17b8ea124d210e446896b306cd004626881a10e2216fc09a801b002e13e41b084ff00220d8c1b282050a06200c49987210ada01e4963842f05ee56ac750923d086210e40e883f91e263ad47858f071e123c44a6b802b23c20e6c1ab442f8a06200c1028253034223ec45188db0abe3632215c51506e10d9e0d0813506ce532445a4367834204d40ed81530ec61d843a7882d01a2535c1c04357a77e2382129c279049713e400881fc84270e7c88042058a065bfa0d0c357040a11240d0801b0426094c1258503094d092e1b18f2b049610ac1b3850312350d9e217820106cd10be28188e886cf140c474813500360d8c1b3897725f61e643b087b128162604240864508ea234408f81dd02a510ae00d801700221224215807b0a95094e09a801b06c624444558f2b0496254c47080af0b52080411f8799248a1ec43e1940b1066255423e895c842724cc10982531155084e4998803002e13fc109801b06c200441b18253114a01e44508505040219d476f8ee507363b721abc205116e0d5cb7f801b0a0612244c8435792c6081445b81a1123a112409a801b11aa04941ab8933092607744c8815308fa09243af898312f2203ca1f4357840a093445b42058186112400b81a1003613e40088079040a244448e8505048e10bc46e80a5026a006c1a18503267e246c38484891242583417e42058022005c06180790892068427f8213026a08142a98ed9040223841ab88028aa7004400d84f906ae10be49982f703f90d5e061801b085e0d1a102c011002e030c03c8449003613e41b083630aa619bc33a8f3306ae08140fe829b1d763c5c0c88ece86af13e41b0801103fa0a6c75c8f1503223b32102c449002e068427f821307363b940f982051eb20d9c7a885e106ca3d1428a801b0ca20d5c2bc877f10be194c7a945538892004400b80c300f2152c27f813509f20d841b18f071e120e6c3fb8f108a9704d400d836106c6365433a8f0c8893006c24384488a0704d4a3444498872140c12884488a0710e4b69801b0cea005c0d084ff04260d841b185030496152c03688bd040223022a5d5091b260e7c83d450380da235221cc5570a96231a0d0c01b034213e400882ed03f9068621c81a10893235409a801709f20d8427f801106c6258c03d856d00da111478341a1834210e4128801b089206149639697252e0d8c1b38ddf0a061414036854b80d6227a282c13506c2)))) (q (q (ReplayFast.packedGroup 6 0xdf670a84e91afd0c666bd81491c210b0607684590dd21bc436081bd0396116c00381c502d251f2129c1bd039603b422d8007038a05a422784592d321bc437484cd099e397c6b48e0919c2052412986c1154e2ab41be8a9084a703b422784591d361ac474b41c581da113c0e2845b1ad2064c69041c5831a0714129829381da116437486f10d82116cb4c8007099a132c267848f19023144644837d1bfa39bc6ad828b0bc216044058a6484a703b422d86fb04a60fb468c81931ac1094e37d80ed06ea132c26783f304a6094441b857109f6121ca4a83d284a7132c267807d04a6121c00988e0838b03b422d8d7b032a38e20c6c0ed08b20632076c2c101da11741498e5b000e37e437881cb0dd213240de81c50dee132c2148295057636446ec923d0d8a386418c82a50d6a2f142568bb0852703b4149811b255d0a4e26484cd0916139c14980ed08ba119cb4c800703961ba40de86f70996146c2149255057658345578759247a0b3c170839d11c62e4c35a8cee89cf03b40b086fb05a70b4c03e44298a72001c0e586f70a364abc14a82b92516091c2b642d381b60fda149c29304f20b0695780ec852703b422e80071c2a14542298e0908ce1bec1ea8293198e0e7443187d7109e56cc35a8df4852711740038e150a2a114c70485e1099213340b0848b0ca2184c43287d924963412076c0ed08c20a4c003947b05810a4e21481cb000e03b4230947b08ce1bec1ea81bd02d20a4c1698d471afe350c28a85e304fe47ec3eb884f0b4a1852169d47b000e0b4c6638e151ba20e7428a88bc85a751ec169828b04fa37c2169d47b0df60f5426484cd09960b4c07080e7089a330c6f885db029214548f487d7109e362c55742d38df60f5427385510f420b4c6778eaf073a0524ad145518df60f543aa87d1022247a4274c14919dd139e37d83d5198637c40a488d885a7178c972851523d223643eb82d3197110a60e580070dee03b4230947b057237e46aa8e5b1bb20a2c07385e3085213a4669814902221d6c43284e689d3178c07380071bf20a2c97c8d91054a1df43d0885f09cf299472b442985260b06150932081db03b41608d5500523442160c02b005a33d2149c293005a009c65b42939aaa009466940ed81da15cc6aa40ed8cda001c37d83d50992133427480ed23f60dcc272848b02824a6473e9321052e38446bd8ded19e23682076c7db0eba1f44402866d08a2001c37d84c9099a132c26780ed052e0b042458141253200c42b885f7085201e400983d309ce0a4c08844e79ad2350ca478d6085831f6c3ae8d650cda114426484cd0526139c08840ed8dd206f4003923d0cda072c99080ed02d20b046a381951be913a6336800703961ba40de8279264205a491e80ed058215446a38df505023742076c66d0a2e001c0e586f705720aec29c80ed0ad5119eb4c80071bfa390c233845d08a219b46ad8e5f005a03a427486a10fb61d7408882871c391a86b4c8d5b005a1bec1ea83731cd513a626484cd09cf05042454467ad32390c0038dfd0df60f54737851508ce11846ad947b23d20a2c6ee87d10fae039c2f187a1109e236497282d30c25119e28a96990df60f542298e5f08ce139c8fd87d7109e56cc35a8e1c89cf5a640158d1488cf001c6fe82891c390db60168d2b06d9117e128807c823b0b6c16a8a74805f00bc08e418d91ae1a82054cdef07a5006627d9372800f0634273818d03fe117c23384e900321bfc2278007073e239a003c0a90df633bc670850d0bc232c466e83ed19d6001c66c46ff831a07fc22f846709d21bfc0c6801911cf1bc437486c10eb122f637d83d506d61f5c42782850bc6185434e87588dff0e7c1cd8cd2803307fc37f86f10dd222f46cd801891cb094412948e3999e0e7470e48e18bee0f4a3acc4c909960d84256875891bf19d46c148ddacc60014b4648db8bc6232230fc61509da48122f8c0db26dd154637886e90aa1063637881cb0dd21bdc30f818d053a1cfc33782bd0aa31b1c2f8418d88be31142a88563031a0654712473fa8920bfa2a8c4cd09965134148927308c1063622f85630aa2119c30f86fb07aa072c37b82bd031a194424382fd04f2236c2b9850f0e7e1f5c42781951c7e51146ea48db83e602a437d83d5089e0fb40ca8e3f1baa38a471c8e1f0bc60d7c35885790a1a48022b9c1951c31063637b81cb057a117c2b1861f0992133417f848b031a09e40a081950ae51cfe287802d23f515ce37d83d51c7e375466780e7004a23640888e190eaa113c1f691d1100a38a470f85731a15117e33a88db05221bc40e2831927de51c414e82790992132c2b885bf08be1cfc35888dd17be353c6a183091a7d1cfe37881c5063213242658e391bda1cfc6e4445f8de2071418c84c9099637c471f86a108be373246ec6fb07aa144435888771092213c30a81950bc6375246cd1e9005a34aa30fc4c9099a187c46c88db8a361bec26584cf24e607f400686750bee4fa230fc5510992133430f88d985ee0bd4245461f988a49cc30f8461099a132c46c8167267657bc27b844c91b3119c26484cf049e0934218821b19b9187e93986fb0de2132c267851d0cde07f4933800d0c3e4fa22a4c1dd0a91235e35886b51c711beea3986fa91ab091c58242df94aa301453b82df16752346093941c8d531aa454b46fb8df6) (ReplayFast.packedGroup 6 0x30cc5f687c118712aa618980ff04ed2a5e19f8131003e073c07f82bc8dc302bc3704a55859e2e4a4cccbfb181e2e4c60b8ce515e5219e4cc88669337254c53a486794c2219c5d54999824a20524cbc20125f52656133892a932712c42568c3293230f94742498393062bd24c7cca9131e0b5416e8a82931f263c0914033806659ba325c64b0a89263e17382e3148d25b619e81ce8f5309a43d442c5858a25b2008c0110d85263637586fd0bb1262e3728e589313086c82c483d808220f24c3d18b22ea0e6c8d5437987e60de2434c8690cb5261617382e117f1260e1008b94930356bc61b497f867e141c32684ef2a3125f6aee8a7e92f725ec53a8bf52a0e2fea4bdc81528d22a2a4bcc629259511ce0038473039d25de48196590b4925d6327813d05760a44a484973a26e3c8c1d0915692e341e4791821b22ad25be87e8f9f07ce43ca4b6c12305c652a24b5cc33187212e461992bd17d925a661b86091871259e5308aa114763394554496597da51a461949638c9a0ae24aec5870a0d255e95c941292ab1c2c33049278e1a1c0c64d446b897211aa265c33d0992132c49349518dda2542082c44b0209254e52c8a7b1462339453c40fd81fa11324a8c5870c9917ee2fd8460929f0ab41394773821e1dca4a3d1ed23d524d62f692708d431c84350493380aa0832380c1b90e024762494c9292b8e0e847e8492f800e0e4a200c64705da1002496c7170ae524ae175938a92533efc7e3839f1d71249e3498506924b3eac7d183dd1f4d248e7b68eb107423d9a490d5492089247e7b38f6f07b23da248ec91d20723b541ce9040923b24741d0839b1d9d2476766839f2061246e7869119073e442a326c64d0c92141a252c69102f2129248cc5850991245e9709486922b19a433984c892271a243114911a946122a480d13122920e6c89d48a9a326458c798839b1e7d0d5685188a906aa3bc2454c39b073a3be20aec8a90ced055e0ab815d039d005e00b89012259243ea768fa4921757347d449078c461bb420046238c4658da482c47923d5240e37686e30ced240689e83a11e2d23fe89d8f1b073a44c247ec03f107911ce23983929073003c41c48fb82b205940e748f9809253a2479d27f16fd0f161e2809491e31a4447148ef8d22127a2b4c185057614d42b448ed8d6e1ad48d748eb84f209ca449cb7f1ae21d0241cc4ef04e50a969ba91d30a6a15ba0e1c8930026397415280d9038613a441c85f70ae258c425183d290730a94128883911260a9406c81c309d20cf419f8519002a15b427e8277264252c4473c45b054120e631493208dff127447141c38386146443e88390dda14d42cc86fe90fb173ca8e4839838620e437185d30b3215c241cc1c3112620e40098e5d099221f41f988e38b0a0f4a43ec1c3099212741f942a580fa059c1524699849e0bfa152c8e31126146446e856f0bee21f42e9883900263974152856311ce1a641e983f291d315ec75448e7912623745e7804d006614642b78535236a005413b88e3107201f422c848521961b24472812313b22dcc596829916a5239608d82a0854b093c449804d006614642b78535236a2f3c2df8839002a39741ea833d042a3a2c701827709c60b146f08845054a1e841318e7f08aa115c150927291c720e44718e8b1d0a1ac422c8e8e91c721f42e9851911ba15bc2b18893006617dc03e8839002639740b2858107e612741e948e1a22e43dc35b911a91bb121c03e48d7abda0d3a43ec87d00f920e672e930301b6175441c843090ef144435895b510ed0c662bc835d0a22178418c48bd8d1a060241cc425091215c2125c33d04961322278c5110af20d7424785e1107213c43f9880911b91d0e01487431c89224e019807b11ca21f62438570906f0fb4450417b82f605de0bb801e901b1464b3d8e5d0066179c1f6841d082e02f403c480bab3e4f6a3d4c13702091df60dc93988ebb0cfc09981ce8eb3077c03693f68eab1c340f1806b29991c0608981170175179eb3b961a87ff099c1ff40098d0e0764afa8829103221641ae8171092a20ac91a87b7105a1ec419a870d187630c4188830f0bce4f7c044810d021204846c791cd101a00243d493ff04c51bfe28c856e8df702ec120405580aa01440e746f7849a0c0a378c51525bd1ba614292e480ff1c34a68807f28a91a8632394ee82ab075c16b815480af029c2d093d6800f001c02b4363800e0d8a329c00728291666003859881a7001c0694613800e349a130c00704c117ce0038d848bdb001c2f645a5800e58b22c0c007262d15ce00394848ac7001c7394551800e472a277c00725f903f600380fc89d3001c94644e7800e21f2267c0072525133600388928997001c90f44c9800e1c020e7c007039d119e00385f327e1000e0028003013910de1729468885310dc31d846c86fb01349b843198efe47ba160c4fd09ee15b2149c5310efd094e02f811081db145407641cb85c62faa0e2c9ef065a28320dec24f0ae1020604081fc831b002c9bb408180160842003c081000e158c0c981951a1503b614292ce800f0714076845b000e0b040c6831919d50636129800701da116422d81c505820df40c686fb052606f421484ef1ac106f612985e1099203b426681bd0396116c00381c502d2122c3288cbf0ca632c2214c0070df6052470083ed1c09)) (q (ReplayFast.packedGroup 6 0x19c0ed92f689cb185c272861090cf38544338a470592290a433c2e1059e2c92311c4b31439104620882c305b6296a2fecca9151e0b7452444e99516019c50344a380da157c7884411964e0b3c52440fd81f609d206cc0fd08c1012e025833f05fa0c0c3798623097e0afc6f68adf0946120c0e686fd00fa036c20a8251067a0cfc1a0805d2d3e10441d680d9120211e443340d989d20362251c04b067e0c0c2418ded0096073437e833f060601f406d841505fa1bcc31182bf08f20cf419f834100ba24545e28e3107ee128c1b09469133517ce5f48e290aba051a274cbc5096e33821bcd589180d0b4e18e832b17b5012e03e804b060a0a4418180db2cce36fca4586e52be5051e5e48327185504c6aab8177062903665f48bc501b20974a6a81ad27722efa06cc05d178a1b7c12e8dd4809737b403e824501b6035412884bf00620afc02e86750ce619a406c851f24e6051c227891305220bb4a4a96671b020de4025935711e254c42cd86ef062e17f46e8891517d22f147128e310d6e2a9c5c4931b13310366334807d048a036c06c80d504a200c416982fd26765984a4a95ef2cce04c454b84e91a6217cc9af95291fb223e2419c329065e2fea169c6690cea37b403e824501b6036406a8251097e0afc176829b03f650c4489966709d20b4c4198483082120cea4a84bf0b0a1cbe41983d0882310448b38965130e24046d286b3174e31d46318c79180e1cbc5854dd5a73e3752688cca714f12e5e61c832d17d925ee5fc855d17ed259e5ed831f180d219e1288def1bea4d544338a8a922b24544cd8ddd10ce259a48ac97b1bba2e5c68845f38ce617cc48a499b933622ca71cc26d030138c612e899a9c532fa42ae8bea97b330045ec832118e9225e44b82409c4b2fa49d18bc487330e642ec4e1f9c3e2cec1968b5c9c3f0ca41978c069c3b38747e281951ecd38760cb8191206d2e2615f866905da054c4898b889a63191c15e82ed2b1a4cea4a8c6f512a125b627992da81f703ec69849218b5e151237cc6f90dd619da48fc91f12420f841f39032923324644b64a4b969a51a459c48e38d1a238c1fa496d94960b8459d40ff81fe03ec4b682709c33048c2b0855d169d3736ad38dcc9c2b0b6c16a82c314b1246616d82d514ed160e2c1891882a3043c0a845858b06161448a4e118af623ca019c033038535de08e8d77167124b649682fc9c13340c1f38e0e9c0b15842af8c269c071b5c9d94e01a28e3f7c0c890469bfb0b841648a6684f70cc413d4df989f613d42b64df597f62fd45c18a750e0a538a6f8d54b1501244eaa68545122537be5fb946918a537b6027966691e324541a3967711e1378635993ca8c371bd437785fd0b6516e645885b90c3537769a9899a9bb30cb45dd4dd5a5622a126e8c5b30829373661b855d1869372687a90fb073643ca6dfd6670916193ca454daf8d36133a6d0c4b91575367e63d832d1809365e2ae8a169b171c24282446b89a211aa125c71f049522de25688b6919f04cc46748cd850623320f7c1d703dd2aa61f38d8a924f1c4c98740f9806a03e2136c69304d920363858926838720340e1462785e2189a2fcc5f91551133e0ff84ce9b27009cb484d9185a259720f7c4c303dd363e38694cc9b1715ecb66408d83ea023209ac7070269181e38586069b130cdc71846bf8e061afa1a6c327069936161008d969b070b9c4fd4d7fa6be51326bec2eb26e934ae90a8d2a8ee7074c3b94a97a9162a5a6a7c16f27bd351e6a3832d1a9d35ee6bd8a7f05b62d0a6bdc2d505c229426bbc2e11491098e6bb8e6704c535ae575957115e135a625c8c069acb550c3838c2a857304c415c495792ae15ba6b0cd61198e0b746024d61998e2cea6adc10f14e935561e583cd09f6004c1084a3f85c60b8451f497d92fa0b841738c229a9f0cbc5a14d47984a0ca45b94d438e1a30aa225c48b0896377a69fc2d7151d34f6882910d073a3c3a698c0ff039d346617092b11a3133866708bc484db09b418b484d9c8a21348fe4d2b94ee0b2452e4839907207f2693c71f0ced348678383e71e252f061f09110921b2efc4cc83270e0e076456e890d17813386aa78ce094ab29545424d1985c2345618f8a729a23259c5454d0b8e06182432d4d05aab6048a124c249165d2f2e1918bca99eb0c7c5eb495d912a2572678c1df14ed33be5738201170533ae6758ebd07b23b12675c3e707b63d1a670cbbd064e301a5d7cb39065a2d4a5c4c125024e2eba553caa715222ab45208ce514cd266e4cc899b0e0e541ca718b8899bb095c8414cd9ad2a4412004c4ad00111ae619386b899af132c13b4cd38d663d3a667c48b08a6377a663c2d505c6048a661c68f241932fe17094689973191ca2c4cb78c6e385c97d4b51824e2d42658c127196117ce18985f29963054c1fd875e9913452c7d983e72261045e08b8f21042e41da08bc21d04323b6a089c1170226007a44fc75d0126227a0bdc33d02f53206245864f2a0116b62d685af0c3622c2637c1ff041e133e10a84ce988b36f46224c51a9222e946ef4c45974a504c1c84c3b8dc61bbc2ec4985930a29d41718a8e982f44d4815915901da433a5efd13517633c5410d90709757419c10d8f0686c30d8425c84ad18a12d86108801311e105ee03d817b11f52cb60bc84a0812b06fc04a81309597) (q (ReplayFast.packedGroup 6 0x28be2ae85c693d71574919499983c64efa4cac1012bbd1de619c8778930f026c0664983a646171a4bbc16712d74c1402549319c721132488cae504022e0207fc0ff04e5242e5cb896a920f4ce497d48e187b60f9c8cf48cb863e27aa45ec267132a1bb418b47579c4a164a3a2c20f099e1a3c0ff8215041e083449984cf0026005445e46f986424d5229fc6f9080e25da211cf33232a45941cf917e822f086410e8ee280ff045c243807e822f108c08b88e100fe093c29f93cd26ea583c1624445a6aa57aa08bc757088a108c03f824f0c2e3b9c08b81eb0e8a2e144c39622822f108c6fe81f5022e185c3a288ca91e301ac79748cb84a216fc5c28d611b3e09e4732954305c62f644c1940d1262301c9a48bbc8e8b0fa41f38f2d042e41f229fc90b2ba2065c66c4445884601fc12788e10e8a232cac383d504a216fc77381171bfa15ec222841b0a7e47e442291cf1f820c1c0a38bc51756072caa1806b194e2efa29fc5130a163cbc10b907e888b045c1278c3b13164dd4162853f08891d1621188e12b0e0f5412785bf0c2e529c109837b133223c4ae8802b0a2615ec8fc88451096473c3a28fc116fe0c1c035818b028e363c5e248e1884601fc12785bf0eae232c5ce83c51dce4ad414a81171bfa38745548ed29197108c521475788462a9a343cfd707b23f1a326c4b913f90f1e1e3864c8847175421146598d0e22da13fc70d275a1c3432c427d84fa0a2c13f900c84fb40bc13e90d28d5f07acb11464381ce236229fc31b062e0a5494f44f98c9a4dd2211c07f090a108a222c14703960b445918b928847146c127807f0ade0a9429b83f70846222c5c24423abee38a21ccc8cb0ef904dea4184e2812b2384686407f80fe120c04a813700fe1c8c2119587049e57c443694a30732107c1c74423849e26121cccc3b245626342d28d94871f2b7c1a3c8a912520fa41f3963286670e441c982cb89f6373a09bc07f0906345404a807f059656a420f82130a7e091c09b838f13310b2e03f813704a20ccc20f824f1a2a0b2a199c0952b55084e109842308890b2e4ff85ef186e30b427c8bec826f025403f84252b55025604a848300fd02562ea8137049e263c165807f0bee1c8c12885bf2bee146c95192af0ade003412385350a6e137c3ab81b7079e0aec4888095164d0b2eac3807e826f175403f824f0e4609441fb82470a3615bc09b898517d657c4035922e826f14dc29a95f709be583c0db82bb297a0b2a04ac8ff032e34f203fc07f012a190c32382b70e3e19dc1998185026e11940db923d0272528c68883990ba21474265834715be101c20d83d712310e661cc8d951aed190e6888333049e219a199c09500fe1c7c65c809500fe516c19945ad875a1b2a1c7c2510b7e2c9ca538d3112150cce03f8095049e09444838d11048e29541c78d2b251e16b45f282e10c8601ac16483328b5b1abc2d6806903b628bc05280d10e9e20bca8695da945f0b3c56846af9462269452c86171dce01ac10083e71db916b616789da871f093c688809500fe241c52a838f048e16b438f85d908364a3c4bb88a9002e1abc5174d11812a2a9e2df8aa70c2d3436603946918e92df6892912b0d6a448a517c25108364a3c51782e1059e01b44ed8b8d194e2e1a517c64300d62df41648be506670ccc5174b7d9a2229fa321c9a505922682320c6430c8125fe7ad82191dd10e3e314807e827704ec1c7409580fe159c2b2871f0b9e199c125824716fa0cfc0c2897f026e34342c181c703f20252665ce8f0d66388a631cccb19da1acc6744b7d849e17545be83f7111634aa5bec07f0b9e199c12585d52bee15942b3866d18c6093c1fb8ce121ed0dae1b5952f1a7e048a48ac3e716f924467d0891512210e3e05e838e975f55a4ac2483390662eba690cd211d6924467d592491f4501fe127891100fd0daeab18bf88427441c1098f0680ff01fc2df836b154e242a698ce511c7d2df60158b7c954f2a9c698899911e239460158e438af62df271fd09907423baa1b5c07f0b7e0daa03fc5470baa17dc5e7851b0916141ca518537297a01fa718c09107a101feafb825107ee17bc5ca8c37150e01fc6194911922221b2714d4bd12c93756316920d1baa318a712d1f106dd38560e380949bfb3b5c10e821720bd17b627785ed0541345668a8dfd07ca0f9c8914dfd9f560f8c7d34df5a41a4b14b0a4defa3763eb489b83e922653776141828d2015375637685449b7f12cc6484da580ce3c3a6c1c2471749261e5c28d61052a4ad21b5c99911e22a9c4c3836b0faa211c8fc8d319e2641b410d91269a2b442488283e91f41318e344920c97d72fac1708d8297d7269417189b497b7051c1738b24930755f450c42cb950e260c5ca8c3717da2e5c1654bab83964caa5c4cbf505c63152593c5ef13063b62592d2b11a2a2a120a3cbeb028d29566fe8a5495bf016429f495d83d21c9491e46418dda19044ae43c5998e2fe416e8b38803f007c1e28506954f554c30b8bab1a420f9c10d906c952f1054547c0bd26e114fea5183911b7a14fc15d4a5b8b7602fc12046178c2e290e759821d042e3e024cdc5d522cd26665d5910680ab004c0c08054930f143c2899126922b009c0168ec892272a342ae8a8e91f34074883912901da4312478d0991dd6086c82b46179f523ad410d8f728c23) (ReplayFast.packedGroup 6 0x2d6c309473792523f1c7b68ff101da3e6a321c5150e6d187600b8c168b67397422283e70b650abe00b8d10843f0944029964105220a7417a8279090e121423d82bf06ee050406191eb043e397415784450b66221c01587db0e8e0f9c309cb7f032240222d9cf8f1fe223347cd4445a17e3fbc82a91b321da00a474e42af9cba40ac8ac90cf1762190a10fc251118d014e126805282b73164ab38c5280a70afc10f805304a2121c2b8848506ee0abc2d988c702b611144198fb907ce44d2222c61d12510abe12884870ae212141bb814101860f5415788c71066056c89e9135107a3c82157c017175a0c1c124415b915220cc8ab4053890e094424287290e7e0cfc2b881e7048a0ddc0ad847b057e030c8f5892f00a63a641fc8407081624d430986ed055e0c5c1248971118e23cc72e80271e41087e12884870ae2079c122837702b6121423d82bf043e11142d988c711c31a1c7e38fef07c63fa2343c61d22fa0f948d8461d87d20f9c8bc45b384a215c44b28575925236fc00b44458e7e0cfc1288571057e030c4978e99085a0fe42038445123e231ca63802529721a1c8f088e0888b3a64128842d080e0fe40e0869d0e7e15c40618dcd0d92187430685b3001e008413a8307088a15d47c7887b1fad15d68f085750a2645aa479ce6723c245022bacdc7279642c2222d0bf10f6467a10fc69d0e7e0ddc243848508f60afc1ea92530d920fd42ff861d0c1a4f34005800d001e00841c982510ae209140618b91118e111446781ff043e1e14437865f18aa51a45fc444584a2030c183935f07a615d422288f323823872479d0bf11e63fba222c44522a12e461aa801711522eb45c883070612144c285827521b534467dc9157226a3c8489e83e710792eb6494891d00520d544948e11115116ce30e862b279a16cc6884b91915224a49e5835491c323848b549638d6622a2054c1010126126c0544377ad3e0ddc06d83752676046c1024717918e4462325c2690e2d006695a801912c50dde0f3864b17060ddcac84b8388b605a21bbd69f08b6192c1bb92ba83df02bc0f74b0da2423c3c1cf910c91df12dc5b9464b82c6192a222c445175a57e2325c64b24e5231e477946912f522ce2ad8e888c970944b2082eb05ea059c0ad8487090a11ec15f845906d2091401b82912d3e1b249298e050c9651a445c897b11662b9c5fc8d91170522cea3481d9118e2e42325c25111de57f45e288b3062e05dc33c864b161a21543f487830746087c1bd81ff2a7d2c363899233124e2c32702ce051ad745448158ce583263ee25c8cd6b172230546728c0c84db09b42834e0591de4d4c4bdce0512f523be73f88ef1c7d39fe2b0855d18a520de0eb801a86ef0ddc41b4e7babf6325a5d6cafb17ea168c99648ef8abe3152463c4db2ae220b4417886b10ae4f443308bad0db6231a098c315038206fc8ed81fb026223bc02d464b8c962c5a1bcc1931ccd0b4e16983789ce7093c1824e6f8af62452735c4b9236d2ec6733897107ce2ec2733ce591f7139967f1904b0322452a5d8cbb11cb939867fe83e71eb9397672e91349cbf23347774e5da2fe436c85488cd22f9396e7988f2907c23ae24c8c9911a35396675b821b1ee938a6b4282af243531f626084c5098e31f25ecc6e517b1082e10588989b8338a45a14177862a37040bb4bcb867e2f2c1628df29caf13242a2869097cb2f94aed44f187ba13c22dbc71125fd0e362db838c9173134445c489f8baa52c237fc0930dfd0e1e1ad8386907350d441c471783ce227a008c7170021394e2ce859f0efd380642784e49a631b140cb81951ec5325e69884b9095a325a102c2051c013946373923c8d8b405c87c81931f3d192638d86c489fb13f432495189c7f3264a348c26956312a45584e3996ba2cec1908b329c53078c4e44a3f947e2bc2712c4b72d4509f613e90c09c270b8c16889da93db4cacabe831f13d937ee55d832d150101468df86cb00a123be13681310416141a102cd3f040905e647784a1041605e2465c8cb13f537660078dfb09fa384a69dd35f07a10d9e6198c35186e2fb41b38c2c925f34ec4974dcf925236fe0c8891c9b5f0e6c77f4d9f9e6a3d141cd8f28988b5244622492392462e026c7d03520920e847684d6989622fca570c31f15c134fe0ca81971ed534f60c98197205534c66df8c9c966300340fe4b2396620c7c59c45a5896e35a202ac05516450c4e9af8dc107a1014e19f8391188a16946de839309fa014c1894d11882e2e9415e4cf5855a0abc1898813039d310e62e8a0d1522310c3088c5a97af509c197832317ad291652283271bb12f2e19d833d049129ce5fb832d18b514f61978c5c864b120c2b8431d864a0c741958a728493092459b8bca80a32e94106853d00a2105a124cb3704911b8625c8abc8c9732646418bb30c96203410086e0917320343838711193d133e26784c8817302e445c4cd985ee095265ccb3b06462ef25ecc6e70a89192ea9d8bb70c7e32321c6c38d0c952eae215851527d516f6033936a899f133c2de4b97810e364a5c9ca83065a2af2189c1cf062603f25c0d2ab14b238741d0904f164f06447f44b239b5e0842572ca5b04a92a9e37d8254924706540cb892294b33c7c89983a122a1291667a8bfa838b2c9403680670389260e4c195609487291452b8321148d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4254678821d2161239612293708ad7036c857421184a2091429c82110016146c9518dab0ad51e2e2b892b900fd15b63c5822a80f73e74472856d1e064c8487780311b7e431c10c9063009b013403cc079003201ea2b6c56d21b243c22b6d0910046434c87290f111ce4374289878d0faa0ec41b790ef0a3617542b648e7a4e6239647290dd1b7e239a472cdc721c23e744728f0321e24364289839d10c61f5470290d29bbb146cb024dc791ca3c0c6df90c71b8e085c8314dc79b7e251c8df456d873a15b429b90e091cb239498190e491cb36fc4724cd5806633526dfcdc71e0637e46df8e1121de49cc86e839d1bb938466df8df91b8e3c0c1d08e109b7f37e470890f11b7e4fbc877850b1b8e3c0c70e88630faa434c7028f9c9c3b0f8c8754e11a4e64372702c78d212137e614d8dbfa02a36fc8694ddda1c2373e28d85371cf1371e8788dbd21de142c8698dc721ba42447ce90d90f1a1f544434dc7a1a649cc14d90151b7f06447ce41c3acda070a6dec03326dd1e363c6884728860c9c1144d919bba54d480f4d878d9218844c74d6188b21b222ecc7190bb1350676881911d7d3446a8994888ecb1d941a74d0d84a24ae403e807e99eb11143654cf18a321862675c5a12c553386af091fa988b2b7c6ef4b0f8b42168c58740ff99ea03fa270c4f709e6138260bc0312c2d2f2e8a186b122892ec645984a6880b1c1c5c88404975b20bc0d69332972306b49f1475986f61d625aec41f24550b960ee863705ca34da5adc0a50b4622b2591c1272b9129be0ed80690e1e0b94b23933e87f7029c91183fb0e91265696a821080670944019968308f215c2497c24d1a55179e126886c812b0cec19f886c806709446fc892f132a15c433394b10032525401980db049a09141be80312bae46d42f383cf22ce34ac2418094932b09442b8866d0d9125d6170897493130064126804a92eb2adc5378935a4323cda497c0db003200cc1fb4923ab26200a47ec8fd1802077454c48fd83ca33c2477c62d25891af638486bc91d314dc9854813850a4d3237bc1670095112e007801500f10ace17a807c8337120c242830282b3075404d819a82631ac42728d4123b9015636480550262109c14882e9048a035c06e815912ea23a20acc41d102609442138729056205641fa80191901056615882b3039e1bfc0ac436787ce399a098c0190ded015612682450032094418181f9052203741b388e929222e9422586c9026253f4394805486cf5a7c122829101ba035c0fc801906064944409813100320c0c928881311de073c1288461132a0f5c2ba836691df0064181925110260ac412886c911de29140a38be90be624a469e945291df005c5d8836691d3006424548a38abe327a41bcec11fd20e7c7e74813974a31123aecf2522720e848ac46d5880e005a343c32d14e9192e36d94a48c3b2fdc6278b6718b5184e0c88fc889e307d427843c7878e25422fdcb53169e163c5a544cf8daa196a24ecb2306525562216cceb1cb50f26959895486ef102406fc09301be204a1b3cc3715ea37345f68c350b460b8c41b42af87264b5c1c842718af601c20bdcf4d043a46aa0acc583099d055e9aa8c52822f315c9aa8bfa822b024c1e740fd8cda15c206fc49d07a1035608b8f53042e4222059c2ef26ea1b9491e40b1868a02c48bf851122f902c6285850d230101ce1ec88e880e314442cb91f123d1014e02984bb11dd014e5ae84b916ad00660298019038e02c4059811501aa4aea00cc05301fa0934128848701be15c4039807102f605640b0848508f60ddc06d824503f6055c1ab86630032374432583f122ce0d9c6e6903d1202079e0c88fe082af0944243857102c21214029837702ae18b41fb888b1b9a2e1467090fa82af014c1bb815681fb037c039807102f60584243847b00a60ddc0f3814104a2036c122824d2872598499d84f309ee361c138833f01fa4ad2138c571058a09c4afb950511f20fdc6e640df849a037a0abc5fb0541037e0f380df090e121423d805306ee050412886870eba09142b8815702364aec30982af079218b42168923173910b62b8892f12ca343446394a70d6e44821e4c14125760abc128842d04f215c415081f9114622841e48407289a18744978dcf17390abe1288571055e4f6403b8dcd170a43ea309d2bb04a215c40f3875d0282494c47e8dbd173a373c157415780a6079c12286870eba037c243848508f60ddc16288fd0c26055c22e86c91795184e128842d07f215c406192bb125e37343098f11220e3ea489393d9004e4784889492f8ae2231caa948fd84a215c40f3875d0282030c1ea9253118e38347889107224e24cc239906b042623f2157c2510ae2030c1578017173a231a30ec5711b9a2e1430e468783ce037c243848500a60ddc128929f023611742b8892f078a24d42168d6107ae101c2118929002e1a1c1448e18926b0f1416282510ae21b249298adf084622a400b86b30512331c5a4492f84a215c4479c8c7107b3ea4890819721f51cde73f8c5483df2fd461e8afb189a07bc62b461da20e44a488f901d01d22362309cd6104262592029c16702c6014a2d9d1511e3e086c83a4445a3d6090452d9538843f26247764053857e0ddc0a0825101861214243805305ea0a741489641043e231c30e87371cba11142d9802b110e) (ReplayFast.packedGroup 6 0xbac274946926ce33bc573890717dd13a650395fd187a2bec5cc8bf50b5236120bac251057e0be432084e928d205d2758c41b00b23ac2759c1911d653ac618c82b3018a0a6c73bd2ab06f216cc7bf819104363fa21bcc19506f1365e0148e768633365c28d83d5018a0a4414e8279296216fc7588eb922aa454c8668675089e07dc2b7914f228e148418c83ed227d3ae61ea81931f7a3eec22788771f693ace7f586b31fd93ac6a5885bf1b2e0a741ea80c5052209e475983ed03223f947588fe29d6717541f94eb18d66144427188490322213c30a88430bc6113c7cb4eaf8a2204c273bc025005a3ae26e9c24104a936ae73b887329a1368e2888515226d365e44f83f685671bdc12682b2853f26ec4fd829f13b535767e18191226133660eb8d22942b06540c88fec8c3f1acc288861e92af165c2768070911f145407385e31b451e4e6cb8a148eef01ac4f646438c8610aa2f8c50d0be1031614d80c50e6740b47b7819720a117c635a8eae8a4f146cb4e4293913e031414d904a818b0a7414d8e0104f20314359829304ca149c2cbc5110c2a4b4444345278536149a132c29b04ca149e14e8e01018a0a447b088cd1ebd099613285271c22165614d82048a4f0a6c81a829b0b2a40e4148900f0526099414e8e01018a14444bb8ecd0b2e40c41ad8527200207dc2bd8793288d165e203805904363fda2cac29b113e40d2149c29d0536380406286b30a220a4427685e30bc23d8486c90110b2e212c3ec8887089e403a132c29d0536380406286b30a2209e413285e3119a0a4c2bc8f5f07c21ccc2cb4293853a0a6c70080c504ca23348014265818a0a6c1488f61032e404a077c6b30a2215ec114884501d7473c3d085e31ab9031614d80c50be2409a062c29b1eca0a747008291201a178c0fb85111ffe15ec062902101de030c81382650af6473c11582310b2a40ac0758ff50a520a4c3bf902306ba374c81245958baa336499740ef853603148108f651ffe15ec765829d1c020a4480685e303ee1444077902b0eee473c11582310b2a3fd41498dcf20450a4e1ad82928b2b147c14885390b2a4a2c6d589568eef15ec132c845111e40a2077c0230bc6086c7fa80eb0e824c245bf40eba39e08ac1188ba520460d6c29386a2818b0a6c7b28fff1d96008c14e8e01052240342f182791192031418580870a22409c1f380eb01de364a075c3a101d503be063851107ce15ec011886323821d5c3e886a7033a473c9de822a81d7227c81540c585363d947658023053a3804148900d0bc635246a6827907ce232444387d10fb61e843a3826501d6000c07780c5018e1dda757c61525a22212158c2b112651e66a6987989d53214c74ed2450f5a45c274dc01708460a3448e4e978b4608fa2abc70b0aad133e36684ce8d131a24363403d810e144c1ac857b030e060c01191c10eae218c6c987050fa203148e7822b0b46172c42d81b301c600f46b84e399d2e38e274cc0e70bc64b3274bc3dd07c23fa271ccfd707d2466a6fac5d10865346628996d699eb02fc67a40b383d202ca498c03300f924364868a448203040449847578a261d5a455c7191be916f61a18d1888eb0b6c23a4313a3b60c4a254c28b2b750b4e1698e3882eb05d45fd870704a227bc23c8d2717e2121c15f85bd14e905d6310871f02ea4b145f941758c4258dc0ba868f177505d60ba83350c4209444f781e3098258dc4558903187611e415f848717e229d4093806727f61d7c3b0873d105a029c26a8bef0952106c5f64403835622221d7c0a702e20ebc0ac87690ff6206420186d710b13a3ea498bad27e53a2e385870518b93a160e981d503ae2692698c4b918511b1669886c51f4e064480d4e798c521a820aac1dd0652579c0aa4e5d9cba1c343878bf49cbb315438a8bf89cb7396c389870918f1396e6018705180d38fe28d8618811b1a8c046867b250538761f0884c9c230fb4b4f4e05803250f2700cf71205e065c8294d818a3e36020e1c033038537e62ea8dc78ae2370e01988dc948711c47f3431d863a290a222d1eb14b658a42224ab1a6e201fa235c46b2bfd04ee245813b0861188e25c86228c37186c20b413982720ad2354c6a9096a2ac26dfd0d10d6243326ddc9512715237e10a81ff067e0cec66a845b11be01fa5becb7d21fe43e435890fc901b550c127880c861f05bc1874db9857e51a2538c0192cfd184e28a861489df184c81d40ff89de03fa534c57b240647e24b3cfa521ee064480c48e79cd6580227ec4fd05c20b9c5e444fd94e20b8c534426b84d613f2108c21112ce18b44734cf18e1e0b8ca4d4cb9832a09722b5c56b11cd2cce035822491cf32e418f8329166523961238ae88ad70844b078966876307fca5142bb8e1a01ac98f4211865a370a042d1e9051638043eb40839c2a254415d406f80de15ac779406f81064254037905b010a086c858408584a252c2041c06f042e416a037d09b11ce42940138f8900de4254041808521620e8410881912005084613c925f052a42d4847865726fd0216128808303f61862041c08321624a8c00588e4810701bc10e909480df3e2447390a5018636ec6dc82bf21660f9c2898211048a42c45d283a1076242ac6c987d10082149c04180850fba01bc1c481270316064499848e791ce147c92b9003213606447c448e784a2)) (q (ReplayFast.packedGroup 6 0x144c10a803f00560d6419e833f010e2dfc4498d930e8203841ce91cf031309dc70d94471bb5061e0158cbd19d2318c28995d281db05d410a81ff06820cec076825500fe24c424380ed042a07fc0ba833b0682095403f844b11be4c8419e833f179e09dc1508235067e0cec1fb8991170a0cf419d8df31c1208420bac33f067605d2088c33f067604440bac03b0cea0bfa088c2151a06085c65794411a3503ce19d86f681db00cc92140c58e26519a05cc149095102c601d9272813b03cc399408b80761834007846480f74fbc44f8e6480c73e0c83c405f8bde01ac03689a88077017c05585270076018c04e829b09dd018e031803b018a022c012807b04f2145405880b900da3a6205cc279018a01ec04580250076018c05880e701721e9c3ad806d022102e601d8063018a01ec1938812816314546d3409d815602742df94b0815b0cdc31c93aa813b018c01d807b04f202b42bd80eb013902b613c80c500f6022c031851100761acc05585e3004a03b405686131d32217c0a087a10dd20a8c33a81bd060502b6062803b03223e1a055c07b00c600ec062808b053a09e407680b1015a06442f180251fde3f241d085f106e202ac0c487d10d564cf40ba40ad8076018c076807b0566031414d82790172064435985e31f8e02b40ca8b80817300ec03186b301da01ec2f1808b018a09e40c880ab119a3e1a055c3a101590276422859080c700ec062829d142900ee01d829d1f7a0a7401d80c50326455201dc279018a01ec045803b01da368c04e8063032644ca031c5e3004a039c1f388870b2e23643e887d70d4e1e8442786e91026511405583590742018ca688d710bbd027601d809d018900ee7dd8279018a01ec05c805f2d3e022c6e78d091f5a3ebc1ce803a817303b403d85e3018a022c01282b304f23eb44648a590157178c01288c91c5e00ee28885e3004a190c37892370d4e1a7c3e8803b0fa5022e159805f2d3e022c78a80b9053a3c94062802d04f201ec2f188c906b2368c6648ccd01ce07dc15f8eed0af6061c8f488d90fa21f5c3ea81d3239e1e843bf884f108e1ba44098615288a0494186830b0d4e06cc0cf8d7123f208ac0558e530d9d06ce31e876d0ed21ec441d852d0551061e05c808b0566017cb4f8f1507ce3ada02ac2510ae20152045c2b3053a031402f807b0172061c04540738a2601ca0c3d69f04f2178c72f802d1192233477b40b98566031479181911d8902b6016864281170644763407b80f6017c293808b018a0a4486481911f25022e062808b032a0a4403d889f21c5022e148829d018a0da415982790172433203dc291053a01ec02f86c9011643448678dbf219a03b486483e3015903b602f969e81170a44062805f011603b40c3819521d1061eb4f818707c619aa0c3d0d91f3103b614e86c9052201ec02f80ed21d21acc05640ed832a0312056cc39057e158463d82f705da0be42418479180e2e9c54f8c7518d604b4269408b832a439a01dc0ed03a61e84409816f0dd2178c07381f7005a0d6405683110af61dfc01d8dab0a461b3a01dc03b01161caa056c639066e049407381f7005a0d643dd87bd0f721ec443581b3108232aca6880ad0a4617042bb82370b5505d63d0881282771ac48a3405f80be1652079c0f3032a06447f540f39f7602760c9915280bf031404e80f300be04ec0c89132827702740798fc500bf0a7406280f300be28548aa405f818a03cc1598291053609e41ea91e90faa211c3eb884f0fb61d1c3e887a1005a0d6409d80e7111e23649558fb7213e2dfc02f8d70827743a430f90cc81e70a7404e82b3018a0a4413c80b9832606546cb8fad1f7a3eec46d8f90813b0c641ea80c505220a7413c83ed02ea02e4082809d032a064c7de8fbb1f223ec42f18a6510be2014227948f1f6902760628291053a09e404e8191142a3acc7ea8feb1f3214342bc85e31a95027606282b305364aac0128291053a09e47158e2f1f6e44fc8aa9153219a060c0c3835d011207dc07385e3213e39b4186809d01860954118822b0f221d6c1298738813b1434044835d004a02743a18893279621343a0814300761a9c2e086a30a4a4a0a05cc175053a1b241f6831905660314148829b06760bdc17482f500aa02e420c844f04864aac0828025027639dc106820f0072148407981c70382064441b8c42838f06540c98f851f763ed47de84f11f6103ce0798eb30383427c0fa81c082774aac082805904360de47bf40f3832a064c5e58f851f6a1cd47c840b9853a0cec18c82b305360bdc02a82f502ea1b241f6829101720ba414e833b05660a6c17b805505ea031414882790862014408292ab004a10c428f8037089e122c09d838d094a39ec7bf81f3007e14a40e081911faa3e347cc80f31485070684f914f1f6e45548a9857b010e0d7c07485e10a1a4a22082c105032a3392082cb2722a102e6218851f0172113c30d40b9806e07040e38105017105d61278eb1084a106c128829d0d920fb4159829b02ea0a7c16689f700d64aaa166d2ab034201b403589b1144a0be4175832d14460b344ee429f848e094428f803705660a6c15f829f28d213a418189511c2a5402274c2ed08f2254c03692aa853f0acc14d82bf05f20baca3492ab00d60a7a0bac319048e094414e86c90a3e0acc14d82bf089e4aac0ba8e5d2b62) (ReplayFast.packedGroup 6 0x43c023406387aa25dc6c08d1507aa360415880630876040610c8f7b07ce421a031c3d51b0200c406d9303033e4f740b0806309ea147439783d680c74c0c0b0814101b64f740189617033e0ac41ea8d8103fa09e408088e10432018c730410187ae126c23d810080c7143c0318f7d1ef20e6c96e406387ce018a158c3d51b020ac410c88e0856342047bb83e920f9005600a82b080ab005402a40ff802a03fa17fc0151cad0b3600a85ec81b3005406c40fb802a03ea159c0150b090a7e00a8582853b0054239429b802a23ea149c01512650a4600a8466800f00540034277802a0d8a138c0150ca5099600a859881a70054069425b802a1602129c0150ac508fe00a84e6846f00542664235802a13220e7c015039d00beaf7802e845b0eec3654215a54649cc0058ab08423095c2ff810701e5082e25c81d927b648fc752420383e22de420c8727247a1b2436384590c1a003447141f783b64e920f9c1dd1d250736af88d7d1709072e2118963002d07262a0820a838f019c53b41c1ab36156c32541bd83aa075c53b801913e106eeadc94448367101c199419f802a00640b28580832b029c0528ae1177d06260c081318776105a094c28d07ce1acc4ab4001800208b2088c03b09c207f2079c03b0541031e01d933a811b16c49f68a96808f011c810969f205a011c81080f3202e031c815927304f2409c1f690252052023428586570261031e0239021205a49cc13c902707da4cbc81290290ca218a47578e00811b11647004047818e3b2c088965f018e3b2c023851b00620444498844b10fa409c37d932f0baa4d1a023c0c71d9600c4088902b008e0e6cb0b9022808f40ac7b28111018e3b2c0189617204640b4289818900560dbc3ea88470fb61d1c3e887dd1fea14a46a48d4d008e0e247ff91cf005614a428983590af647e41158b7f0d4635c411485c10b8608cc0ea863b025202320c4d02d07ce3d92076c4850861031e1b4805d018e0e741d090232056409c6e7818700fe03b20c3c5d51c7d031e81685131eca0f9c43187d5108e1f6c3a387d123a21f740138d491a9a061c8128579011237fc7228d191ada0ee405385a1018e1c1425981710cfe06743b4876f0ff6206439e883b10ae329497884691b3a172a0c3d02d0a263d941f388630faa211c3ed87470fa21f748e78027075a061c7fa8fff045647e45bf8229046202942d196070e0a2e9411f9023248a39043cf4187a04e40b42898f6507ce218c3ea88470fa21f748e783591a9235340f9821b2056085c80b829325463ffc005857b045647e4a21822911d2080c2d186810e0a408c3bf91d50c76484a088c111030e40aa088c111204209440198ecb01da40b408890210a26030c7b28fff07ce2e5a0c3c1871d963d94816811120420f9c28980c30742364c0438ffe830f036c813411184a204448158037254609e42b8969f0ca218a4700902d0a22409c81483ed026240920bac5192c09044681380db1d9649cc01d821d202d03ce132927281db0e841ce902b1bba408a055c32d14ad0276259867f02e2075c3e587c50ee21fb442896e3033e4d6424a86bd250a03a43a140958ac233c201fc41909bd005601f969f07aa00dc076821503fe1bcc37e86eb067e0cec939827928de05d40888079002a025400c848502362a9c23d85bf131a106c22c844f01562ed404e80f31c7638b443b8e2681e70cf419f83410676072c48640ab81e6340c6f981971c15025607980ed00fa02541288e0d015637ca088c0f301da00fc0e481bb170602540888e0c82eb03cc076945a82230444079c0b1007d03b60798251296203b422c803e81db05d436286eb0de61b04079801901da085419f833b14aa085c631417588b600fa0afc35d01121cc2079c0ed007e0724379833d0dd606ec1a0833b006e05d412a92a317061754711946f038a336a076c1c3007d02ae19e833b0be500fe01f823501da02ac7198eab194234a46e286551bd502ae07980ed007e0cfc19d815f015650ea0afc1890223061c66240f381da00fc11a925f097e03cc6948e33032235ca079c0310a1e057c07981951c6e044406d8e22832b06240c88d448313086410a415f842a086468140f3842a08646d4404b82be012a076c0ed19a21bac37986c3042a0cf419f83411a0e33fc6968d3319f61acc184891081db00fc11a83450dd61bcc361821501da062475580f30432383a0c4c03107ce06246e2825b1d5a38cc90286b3108a09c48e78d73288e33046f5418987ce00ac1a0833b031236b46e586b3032a09542df84e310961f641b7839b2c2e36da0cac33f067600644c48a551b5106261f3802b0222030c06d8ccb279504462bd82150a520f9c015835903e60cf419f8341067609542df859314d21d5c42285db0736473c2259617031103b611a803f068a1bac37986c306b208540f980ed02220f9c0ca8ce7197a33b463185290af609c49008cb30bc2114c66f419587ce00ac19e833b030e096c7568e330d661ddc8e0418784360852088c2151d56086c67440ed868a0854061818701da086c75540ed805608541f3821b1b8a3ab46f08e32807f08d410a81ff0de61bf40e686eb067e0cec088817501da1754a20932f1ba619b4aea82c1018600643618537030e065401f8dad1b52372c3598a54832b0cfc19d8e0f1cd20e74947403f87ce))) (q (q (ReplayFast.packedGroup 6 0x88c54d8243146a1c2c224886f10ae27aa224c2231536092c15f8954849749a454c81d904462a6c38895c113522a1c02f84332c5e015c9fb8a352c862a4a11bc2431469088e1278237153229dc1118a9d2be2582a111c237044629dc12582bf123234ac32386291a4d092ea348a98846f088c12889a914ee07842418a9d2be2348c3e58751150e1f3c2288a92844708dc2418222846f29dc54c85cf0496199c11b424b94ee2a6438a825113522a742248db0846f15942b3871f046e08d41258a9f0d2229b4354961c844729dcaf882511352078454e8d230f961d442a3805f0446208451a42238f961d443e3878304a226a4543805f0f9e088c54984c583fe296a185c58f0615130e091832917f113060f081db150112f61de8432856f251c15b44a98c8e2292252c3112819051625c814489371c2444196e0892b116c102438387da4d72027c04f07050efe2188433077e105a1bcc53d02450136018804c8353171c9318986828b06a40a28c30850f0a241438e00845b10c4116843284cb09941bc44738e1e1c2464f4471848e26f2234c6370129119e5058a0d140e1fac4f744659e3e454410e90f888af0d4c39444518e462d72220c8b909b500a64968304804b00a40128eb687f7384c1fd413b8276452a21fc03b2545102e529858f14ad0fee4fd82c913c103c60b980f08553080443a86db0551094e219853704a604c434d43e58bc60a1491b43e38b7a4d544ba43dba34e1acc8d443d98e2a1c1c6a143b9824e076c03483fa876b1c3c3d2429b85364c0a1d9cb1b124630921c8c53304a257521c6c4170d962a3a1c4c6771206191c6374103820611821c2c89519ad0e0e024841686bf550c330435d8c46287c2568a24839b145c33684591cfa11746cd835d179e18bc6de8d0d12ba14d42ea888b07ee07344b3435d8c5a4c821a6c70d00ce0b9c5c893f281f7037406b80fa8683116403f40ad88160e42001c003015900f6001803c8363000c3bc41af800650aa0d3c0030ed505ce001873c8087000c3ba40079076000e0218441000e064c0018389034e05cc6ac840726a20d0469c8cb5043635d423b817c800f010c1af83e502e6001c0d7834d1aea35e444381b10fa10d360c9804286830e2400181a7080e11dc9d841b18fba119c73e8d38835f0d7c287804300560e6c1c1836e834f05cc021838502e6010c1af802b06ba1192001c4c30982000c62684c718fe0e2436e81a703621b4c0d7841d08360ed20d7c4c30982000c626835f008631b41f281af0712130c26084c7000631fc203835f098613042628c871cc60e6c1ce8e9f19c611ec49841af8986130400183b318d9000e001834d035e0944260838d142506be021834d0982026c61984c50982010c04d8c65034e06bc0d8847b153211040c98340869b000c2df817306be010c26184c507b20d3444389150fa213b4402843f1ace064c748434d80060e2420d83b880070f8c1c48019000605cc02184c107b60d3454c8c330882064c06d806d196911061ed8e2e869b0d7c02183e51c5d000e1f180c30712010c1af802b098e13041ea841d19060f6428980032796093460483b9098e130436c94191c9e2f72001c4c7098231f40b9804306be00ac00385ff098613141dc888728321f443ed8bdd08f220143a38c8500062dfc1a684410326359a1f1c3e306be0da41c4843107760fd21f1c43307110f6e0b980430322065c6b743d982e6119402143b5991e4f5c50e43b386be010c1ed83e51ce90e361af804307ce0f947514389871205cc6b143898086064c74343859cea064c6af437984a615ba1afc17306be354c02181931c9905ce92f80068087001c021845d19e5010e00380430fa220140b984511a3d010e1af8d0f005a34940218d2e86bf1164003c007070a59cc1bc84c3000e0e2467991e3100e1fcc1af969f07090d7e0038d2f070a0d7c1ea83ed0766345a1c4c45b070b001c6878379000e34bc69283e319f20e140169668870b0de428a80071a5e34941f18ce109790d761ae87f129810d7e68e8007800e0de4746835f1d023a1c35883b51c92064c1c6435f9d0e0fa467c400786f2115c288846900560f9c97991fb0fae20941ec8e9108d20de422b802b0a220f9c8fd87d7104a0f643e887dd071239d40038e63070a0d7c2338e9f19c63664019965e88d311c4227846908ae0de42398e712cca201c41183d91ce911ce708847188ae0de472683e9097a209442487df1b6511a61bc8457098e0f846ff87f5104a12f472683e1098e37fc3fa8825097a2024b32844f1d21119e26384c52985115e22b8e5508b611966bc81931d45001e2388407072631f405484dd000d115e1bc84571d2a599440487d724963a8a22bcea3032659aa1ecc3e909790ee62238c7c876b130c260924b07ca578a1c6c4571ac50e261ed8e3507690e161cd91f48707481c1c143799a6a3a9c0cb8e3c86e337fc8e48d1886c700ac2898de686bf131c2628041073a0e121aec3d907650d1612192d8868301a40fb939b0299097e3cc88748113219c12f898e80df021c044806e867f2a441708bfa867b006412895d90032094417082c914c50cee0f09624866749a412a4319800e0e4a188c06903b620b441787610e9e054c0d681f6812b078404a430d90ae249a185c70528090c261918d4e85634f342a28688833f) (ReplayFast.packedGroup 6 0x914a9886c910da1b7c23c83a30abe0cf2224c0b10d890416058851f0296006412881051c7e140c2b4824d08910416126850301b602c422c814b00321b2495586c517ca25f493987b5178a011c10e81048a075a7c058803707da052c00c824d1c2a11265f286c4884f157c1d585b700da28c21d9c55f064a56841d941838306140a210ca9114ea1f0454543a38032136c416882f0fd2215c1d183ab00da254c00c82511546200c51c8a36871f0064128908b17ed0c962d085a31621060e2d085a32cf905f659681792a6d052e1268427003205f42248251064a109cb4f817d0296179c126842101b60064241838f10d905f60be85e7084e5a7c68a417d8296179c122824d0842109c06d801904a206f40c18c0317fa01b42af8f110ae205f4784847d2aa9060e0ee8183160e317c03680af1962319c2f992450f86348c23e8c768be74bec4cb81ff29462e8a0c1c1dd008a1f2442b8585124e2c0a0a5c5e7048a0934210842701b6006412885f3037a2bd46168bed186a077427f95ad2d96151c6e687c70f961f0c23e8761248a30bc97d812703fe086c92386170306052a2f9c5f30906179c1268019130a34522f9c4272d3d17c600c928e8bdf38e4a5c45ed8b96006c42a8bff0ec22c8a27fc01904a206f457a8bed186a168c27f45e78906093400c83d282fb11f40be43af80d20eba1edc8ed07b5177e7a68cd31e3516d67d2821d1d7d16be84b90b9043a3bd22d4cf1b043a45222c8d0692b563b8410c8f4a89a7157c7a5440f892a09a61348d5d206909a692f917722ea429c2bd91311f86233486b80f9060e510c8e7884511164812075c0eb0c1d05b6043816d0455094e99b87ff24c1007e1048269003d070e25d84d2830b043c5a1418187ce2dc20bac44b04b64f740c04103849e19d4390923d036e040c71f8184820719d41279269081e164421984311d4224c4390923d037206dc0da81c301fa05d412982a12baa07e49a781031169094e07e8675081e1644127926908620b04390923d0372146caea95d7107214bc129403d808e23fc898914b1912388478d909d007a3eca2c8c1c3040914665948ac516b227343ca8b568387070c07e8ea10e42146c9f79269081e48f4a2881b90baa14bc9fe95d52bae0b04129c6c904a5070e9f7840f02ea3a8403e83f71116017c2c88f1a82eb1464390824d0386116c058923d049e06e40ba86192a3a16a49fe8e11082d102e20581bc8b53259c2d482170b57350478d45a9a0e63dec0c88ff8896b163c25a8de88a6f004c006807884a714dc1298dd08aff2ea41648c0c889b1c34907865a87a700ec18241cd883a0f4a07ecd9b0cda11344b680fd00760732226c66d0ab215c2089c1130ef907366cd8539039903260ed80c8868311ec22641cd839a0d022acc6c90baa1174102454f8a1649e2078c16f066a0b9c033870303aa18dc093936d0a86475ca6580f10ebe15842a785590c02028c05387b7035e0e1c2bf91988adf12dc9f2448f814a2daa1d7c1e3290e2eb448b419d8cfe1c240ee8171065a12cc2018b67091e15bc0ce40c9814a032209ac4b9026a1aec8ff8605075d166636686d70b95165e12a93712b6e1762247c4032b1e123c92e44578ce6115a2cacae728d22bea2c8cebf032e3d220cfc32f033d16162af88c284d74ae4945871f04d622542b945838b0636bc7804583873a0e8486f4581a42e4844a518d7e8af30d4407f45778652546a2b7c10d23fe38722b3c32d17f115960058013040e22922a2d4fb01a10e6e2d087112769079e2a28d9500fa058481e89011aba079c1cd81911f99158e018807d02ca3944b0d454587ee36544c485630a8a541400c8565009a00c4254888b125d159600c94951b29158e6ca898909060934a8283f711160064af84545803254146ca848b009a528c2f34541974a023229dc5e305061acc3094111807604440058dd88a6b12ec4604533ad72261a296c62d0c910a1e197823e84fb0a1c13e430b83aa026c1854527931e084a292c2bf24d1100e79b94b326b508fe383840327cd004611f868f0aa216bc008452391463172290c4bb296e0cb459a413b8276453228bc5f725722e7427c898487bb0f74b314511813e09020f2c1e503c627ea077c28301dd143620383f489e31c546b244ef865e1972274c70b13d500560df8014850f0a1c6c840df853e037a239c71308e5139e3109638815b14ec05643af83ea29a216bc4b1075d055616b815486ef0a7c1bb42b584ce0ad2270c1e30575137e12888dc89a7380cae744cd863e4d52264c3ad2c41131eae28912849701b44d94227aca65952111c707281906f60de8a9904964fd41118a77044e2a7a111c24d037a2a644d482231536090c3228a34846f028c0af41bd950e08dc0de8449890657c20dec483037a26a41118a9b046e29dc5d88a9c846f088c54d9269057e120c23b8a9d152a1ff443788572c4e08da0dec2231536120c54e855b049a29dc22481bd1246091451a444984960cb454f424b950e092c53b822315361124af880c50f8e21ac0de8a9d03821ff454c847715291126125960d123229dc1118a9b0906592c54c424b84462a6c125855f150d092e12582bf04462a6c2248a9d05e2093402f8a5d1352090c51a80a50b69112612684c7152a18dc22444c784462a6c1218a35135211dc6c68a988893)) (q (ReplayFast.packedGroup 6 0x9340a580db003209440ce81bd018a128c4b241458036093400c898f265e38140498245020a052c06d8251118e554c27f8f11022f01b40de4093849a006c0a5801904a2024c08b81451c0a4cbc479414588f2024a08bc479131d024e0a580190916024c08283f5028a107406e80d704ba093400d80db055e4d7c12480171aee045c5258421033e00d413841458036041407e86710cce0e4411a92af0931024e00c814b0916037406b801b020a024c07e867107220a44957846081f7041406d84231152005c74d86b30289024e0a580190916107400d810507ea03ec04994bb0dfe02a47ec84f504ed03ee08283f502960064245825d049a006c12880fb0cca549c312829f1662073207dc0dd01ae073c08f841d053a04140a580190916091412e824d0036036c0f7824906360c54349890301f6253a0f7c0171aee045c52584210d2a07ba13bc27724aa1182186c01928a20af20a2c24504ba093400d814b0032094452b8b73028a2dda15ccd77068e24620e6c1cd07a106160c28a7e84bb006c12e96131c09097600d824d0032584c4c786c90477117436241f39ab62ce20e1c3cb079a13d45984115820a247a02ac3770229006e00d862d00a906760828d14818b31c4a348c0280ab1b2400dc24500360154062819d049a51a4388814b003254c40e184d7105a20bc4358857029607cc57885b717f107ce2ae835f0db6155a0e1c019029654c412885a5083a25ec25c83252b41067606280550036052c00c824d2a6221b40e1819d0b4a39ac20e88bf130a2f6c25c83b2833b006400d8055018a09340e1814b2a621c4408280db09ae20bc42b823b05ce28fc615819d03e613f211dca3109d22a0a0e1c2e305c22e4c37092bc818b006c00c80c503860b8411d93bb148108ee06281c305c2015400c814b049a54c400d85a3047606f49fa88af28d6157c19f423b8b460b8400c814b049a54c400d841d047651ac95e855f0d0e0cfa11dc2e105922abc9aa85bd0b9a22fc1d68a551016297a0e1c0c50032052c126953100aa006c08280db0386168c11d825d115e0ae420e84b90b461c4426b946b105208642af924525f62fba15ccbbd033a06f212ec01904b908ee0e180c5049a015400d80190476097654287f7067d08ee00c814b2a6212e40f9c5a3115e0c1c38884d728d620a410c855f248a206474b92fb047606ac43d935f26b22fca0e1c0c5057e00640a5824d2a62015400d810501b62bcc51882cf15a2191c0ce8add2aae099c0fc82b8833b4f6c4158851246a12e419386b90d0210bc448927b0b16365c67b40c58032052c126953100aa006c06284b90306051454285851481060ea348bfa828b1fdcb258af2818b006c02a87110032052c126953109ae20d43e6882f10ae55840628a310b6e1082062c01b00aa1c4400c814b049a54c426b88350f9a55844178857105249144168761018a2b9c5fd85a3246622bc485841d08f22fbc5f892fb04364daa062c7f7164611e457540558036052c00c825100aa0934a9886df0306070c26b882d0ec20514062825d164611e460941458036094402a824d0dbe00640a595310386135c4159235057e0cf40f98c2915020e3c1868145122e041c314819d05410c36323825117d2527c13386e312f107ce00c8251257a0b846fd41c380320944698946905c236820cec25704ce2fa436f84db26aa20a46148bc70f6e420a0c1c01904a2316c5468bf705c21f0202ac24d04a215c400d88b901b6006413d80c503061f04613897b071e344402a92d2830730a421b8c9e818b00641288df0803709340a580db0032067400d8c25018a1074600858f14fe2fd40368c25180212ec7aa40c58296006c604819d184a1c1400c8a7f048a2bb406282bf17ca2fd42af806d2466215442987e9248a4c6497d83b1182103160a58aed0e0a052c00c8a7f17ea157c03692331bae215200dc2450296006c0ce8019156e54c41708b1b0b0a315a00dc19d0032052ca98801b018a0b840f9832d038503160a595c31306168c2af824515f5006e0ce8019029654c42c781f305c2006c20e8c330b0a0914582401b833a163c0f9819d2d961f2442b87c3248a0b840a5801b030630f200dc19d018a00640a5953101b61684493801b2bfa091457d899725f62e6410d82ed1e0907ce0a58019037a3cdc20e87c915160c3455040c5833a00640a5953112fa03140f98a7f156a124c2ae89830b42163c1d18aa083e706740f9814b1846157400c897d01b609442b88bf500da05f20f9c19d0032052c4be953104a207cc00d83b58abe1cda0f9c019029654c44be95610b4607cc1228b1883e700640a5897d107d031600c814b12fa309464e883f018906760a5825118420064a9882510296326c00c8ab305c252dc3e288510f861edc3e587ed0ee21f1c3b080c3033a323c62983b500da2c8c64581f3176622fc17691ed19ba2f821dac14b003209445598c5300da0b840e980db193215c473f8d57076a015678885ff020e01521d1c41d037905f601d8f10820b116c12680b10d8a052c00c969f089e107405883a3188a122c06d8adf07da00dc28f817d020a11641b48251048a54c436492730542385404186df0f6a095c30c84db105a20bc3f4885708920f8c7358427148a1192224c46b17d211921d1c1052d3e116420e83690296006412884490be2) (q (ReplayFast.packedGroup 6 0x3dac006800f1fca01dc7d98f8b119a1acc2bd8f9500e209cc13783d522ce140469d4077805a03f47f293ef1ed603ac151840f005a4fbc7b580fd1fca10fc007807b007603141b494ab1f2a01dc27685db04ea0c1c07182f3024618040a240e3881e00b49f78f6b01fa3f9428d80c71d7e006c21f802106d2493c01d80c52ca6267c215926d0fa2001407280e303aa473c0d8822f1f1501de207802d01fa3f9421f8021022601ea016c02d00ed03c628d82a5126100b67d280f11ed600b42768fb3081e0da47f186b3028b222c038402d8516103c0168fe3022723247ef40f181fa3f942078cd51d7e009c07892af1f660a547ca811310ca1f64215839d1c7e360c7e64113881e14ec7f140f19f4a335475f82171ef5031606286510282103c1b4811301e200eca3b93ef1fc63f947f0830500363f7c44583f7034a1ac412786c90f260d3463a40f181e20312089cfdf1a7e3eca078c2e71f4903160628141126203144bb8fe1018a3e9402682191ef503162078ebf004e0da40788fe5018a3f8c0898fe129d605147b584531fba17845d586b11fbd051620783e51f2a086c0888f7a8227031401d80f11fca4fbc33a8f6b024603ae1468fb2818b03c475f8fa502923dac062840f1fca14549578279052a3ecc7ca85e31fc63e2c359857b01d503c675f80f11f4a052422e8f6a81e3103c07e836929d63afc0a0866f0076528412692a48193026c4844093812603c40894093849a28240498c5b040630d4934824301360afc57e814503aa019c064874d0ec24db408b40938126313a08bc4771891024e62c824d1412075408b814b169e5bacb438a8d04862e6c57e8337024a08049ff80a50125052e3b98145890a2a32078cc59049a282404d8c350406316c4af935f17a611dc2428c4901e22a3208bc16f02e22f4c9af8c4e8227044c0b78116827f0c9c08bd35f17a5044e1268a0903aa11dc2428c49151a049c0d8824315f90416506893513c9037e05c953c803326142428018803f167c8f2401981be16ec4c28b9d020a1c0415f80190172374c00f898108665a7c089821d245d007e0fd86630412141c10381f90e020ef46dd8295253e007a089c985003202e42b8898108665a7c21d40df971226145ce8019017215c421888bd01be25ec4f78bf717de154c8a481971945037e26680de820b01345ce8985003202e415f93750dea112c01880bb1ba5036e4f794a303fe2fbc97d879d1062524a05cc0db01720f14b0782e318aa035c62e40df85c62f5205cc985090a037c4c28b9d057e39745fa81050836044c05c91eb06ae0456b4f807e817309444f78bf503c6037c72e8bf90226136c417874f10561fe491a882d10222fc4082841b130216c405c40e9814a03ea05cc63703c6026c25b8987019e087404f81ab035a09fc20b815908da0eb407480b907d5044e23d8984820b2fbc12889ef03c6136c6538829042e4914080d2fb01f7091c57340df930a2e741e28663057e07ec44a8517117a262c2ec9375009a29142d440dd83120a6a05ec41b0b623a0c20a80bd0225036e242898481b3329c62040d78ace4de200ec01d23220e848b040c58b6a3f82056c4771895024e3d881a68067032c0d588168037006c2a38033048a093400a840f06d2006444583f7022e13fa00dc015092a005401980c304d2021c00d809319123ecc037909c81270054019824d1116030c00a805d04d2021c00d924d06de1f6c3ea8747108e024c05680c51f1608a434e8833007616d2062c015018601bc0cb90b6815b3f8403790b8803709a402e83a129ea53ac00d91aa8067005420780ad018a00cc1b48015003225ac026843b020257da062c0ad003252544b5824d00660da400a80c3009a37b4018808703ce03147d2806f212d031600c85f109522612056c015015a3d3c28a836901863afc01585df1dea3d3491793ca815b005492f85aa812700540618fe316fe42ea043c369249e144c28780fd235501de07e8fe480df00ac2484055ab5a259200dc0870301005600c825102960414126825d0126051406c82bf002a166c23c935d0812006c03b88fd037a396c06289650abe17b200dc0150126052c0a2935d081211e405680d90cd219d400c824d0036528417e82bf020a015415682ab061a03ec4b28a4b027e0a3408a4055802a024c0a5935d08121bbc12e824d0036041406d8019062e20cc169831d00da10b200ac01501be06fc06e801b01ae0974128814b01b2115c07f824d062a092200ac0dd01ae0974128814b01b2115c0a28675057e024c122824d020a036c061805501be00544b88bdf1cce06049ae89650daa01ba06fc0dd0036035c12e82510296036422b80ff028a19a400c824d05fa024c0e782bd01be59d4b7d40558cd219d403b82b300aa073c00a8971023f0d9c5ef40d9820a006412680930036047c48c83d70036093400c811f0126052c9ae8145020a036c20380d90ce20ae206cc09302964d742048407028a006c1268019023e219c323810501b6037c15c80190036093408f886701ba035c0e7813d028a15cc1308245020a094407e82c12596479c95780d8823f041468a8093029606749ae83f9072205143338671048a037406b824d020a036c00c8251018623f40de80c512ca01b47898eb51e0e00ac8f08f0b01be073c08f94c918021614582419d8126) (ReplayFast.packedGroup 6 0xd0c32380b904764a6a08bd469022e0d0cb0980b8822f006c38a93bb01cf039c5064113848e2bea07cc1e1068602e41a787cb1062121407c8c41292630f207cc1e1068602e41a787c3248a1f1c435850501ef091c1a180b928d2165462a8cb7188d03c661b80c91881039e0f0834301ce2a4419f806709020d3c0d6939281cf121c0738c57068602e4a3440e781ce03ae212800081cf078461c834301720d3c3e58751013646341238b0081870ca435f8609250a126c36b867b0cfa153c267409383c6076c5fa848514e90026075809318a6257c4b08009049a28240618bd301ce21c462d40e7801203c2061c009169e00ec075824315fa093450480a500122d3c1ff8b9b01ee316c07c80c3012657e491e872118b20b4487c80e700fa369454640f98672030c627809318a603ac0f681e914122a3405281252db103de3168e068013002404980eb25d2316c19780f71d42316416e815a81ef2a3406180932bf203ac07c824d1411002606180932bf203ac6298c4f17a60c8c07b825704b22e6c3138c5905ba0d2c87c800905de2a3207bc0eb0186024c5e98323189e314c91087bd10621dc407b8a8d1d4204ac62c40f9a60a019c78f40eb81f2024c62980c3189e316c25580ea81f3024c6298bf7018657e4b078b4f06524af2075cbf714e64af2073cc5b064e2f4c1978b4f07fe2e6c0498c530186313c0738c5908f6362462440df802a10ca049c0eb090631640498bf7090a2a3406f811703ba348c90487c681cb075c5b38403065a0f8492e40c38186120c07c8bf70186039462d868d02522a3423b8c4918b20dfc2968b4e81cb04a45468113186a03ac07c809b01ca2fda094c4850185044e06181290226316a094d3150185044e24280eb01f22fdc38480c3195a30fc0538481151903e606180938906024a061c0c318a603e462d811301d608fc61a40c381d6314c08980f918b6030c09484310972451a094c0f918b603ac629895f12c21b4449d8bd281f303e445d8bf6822703e45fb813f1176316a07cc34302ae29cc0ab832901e3583c5a740eb80362822073cea114e503960ee87090d3a0d0c53982c70f96006c5048535186a4e1c07280a7187d03960ee87090d3a0d0c53982c70f961dc430e8cad18a612e475286d117a5038e18d8315052e240a06bca8b05ce3152069c4850379022e0458d6a818b4d4400b408b9f72455c92f845b226a456444387d5108e42843ef915080eb15fc16882e3170d01ce22f8487009a117c0398c95256a50e422c851d04a2305c12381650002175c2e880750dda0c5c318803d08be0584000805d00c637541278251011603145c2841b00f503166e489ed178a051c2b0956a811702e436240758a3a094460b804d0062248426582ff02e901ce127804d00e649cc26f845f02c201d495a858108c101d616286c480e7117c24381fb048e117c1278161009a00c401e805d00e65a7c24a8e110d8a583c20d808300f501ce0fd845f02c20a841288c17089601340398075124200042eb85d1059a0e1203ac2510896117c37286f50bea034c9af834100e901ee12880b907f62ed40ea84f1194e15fc15d82e305a20294568407797f2035c62a407582c21182039c1fb08be09440b2804d006200f49ba88bd010613e40ba83c70782012a038c41b2455012e9ae8000807b09449e1402d80021c5a010c6b3026d002e1ed813a800316fc0008021001600b401e849504d2021c1f3804b06c61f5442391f9009a42e484b821920b9012e24a825100ed00f6000802d0016008412385bf081e16bc2c8836900560f9c2bd8ba503ce1d5a016c00b0042446c0bd800b0042446c8d5804d0432421a005c24f0dee002c010914b187600b4906824f235600ec7a6821b210e09240888316805b002c92f8e64801700840588269000200ac12382510b7e0f9c016925f0c1a12fc127800b007a15ec3ab8d8f0322569201ec03b217253d477a909d043641742cb8832805b0004058826907ce0084043802b0b7e00b4127804b1cde53d485e909d06de47c48fb402d800202c413483e7005616fc03840218a8e03f4128851b005a091c0108215092a01fc3c580730a8214e45d2826b052a2d841fb9167090e00f402f8d4080e701fc3c5928b0e3e4b2a010c0fd0b7e000403d80b104d20f9c21f802127de01c67219005217a04a484e402d848e146c0639321049e370c24a80fd04a20df4016829500e201d409c886d2236430c84b911d220603bc87b4071805a046c990402d8ba6173c1be93210a36031c01880fd04a20a8449880f102ca09942fc825a800301c47f18f8b0af63ecc00d8fa5005a103c04580731ed6497c7f2890f119a1acc14484e51f2a217c43280f9239e1f641838001085501ce7d9810700e5022e016840f06d253ac03bcc1703cd01ce69f8fde80e300b47f08f8b1f6601c418380731fa6022c1898077022213d47bd80c704363afa045c40f06d20fda039cfe3005a3f84207807324ea1acc3c88fe50fb212fc4428ebe80ef4d7c00d803b062604440e183d11c62296c8dc8de324561bbc2bc825480e3103c0168fe10a1e03141b480711fca12fc92f808b29d63dac7ca80e7050249b2038cfe30af607d401d840f005a3f842878359119a3e54088921101f23dec7ee8f6b0a5217849168842805b103c1b4802d00764fbc21f80fd00f6))))) (q (q (q (ReplayFast.packedGroup 6 0x59c0b08141009a01cc6e986f511624dd41628273005a09f470c88f8805b0014939801b182e00f40f38167009a01cc57280ec800b00f40b38073012609e401880790072059400d825b182e00f40b08141009a00b4793848500c6013c24a81e700123a2c06d8269010e036406191ab2092118c90592dd0fa2468c8e880a906da465c8d283ef000a264c1ee40d98012006c02e87370aba036450540db8036059c2b140c384d246248249085010e482c2989478809f00b40b2801b0062112c9ee8079182e00f40b3804d086210cc728804902ca059c02783bd247a2f6406e81fb04d900b62428093006201e4024801b182e00f40b3804d04aa2b940fd8443086213e424a802d03ce2e72049c03100f2012401e8167009a006c0398ea104aa374c22185b880df13ec28083971ba212f420b403d9b8e37e40004025a7b20efa003c0071e2a116c95540079d6e00ac00a808b1e463bb41f380071c85005678d80150baa0094997810304aa296c9fe4025830e3c6a003c50b0af607d42af854d0aba3c6c00380c301263c52003c5c30b82157c2bd8cc9007a178c2f585e50bd23c9478e800710f2497c023802500de115478a406f87ce47040c986ba807b3bec2af850b0a8e15ec01e80b102223c5476d811f00560d8c8e0806f0fa219ec0ea91cf0456510c1198545061d00f678d855d0abe15ec782821901263c541f3802b007a0d8c8e087970fa21ee48e790832885024e93982791c22024a061c35925ce0d8a049cf191e3e024c7578f248127497c955403d87ce142c2af85c106c601bc43a856c8053160c86d90d5073e3bf2008c24f0036004401e8001084a121420f8bef13de29d403380a7012603443a480db0e9648d440c87fb17da1c8c2e8802917f6091c57391c517e638a44628bba8053030c0f9802905ae1a345f940db803600444f78001007a107c5f780a70126121453a806701a21d24922807d084a04540ff810081871c8c31688ef19862fcc6b491ad177500f6127803d0186093c064c4870171030e127801117ea00f4061874f105e121c72e9366818700f424380c901ca004400d8bf517de06840618e5d17f2039c06d80fa81cf00449b38829248a20b44358bf917e218dc70b810081cb004400d8bf501922fbc0d080c3007a0bcc72e8bf9048e2b9c9b38829248a4bec10d957108f62fc2064c01100362fd44f7800108362fb404d80e92d81030e00d89ef0186000201ec01b002206844f7800114ea019c01e80c3930e488c5f6841b17dd00f60088a7517ea006c4f780010e9a1d3c3b0882f27b652245fd8bf90baa100423a8b388023006c1a18117007a0afc0618e850022281c545806702761d3c3e48349069e0ca472e82ed169900461a1801b01863a1401e82bf0002109420f80e50022039c064874f0f920d24691883305da03c2064c0c9130d00460728001083e10941a1801b01863a1401e82bf01ee191c176801106921f2c3a880f90192017a07cc98702550046008849c81ef00f406183432c1e0c12072c001083e10941a1801b01863a1401e82bf13fe280407280f71416348c3e58801262a28148e2847081ef269c15f83430c8e0bb44e5832906921f2c3b885d10052154434689e5140a12c418440e5884a27fc4d387230546283479b84bb0f9603943b88a0501ee191c17689cb061227942e8921a81ef28145068f370f8e20444d38343060a282c13c84771406501c21a826328320412061c485007a0bac17982bf022e0d0c000801b140e25644ad8c551cba2d340f08cd906521f1c3e587c510d6200442880f718ae14d4619841b187a029c19d8129012e064c06140f788f6045c00d8a07007a0bcc1a18e5d00020bac5a6832918aa0afc66c87cb276e313407b841b01f103de00d8a071866264c46040e78036017c6168d8b187100f61a1803d0ca202e438780e7022e000400d80f726ea4e2c09c81ff04ae078469187c3248a1edc09f8145187a4bec089414583c200042d8841b1866026c19d81ab0a42315c38c8551046a2f4433c831f061d04ee911813a827f109420f81248277000461e8987083630ca07bc343007a194405c811700363a1469187cb0ea203dc5038a8b00ce208408940f7807a0d0c32880b900363a1469187cb0ea20004212841f0baa03dc02f89ff0257488c61640f7803601f407b8f131e1e0fa475a40f78f961d4400d80c9140211c43e192450f96200497d941f04360eb471c9126819303240338a88807b045c00d803d1416120c50340f1868602e4095403d83c2039c08b8343000200f407b80b918aa109420f80f1025617443a785510f922f5418f834881ef039c08b871f01ee04dc33b848309d504de2ea800081ef120c545847900ce05540938c46807b0d0c24380b90079039e08b83430002006c32380b901ce04e407b803d98aa109401e86af026e30da09cca07084a00f435789ff026f116c68a40f78e1e039c1a186470172045c00080f70836107c619809b067606ac36281070236275c5a640f78686191c05c81e11a461c3c073864f022e00040928425187a03dc28241298f56315cafe8609051d03de3e192450f8e21ac38780f6824b121402540e7803600040928647068602e4327848b083e04ac38780e70c6204dc4d38a0302520b9209bc1e1025234da095c01b141631749538d8b188104a62ff8b7c824b) (ReplayFast.packedGroup 6 0x20bc3a781e301a20294574870d194e2ff460180df2c8653ca04bc1bd012630040f181c7012e3014af88e8e812f071c0de80931802078cb098c070e0e088c653882f17fa1d3c06880a515d2091c5f68c011806037c3ac93ec8067032c5a181ef03aa025c5a280330b42029c59c8143169212e47258ca3073e1f8a065c033012e2d142d081ef014e032c5a48485148e2ce4b0988ad0245032e0198097168a07bc0ea870500ae2ce2019cb3d030a025c5a28b392c262d2401984851686032c09093db158220a49f686cb103208b41d6935b168100ce59c8097168a157c0f78b39148e01a404b8b452c262d2438282c510ae48cc5608483168600cc1d742c583de025c5a2961316921c14417940d09062d0a0c2cb3d030a263c59c82ff012e0b1459f82fd27da11fc06542fd83de075459c82ff0246025c5a2847f1686566c36b8308858b2ce40918463057e0bfc04b8b450ab607bc2b882c500d60c3417e830910b61662186d3ed06ae3d2a184c0bf0b76025c5a28b390e1612145a180cb045a105c5a083ad116d0bf60f781d5012e2d1441894d705f90bfe0918097168a07bc56085a316b6291c0ea959b05fb12145a142e58aba0aee6a894d70db60f220c2c123012e2d140f78b39046e061452342378ab61c2c11b885d10e6593211bc7530ece07dc0d693e0830b048c59c8485012e2d1415d8b42812f061411b809685a7106c00042698ba2000204bc097167108de0f78185148e2ce4000841f167a0ee423b8b3e830b121411b8b4903de2d0c1348b3900024f6c417874f030a106c9bd8b3c830b2d0c11b8b4916722cec9ed882f0e9e061211bc48516722d0c0f796130002048ca49882f0e9e061459d841b167a029c270418583de01ac4c340979686025c0f78a47281a20bc3a781f703de02941238ac082872ce45a181ef2c26048c5a2855b0a5658d2065cb450abe032a090cb4303de1c44134962e81972d0c0f78b4506f61c44134806b275d025e38687070246584c5a44033848e291c5a28033012e1c44a4493db19fa048c5a484e7168100ce0908b450e2207bc2688a4704de2d2425c93c10196050c0c88033165d025e0d6882f0e9e2d143888a47273e2d140f784d1019a06446c38096828720bc3a78829066a05bc0f78a4702e6050c068412183de291cb09834d024500ce0f78b4909722d14930882b246a1c1c0908067006504860f78b4909722d1493088290ff6068404d8b3b030a2d0409092a0830b07bc36885cd27122cf2090cb45169207bc25c926110522064084810d03422d049ad81ef24c220bc3a788f500ce49049118236812f06840c28a4703de23dc47a8b49021a04240218b2f09724984414881926be2d04aa3935b16760eb4939806707e24c0c0034043897249844158851246a20a43db88350e0e0cd49b2908302de3a9434087bf012e1aec2f1812100860b4c0b942d784260042169c0a302d90b3611d80df07da1b2a125c06b04950b1e000823e813b0cb404e4195832a095a142c2851d31022615f8088838f071c04942bd80d2101215dc26903810ae60148355002e22a446684228563163c54042ad8c521c84081815c82d307a494f8169269e04ba155c8a102d10a8e8bd81ab27c90a7e08d8780853b4b64939807e80870ce4052804285372a4414bc06702b50a4616e855d0aae1b6c685428f8b42252a069c6c90c564c5438d86c70d16034c59883d081a71b2422c93c9278e0f5c5a5828f008e043c069428f96960c8c5e6428baa5a0ac2037c0110d31006e00d806e804b006c012428980362b92125c01b0495089e00d822683cb006c0f2427780360cca13ac01b08cd08b600d822c84e7006c1ae426f80363a12136c01b1be909ae00d876484d3006c6e042658036232a0e2c01b0389098e00d83fa84c3006c326425d80362eba02fc01b00bd096e00d92a684b3006c5f54257803627b20d0c01b0341095600d965084a3006cab7424d80364ff2122c01b1975030600d80c0847f006c12a423b803610c2117c01b1365086600d889c842b006c44d42078036229a0f9c01b13b107be00d89c883db006c4e541dd8036274a0ebc01b133d073e00d89e8839b006c4f341b18036278a0d3c01b1345067e00d89b8833b006c4e34193803626fa0c4c01b1375061e00d89c08303006c4d5417b803627ca0bac01b136d059e00d8a2282cb006c4f7415b803628320acc01b134d055e00d89bc82ab006c503414b8036286a0a4c01b1441051600d89f8827f006c507413b8036284a09cc01b142d04ae00d89ce8253006c4ea411f8036277208bc01b1421044e00d8a0a8223006c4ce410580362712080c01b139903ee00d89b081f3006c4d640f780362682078c01b136903b600d8a2a81d3006c4ed40e780362782072c01b144d037600d89de81b7006c51440d98036270a061c01b134902ce00d89f68153006c4fd4093803627c2043c01b144901f600d89fc80f3006c50c407380362742031c01b135d013e00d89f4809b086c83c404988f22fc201ec629071100e6045821d000d00c649283e917810016002802d803601f2002c005006207f427b801b0896013403c8049005a02cc139816102ce1214127927328724f7460b803d02ca018c1218ea1247a09f429786e71c3214641fb80dd086100b6018800503fa13dc939943900f2012400d844b007a)) (q (ReplayFast.packedGroup 6 0x458f40318c561c7414540298002040c11f40218af6003200bc6c92c1e50da009c00105622a12008c00102ea2aec55e8ab7029e2902006c51323e60dca000c137002e0084009800d0022000420d824f2c1e068401480b9176a098c1ec84db00d600da014c029007a0612014c0010022005c0108013001a106c127960f034200c402e8029176a0f6426d803784c620bc3a7922300e900a601e80288063004401e807f006246fc10980172c1e008401e824f002606cc01b842100ce09d201bc11b0d8900c6008800d002e583c123824f0836008400980b904c601ac03d4011807a00c4008847b005a06cca51801729ee04f40108013049e360cb078c8129fa0714109836108c90046018803d005200c401e8011089e01fc1c082d680230084009803d0916005cace811b0266198c00687a900222b7c8f5841b056a262c4674011802200c40098021007a122c00b959d03660034109891b161a0fb4250960f018100c60188005007a005c0108013001a0144025800100aa0fb428f80370106113c0bc4055807a015456f80170042004c006807f07ea0f0c1e094fd0cc607e40fd81c90a0d0156006841b268601c2028c0d51b06008401e824f0172005c009800d003a116c22784590542377c01c824704ce122c5e28257028e02f40ca84e08097325c17182e711ce0a7c557403d8076005a018d60f002d00ae036806b04e603ecb0580c2805301740e34017826e49cc002802b0022005c01a80310ae9005e0fe84f7286e00ac0089273000a00341ea85bf006222a44948423002e072c2718355108a03bc8e7802928860644183949d123900c60158001001a106c01082af15be11ec739402b80421a640028247053900861278137004200140158059001a0f542df9613048e00c493992d9002222a41aa8017125215ec12483072886473c42281910b2624742849254806304dc123871f004200ec01e402180420044002803124e61cfc03f4031800a00c2010c005004200c601d803100fd008609b800524e601fc337871f04d2584c3349273001a001403f82bf00260f542df804b049209746a3921b00d651a44738f571e5a3d5476080211ea5012e4b9875d17be022c2d98e670afa087a018c629002604dc134967100560e0c0068d2706ea1902015c2d30019004e075800d801a00ac1eb80b1002500ae015804b0912004c015804b05f2093c02a8051000a30cc018806b000d0156009824f01260afca34813a8097012c009802b049e024c15f848508f60c22025c02b090a004c015824f01260afc02582eb28d2093c049813b18e62e8431c80951865012e02580470026058c01540518026093c6dc80928097093c2b587a31c3d00ae0de8013057e0954015824f0126012c176805f28d201440639613065a31d2028c19b0025012e02f8013057e093c049802b006202d43e38761037a2054093815108f22d52018d6131c3d00ae127805f0056004c18183050dee04dc15f8011006204e42b0817c80630fe400983030022012c04981bd077229bc23b8c688057093c0098093037a04dc15f802b08a2020402a402b985a04fc5378c60802700340028013022a00ac02580512d3e000413680110062360c1fc85bf071a367c49488a91bfe47441b888451e5e142c8fe40318002003400280130056012c136805f00620e6420b4031800a360c08a402b800a004c127802b0366121402f402b890a024c17081bc8027003400982fd0062448a009c00d2612004c4cd85ee80270874002800d2d3e10b2006c005002604546c1802b001a1754046402bad3e0034009800500fe360c015922b01920314494819700390326127800d0022004c22880cb1a2a0044064928e8197024c5ca82c912c900ae009800d000a01fc6c184510e3e1c9438c85d703ce02e4afb8aca802700ec00681370b62004cb38840708a20afc002824f01960bcc008969f068e007400b88a90056024a065c013049e5122063c3490f961d44a348815270604ea040c09328d204ec03582fe80df01b4061404d8622524a009c0010076003409b824f07a65a7c002840700de058c2ba400d819600ec026824701020f3c00680131329020627d84f50101013612780cb0076013400683cf024a0acc182404d819600ec06381c3016216fc30692a303fa13cc27a83cf0026093c9af88ab072a0924003808b002e013410d90591eea2aa483840c7818e13d429b83ce8197032c1e685370196091c6aa811481975a7c127935f026e001403f8d83048e08340658010841b083c165820c861b12dc2994309861231cc619813b08d23192184ccb926a90bfe049813b05fe029446a42ff98e610e409d42c581460342139c06d00d603c2060c36100d609ca015c1bd0d6e51a41624021874200ac01080068123024406042fd806224941ef9114858b024c09d8c752c2629bc6394223805a06ca0f7c4850059071e00281b38d8a06cc22d8f0683673c4c1b48eeb1d6a3c1c2898d21110e1f543c68006830b116c362402f808e00bc00341218c1604820a1c34707ae06cc44540cb802e0d1c2b54093812606f4242809681272fb40498c050906025a049c09301962ffc1dc8bfd012e15844a0854318061c0c2288559180d04863019200819711dc04bc0cb090e025a065cc0101262fb4602806b09c2032c05288e48197024c6008bed2926) (q (ReplayFast.packedGroup 6 0x4eec09c40ab82723a849dd803280a7014c05581ce821b0adc20b40ab815604340298139159a584c09181dd069a28b20eec053021a2b34b0981230272078c0a19611057e0b92086c0530272050c055810d02460d342ae8a2d03d24f6c416878303ba2afc177923d0dca4dd40ff8ac303d701ac11041dd80a604e414c8ac2821b121c0a181390156014c9ed882f0e9e20b43b084b903c628b403392410d5a06b4a83814d0322040c9828038815704e40f185c50285014e1218143006602ac09c81e30e2204349dd84ad2c26014c5b6818300ae2d8c3688b3726a9043609180330272331cb0540ab828604e493088350f9a090c01984a7198e090c08681430272498441a87cd0066457424381432d9602aa086c1390286498441a87cd048600cc2539613198d007e340801f1d4a4d943df91ff0c6a18cc8f24043a4c220ac91a81e300860434448401f8f6e1c44752868121064d940d783270f7e181c93d85e3003d018603082c483a318e4168855d12a9066e12180328317026c2b741438272062c0918129028600cc121819b014a1384004418b828600cc094818b014a090c0cd418b8272050c019961301963a840a7812903c62dac3a7882f2439050e0a1817f824605ac09c41438286051e243814e828732fc09cc143027235ec09c81430066121c663413982860afc09c81dd028e062cb08817e837716b49ad418b94a2051c0a1813903ba32a4b09817f96e61c141218ac72c5e2d320a3c1d503b9050e0028b4d0272157c0ee8143028e00cc0e7871303c2141446b84c516bd051e0a18b4d0272157c0ee8243004e2b1c04580a5028e08943c38751031603420a3c139169a157c7614143969a01ac0ee40d3a71a1ff2038c32f044d009e08181fc80430084364862d004e49a43108d61028d009e3648459004e12144b586c901fa008431684770286034a013c0210d92121422e896b00be4aaa010c6c90c4218b42428203060a1b249e38d6104060f54310862d090a1a74038849d06d600b40d990f321fa424c013802080e3121401686c901fa01c420c8d6104061884316848509ba11dc0bf86c901fa01c420c8d610c561c6c1fa888d05161bfc18c417fa592149a0a3c485131e0c140168d1500be06ca038cb2b00e235844454071ac1e2de40e881eb03e206f4049848308ee0b7c03a87c700e231a46178a6f022d01d6691956100e901c6093876110d6344c087807116961ff4091409782fe30ac054813b0332308c9ed871103ca025c9df8af0812f05fc615813b0332308c9ed882b10a220a43db84b90e2208c404b82531792051c26c87bf0d721a04105830f0456162c0dd86ba84a705fc6158199184612e4054813b0da2173460683ad04a5025e0bf8c2b015204ec0cc809706164d7c5e4417fac1e05fc0548af1014a04ec2d1819918461c440f282b282ff00cc09d819918461c441698a83021e05fc60a898f11a105fe0bf868d0332308c054813b088e0a5c24f42d385a611ec60a42d38332308c054813b08c60b4c5fc932519ea3032169c17f0332308c054813b052f0eb41dd839b181905fe0cc8c23012e583c14b817f250d0a5e09d871101522f24682854a833302a409d935f17920a5c602830b18561a34296935f1a0a00cc0548297180a026c0ea82d308ee121460a8a83024e043c0cc876d0ec22fe4034814c85a74d7c0b78bc8852f12145418cad181a0a5c05483b917f10ace9eb8bf8852f11dc60a424b816a0b3c0be415b815a158415941518462073a056c18318ae02b42428a90815b02b40a0833f0306315c29280ad82b6076c0c18c5700120a5c1258297015a0b4c5a9815b02a21d8c3a782431602029492042d380120bdc745815b03b6002417b82e918ba2e7c2ae94e6815b0a5c0ad81db0306315c0568008849706cc12580ad97f61c4c5a880ac84970504982418384960a6c0ad80092d4a0294580824304960cfc0c1424b890e092a166c3f50776072a125c15b00123174a4988350f9a1c440f193bf1b622c041218bfa8003000412542cb80020b32012c0010049006e000801a80130004004428980020a22160c00107690ad6000840a8567000429142b180021302157c00108e509de0008276854300042fd429d80021102116c001045909ee0008a7084eb0004a954273800238fa136c0011cb509a600088c684c700044bd425d8002131a12ac0011c31093e00082c0849b000413d424980020cc2123c001296108fe00086de84770004aeb422f80025372107c0011e810836000824c83fb00042b841cf800208fa0e5c00104750726000822e838f00040e741c580022f9a0e1c00115dd066e0008ac8832b000451e41858002302a0bec001157105e60008bb2829700040a54149800205220a2c001028904a60008128829f0004529413f80022d9209ec001171d04ee0008c26827300045b7413780023082099c001178d04960008aaa822b000453140eb8002306a072c0011639037e00080e481bb000406e40db8002036a06cc00101b1032e0008b768193000464640c780022c5a062c00115ad03060008c92817b000446940b98002326205ac001176d02560008942811b00044a2408380022a02040c001182501fe00080de80f700045834075800231da038c00116b101660008aba80ab00046144051800231e2025c001193500f60008bb8806f) (ReplayFast.packedGroup 6 0x4dc004813b04920134041401d80260034a98802d04c607f400f8c2301522fe454194d70e2236340359369075e0c445788f4b1eb20dec08382bf10da01fc2458d0105960f54364801c803f0034009801f016625f45fa823714fd007e009822f001a54c413184db2b4220b436d886b12aa26140478258801b098c009801f014200cc006822f05ba028c09b893d127e2fd40d0806b00ae302414481ff16f61e1c3c287830ea221bc42a8987012e171a051c00d003e078c050803305ba098c05182bb0011028e0f182dd2ae2070423d8080812f0b742e582910db616742cf81210cb500365fc8263003e028401980131846078c09d871100ae01acb178af1181a16ec05f8c0d012e307409d871103c62524aa08cfd1c4a1f8c356946d1bd220b441580a301321b5c2ce87e9246a22dc1d6815f082e042c1bd832f001a0e9a050c01f04c6004c0d080e9184604ec04b8bf90e2258bc02b8c1d2a8201ac5788c0d19fa1f8c356946d1bd238942dd80bf105a028404c86d70fd222dc1d683b7082e47441bd87d106e60e9a074c0130342007c13180e917ea002415d8d8d00322b9a074c0130342007c131806b01d203cc1bd80f705d604dc03583a90fca1fbc3f4880f0f121d4c42a80d1129606b436d846f1822528c0ff822081ef0dec009813704c62e34a3a81d081e7004c07481a1003e08bc09b8057181258bc57680bf0b76098c365841500fe0ef40798b8d176a01ac0e888730f120892079c66301e503a600f806b002608bc0fe875505320deca49882d0fd253fc1b481e7011e04f407481c3014a1382074c1cb117a08b4365813301d60eb432c408f802607f43aa837b00d6524c41687e929fe0da40f381cb0342098cb52959b2c6a027c2cd85ff082e023c3648e6b000a3d4a00fc263015203dc0a28013016605940d094d7105a20a4415882f10d648d4428885703a216dc07488bd003e0444295827e82231b6cacd401f83620514388820700fa098412b801e81ef02a40b280130166051401982dd03420702009c485002601bc0b2806714e901be035806e8027120c01081fd04c6004c6158199183a03dc04984af090a03ee0168f5281ef004c5fc80f701520084615870504c607f4242802d15063d2c0ed841900ae303207cc58f0351004e0f7801302820b9c1e981b28027121413181fd01ee008453a8f4b1eb2004c049841914f211dcb0f8a7a81ef12142418083028a0ac4004806b0042015409d824d04c61c0c8ef8477010103ce0fd85070412225a078c1d503a60112065c0050b21030e0028ee6815f072c286807e813b240c2c3815c810b09f404e401d83fa0074109891d08461ac40ad80ed010a23c204ec0f30065023e0e583bb00fd018e29a885b11024d02029cabd00422ad2022c08f018602bc029960f02ea0cb402292bd01f50116241804480a70114029848301f5014e04780c300660ca405792bc808b072404780c30e2602bc029806301e20114019825106524e5404e81750042502407d4045811e011407880c300a6018c04e8f36815f014c03184ad096603ec0108174811f072412181110b46023c07d848324d203c415f815908ee034c07c408f80a6018c0e48711048604440ac8cfd105e215c2db40538392032c0ba870500a604442d1848d042a086409180fb025200cc07b80c304de0cb479b925912461f2c3e1858b0b1e162440092450f6e06f46568181015e08f4a0f808f26be49e40d3867b035e179418740f78392120c078968709d23aa407b4129819605d409180fb00a604440e4848301e213a42ae860905ba548a091c1c9019605d4029811127b620bc42b85b702b104069ed882b10a248d441487b709721a0419384d92106224493d82110065014e02981750197008407d868d104e499c07880c30aee01a6b07803280a7014c9af81a680a7056402984bb0392163c1938df710fe215caaf81c880a701a407d81bd02b2120c03480fb195a06040e480f1051e21743e68f3700a501a69dd80538486030a022d60f02e900fe16c87e08067014c242803f0202053c02981db001201a402280330906048c934896b000e0afc065870308ee04fca6586b325dd04060298045006612140658483024615740fe802d044e02ae0558f528197014c01080cb0906048c01f848508ee295c4a08b68808b014c0228009090600fc029812314de12140a74045808a00fc029802103c204040918255198e260c1508a6f090a0ad2080c48300a5011601f81e10686014c0108045198e0b840a3871302021224656841914ae293c16384c9080504060a3803f00a6122452480571499011602984830686011409c8304808b014c2428227044500fe0298483007e048c0948053004207cc02280ab8aba0694934889f057e022c35b86b52a4628ba01fc03f0156048c094855d004e022a01fc0530156048c094802103e615740f68027007e04042c791b081ff103407f403f8252156c0299269057e07c4393802103e600fc8d8812b0d6633aa09cc48500a502ae0298045890a09440eb8033024604a402288b303d901ce2ae95a080a7014c055817e80a702ac09180530272050c388803303ba07cc45d807319fa20bc42b819b033d077605581230272014c0a193db105e215c121819f89d2067a055c13900a6050cb0981f30156075c0ee80330486067c3fb81ec83bb)))) (q (q (ReplayFast.packedGroup 6 0x3d2c1a9835103fa15840168055255901860098d0080ab0c0424581cb031a114c6678c511b6a03fa008c02b03fa00342b08003005a013cb078243011601547ac80110d6e3d4a02ac00d0ac2000c027803b03fa00b41738f10809f000c00e402b800600b4006856103fa013c4be802b07a63c42027c16b0001000e006800300020b8cb05800d0006068400082e31a46013c41f8148809f00040d082e31a461f1c3c185611665000e00280030066013c006856103fa022c02a870d2a160c8c0ec81c100c220b49b340618f0621ac32f85ff044a01ac06d8e07038d0156027800d0ac2000c01981fd0116015403581b305de0d4c0f4832f00c205e402582430e8a53140634061801a15840278003006607f4045805503aa0cbc385962f00c2090c58d406183fa022c019832304864ba457140558292090c385832f0646061c04381cd1c0e5adc2ff811f0c723a744344003809e00342b081fd1e4e0bd440691271e2201ac121808b00aa05240c380870b461a941938003039a0ffc08f405583b2070406d84b92241013e00682dd0066046c00682dd0066001415f81e903fa1e0494f8243052616440fc807f02d2072a021c11b00650076035806d008900360fe800d039e00542af801d002a157c021946d03b2135436b859b0b462c3c414882f020a20643a7806b00de261cb52837b1612027c20b8131075a216458a4043802a157c0fe82451632059c2d1806b03aa4f5c06894250d9a1c143a68749193a1fa4922881907560ea493283690a260dec0f3807f03960f541fc8229108a4744a2588591176324200ec08b002a063c0cb801d048a2c640b39425019e01ac35b874d0e9232743f492450d920ea474b837b03fe00c200ec4ad097256842d18b2111762c5200ac0b901ca037c052806b03c603443a7882f053a135438e86c70d1a12b4060400d801a02e4121800128d2331c1649355049a02d445e831f0389003600a81fd001a0afc121801d14b6072c065401d80020b241708cc70abe07fc00e8bb502ce25f445e806b17c645cc3e38783044100760ff80010abe535c9aa882d0f0607ac02280e7117a099200ac243000207940f08166801b157c00a824300190056389834f28d20d943e38167190a1e0c0358b7514b5004e05783f680030004b09800c8003018c0068013047e00740d08e6b09ae20b43b0804f000203ac60f8937127201540d6806114fa019c34b814d02a61ab4019819102120afc167804317162f0c3da8005002a06fc0714061890e003202ac0eb2d4a01ac5f9400180c608fc00981a1003a39ac26b882f0e9e003402780610142018402a8063047e004c0d0801d1cd6135c414881926b60eb4027882f0e9e20ac91a882d0ec20254031808d127604cc006848708f200240418001010213bc5b5936b1bca00cc04f82bf027a099ca92810c80c3013c031823f0026068400e8e6b09ae20bc42b874f1052206441687e9001a4efc030807d06f6121c04c809715ce06ec5f7409980ae029c9208a74812f0264aaf855f00d60eac44387d107fa4d6a03ec0130342018c00e8e6b009e01bc03e800d090e29d401680671e7501f603180130342013c037823f003a39ac26b88290ff632949df800d120a2fbc52d8ae680c3013c031801303420184037818280c3018c04b823f0026068400e8e6b09ae20bc3a7804f00c2215c03e8057030501f61bd894d047e303c36583ad116e166434186850aaa15342af838680df01ac9fb404f80fa0514031823f0026068400e8e6b09ae20bc42b804f0126163caaf8164809f018c11f80130342007473584d710522064027807d26b60eb40a2882f10ae003405181650b6e0624365837b00de4fda051c0a3041a0032051c01d009e018c11f8013034239ac26b8829103201f49ad83ad07e502860c280a7090e2dac041409980d6033200ec00d003a02640358067090e29d204cc01d001a0594037c48700dd025e11f805500fa2bcc4cc963a80930294b52401d80c608fc00981a1003a051403e826127b620bc42b8049012605942af93af0b6e51b41bd81890b4208b49a5817a809301f40a280630bba4d7c12b401d80c608fc65380130342136c00e882f01261d3c06880a5009201546078af307761b2c056837b0abe4eba024c01303420034031823f09b620bc3a780d1014a20b43f4801d0092025c20780990abe0e940e1837b045902660e58ae70b7608b423c91eb0a21025e04b80928093018c25c800d047e004c0d084db105e1d3c06880a5003a024c65380990092072c04b840e8093068426d882f0e9e03440d6809f105a204400e809302620dec9d780092b421b6c23780488133166ca3081850b76070a04bc01306d2023e16683f680c7003400980b3026e06845fa855f2c2601ac61280f90e0a024c02b962f18122bb4031808f045a11e4222408f816604dc0d08c250e0a58bc5768057181201ac2af893f127a3064b0081710cfe023c24b958f075a1b2c1bd83a90fde1fa43a9885500c20334aaf8861013237fc2c585890b3e057c39d843d0ef5023e382805700d6157c40e881f0fd220443a7885707520eac03080d1019a557c43081ad0b16221c2cf87d10fba394c214838a80c74fb49a5841306f630641d683a926b6206c3f3404d8e0a163c25d8062803f1574a3086db089900760f1830c801b0034009801d028a) (ReplayFast.packedGroup 6 0x7c01580df02fa03240338127007e088a015c02b04460074004402bac2600b40818039003600cc16d802a80b3584c02c8707008a029409280bd05e20454100812d0c7e547c12f87af0f661b5c2d388510f3608e4143832f026900fe654803f07fe0714052833900ae05bc0b98749091d00f606e82bd0079005623c805b00aa007c268805701be123c3a7882f0f1e000400a800880b7002400f8045014a01540be8057003a03443a7882f2c26487402c405580aa014602b801f0b4601ca026c2670f6a06fc18a40378486007a01ac02d1516055403382e1036500be92f807f0409005e017935f011e2f5c00b402f806602b41b0832f08c9006e0fd926904860014390923d037206dc156862908f20e24458802f0b2214fc106805b003500be458809c80530754022401f839e007c0148035005e00dc02680e5020a163c25a82871c4a026c019821d05ea3eaa01bc029039e3a84014801f090a2c62017c01f006e00bc0268b2100422c62026c0291d42073a01bc01f020a584c0ce402f8052007c0e7802f1e4e584401982bf05f60bbc56c801f01ca1c440148035096e062c04d94d503560a8c41688890f620a049c0847b162500be014801f039e3a84590402980ba584c014804d148200bcb098483163600dc38884a5015900be02e96130052290416782db15b60194019402980ba120c014802f032a28ec25c8051005a28cc2af8f5280a30144017c1cf00ba0134033806b04460bdcb09848308f200bc38382bd26d62be2017c02f006501ae02681db039e0174241872100520afc16782db006648f40da8065018a2b540808acf168e18a40fd815c80cb073c02e80291cf100be037810f005d018e002897080bb007c0018afe805300a40fe404d803e073c0828483030e584c0ce84b90206007c0828483030e015c06c804d28d6157c0ab404d803e0414241818700ae013402e80d90b8203ea02ec0d9003e041424181870e22135c41788572abe055a028c01d1465007e028801f003a01ac0338a32809b00740ab401f806a018c026855d00d612d40f1805100ca1c2c0a0805d039e01b404d84b7031637a493082a3035a163441681070f621e0456d82d1054e0a1400f406d809a018c2ae806b03c6073cb0882bf057501ae328806a809b1944026806b8006055a026c03500c6014403581cf00da01e402696eb00e901e60108b0080eb00cc010805100d60cbc580406d80a201ac57d406380a20364035800880a3018c02880350ca2000c00481571c4a2bea031c0510ca2000c031405180a2015632880030011014624280510ca2073c2ae802d03fa3d64001858f1466055c02a86112aee2bda028c02100a202b2031ca3315fe055c1a68afa806b073c01a82f504f6000c177848500c61b24036803280df0cbc58d40638bfe121401a827b00062bfc0ab800900c658d457d406395fe15740044035839e00d475081fc806b018c01a84870066073cb088003090a01b65698aff15f62c04161950a806b00140368617006a4aac36280d5043a34f201ad25f052a00d40618dfd007215ec11591cf108a48144bf821d042e4232036c1cf03d2018ca18959d0525018e0e7805f000a0a7a02fc00b000a1e0202bc1e303be011202ac055160a064c02b81bd069a2c240e781030326015c0de806700f6015403f8af5005a134a02bc1cf1d42000c57a405595ea01462418002809f299c9dd8a60807f092c17382d1022900d60d99065006a086c8949127218a03bc84c4035a0da418482b80ef20dd004611d8273048100362ae825a8017003422d8011015e004422d8033020e11741fb888b0d92002c03c805118ea075438884db105e215c01a8c7b090e06f41d780ac806b014403c803f0126090c2748b0a80230044010800d0906116c0198107090a11dc0c683930832101c1eb81bd01e2000c0048e8b12d230dc7238c2e80230084241845b0066041c0d283f71116121404981bd1c3e09b416f826f00ea152423b87c7185e045c3b09582801b497c93992af000a0044006927d28a203d415c80890bfa1a842084017800e37bc02f400d80220014957927324be005c3649255006a0634a28817705722f5c0038def00be0fd41fb800d041a19cc33483bb081249ac11a40178d9206cc5be82130535003693983f707ea497c3648011006a00340568b7d07a60d441808243199e10640c6809104e10046008816302c2013c22e81190066005c0568b7d00a70cbc01c404f890e000a008c48703f9000e0018485003a000c008805324d1004601680110002000c02782e10366014e01d800c809f008400082af005a13440fe825d008a014c0be81e100ae2a947a5841901f206f2008c02d0006008400882bf24d2001c000832d2a650046006802d007606ca006c02d03fa00cc00e8011001a158402a804f1eb50156003828d05063b54a288f00809f00cc22e810f1da90036008801d005a00340d9830500060084027815b01da090c59080a52482375c3a6404f805a001c1978032802300740168007000600cc2688011065e014a008c01d005a001c019800300420044015c32f00b100460fe8003005a007400681b3060a097401080ab048629042d180d308ee2ab2006c003057e49a44c7400383fa00342b08003005a013c008803300560b74788402b805600340018011048600b40fe8561009e)) (q (ReplayFast.packedGroup 5 0x16c1968f9f21fa424c87a802303ea08ac1ad80410f2205b43ec80e106c6011c879801108b6004a006c0050016001c0d9801d0036000401a9613015a0024382826b0b921f2a003c0050016001c006800f0032000c015961100720b7429e40199d4200aa007c51b01fa093c13981a300b20a94042800f11d50036002800b000e008400681fd00320096934803703d248f437286e7005207a4021847b00624a7c3be82ab025e00940258590805300143c0802f00a900362438007800a001c006811d00ae584c013805301590036003800d00d202b2006c021000e0014005800d24d201840008985251e0b84323804d14d6018c190803f007200b4008400d800e002c00680370036035c004805104b60124089400d8002261494782e1006a013437c8a6a800f0014001801d2c26001c019802b05b6120c01b800d008a00f401487112c5d00ce001801b090600ca00dc00b0206006a019c005003a001c001800105920b84b098b25009a013a005c2470015004e00280390025006e00d8032803f09e402f40118022007a00bc279002d0136026803280a308c40284019803200ca031c565003d0186118827680bb09e41a2405b888a007a02cc279255d015e13c85fc80ab24ac019404b84620a4a023c0bb003d00fe44c8032806348c4019402f852a00ca016c0b7003d00860fc8032802b3e7c0118f9f2126022c87e896f21e608ac285946480271b14005c9770016004cb0980028027002c025802d04f20afc00182fb09060bc400e8007001a157c11283450f0e1e0c772875110aa157c121801f1df208042db8233023e07dc530400d807e090c00a400b805a09e40059613001a0c0401080b109161b24030802e801b00b413c804b05de0d1400580b100421b240188013005d002e01680ad065e00b413c800b00960034178834505f6120c05680b1011625c45ef8e59043e011c39684d92d1100360568009005a015402b808b001a001a02bc00904f22f5c1bc80710c12157493b8f5a80ab00b402580b104f20bbc1a28485007702b4004832f01160b040ec81010075012e016804b0002015400e8329000d015600080552c26012c0168279057e20cc056800b09061f04b44804680ab00b413c8305009700b413c82bf0002121c242800304ea0684004834f04d2022c74484c2807f0cbc025403d865e2ada01dc08b1cb2018c10f872d17bd00b601d803280570b540004019839e000c00c4015839e005400f802b057e00b4b0982f705e200cc02c8009041e015c00e81530ebe49143d6803d2a3e0aa40a5402d80560afc00a8055003e015c06f817d0192019c9b687630e9e123a015c01500aa) (q (ReplayFast.packedGroup 2 0x94034800d090a003c00180ad000207f419680090116157403b400f890e0036002800b000e06cc00e800f2c260034056969b0022120c013801680235a6c00281b300020544195801500b21b12007c0050366007400481fd04b6157441e400d80420014005800703660074b09801b015a00040a8800d08fa) (ReplayFast.packedGroup 1 0x2c0028007001a003c0fe800300125a6c000961124d2007c02e803a80035a6c00181fd000a06cc000815106520052004c00f03fa0014005800d0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33274 : (runProg 6 (evenMask 217) (s33274,get4 s33274 0) p33274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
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
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h20 h40 h82 h84 h86 h88 h94 h100 h106 h108 h110
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33274 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,(R Z7072 u85 85),(R u1 Z4 1)⟩,⟨(R u20 Z922 20),(R Z4860 u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1999 u40 40),Z5721,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2966,Z6464,Z2966,Z2966⟩⟩,⟨⟨Z194,Z3878,(R Z7360 u118 118),Z194⟩,⟨Z1294,Z5009,Z1294,Z1294⟩,⟨(R u108 Z2278 108),Z5831,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3128 63),(R Z6631 u40 40),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4400,Z7643,(R u65 Z450 65)⟩,⟨(R Z1444 u84 84),(R Z5472 u100 100),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2534 113),(R Z6052 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),Z6815,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z669 u78 78),Z4680,(R Z7768 u118 118),(R Z669 u78 78)⟩,⟨Z1785,Z5597,Z1785,Z1785⟩,⟨(R u49 Z2719 49),(R Z6234 u85 85),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3508,(R Z6929 u70 70),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R Z7118 u94 94),Z35⟩,⟨(R (R u20 (R Z993 u18 18) 20) u24 24),Z4898,(R (R u20 (R Z993 u18 18) 20) u24 24),(R (R u20 (R Z993 u18 18) 20) u24 24)⟩,⟨Z2065,Z5747,Z2065,Z2065⟩,⟨(R u106 Z3003 106),(R (R Z6505 u40 40) u94 94),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z302 15),Z3992,(R (R Z7441 u85 85) u94 94),(R u15 Z302 15)⟩,⟨(R Z1337 u94 94),Z5032,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2343 u110 110),(R Z5879 u70 70),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3183,(R Z6692 u110 110),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z513 15),Z4468,(R Z7682 u110 110),(R u15 Z513 15)⟩,⟨Z1504,Z5508,Z1504,Z1504⟩,⟨Z2594,(R Z6080 u70 70),Z2594,Z2594⟩,⟨(R u127 Z3297 127),(R Z6836 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4738,(R Z7817 u118 118),(R u15 Z727 15)⟩,⟨Z1834,Z5621,Z1834,Z1834⟩,⟨(R u63 Z2814 63),(R Z6288 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3553,(R Z6972 u70 70),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,Z7142,(R u1 Z92 1)⟩,⟨(R Z1181 u85 85),Z4965,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2105 u42 42),(R Z5766 u100 100),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3045 127),Z6534,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,Z4072,(R Z7567 u94 94),Z349⟩,⟨Z1395,Z5420,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5978,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z6727 u70 70) u110 110),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z565,Z4540,(R Z7709 u94 94),Z565⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5537,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z6118,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3372,Z6855,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z748 79),Z4809,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1905,Z5657,Z1905,Z1905⟩,⟨Z2860,(R (R Z6334 u85 85) u110 110),Z2860,Z2860⟩,⟨Z3613,(R Z6993 u70 70),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3845,Z7320,(R u20 Z147 20)⟩,⟨Z1257,Z4987,Z1257,Z1257⟩,⟨(R (R u106 Z2187 106) u110 110),Z5794,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3096 u44 44),(R Z6586 u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z406,(R Z4332 u100 100),Z7604,Z406⟩,⟨(R u20 Z1411 20),Z5446,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2509 49),Z6008,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),(R Z6772 u40 40),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4579 u100 100),(R Z7737 u110 110),(R u108 Z606 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5564,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u20 Z2667 20),Z6140,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3434,(R Z6888 u70 70),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z766 15),Z4836,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1934,Z5702,Z1934,Z1934⟩,⟨(R u49 Z2920 49),(R Z6422 u40 40),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3647,(R (R Z7019 u40 40) u70 70),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,(R Z7079 u85 85),(R u1 Z18 1)⟩,⟨Z961,(R Z4865 u100 100),Z961,Z961⟩,⟨Z2006,Z5728,Z2006,Z2006⟩,⟨Z2978,Z6472,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z201 1),Z3882,(R Z7392 u110 110),(R u1 Z201 1)⟩,⟨Z1301,(R Z5013 u100 100),Z1301,Z1301⟩,⟨(R u108 Z2287 108),Z5856,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3151 127),(R (R Z6640 u40 40) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u14 Z460 14),Z4416,(R Z7650 u118 118),(R u14 Z460 14)⟩,⟨Z1452,Z5479,Z1452,Z1452⟩,⟨Z2541,(R (R Z6059 u70 70) u94 94),Z2541,Z2541⟩,⟨(R u63 Z3268 63),Z6820,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u14 Z683 14),Z4696,(R Z7779 u40 40),(R u14 Z683 14)⟩,⟨Z1789,Z5602,Z1789,Z1789⟩,⟨Z2755,Z6248,Z2755,Z2755⟩,⟨Z3515,(R (R Z6938 u70 70) u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R (R Z7124 u94 94) u110 110),(R u1 Z40 1)⟩,⟨Z1038,Z4902,Z1038,Z1038⟩,⟨Z2072,Z5751,Z2072,Z2072⟩,⟨(R u106 Z3007 106),(R Z6512 u94 94),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z315 15),Z4008,(R Z7450 u85 85),(R u15 Z315 15)⟩,⟨Z1366,Z5043,Z1366,Z1366⟩,⟨Z2350,Z5915,Z2350,Z2350⟩,⟨Z3189,(R Z6700 u110 110),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z525 15),Z4496,Z7686,(R u15 Z525 15)⟩,⟨(R u14 Z1512 14),Z5512,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u49 Z2598 49),(R Z6090 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3316,Z6840,Z3316,Z3316⟩⟩,⟨⟨(R u15 Z731 15),Z4742,(R (R Z7829 u40 40) u110 110),(R u15 Z731 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5630,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u63 Z2826 63),(R Z6302 u85 85),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3561,(R Z6979 u70 70),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3814,(R Z7155 u40 40),(R u65 Z115 65)⟩,⟨(R u88 Z1216 88),(R Z4969 u100 100),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2112 106),(R Z5776 u100 100),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3057 127),(R Z6543 u40 40),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4088,(R Z7578 u94 94),(R Z374 u24 24)⟩,⟨(R u20 Z1399 20),Z5428,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5985 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),Z6736,(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z579,Z4545,(R (R Z7715 u40 40) u94 94),Z579⟩,⟨(R Z1627 u24 24),Z5541,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2652,(R Z6125 u94 94),Z2652,Z2652⟩,⟨Z3392,(R (R Z6865 u40 40) u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z752 79),Z4815,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1912,Z5661,Z1912,Z1912⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6344 u85 85) u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3617,(R (R Z6999 u70 70) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z159,Z3858,(R Z7336 u40 40),Z159⟩,⟨Z1264,Z4991,Z1264,Z1264⟩,⟨Z2205,Z5805,Z2205,Z2205⟩,⟨(R u108 Z3107 108),(R Z6594 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z415 1),Z4356,(R (R Z7628 u110 110) u118 118),(R u1 Z415 1)⟩,⟨Z1421,Z5455,Z1421,Z1421⟩,⟨(R u49 Z2516 49),(R Z6022 u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3251 127),Z6778,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z612,Z4600,(R Z7744 u110 110),Z612⟩,⟨Z1712,Z5576,Z1712,Z1712⟩,⟨(R Z2694 u100 100),Z6148,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3451,(R Z6893 u70 70),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z790 79),Z4846,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1944,Z5706,Z1944,Z1944⟩,⟨(R u49 Z2930 49),(R Z6436 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3654,(R (R Z7031 u70 70) u110 110),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,Z7101,(R u65 Z23 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z4870,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2025,Z5739,Z2025,Z2025⟩,⟨(R Z2988 u42 42),(R Z6488 u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z233 65),Z3898,(R Z7422 u85 85),(R u65 Z233 65)⟩,⟨(R u82 Z1316 82),(R Z5020 u100 100),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2303,Z5864,Z2303,Z2303⟩,⟨(R u127 Z3162 127),(R Z6659 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4432 u100 100),(R Z7663 u110 110),(R Z483 u42 42)⟩,⟨Z1471,Z5487,Z1471,Z1471⟩,⟨(R u49 Z2546 49),(R Z6064 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3272 63),Z6826,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u14 Z688 14),Z4712,(R Z7791 u110 110),(R u14 Z688 14)⟩,⟨(R Z1812 u100 100),Z5606,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2775 u22 22),Z6256,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3524,(R (R Z6960 u70 70) u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3762,Z7128,(R u82 (R u65 Z64 65) 82)⟩,⟨Z1129,Z4955,Z1129,Z1129⟩,⟨(R Z2081 u100 100),(R Z5756 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3018,(R (R Z6520 u94 94) u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z328 79),Z4028,(R Z7465 u85 85),(R u79 Z328 79)⟩,⟨Z1375,Z5050,Z1375,Z1375⟩,⟨(R u14 Z2357 14),(R Z5956 u70 70),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3194,(R Z6713 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z543 79),Z4519,(R (R Z7690 u40 40) u94 94),(R u79 Z543 79)⟩,⟨Z1553,(R Z5522 u100 100),Z1553,Z1553⟩,⟨(R u49 Z2610 49),(R (R Z6096 u70 70) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3321,(R Z6846 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z739 15),Z4747,(R (R Z7849 u110 110) u118 118),(R u15 Z739 15)⟩,⟨Z1885,Z5646,Z1885,Z1885⟩,⟨(R u127 Z2840 127),(R Z6310 u85 85),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3575,(R (R Z6984 u70 70) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R (R Z7168 u110 110) u118 118),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4975,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5782 u100 100),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3071,Z6558,Z3071,Z3071⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4108,(R (R Z7586 u94 94) u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨(R u20 Z1403 20),Z5432,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2454,Z5990,Z2454,Z2454⟩,⟨(R u63 Z3234 63),(R Z6741 u40 40),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4556 u100 100),(R (R Z7727 u94 94) u110 110),(R Z589 u44 44)⟩,⟨(R u88 Z1649 88),(R Z5549 u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u20 Z2657 20),Z6130,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3397,Z6871,Z3397,Z3397⟩⟩,⟨⟨Z758,Z4821,Z758,Z758⟩,⟨Z1922,(R Z5668 u100 100),Z1922,Z1922⟩,⟨(R u88 Z2895 88),Z6404,(R u88 Z2895 88),(R u88 Z2895 88)⟩,⟨Z3632,(R Z7006 u70 70),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z172,Z3863,(R Z7343 u94 94),Z172⟩,⟨(R Z1283 u81 81),Z5000,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u108 Z2217 108),Z5811,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3114 108),Z6607,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u1 Z424 1),Z4372,(R Z7632 u118 118),(R u1 Z424 1)⟩,⟨Z1427,Z5462,Z1427,Z1427⟩,⟨(R u49 Z2524 49),(R Z6030 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),(R Z6784 u85 85),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 (R u14 Z622 14) 15),Z4620,(R (R Z7750 u40 40) u110 110),(R u15 (R u14 Z622 14) 15)⟩,⟨(R Z1736 u42 42),Z5582,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6156 u110 110),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3456,(R Z6900 u70 70),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z794 79),Z4850,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1973 u70 70) u118 118),(R Z5711 u100 100),(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,⟨(R u113 Z2947 113),Z6448,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3661,(R Z7035 u70 70),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7111 u40 40),(R u65 Z28 65)⟩,⟨(R u20 Z979 20),Z4875,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2058,Z5743,Z2058,Z2058⟩,⟨Z2992,(R Z6496 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u14 Z258 14),Z3966,(R Z7431 u85 85),(R u14 Z258 14)⟩,⟨Z1324,Z5025,Z1324,Z1324⟩,⟨Z2338,Z5869,Z2338,Z2338⟩,⟨(R u127 Z3166 127),Z6670,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4452,(R Z7670 u40 40),(R u106 Z500 106)⟩,⟨(R Z1496 u94 94),Z5504,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2570 113),(R Z6072 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3292 127),(R Z6831 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u14 Z692 14),Z4728,(R (R Z7801 u40 40) u118 118),(R u14 Z692 14)⟩,⟨Z1817,(R Z5613 u100 100),Z1817,Z1817⟩,⟨(R Z2779 u22 22),(R Z6279 u110 110),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3539,(R (R Z6967 u70 70) u110 110),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z7134,Z88⟩,⟨(R Z1150 u24 24),Z4960,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2096,(R Z5760 u100 100),Z2096,Z2096⟩,⟨(R u63 Z3025 63),(R (R Z6528 u94 94) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4044,(R (R Z7471 u40 40) u85 85),(R u79 Z341 79)⟩,⟨Z1390,Z5054,Z1390,Z1390⟩,⟨(R u14 Z2364 14),Z5966,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3198,(R Z6721 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z555 79),Z4535,(R Z7696 u94 94),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5532 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),Z6107,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3325,Z6850,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z744 79),Z4799,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1896,Z5651,Z1896,Z1896⟩,⟨(R u127 Z2850 127),(R Z6317 u85 85),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3591,(R (R Z6989 u70 70) u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R (R Z7296 u85 85) u94 94),(R u65 Z130 65)⟩,⟨Z1236,Z4980,Z1236,Z1236⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5786 u100 100),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3092 u44 44),Z6566,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u88 Z396 88),Z4120,(R Z7593 u110 110),(R u88 Z396 88)⟩,⟨Z1407,Z5441,Z1407,Z1407⟩,⟨(R Z2478 u40 40),Z6000,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3239 63),Z6767,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4573 u100 100),(R Z7731 u94 94),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5556,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u20 Z2662 20),Z6135,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3417,(R Z6881 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4825,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1930,Z5676,Z1930,Z1930⟩,⟨(R Z2906 u118 118),Z6412,(R Z2906 u118 118),(R Z2906 u118 118)⟩,⟨Z3639,(R (R Z7014 u70 70) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3873,(R (R Z7351 u94 94) u118 118),(R (R Z190 u84 84) u100 100)⟩,⟨Z1288,Z5004,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5815,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3124,Z6618,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),Z4380,(R (R Z7639 u94 94) u110 110),(R u65 Z440 65)⟩,⟨Z1436,(R Z5467 u100 100),Z1436,Z1436⟩,⟨(R u113 Z2528 113),(R Z6040 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R Z6790 u85 85),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4640,(R Z7763 u110 110),(R u79 Z657 79)⟩,⟨(R Z1761 u100 100),Z5586,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2706 49),(R Z6163 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,(R Z6923 u70 70),Z3463,Z3463⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z4856,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨Z1977,(R Z5715 u100 100),Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z6456,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3672,(R Z7061 u40 40),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3688,(R Z7074 u85 85),(R u1 Z5 1)⟩,⟨(R u20 Z924 20),(R Z4862 u100 100),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z2001 u40 40),Z5722,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2969,(R Z6466 u40 40),Z2969,Z2969⟩⟩,⟨⟨(R u1 Z195 1),Z3879,Z7367,(R u1 Z195 1)⟩,⟨Z1295,Z5010,Z1295,Z1295⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5832,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3136 63),(R Z6632 u40 40),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4404,(R Z7645 u40 40),(R u65 Z452 65)⟩,⟨(R Z1445 u84 84),Z5473,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2535 113),(R Z6054 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3265 63),Z6817,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u14 Z676 14),Z4684,(R Z7772 u110 110),(R u14 Z676 14)⟩,⟨Z1786,(R Z5598 u100 100),Z1786,Z1786⟩,⟨(R u113 Z2738 113),Z6242,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3510,(R (R Z6930 u70 70) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3745,(R Z7119 u94 94),(R u1 Z36 1)⟩,⟨(R (R u20 Z995 20) u24 24),Z4899,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2066,Z5748,Z2066,Z2066⟩,⟨Z3004,(R (R Z6506 u40 40) u94 94),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z305 15),Z3996,(R Z7444 u85 85),(R u15 Z305 15)⟩,⟨Z1341,Z5033,Z1341,Z1341⟩,⟨(R Z2344 u110 110),Z5882,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3185,(R (R Z6695 u110 110) u118 118),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z517 15),(R Z4476 u100 100),(R (R Z7683 u110 110) u118 118),(R u15 Z517 15)⟩,⟨(R u14 Z1506 14),Z5509,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u49 Z2595 49),(R (R Z6086 u70 70) u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3298 127),(R (R Z6837 u94 94) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4739,(R Z7820 u40 40),(R u15 Z728 15)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5622,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 Z2815 63),Z6290,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3557,(R Z6974 u70 70),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R Z7148 u110 110),(R u1 Z100 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4966,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2107 u42 42),(R Z5767 u100 100),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3049 127),Z6536,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,Z4076,(R Z7571 u40 40),Z353⟩,⟨(R u20 Z1396 20),(R Z5421 u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5980,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6728 u70 70),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z567,Z4541,(R (R Z7710 u94 94) u118 118),Z567⟩,⟨Z1606,Z5538,Z1606,Z1606⟩,⟨(R u113 Z2636 113),Z6120,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3376,(R Z6859 u110 110),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z749 79),Z4810,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1906,Z5658,Z1906,Z1906⟩,⟨Z2870,(R (R Z6336 u85 85) u110 110),Z2870,Z2870⟩,⟨Z3614,(R (R Z6994 u40 40) u70 70),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z150,Z3847,Z7331,Z150⟩,⟨Z1259,Z4988,Z1259,Z1259⟩,⟨Z2189,Z5795,Z2189,Z2189⟩,⟨(R Z3097 u44 44),(R Z6587 u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z408 1),Z4336,(R (R Z7614 u40 40) u110 110),(R u1 Z408 1)⟩,⟨(R u20 Z1412 20),Z5450,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2510 49),(R Z6015 u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),(R Z6775 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4580 u100 100),(R Z7739 u118 118),(R u108 Z607 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5565,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2668,(R Z6143 u40 40),Z2668,Z2668⟩,⟨Z3436,(R Z6889 u70 70),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z767 15),Z4838,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1941,Z5703,Z1941,Z1941⟩,⟨(R u49 Z2921 49),Z6426,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3649,(R (R (R Z7020 u40 40) u70 70) u118 118),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,Z7095,(R u65 Z19 65)⟩,⟨Z963,(R Z4866 u100 100),Z963,Z963⟩,⟨Z2009,Z5729,Z2009,Z2009⟩,⟨Z2980,(R Z6478 u110 110),Z2980,Z2980⟩⟩,⟨⟨(R u1 Z206 1),Z3883,(R Z7395 u118 118),(R u1 Z206 1)⟩,⟨Z1304,(R Z5017 u100 100),Z1304,Z1304⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5857,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3152 127),(R (R Z6646 u40 40) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u14 Z465 14),Z4420,(R Z7653 u40 40),(R u14 Z465 14)⟩,⟨Z1464,Z5480,Z1464,Z1464⟩,⟨(R u49 Z2542 49),(R (R Z6060 u70 70) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3269 63),Z6821,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u14 Z685 14),Z4700,(R (R Z7780 u40 40) u118 118),(R u14 Z685 14)⟩,⟨Z1791,Z5603,Z1791,Z1791⟩,⟨Z2764,(R Z6250 u94 94),Z2764,Z2764⟩,⟨Z3517,(R (R (R Z6939 u40 40) u70 70) u85 85),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R Z7125 u94 94),(R u1 Z42 1)⟩,⟨(R Z1046 u22 22),Z4903,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2076,Z5752,Z2076,Z2076⟩,⟨(R u106 Z3008 106),(R (R Z6517 u94 94) u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4012 u100 100),(R Z7453 u85 85),(R u15 Z317 15)⟩,⟨Z1369,Z5044,Z1369,Z1369⟩,⟨Z2351,Z5918,Z2351,Z2351⟩,⟨Z3190,(R Z6702 u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z530 15),Z4500,(R Z7687 u118 118),(R u15 Z530 15)⟩,⟨Z1513,Z5519,Z1513,Z1513⟩,⟨(R u49 Z2606 49),(R Z6092 u70 70),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3317,(R Z6841 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),Z4743,(R (R Z7830 u40 40) u118 118),(R u15 Z732 15)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5639,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2829,(R Z6304 u85 85),Z2829,Z2829⟩,⟨Z3566,(R (R Z6980 u70 70) u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R (R Z7156 u40 40) u118 118),(R u65 Z116 65)⟩,⟨(R u88 Z1218 88),Z4970,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2113 106),(R Z5778 u100 100),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3061 127),Z6548,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4092,(R (R Z7581 u40 40) u94 94),(R Z375 u40 40)⟩,⟨Z1400,Z5429,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5986 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),(R Z6737 u94 94),(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z586,Z4548,(R (R (R Z7716 u40 40) u94 94) u118 118),Z586⟩,⟨Z1629,(R Z5542 u100 100),Z1629,Z1629⟩,⟨Z2653,(R Z6126 u94 94),Z2653,Z2653⟩,⟨Z3393,(R Z6866 u40 40),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z753 79),(R Z4816 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1918,Z5662,Z1918,Z1918⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6346 u85 85),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3618,(R Z7000 u70 70),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3860,Z7340,(R u20 Z160 20)⟩,⟨Z1265,(R Z4992 u100 100),Z1265,Z1265⟩,⟨(R Z2210 u44 44),Z5806,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3109 108),(R Z6596 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u1 Z420 1),Z4360,(R Z7629 u110 110),(R u1 Z420 1)⟩,⟨Z1423,Z5458,Z1423,Z1423⟩,⟨(R u49 Z2517 49),(R Z6024 u118 118),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3252 127),(R Z6781 u85 85),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z618,Z4608,Z7745,Z618⟩,⟨(R Z1733 u42 42),Z5579,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2695 u84 84),(R Z6153 u110 110),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3452,(R (R Z6894 u40 40) u70 70),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z791 79),Z4847,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1946 u40 40),Z5707,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2932 49),Z6438,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3656,(R (R (R Z7032 u70 70) u110 110) u118 118),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R Z7103 u110 110),(R u65 Z24 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z4872,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2027,Z5740,Z2027,Z2027⟩,⟨(R Z2989 u42 42),Z6490,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),Z3914,(R (R Z7423 u85 85) u94 94),(R u65 Z238 65)⟩,⟨Z1318,Z5021,Z1318,Z1318⟩,⟨Z2312,Z5866,Z2312,Z2312⟩,⟨(R u127 Z3163 127),(R Z6660 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z488,Z4436,Z7664,Z488⟩,⟨Z1492,Z5497,Z1492,Z1492⟩,⟨(R u49 Z2547 49),(R Z6066 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3273 63),(R Z6827 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u14 Z689 14),Z4716,(R Z7794 u118 118),(R u14 Z689 14)⟩,⟨(R Z1813 u100 100),Z5607,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2776 u22 22),Z6260,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3525,(R Z6961 u70 70),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z7129,(R u65 Z65 65)⟩,⟨Z1141,(R Z4956 u100 100),Z1141,Z1141⟩,⟨(R Z2082 u100 100),(R Z5757 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u63 Z3019 63),(R Z6522 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4032,(R (R Z7466 u85 85) u118 118),(R u79 Z331 79)⟩,⟨Z1376,Z5051,Z1376,Z1376⟩,⟨(R u14 Z2358 14),Z5958,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3195,(R Z6715 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z544 79),Z4520,(R (R Z7693 u94 94) u110 110),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5523,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6098 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3322,Z6847,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z741 15),Z4748,(R Z7852 u118 118),(R u15 Z741 15)⟩,⟨Z1892,Z5647,Z1892,Z1892⟩,⟨(R u127 Z2846 127),(R Z6311 u85 85),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3577,(R (R (R Z6985 u40 40) u70 70) u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R Z7169 u110 110),(R u65 Z127 65)⟩,⟨(R u88 Z1228 88),Z4976,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5783 u100 100),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3073,(R Z6562 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4111,(R Z7587 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1404,(R Z5433 u100 100),Z1404,Z1404⟩,⟨(R (R Z2475 u40 40) u44 44),Z5992,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3235 63),(R Z6744 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4560 u100 100),(R (R (R Z7728 u94 94) u110 110) u118 118),(R Z590 u44 44)⟩,⟨(R u88 Z1650 88),(R Z5550 u100 100),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2659,Z6131,Z2659,Z2659⟩,⟨Z3399,(R Z6878 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4822,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1923,(R Z5669 u100 100),Z1923,Z1923⟩,⟨(R u88 Z2903 88),(R Z6406 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3633,(R (R Z7009 u40 40) u70 70),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z178,Z3864,(R (R Z7346 u40 40) u94 94),Z178⟩,⟨(R Z1285 u81 81),Z5001,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u108 Z2224 108),Z5812,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3116 108),Z6608,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4376,(R Z7633 u94 94),(R u1 Z426 1)⟩,⟨Z1430,Z5463,Z1430,Z1430⟩,⟨(R u113 Z2525 113),(R Z6031 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),(R Z6785 u85 85),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4628,(R Z7751 u40 40),(R u15 Z630 15)⟩,⟨(R Z1737 u42 42),Z5583,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6158,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3458,(R Z6920 u70 70),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4851,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z1974 u70 70) u110 110) u118 118),(R Z5712 u100 100),(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R (R Z1974 u70 70) u110 110) u118 118)⟩,⟨(R u113 Z2952 113),(R Z6450 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3665,(R (R Z7036 u70 70) u118 118),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7114 u110 110),(R u65 Z30 65)⟩,⟨(R u20 Z980 20),Z4891,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2059,Z5744,Z2059,Z2059⟩,⟨Z2995,(R Z6498 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u14 Z262 14),Z3973,(R (R Z7436 u85 85) u94 94),(R u14 Z262 14)⟩,⟨(R u82 Z1328 82),Z5026,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2339,Z5870,Z2339,Z2339⟩,⟨Z3175,Z6672,Z3175,Z3175⟩⟩,⟨⟨(R u106 Z501 106),Z4456,(R (R Z7671 u40 40) u118 118),(R u106 Z501 106)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5505,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z6074 u40 40) u70 70),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3293 127),(R (R Z6832 u40 40) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u14 Z693 14),Z4732,(R Z7812 u110 110),(R u14 Z693 14)⟩,⟨Z1821,(R Z5614 u100 100),Z1821,Z1821⟩,⟨Z2806,(R Z6280 u110 110),Z2806,Z2806⟩,⟨Z3540,(R Z6968 u70 70),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,(R Z7135 u118 118),(R u1 Z89 1)⟩,⟨(R Z1151 u24 24),Z4962,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2099,(R Z5763 u100 100),Z2099,Z2099⟩,⟨(R u63 Z3030 63),(R Z6530 u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4048,(R (R (R Z7472 u40 40) u85 85) u118 118),(R u79 Z343 79)⟩,⟨Z1392,Z5055,Z1392,Z1392⟩,⟨(R u14 Z2368 14),Z5968,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3200,(R Z6722 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z556 79),Z4536,(R (R Z7698 u40 40) u94 94),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5533,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),Z6108,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3326,(R Z6852 u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z745 79),Z4802,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1899,(R Z5653 u100 100),Z1899,Z1899⟩,⟨(R u127 Z2852 127),(R Z6319 u85 85),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3593,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z139,Z3831,(R Z7299 u85 85),Z139⟩,⟨Z1251,(R Z4981 u100 100),Z1251,Z1251⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5787 u100 100),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3093,Z6568,Z3093,Z3093⟩⟩,⟨⟨(R u88 Z398 88),Z4316,Z7594,(R u88 Z398 88)⟩,⟨(R u20 Z1408 20),Z5442,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6002 u40 40),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3241 63),(R Z6768 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4575 u100 100),Z7733,(R u108 Z601 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5557,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2664,Z6136,Z2664,Z2664⟩,⟨Z3418,Z6882,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z763 15),Z4827,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1931,Z5679,Z1931,Z1931⟩,⟨Z2912,Z6414,Z2912,Z2912⟩,⟨Z3641,(R Z7015 u70 70),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3874,Z7353,(R (R Z191 u84 84) u100 100)⟩,⟨Z1289,Z5006,Z1289,Z1289⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5816,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3125 63),(R Z6624 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4384 u100 100),(R Z7640 u94 94),(R u65 Z446 65)⟩,⟨Z1439,(R Z5469 u100 100),Z1439,Z1439⟩,⟨(R u113 Z2530 113),(R (R Z6042 u70 70) u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),(R Z6807 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4644,(R (R Z7764 u110 110) u118 118),(R u79 Z658 79)⟩,⟨Z1765,Z5587,Z1765,Z1765⟩,⟨(R u49 Z2707 49),(R Z6164 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,(R (R Z6925 u40 40) u70 70),Z3464,Z3464⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),Z4857,(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨Z1989,(R Z5716 u100 100),Z1989,Z1989⟩,⟨(R u113 Z2958 113),Z6458,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3680,(R Z7064 u110 110),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3697,(R (R Z7075 u40 40) u85 85),(R u1 Z12 1)⟩,⟨(R u20 Z926 20),(R Z4863 u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2002 u40 40),Z5723,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2972,(R Z6468 u40 40),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z199 1),Z3880,(R Z7380 u40 40),(R u1 Z199 1)⟩,⟨Z1298,Z5011,Z1298,Z1298⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5833,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3138 63),(R (R Z6638 u40 40) u110 110),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z455,Z4408,(R Z7648 u110 110),Z455⟩,⟨(R Z1446 u84 84),Z5477,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2537 113),(R Z6056 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),(R Z6818 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u14 Z677 14),Z4688,Z7773,(R u14 Z677 14)⟩,⟨Z1787,Z5599,Z1787,Z1787⟩,⟨(R u113 Z2743 113),Z6244,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3512,(R (R (R Z6935 u70 70) u85 85) u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3746,(R Z7120 u94 94),(R u1 Z37 1)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),Z4900,(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z2070,Z5749,Z2070,Z2070⟩,⟨(R u106 Z3005 106),(R (R Z6508 u40 40) u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4000,(R Z7445 u85 85),(R u15 Z308 15)⟩,⟨Z1343,Z5034,Z1343,Z1343⟩,⟨(R Z2345 u110 110),Z5890,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3186,(R (R Z6696 u110 110) u118 118),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z518 15),Z4484,(R Z7684 u110 110),(R u15 Z518 15)⟩,⟨Z1507,Z5510,Z1507,Z1507⟩,⟨(R u49 Z2596 49),(R (R Z6087 u70 70) u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3299 127),(R Z6838 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z729 15),Z4740,(R (R Z7827 u40 40) u110 110),(R u15 Z729 15)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5623,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u63 Z2820 63),Z6292,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3559,(R (R Z6975 u40 40) u70 70),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,(R Z7150 u118 118),(R u1 Z103 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4967,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2108 u42 42),(R Z5774 u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3050 127),Z6538,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z354,Z4080,Z7575,Z354⟩,⟨Z1397,Z5422,Z1397,Z1397⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5982,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3226 u94 94) u110 110),(R (R Z6729 u70 70) u118 118),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z568,Z4543,(R Z7711 u94 94),Z568⟩,⟨Z1618,Z5539,Z1618,Z1618⟩,⟨Z2645,Z6122,Z2645,Z2645⟩,⟨Z3378,Z6860,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z750 79),Z4811,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1907,Z5659,Z1907,Z1907⟩,⟨(R Z2880 u40 40),(R Z6338 u85 85),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3615,(R (R Z6997 u70 70) u110 110),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3848,(R Z7332 u94 94),(R u20 Z153 20)⟩,⟨Z1260,Z4989,Z1260,Z1260⟩,⟨Z2203,Z5803,Z2203,Z2203⟩,⟨(R u108 Z3100 108),(R Z6588 u110 110),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z411 1),Z4348,(R Z7617 u40 40),(R u1 Z411 1)⟩,⟨Z1413,Z5453,Z1413,Z1413⟩,⟨(R u49 Z2511 49),(R Z6016 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),Z6776,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4584 u100 100),Z7740,(R u108 Z609 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5574,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2678,(R Z6144 u40 40),Z2678,Z2678⟩,⟨Z3437,(R (R Z6890 u70 70) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z768 15),(R Z4839 u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1942,Z5704,Z1942,Z1942⟩,⟨(R u49 Z2927 49),Z6428,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3652,(R (R Z7021 u40 40) u70 70),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R Z7096 u94 94),(R u65 Z20 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z4867 u100 100),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2010,Z5730,Z2010,Z2010⟩,⟨(R Z2986 u42 42),Z6482,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z211 1),Z3885,Z7396,(R u1 Z211 1)⟩,⟨Z1307,(R Z5018 u100 100),Z1307,Z1307⟩,⟨Z2295,Z5860,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R (R Z6647 u40 40) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u14 Z470 14),Z4424,(R Z7656 u110 110),(R u14 Z470 14)⟩,⟨Z1465,Z5484,Z1465,Z1465⟩,⟨(R u49 Z2543 49),(R Z6062 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3270 63),(R Z6822 u40 40),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u14 Z686 14),Z4704,(R Z7781 u40 40),(R u14 Z686 14)⟩,⟨Z1808,Z5604,Z1808,Z1808⟩,⟨Z2765,(R Z6252 u94 94),Z2765,Z2765⟩,⟨Z3521,(R (R (R Z6942 u70 70) u85 85) u110 110),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R (R Z7126 u94 94) u118 118),(R u1 Z44 1)⟩,⟨(R Z1048 u22 22),Z4952,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2077 u100 100),(R Z5753 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u106 Z3010 106),(R (R Z6518 u94 94) u110 110),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z318 15),Z4016,(R Z7458 u85 85),(R u15 Z318 15)⟩,⟨Z1370,Z5046,Z1370,Z1370⟩,⟨(R u14 Z2352 14),Z5922,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3191,Z6706,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z531 15),Z4508,(R Z7688 u94 94),(R u15 Z531 15)⟩,⟨(R u14 Z1516 14),Z5520,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R u49 Z2607 49),(R (R Z6094 u70 70) u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3318,(R Z6844 u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),Z4745,(R Z7831 u40 40),(R u15 Z735 15)⟩,⟨Z1871,Z5640,Z1871,Z1871⟩,⟨(R u127 Z2834 127),(R (R Z6306 u85 85) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3572,(R (R Z6982 u70 70) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R Z7159 u110 110),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4971,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2135,(R Z5779 u100 100),Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R Z6555 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4100,(R (R Z7584 u94 94) u110 110),(R (R Z376 u24 24) u40 40)⟩,⟨Z1401,Z5430,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5987 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3232 63),Z6738,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4549,(R (R Z7717 u40 40) u94 94),(R Z587 u44 44)⟩,⟨(R Z1630 u24 24),(R Z5547 u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u20 Z2654 20),(R Z6127 u94 94),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3394,(R (R Z6867 u40 40) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z754 79),Z4817,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1919,(R Z5663 u100 100),Z1919,Z1919⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6348 u85 85),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3619,(R (R Z7002 u40 40) u70 70),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3861,(R Z7341 u118 118),(R u20 Z161 20)⟩,⟨Z1268,Z4993,Z1268,Z1268⟩,⟨(R Z2212 u44 44),Z5807,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3111 108),Z6598,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u1 Z421 1),Z4364,(R Z7630 u118 118),(R u1 Z421 1)⟩,⟨Z1424,Z5460,Z1424,Z1424⟩,⟨(R u49 Z2518 49),Z6026,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R (R Z6782 u85 85) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 (R u14 Z619 14) 15),Z4612,(R Z7746 u118 118),(R u15 (R u14 Z619 14) 15)⟩,⟨(R Z1734 u42 42),Z5580,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6154 u110 110),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3454,(R Z6898 u70 70),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z792 79),Z4848,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1951,(R Z5708 u100 100),Z1951,Z1951⟩,⟨(R u113 Z2940 113),(R Z6444 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3658,(R (R Z7033 u70 70) u110 110),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,Z7106,(R u65 Z25 65)⟩,⟨(R Z969 u81 81),Z4873,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2028,Z5741,Z2028,Z2028⟩,⟨(R Z2990 u42 42),Z6492,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3954,(R Z7426 u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u82 Z1322 82),Z5023,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2318,Z5867,Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R Z6667 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4440,(R Z7665 u118 118),(R u106 Z489 106)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5501,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2549 49),(R Z6068 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3274 63),(R Z6829 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u14 Z690 14),Z4720,Z7795,(R u14 Z690 14)⟩,⟨(R Z1814 u100 100),(R Z5608 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2777 u22 22),Z6264,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3536,(R (R Z6964 u40 40) u70 70),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3764,(R Z7130 u40 40),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1142,Z4957,Z1142,Z1142⟩,⟨Z2083,(R Z5758 u100 100),Z2083,Z2083⟩,⟨(R u63 Z3023 63),(R Z6524 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4036,(R Z7467 u85 85),(R u79 Z335 79)⟩,⟨Z1388,Z5052,Z1388,Z1388⟩,⟨Z2362,Z5959,Z2362,Z2362⟩,⟨Z3196,(R Z6719 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z545 79),Z4524,(R Z7694 u94 94),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5530,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6099 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3323,Z6848,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z742 79),Z4749,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1893,Z5648,Z1893,Z1893⟩,⟨(R u127 Z2847 127),(R Z6312 u85 85),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3578,(R (R Z6986 u70 70) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,(R Z7170 u118 118),(R u65 Z128 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4977,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2170 106),(R Z5784 u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3082,(R Z6563 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u88 Z385 88),Z4112,Z7588,(R u88 Z385 88)⟩,⟨(R u20 Z1405 20),Z5439,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2476 u40 40) u44 44),Z5994,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3237 63),Z6745,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4568 u100 100),(R (R Z7729 u94 94) u110 110),(R Z591 u44 44)⟩,⟨(R Z1655 u94 94),Z5553,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u20 Z2660 20),Z6132,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3412,(R (R Z6879 u110 110) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4823,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1924,(R Z5670 u100 100),Z1924,Z1924⟩,⟨(R u88 Z2904 88),(R Z6408 u94 94),(R u88 Z2904 88),(R u88 Z2904 88)⟩,⟨Z3635,(R (R Z7012 u70 70) u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3866,(R (R Z7349 u94 94) u110 110),(R Z188 u84 84)⟩,⟨(R Z1286 u81 81),(R Z5002 u100 100),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2241,Z5813,Z2241,Z2241⟩,⟨(R u108 Z3117 108),(R Z6615 u110 110),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4377,(R Z7634 u94 94),(R u65 Z434 65)⟩,⟨Z1432,(R Z5464 u100 100),Z1432,Z1432⟩,⟨(R u113 Z2526 113),(R Z6032 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R (R Z6786 u40 40) u85 85),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4632,(R (R Z7752 u40 40) u118 118),(R u15 Z634 15)⟩,⟨(R u106 Z1755 106),Z5584,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2700,Z6159,Z2700,Z2700⟩,⟨Z3460,(R (R Z6921 u70 70) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4854,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),(R Z5713 u100 100),(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨(R u113 Z2953 113),(R Z6452 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3666,(R Z7057 u94 94),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3737,Z7115,(R u65 Z32 65)⟩,⟨(R u20 Z990 20),Z4894,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2060,Z5745,Z2060,Z2060⟩,⟨(R u106 Z2997 106),(R Z6500 u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z270 u22 22),Z3975,(R (R (R Z7437 u40 40) u85 85) u94 94),(R Z270 u22 22)⟩,⟨(R u82 Z1329 82),Z5027,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2341,Z5871,Z2341,Z2341⟩,⟨Z3177,(R Z6690 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R Z506 u78 78),Z4460,(R Z7672 u40 40),(R Z506 u78 78)⟩,⟨Z1501,Z5506,Z1501,Z1501⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6075 u40 40) u70 70),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3294 127),(R Z6833 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u14 Z694 14),Z4736,(R (R Z7813 u110 110) u118 118),(R u14 Z694 14)⟩,⟨Z1822,(R Z5615 u100 100),Z1822,Z1822⟩,⟨(R u63 Z2808 63),Z6282,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3542,(R Z6970 u70 70),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3771,(R Z7138 u40 40),(R u1 Z90 1)⟩,⟨(R Z1153 u24 24),Z4963,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2102,(R Z5764 u100 100),Z2102,Z2102⟩,⟨(R u63 Z3036 63),(R Z6531 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4064,(R (R Z7473 u40 40) u85 85),(R u79 Z344 79)⟩,⟨Z1393,Z5056,Z1393,Z1393⟩,⟨(R Z2369 u42 42),(R Z5970 u85 85),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3201,(R Z6723 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z557 79),Z4537,(R Z7702 u94 94),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5534,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6110 u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3327,Z6853,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z746 79),(R Z4803 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1900,Z5654,Z1900,Z1900⟩,⟨Z2855,(R Z6320 u85 85),Z2855,Z2855⟩,⟨Z3595,(R (R Z6991 u70 70) u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3832,(R (R Z7300 u40 40) u85 85),Z141⟩,⟨Z1254,Z4982,Z1254,Z1254⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5788 u100 100),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3094 u44 44),Z6572,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u88 Z399 88),Z4320,Z7596,(R u88 Z399 88)⟩,⟨(R u20 Z1409 20),Z5443,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u108 Z2498 108),(R Z6004 u40 40),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3244 63),Z6769,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4576 u100 100),(R Z7734 u40 40),(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5558,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u20 Z2665 20),Z6138,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3420,(R Z6885 u70 70),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z764 15),Z4834,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1932,Z5683,Z1932,Z1932⟩,⟨(R u49 Z2914 49),Z6416,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3642,(R (R Z7016 u40 40) u70 70),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3875,(R Z7358 u110 110),(R (R Z192 u84 84) u100 100)⟩,⟨Z1291,Z5007,Z1291,Z1291⟩,⟨(R u108 Z2274 108),Z5824,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3126 63),Z6628,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4388,(R (R Z7641 u94 94) u118 118),(R u65 Z447 65)⟩,⟨(R Z1441 u84 84),(R Z5470 u100 100),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2531 113),(R (R Z6044 u70 70) u85 85),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),Z6808,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4648,(R Z7766 u118 118),(R u79 Z659 79)⟩,⟨Z1770,(R Z5588 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2712 49),Z6166,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3465,(R Z6926 u70 70),Z3465,Z3465⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z4858,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1990,Z5717,Z1990,Z1990⟩,⟨Z2961,Z6460,Z2961,Z2961⟩,⟨Z3683,(R Z7066 u118 118),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3701,(R (R Z7078 u85 85) u110 110),(R u1 Z15 1)⟩,⟨Z960,(R Z4864 u100 100),Z960,Z960⟩,⟨Z2004,Z5724,Z2004,Z2004⟩,⟨Z2976,Z6470,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R (R Z7381 u40 40) u118 118),(R u1 Z200 1)⟩,⟨Z1300,(R Z5012 u100 100),Z1300,Z1300⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5853,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3140 63),(R (R Z6639 u40 40) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,Z4412,Z7649,Z459⟩,⟨Z1447,Z5478,Z1447,Z1447⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6058 u70 70) u94 94),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3267 63),Z6819,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u14 Z682 14),Z4692,(R Z7774 u118 118),(R u14 Z682 14)⟩,⟨Z1788,Z5600,Z1788,Z1788⟩,⟨(R (R Z2750 u85 85) u118 118),Z6246,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3514,(R (R Z6936 u70 70) u85 85),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R (R Z7121 u40 40) u94 94),(R u1 Z39 1)⟩,⟨Z1037,Z4901,Z1037,Z1037⟩,⟨Z2071,Z5750,Z2071,Z2071⟩,⟨Z3006,(R Z6510 u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z309 15),Z4007,(R (R Z7446 u40 40) u85 85),(R u15 Z309 15)⟩,⟨Z1364,Z5035,Z1364,Z1364⟩,⟨Z2347,Z5914,Z2347,Z2347⟩,⟨Z3188,(R Z6699 u110 110),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z519 15),Z4492,(R Z7685 u118 118),(R u15 Z519 15)⟩,⟨(R u14 Z1510 14),(R Z5511 u100 100),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u49 Z2597 49),(R (R Z6088 u70 70) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3300 127),Z6839,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4741 u100 100),(R (R (R Z7828 u40 40) u110 110) u118 118),(R u15 Z730 15)⟩,⟨(R Z1841 u40 40),Z5624,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u63 Z2824 63),(R Z6298 u85 85),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3560,(R (R Z6978 u70 70) u110 110),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R (R Z7154 u40 40) u110 110),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4968,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2110 106),(R Z5775 u100 100),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3051 127),Z6540,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z364,(R Z4084 u100 100),Z7577,Z364⟩,⟨Z1398,Z5427,Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5984,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),(R Z6730 u70 70),(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z576,Z4544,(R (R (R Z7714 u40 40) u94 94) u110 110),Z576⟩,⟨Z1619,Z5540,Z1619,Z1619⟩,⟨Z2647,Z6124,Z2647,Z2647⟩,⟨Z3380,(R Z6861 u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z751 79),Z4812,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,Z5660,Z1911,Z1911⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6342 u85 85) u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3616,(R Z6998 u70 70),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3854,Z7333,(R u20 Z158 20)⟩,⟨Z1262,Z4990,Z1262,Z1262⟩,⟨Z2204,Z5804,Z2204,Z2204⟩,⟨(R u108 Z3105 108),Z6590,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z414 1),Z4352,(R Z7627 u110 110),(R u1 Z414 1)⟩,⟨(R u20 Z1414 20),(R Z5454 u100 100),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2515 49),Z6018,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R Z6777 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4588 u100 100),(R Z7741 u40 40),(R u108 Z611 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5575,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,Z6147,Z2684,Z2684⟩,⟨Z3439,(R Z6891 u70 70),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z789 79),Z4845,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1943,Z5705,Z1943,Z1943⟩,⟨(R u49 Z2929 49),(R Z6434 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3653,(R (R Z7023 u70 70) u110 110),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,Z7097,(R u65 Z21 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z4868,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2024,Z5731,Z2024,Z2024⟩,⟨Z2987,(R Z6486 u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z213 1),Z3886,(R Z7415 u85 85),(R u1 Z213 1)⟩,⟨(R Z1314 u18 18),(R Z5019 u100 100),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2300,Z5863,Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R Z6650 u40 40),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u14 Z471 14),Z4428,Z7657,(R u14 Z471 14)⟩,⟨Z1470,Z5486,Z1470,Z1470⟩,⟨(R u49 Z2544 49),(R Z6063 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3271 63),(R Z6825 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u14 Z687 14),Z4708,Z7784,(R u14 Z687 14)⟩,⟨Z1809,Z5605,Z1809,Z1809⟩,⟨Z2767,Z6254,Z2767,Z2767⟩,⟨Z3522,(R (R Z6943 u70 70) u85 85),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R Z7127 u94 94),(R u65 Z63 65)⟩,⟨Z1049,Z4953,Z1049,Z1049⟩,⟨(R Z2078 u100 100),(R Z5755 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3013,(R (R Z6519 u94 94) u110 110),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z320 15),Z4020,(R (R Z7461 u40 40) u85 85),(R u15 Z320 15)⟩,⟨Z1371,Z5047,Z1371,Z1371⟩,⟨Z2356,(R Z5954 u70 70),Z2356,Z2356⟩,⟨Z3192,(R Z6712 u118 118),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z539 79),(R Z4516 u100 100),(R Z7689 u94 94),(R u79 Z539 79)⟩,⟨(R u14 Z1519 14),Z5521,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u49 Z2608 49),(R (R Z6095 u70 70) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3320,Z6845,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z737 15),Z4746,(R (R Z7832 u40 40) u118 118),(R u15 Z737 15)⟩,⟨Z1873,Z5642,Z1873,Z1873⟩,⟨(R u127 Z2837 127),(R (R Z6308 u85 85) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3574,(R (R Z6983 u70 70) u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3820,(R Z7167 u110 110),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4974,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5780 u100 100),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3063 127),(R Z6556 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4104,(R Z7585 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨(R u20 Z1402 20),Z5431,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5988 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),Z6739,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4552,(R (R Z7719 u94 94) u110 110),(R Z588 u44 44)⟩,⟨(R Z1631 u24 24),(R Z5548 u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u20 Z2656 20),(R Z6128 u94 94),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3395,(R Z6868 u40 40),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z757 79),Z4818,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1920,(R Z5664 u100 100),Z1920,Z1920⟩,⟨(R u88 Z2892 88),Z6402,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3620,(R (R Z7005 u70 70) u110 110),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z163,Z3862,Z7342,Z163⟩,⟨(R Z1282 u81 81),Z4998,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2214 u44 44),Z5810,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3113 108),Z6600,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u1 Z423 1),Z4368,Z7631,(R u1 Z423 1)⟩,⟨Z1426,Z5461,Z1426,Z1426⟩,⟨(R u49 Z2520 49),Z6028,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3254 127),(R Z6783 u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 (R u14 Z621 14) 15),Z4616,Z7747,(R u15 (R u14 Z621 14) 15)⟩,⟨Z1735,Z5581,Z1735,Z1735⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6155 u110 110),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3455,(R (R Z6899 u70 70) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z793 79),(R Z4849 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5709 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u113 Z2943 113),Z6446,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3660,(R (R Z7034 u70 70) u118 118),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R Z7107 u94 94),(R u65 Z27 65)⟩,⟨(R u20 Z978 20),Z4874,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2029,Z5742,Z2029,Z2029⟩,⟨(R Z2991 u42 42),(R Z6494 u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u14 Z249 14),Z3958,(R (R Z7427 u40 40) u85 85),(R u14 Z249 14)⟩,⟨(R u82 Z1323 82),Z5024,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2319,Z5868,Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R Z6668 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z499,Z4448,(R (R Z7669 u40 40) u110 110),Z499⟩,⟨(R (R Z1495 u85 85) u94 94),Z5503,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2569 113),(R Z6071 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3291 127),(R Z6830 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u14 Z691 14),Z4724,(R Z7800 u40 40),(R u14 Z691 14)⟩,⟨(R Z1815 u100 100),(R Z5611 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2778 u22 22),Z6272,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3538,(R Z6965 u70 70),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3765,(R Z7133 u110 110),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1148,Z4958,Z1148,Z1148⟩,⟨Z2095,(R Z5759 u100 100),Z2095,Z2095⟩,⟨(R u63 Z3024 63),(R (R Z6526 u94 94) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4040,(R (R (R Z7470 u40 40) u85 85) u110 110),(R u79 Z340 79)⟩,⟨Z1389,Z5053,Z1389,Z1389⟩,⟨(R u14 Z2363 14),Z5960,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3197,(R (R Z6720 u70 70) u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z550 79),Z4533,(R (R Z7695 u94 94) u118 118),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5531,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),Z6106,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3324,(R Z6849 u40 40),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z743 79),Z4750,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1894,Z5650,Z1894,Z1894⟩,⟨(R u127 Z2849 127),(R Z6314 u85 85),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3589,(R (R (R Z6988 u70 70) u94 94) u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R Z7295 u85 85),(R u65 Z129 65)⟩,⟨Z1235,Z4978,Z1235,Z1235⟩,⟨(R u106 Z2171 106),(R Z5785 u100 100),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3086,(R Z6564 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u88 Z389 88),Z4116,(R Z7590 u40 40),(R u88 Z389 88)⟩,⟨Z1406,Z5440,Z1406,Z1406⟩,⟨(R Z2477 u44 44),Z5996,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3238 63),(R Z6764 u85 85),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4572 u100 100),(R (R Z7730 u94 94) u118 118),(R u108 Z595 108)⟩,⟨Z1659,Z5555,Z1659,Z1659⟩,⟨Z2661,Z6134,Z2661,Z2661⟩,⟨Z3415,(R Z6880 u110 110),Z3415,Z3415⟩⟩,⟨⟨(R u15 (R u14 Z761 14) 15),Z4824,(R u15 (R u14 Z761 14) 15),(R u15 (R u14 Z761 14) 15)⟩,⟨Z1929,(R Z5671 u100 100),Z1929,Z1929⟩,⟨(R u88 Z2905 88),Z6410,(R u88 Z2905 88),(R u88 Z2905 88)⟩,⟨Z3637,(R Z7013 u70 70),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3868,(R Z7350 u94 94),(R Z189 u100 100)⟩,⟨(R Z1287 u81 81),Z5003,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5814,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3119,(R Z6616 u110 110),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z437 65),Z4379,(R (R Z7636 u40 40) u94 94),(R u65 Z437 65)⟩,⟨Z1433,(R Z5465 u100 100),Z1433,Z1433⟩,⟨(R u113 Z2527 113),(R Z6038 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R (R Z6789 u85 85) u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4636,(R Z7753 u40 40),(R u79 Z656 79)⟩,⟨(R u106 Z1756 106),Z5585,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2701 49),(R Z6162 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3462,(R Z6922 u70 70),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4855,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1976 u70 70) u110 110) u118 118),(R Z5714 u100 100),(R (R (R Z1976 u70 70) u110 110) u118 118),(R (R (R Z1976 u70 70) u110 110) u118 118)⟩,⟨(R u113 Z2955 113),Z6454,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3668,Z7058,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3738,Z7117,(R (R u65 Z34 65) u81 81)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),Z4897,(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z2064,Z5746,Z2064,Z2064⟩,⟨Z3002,(R Z6504 u94 94),Z3002,Z3002⟩⟩,⟨⟨Z300,Z3976,(R (R (R Z7440 u85 85) u94 94) u110 110),Z300⟩,⟨(R u82 Z1334 82),Z5028,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R Z2342 u110 110),Z5872,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3182,(R Z6691 u110 110),Z3182,Z3182⟩⟩,⟨⟨Z512,Z4464,Z7675,Z512⟩,⟨(R u14 Z1503 14),Z5507,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6079 u70 70),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3295 127),(R (R Z6835 u94 94) u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u14 Z695 14),Z4737,(R Z7815 u118 118),(R u14 Z695 14)⟩,⟨Z1828,(R Z5616 u100 100),Z1828,Z1828⟩,⟨(R u63 Z2811 63),(R Z6286 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3543,(R (R Z6971 u70 70) u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R Z7141 u110 110),(R u1 Z91 1)⟩,⟨(R Z1154 u24 24),Z4964,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2104 u42 42),(R Z5765 u100 100),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3037 63),(R Z6532 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4068,(R (R Z7486 u85 85) u118 118),(R u79 Z346 79)⟩,⟨Z1394,Z5418,Z1394,Z1394⟩,⟨Z2401,(R Z5972 u85 85),Z2401,Z2401⟩,⟨Z3203,(R (R Z6724 u40 40) u70 70),Z3203,Z3203⟩⟩,⟨⟨Z562,Z4539,(R (R Z7708 u94 94) u110 110),Z562⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5536,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6112 u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3352,(R Z6854 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z747 79),Z4804,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1901,Z5655,Z1901,Z1901⟩,⟨Z2859,(R Z6328 u85 85),Z2859,Z2859⟩,⟨Z3596,(R Z6992 u70 70),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z146,Z3842,(R Z7304 u85 85),Z146⟩,⟨Z1256,Z4983,Z1256,Z1256⟩,⟨(R u106 Z2182 106),Z5793,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3095 u44 44),Z6580,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z401 u70 70),Z4324,Z7602,(R Z401 u70 70)⟩,⟨Z1410,(R Z5444 u100 100),Z1410,Z1410⟩,⟨(R Z2504 u110 110),Z6006,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u63 Z3245 63),Z6770,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z605,(R Z4577 u100 100),Z7735,Z605⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5562,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u20 Z2666 20),Z6139,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3432,(R (R Z6886 u70 70) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z765 15),Z4835,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1933,Z5701,Z1933,Z1933⟩,⟨(R u49 Z2917 49),Z6418,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3644,(R (R (R Z7018 u40 40) u70 70) u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z3877,Z7359,(R (R Z193 u84 84) u100 100)⟩,⟨Z1292,Z5008,Z1292,Z1292⟩,⟨(R u108 Z2275 108),Z5828,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3127 63),(R Z6630 u40 40),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4392,(R Z7642 u94 94),(R u65 Z449 65)⟩,⟨(R Z1442 u84 84),(R Z5471 u100 100),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2532 113),(R Z6050 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3262 127),Z6809,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4676,Z7767,(R u79 Z660 79)⟩,⟨Z1783,Z5589,Z1783,Z1783⟩,⟨(R u49 Z2713 49),Z6168,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3467,(R (R Z6928 u70 70) u110 110),Z3467,Z3467⟩⟩,⟨⟨Z917,(R Z4859 u100 100),Z917,Z917⟩,⟨Z1996,Z5719,Z1996,Z1996⟩,⟨Z2965,Z6462,Z2965,Z2965⟩,⟨Z3684,(R (R Z7071 u85 85) u94 94),Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33274 ok33274)
