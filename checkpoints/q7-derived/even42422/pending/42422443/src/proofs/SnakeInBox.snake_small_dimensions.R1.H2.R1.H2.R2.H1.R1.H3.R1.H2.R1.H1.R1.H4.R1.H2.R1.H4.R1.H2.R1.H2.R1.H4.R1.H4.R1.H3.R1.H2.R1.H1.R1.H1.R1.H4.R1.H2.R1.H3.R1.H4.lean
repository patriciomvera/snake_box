import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s26292 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783720904101576748) (lf 114355115524156) (lf 57349)) (node (lf 3825541159) (lf 8265123215508996046876) (lf 3825541159) (lf 3825541159)) (node (lf 44535388921925) (lf 8855446071655795523656) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040051) (lf 945864779774967878) (lf 2040051) (lf 2040051))) (node (node (lf 10403029131) (lf 954873085252239432) (lf 10403029131) (lf 10403029131)) (node (lf 4362461201) (lf 9150593959243499175976) (lf 4362461201) (lf 4362461201)) (node (lf 1728595) (lf 909832137485139980) (lf 1728595) (lf 1728595)) (node (lf 3178773) (lf 7674674273965792755724) (lf 3178773) (lf 3178773))) (node (node (lf 10537312403) (lf 1008898681950502928) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023605) (lf 95661807009838) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555817037) (lf 1004413778584485924) (lf 53332555817037) (lf 53332555817037)) (node (lf 3162439) (lf 7231889378995314442276) (lf 3162439) (lf 3162439))) (node (node (lf 1564833) (lf 136347495530512) (lf 1564833) (lf 1564833)) (node (lf 117111478853765) (lf 9150485880549023481910) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 936853737799548978) (lf 15503777959) (lf 15503777959)) (node (lf 3187075) (lf 909820588183748650) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 95668450885678) (lf 945863680062013508) (lf 1204363)) (node (lf 58827831894059) (lf 783718699239850024) (lf 58827831894059) (lf 58827831894059)) (node (lf 100949364644900102929432590) (lf 1080983764853276748) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150697582724241866934) (lf 111057050501194) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 81000834017453136398098442) (lf 131954482479180) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 32439284441139) (lf 900814488306352172) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206032956583854226) (lf 860277698713649172) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3309861) (lf 909804096717406220) (lf 3309861) (lf 3309861))) (node (node (lf 14429642887) (lf 819750793317302288) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 1116988373153087534) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 122606687060006) (lf 778327) (lf 778327)) (node (lf 3440975) (lf 909817289648865316) (lf 3440975) (lf 3440975))) (node (node (lf 4362346513) (lf 6715389547731715719196) (lf 4362346513) (lf 4362346513)) (node (lf 127007486189767) (lf 8265105217603160948794) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117024664621465800) (lf 891813887665029176) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 100066497314832) (lf 936846584397135922) (lf 100066497314832) (lf 100066497314832)))) (node (node (node (lf 11074117765) (lf 116561319460916) (lf 945870277131780176) (lf 11074117765)) (node (lf 4094009387) (lf 92364077531176) (lf 4094009387) (lf 4094009387)) (node (lf 44535523156041) (lf 8265123247394833252438) (lf 44535523156041) (lf 44535523156041)) (node (lf 1056887) (lf 122609640079442) (lf 1056887) (lf 1056887))) (node (node (lf 5301723143) (lf 1008923977362178134) (lf 5301723143) (lf 5301723143)) (node (lf 33538661834773) (lf 963864884029161516) (lf 33538661834773) (lf 33538661834773)) (node (lf 14295802005) (lf 891794096455729172) (lf 14295802005) (lf 14295802005)) (node (lf 3195187) (lf 7231952420594004721684) (lf 3195187) (lf 3195187))) (node (node (lf 14698127515) (lf 131948911951888) (lf 14698127515) (lf 14698127515)) (node (lf 11658630518499183001628) (lf 102259682132020) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 843877) (lf 105014501277734) (lf 843877) (lf 843877)) (node (lf 3391835) (lf 8560199067492894195748) (lf 3391835) (lf 3391835))) (node (node (lf 88253503491431971867082756) (lf 900805692213329948) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933703852101) (lf 1080977167783411776) (lf 48933703852101) (lf 48933703852101)) (node (lf 16108044460) (lf 114362027737148) (lf 16108044460) (lf 16108044460)) (node (lf 123158389325840) (lf 1044936275599523896) (lf 123158389325840) (lf 123158389325840)))) (node (node (node (lf 11208417415) (lf 109962102112320) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943849737030778894) (lf 963862685006004264) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192777) (lf 1004392886252634124) (lf 62128917192777) (lf 62128917192777)) (node (lf 8657969217) (lf 6789140486433576091660) (lf 8657969217) (lf 8657969217))) (node (node (lf 10403094675) (lf 900805692213133328) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 1008900880974053420) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287332425) (lf 860278799299035172) (lf 53332287332425) (lf 53332287332425)) (node (lf 3440955) (lf 936830092259754004) (lf 3440955) (lf 3440955))) (node (node (lf 88521223348365) (lf 119852807749648) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 131948912148532) (lf 680003) (lf 680003)) (node (lf 1089999768120737954) (lf 945849386612178986) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3178857) (lf 7674728331454972461094) (lf 3178857) (lf 3178857))) (node (node (lf 88859811120682653817520134) (lf 8265042150715703230492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033081294923) (lf 7822347338732888768584) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584161873) (lf 945863680263340100) (lf 7584161873) (lf 7584161873)) (node (lf 1008913529384468508) (lf 936849883737489464) (lf 1008913529384468508) (lf 1008913529384468508))))) (node (node (node (node (lf 155655) (lf 107213926957100) (lf 127550328864828) (lf 155655)) (node (lf 7046766629) (lf 6715389554328785485864) (lf 7046766629) (lf 7046766629)) (node (lf 42336231399437) (lf 963883575726948428) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 108864469696582) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624270987) (lf 1008916280780783688) (lf 13624270987) (lf 13624270987)) (node (lf 3020234769) (lf 6862972516317008347180) (lf 3020234769) (lf 3020234769)) (node (lf 102158438020456222141603906) (lf 1004417075508805644) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 3391773) (lf 882782497342455820) (lf 3391773) (lf 3391773))) (node (node (lf 14295408773) (lf 94561490010128) (lf 14295408773) (lf 14295408773)) (node (lf 11511308765289750364200) (lf 819750793988456494) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 51133398229021) (lf 122606553071652) (lf 51133398229021) (lf 51133398229021)) (node (lf 3293511) (lf 8560054952304818077732) (lf 3293511) (lf 3293511))) (node (node (lf 1564827) (lf 1080980466318344208) (lf 1564827) (lf 1564827)) (node (lf 116561454579844) (lf 1080963973643862070) (lf 116561454579844) (lf 116561454579844)) (node (lf 66527500509225) (lf 105015306551346) (lf 66527500509225) (lf 66527500509225)) (node (lf 3383707) (lf 1044928579018129450) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 95668450983982) (lf 936857580050448454) (lf 7158066364012550996100)) (node (lf 96218878664843) (lf 92363272126504) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405666967751) (lf 1117024657037197388) (lf 131405666967751) (lf 131405666967751)) (node (lf 66527500640313) (lf 1044957722653294666) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 95118293049477) (lf 1008919579315667022) (lf 95118293049477) (lf 95118293049477)) (node (lf 92487031319405306755432466) (lf 819749694476828716) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972369477) (lf 747678908379611156) (lf 48933972369477) (lf 48933972369477)) (node (lf 3227943) (lf 8560226075896518934540) (lf 3227943) (lf 3227943))) (node (node (lf 1515671) (lf 95662612267024) (lf 1515671) (lf 1515671)) (node (lf 104466155454618) (lf 1080959575597350958) (lf 104466155454618) (lf 104466155454618)) (node (lf 1827031) (lf 891817740720455718) (lf 1827031) (lf 1827031)) (node (lf 3162451) (lf 1044925280483246116) (lf 3162451) (lf 3162451))) (node (node (lf 15100813469) (lf 7895981168451274506268) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489772093634) (lf 963880277192015936) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664621220008) (lf 1004417078461595704) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 13086752784) (lf 882803389405626418) (lf 13086752784) (lf 13086752784)))) (node (node (node (lf 13221798021) (lf 100066497396790) (lf 1044950569250914386) (lf 13221798021)) (node (lf 33538124898317) (lf 1008898681950699560) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412361) (lf 122606687084582) (lf 53331750412361) (lf 53331750412361)) (node (lf 115457138689183988937637950) (lf 6376095832) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 11745222791) (lf 1008926174237950042) (lf 11745222791) (lf 11745222791)) (node (lf 31339638464533) (lf 1116987273641459756) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 936830092729516052) (lf 135804116164807) (lf 135804116164807)) (node (lf 3424565) (lf 7748461254658811691028) (lf 3424565) (lf 3424565))) (node (node (lf 14698111115) (lf 100060658843664) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 5100798004) (lf 516143) (lf 516143)) (node (lf 942183) (lf 1044957720237375526) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 945846087875969060) (lf 3318163) (lf 3318163))) (node (node (lf 88255274414894044026257412) (lf 819740898383806492) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12101532535098593321030) (lf 1008923970718318656) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7449731119) (lf 12818546748) (lf 7449731119) (lf 7449731119)) (node (lf 774708756574732316) (lf 7748515317645549535288) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 1646727) (lf 113260637044800) (lf 1646727) (lf 1646727)) (node (lf 855780147877691534) (lf 7896134297435675148328) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 101553901283135817486237712) (lf 860285394758287372) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3219847) (lf 7674584201973245181964) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 1080949679992307728) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 8265069181109560524844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438565960) (lf 1004400584444756004) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3350935) (lf 6272640672762163413028) (lf 3350935) (lf 3350935))) (node (node (lf 87971467575436) (lf 109956263641104) (lf 87971467575436) (lf 87971467575436)) (node (lf 1728707) (lf 981902372551442484) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 122606955757610) (lf 1892455) (lf 1892455)) (node (lf 3342697) (lf 909818390100131878) (lf 3342697) (lf 3342697))) (node (node (lf 100616656707719) (lf 963856087936237596) (lf 100616656707719) (lf 100616656707719)) (node (lf 99739700883462732043010058) (lf 8855365006862502707272) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192074449) (lf 107764958068804) (lf 132507192074449) (lf 132507192074449)) (node (lf 783718705078321192) (lf 8560235107285029503032) (lf 783718705078321192) (lf 783718705078321192))))) (node (node (node (node (lf 1138821) (lf 927848737165393964) (lf 7674755369545411149892) (lf 1138821)) (node (lf 12416524455) (lf 7600833269868454576168) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140365) (lf 963886874261880908) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712130791) (lf 1044943972181205062) (lf 16712130791) (lf 16712130791))) (node (node (lf 7453250302387237781643) (lf 113262784528460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583670289) (lf 7600842279266732589100) (lf 7583670289) (lf 7583670289)) (node (lf 102158438020456222074355730) (lf 76972190007308) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 3408159) (lf 76971720015884) (lf 3408159) (lf 3408159))) (node (node (lf 5838921751) (lf 94563100622864) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 8855274920576303972398) (lf 16711622839) (lf 16711622839)) (node (lf 51132995575837) (lf 1044925280483532836) (lf 51132995575837) (lf 51132995575837)) (node (lf 3162443) (lf 828752495416639524) (lf 3162443) (lf 3162443))) (node (node (lf 1826967) (lf 1008926169741606928) (lf 1826967) (lf 1826967)) (node (lf 47833655336967) (lf 954865381221597242) (lf 47833655336967) (lf 47833655336967)) (node (lf 108807751456828358694338600) (lf 1044940128856637490) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 107212852920336) (lf 909820589123387434) (lf 107212852920336) (lf 107212852920336)))) (node (node (node (lf 2483200005) (lf 981891932828155950) (lf 108857825886278) (lf 2483200005)) (node (lf 102816082649227) (lf 963862685005807656) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717199) (lf 8855401038958056620110) (lf 131405532717199) (lf 131405532717199)) (node (lf 13872528070709319761976) (lf 122609505861712) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 94568470126730) (lf 963886881576763476) (lf 94568470126730) (lf 94568470126730)) (node (lf 837769598262853778) (lf 837764092986343468) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 46734814781461) (lf 860285395295158292) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162411) (lf 7674584206371291693076) (lf 3162411) (lf 3162411))) (node (node (lf 101165808402580) (lf 1008901980485435408) (lf 101165808402580) (lf 101165808402580)) (node (lf 35738222026781) (lf 9150666020136072118318) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095537232) (lf 936853736994242598) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3424599) (lf 882795692824231972) (lf 3424599) (lf 3424599))) (node (node (lf 352291) (lf 783712100559470620) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 113254932774976) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925323) (lf 107764957872188) (lf 1925323) (lf 1925323)) (node (lf 13086851088) (lf 7674755359649806499890) (lf 13086851088) (lf 13086851088)))) (node (node (node (lf 4765048839) (lf 1008913531129298998) (lf 4765048839) (lf 4765048839)) (node (lf 33538124849165) (lf 7600959370658021179432) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412305) (lf 107764958093380) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958111) (lf 127556167467100) (lf 1958111) (lf 1958111))) (node (node (lf 10035389081661512728588) (lf 1080987066810892384) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1499191) (lf 7896107278036934131756) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 105013293285396) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3506487) (lf 81369766526996) (lf 3506487) (lf 3506487))) (node (node (lf 51129505521685) (lf 900822184887795728) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362575929) (lf 109956263641140) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 105014769451050) (lf 1990887) (lf 1990887)) (node (lf 3473761) (lf 765703202024013862) (lf 3473761) (lf 3473761))) (node (node (lf 92370051022980) (lf 8855274910680699322396) (lf 92370051022980) (lf 92370051022980)) (node (lf 14027399367) (lf 1117024657037197376) (lf 14027399367) (lf 14027399367)) (node (lf 16175194287) (lf 127558314950716) (lf 16175194287) (lf 16175194287)) (node (lf 89620667170844) (lf 7674737348549831868472) (lf 89620667170844) (lf 89620667170844)))) (node (node (node (lf 13490266245) (lf 119859854393408) (lf 13490266245) (lf 13490266245)) (node (lf 8781505959233624260750) (lf 8265096200508301541416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353743) (lf 105012756185100) (lf 132506252353743) (lf 132506252353743)) (node (lf 3318163) (lf 8560036924712169029644) (lf 3318163) (lf 3318163))) (node (node (lf 7748434236364146507923) (lf 92362466721808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 8855401020266358947884) (lf 1515577) (lf 1515577)) (node (lf 51133398212635) (lf 122606552842276) (lf 51133398212635) (lf 51133398212635)) (node (lf 3506497) (lf 7305658340891777351716) (lf 3506497) (lf 3506497))) (node (node (lf 270351) (lf 1008916274136809488) (lf 270351) (lf 270351)) (node (lf 42336097181701) (lf 1080983764853276724) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040927463) (lf 105015306321970) (lf 16040927463) (lf 16040927463)) (node (lf 3482023) (lf 945847187119161382) (lf 3482023) (lf 3482023))) (node (node (lf 8486322024707362447522) (lf 1116978477548535836) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129207314800843) (lf 8855392028460266979400) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896979) (lf 1044942872669577284) (lf 7986896979) (lf 7986896979)) (node (lf 900827139132686376) (lf 891820483057057852) (lf 900827139132686376) (lf 900827139132686376))))) (node (node (node (node (lf 1138823) (lf 1008913530458210348) (lf 936856480538820676) (lf 1138823)) (node (lf 15637881001) (lf 9150359772062875484200) (lf 15637881001) (lf 15637881001)) (node (lf 61028331806791) (lf 1117009263874179148) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880247) (lf 1004418179181199434) (lf 16577880247) (lf 16577880247))) (node (node (lf 42334217707533) (lf 119859854393420) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583834129) (lf 8855220876281263800364) (lf 7583834129) (lf 7583834129)) (node (lf 133605092909203) (lf 122604942491660) (lf 133605092909203) (lf 133605092909203)) (node (lf 3178789) (lf 882782498684698636) (lf 3178789) (lf 3178789))) (node (node (lf 1761431) (lf 1008900880973791248) (lf 1761431) (lf 1761431)) (node (lf 33539064487979) (lf 954858784151830574) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839352759550854397980) (lf 1004400584578973734) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3293515) (lf 828752497564123172) (lf 3293515) (lf 3293515))) (node (node (lf 1318945) (lf 756690504405811228) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 8855337977568157040698) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 882810542673657912) (lf 136905372803273) (lf 136905372803273)) (node (lf 107213926793232) (lf 7231952437086679138354) (lf 107213926793232) (lf 107213926793232)))) (node (node (node (lf 1220741) (lf 10939269172) (lf 945866978328461386) (lf 1220741)) (node (lf 8633913990596238000266) (lf 8855256902879259574312) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297806) (lf 8265105231896812109908) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905708339384) (lf 1044949475577888848) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1140973575) (lf 1080980471888609364) (lf 1140973575) (lf 1140973575)) (node (lf 33538930286643) (lf 900814488306450476) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995510293) (lf 122605479100436) (lf 51132995510293) (lf 51132995510293)) (node (lf 3408175) (lf 8560036929110215540756) (lf 3408175) (lf 3408175))) (node (node (lf 6107389979) (lf 4295393296) (lf 6107389979) (lf 6107389979)) (node (lf 35738221977629) (lf 100060658843700) (lf 35738221977629) (lf 35738221977629)) (node (lf 106390194929471083827036192) (lf 1004418176765280294) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3178841) (lf 891802892347424804) (lf 3178841) (lf 3178841))) (node (node (lf 1400995) (lf 8855220867485170778140) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 123151745384512) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974507) (lf 108858027065404) (lf 1974507) (lf 1974507)) (node (lf 117660831105040) (lf 945853784457363506) (lf 117660831105040) (lf 117660831105040)))) (node (node (node (lf 1368199) (lf 107214866481210) (lf 1368199) (lf 1368199)) (node (lf 11611185293) (lf 8855337967672552390696) (lf 11611185293) (lf 11611185293)) (node (lf 44535388905489) (lf 666609717040283660) (lf 44535388905489) (lf 44535388905489)) (node (lf 8658034801) (lf 7674512144379207122956) (lf 8658034801) (lf 8658034801))) (node (node (lf 5570224147) (lf 756690501989793808) (lf 5570224147) (lf 5570224147)) (node (lf 65424633258023) (lf 927836086473424940) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882133) (lf 122605479362580) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277113) (lf 882786896999645204) (lf 3277113) (lf 3277113))) (node (node (lf 51131384569869) (lf 5100797968) (lf 51131384569869) (lf 51131384569869)) (node (lf 1597507) (lf 116553870311476) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 1004410480452206634) (lf 1925315) (lf 1925315)) (node (lf 3162467) (lf 936839987327369254) (lf 3162467) (lf 3162467))) (node (node (lf 56628540203047) (lf 900805692481929244) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012101) (lf 981894675969966152) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 909834883244310596) (lf 16040911023) (lf 16040911023)) (node (lf 107212853313564) (lf 909828285704781880) (lf 107212853313564) (lf 107212853313564)))) (node (node (node (lf 2885787659) (lf 131954482479168) (lf 2885787659) (lf 2885787659)) (node (lf 7583686701) (lf 8265105207707556298792) (lf 7583686701) (lf 7583686701)) (node (lf 131955422773448) (lf 1004410478438940684) (lf 131955422773448) (lf 131955422773448)) (node (lf 3178765) (lf 828739301277106188) (lf 3178765) (lf 3178765))) (node (node (lf 10182981059645553156114) (lf 92364077334544) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 35737953558569) (lf 9150593961442522431532) (lf 35737953558569) (lf 35737953558569)) (node (lf 999919527894007962) (lf 891817740586237988) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195205) (lf 747687704271306788) (lf 3195205) (lf 3195205))) (node (node (lf 86441664369572614215221262) (lf 117653516156944) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926090784102505085681668) (lf 100060658925622) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911047) (lf 1004410480989077554) (lf 16040911047) (lf 16040911047)) (node (lf 3424633) (lf 7231952432688632627242) (lf 3424633) (lf 3424633))) (node (node (lf 1384489) (lf 8043735265026314502172) (lf 1384489) (lf 1384489)) (node (lf 981897982089117834) (lf 8855401035659521736776) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990835) (lf 1004413780866187334) (lf 1990835) (lf 1990835)) (node (lf 1008913530189774888) (lf 936857579513495612) (lf 1008913530189774888) (lf 1008913530189774888)))))) (node (node (node (node (node (lf 90117) (lf 878297596391964716) (lf 1044949469739221052) (lf 90117)) (node (lf 7046766631) (lf 9150566931048665137180) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140427) (lf 9150593976835685220424) (lf 51132727140427) (lf 51132727140427)) (node (lf 1990869) (lf 1004418178912763974) (lf 1990869) (lf 1990869))) (node (node (lf 11476770955) (lf 963880284506996808) (lf 11476770955) (lf 11476770955)) (node (lf 7583834159) (lf 9150666016837537234984) (lf 7583834159) (lf 7583834159)) (node (lf 50033618231379) (lf 909804096918732812) (lf 50033618231379) (lf 50033618231379)) (node (lf 3277077) (lf 828739303156154380) (lf 3277077) (lf 3277077))) (node (node (lf 14295408787) (lf 1080956277062172688) (lf 14295408787) (lf 14295408787)) (node (lf 66524279119913) (lf 954858784151732270) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555816989) (lf 945846088077295652) (lf 53332555816989) (lf 53332555816989)) (node (lf 3211591) (lf 7305676355290286866468) (lf 3211591) (lf 3211591))) (node (node (lf 1826977) (lf 963883575726948368) (lf 1826977) (lf 1826977)) (node (lf 116561655931074) (lf 954863182198439990) (lf 116561655931074) (lf 116561655931074)) (node (lf 9076870068535266164902) (lf 1004417078058942514) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 936842186350624810) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 107214061174830) (lf 107758314258500) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 7822203205952626606120) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912858300615) (lf 1117012562409111628) (lf 114912858300615) (lf 114912858300615)) (node (lf 2039929) (lf 122609103241290) (lf 2039929) (lf 2039929))) (node (node (lf 81000834017453136196747268) (lf 954876383787122766) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 63225878454323) (lf 94563100688428) (lf 63225878454323) (lf 63225878454323)) (node (lf 8929206034056095482002) (lf 738671709124853780) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3326245) (lf 7748569336651822268428) (lf 3326245) (lf 3326245))) (node (node (lf 14429905047) (lf 837765192095219728) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 8855337970971087274030) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 882810541465698342) (lf 778319) (lf 778319)) (node (lf 3457359) (lf 936838887815741476) (lf 3457359) (lf 3457359))) (node (node (lf 6509830161) (lf 774704902110019612) (lf 6509830161) (lf 6509830161)) (node (lf 127008023060679) (lf 109956263641152) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621465768) (lf 1004411580903374904) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 107214597963792) (lf 97862709379122) (lf 107214597963792) (lf 107214597963792)))) (node (node (node (lf 13221601413) (lf 117660831105076) (lf 114355384025168) (lf 13221601413)) (node (lf 3020251149) (lf 927833887450071080) (lf 3020251149) (lf 3020251149)) (node (lf 53331750412365) (lf 8855419057754612645974) (lf 53331750412365) (lf 53331750412365)) (node (lf 1056879) (lf 122609640112210) (lf 1056879) (lf 1056879))) (node (node (lf 5301985295) (lf 1080981569252753494) (lf 5301985295) (lf 5301985295)) (node (lf 29140480991253) (lf 981879282807078956) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112082825364) (lf 1004411578487455764) (lf 117112082825364) (lf 117112082825364)) (node (lf 3277107) (lf 7305739396888977145876) (lf 3277107) (lf 3277107))) (node (node (lf 12550627475) (lf 136347495333904) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 954865381221548084) (lf 532543) (lf 532543)) (node (lf 876645) (lf 91265841201190) (lf 876645) (lf 876645)) (node (lf 3473755) (lf 936838888352776228) (lf 3473755) (lf 3473755))) (node (node (lf 88255274414894044227608610) (lf 85767007666204) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874309) (lf 1080980466318344256) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 122609640030268) (lf 1957999) (lf 1957999)) (node (lf 131952334995472) (lf 7305793459875714990136) (lf 131952334995472) (lf 131952334995472)))) (node (node (node (lf 13355901063) (lf 109964249595968) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 981877083783921704) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750363153) (lf 860278797688422412) (lf 53331750363153) (lf 53331750363153)) (node (lf 8657838145) (lf 738667308729532428) (lf 8657838145) (lf 8657838145))) (node (node (lf 12013707411) (lf 85767007469584) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 1080958476085723180) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 1004393987374891044) (lf 66526963769429) (lf 66526963769429)) (node (lf 3506491) (lf 945837291514511380) (lf 3506491) (lf 3506491))) (node (node (lf 720662262378037388) (lf 123151745286160) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1614019) (lf 981897974504865844) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1004418177033715754) (lf 7047258181) (lf 7047258181)) (node (lf 3211625) (lf 882796792335859750) (lf 3211625) (lf 3211625))) (node (node (lf 100617059377319) (lf 8855337961075482624028) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829174317131) (lf 7896134315027861192776) (lf 58829174317131) (lf 58829174317131)) (node (lf 13577380161132323209296) (lf 1004418178778546244) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 1080953531236483100) (lf 8560226100085774745656) (lf 1080953531236483100) (lf 1080953531236483100))))) (node (node (node (node (lf 286727) (lf 900814494413422636) (lf 7674737355146901635140) (lf 286727)) (node (lf 57728185999397) (lf 774711499179786280) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132458688525) (lf 981897974504865868) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121147447) (lf 108858027245638) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476885643) (lf 1080973872671359048) (lf 11476885643) (lf 11476885643)) (node (lf 7583670313) (lf 783720897457799212) (lf 7583670313) (lf 7583670313)) (node (lf 102157552558725185994768402) (lf 945860934504169484) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3490077) (lf 891789696731414540) (lf 3490077) (lf 3490077))) (node (node (lf 954848892909928580) (lf 819749693805658128) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11511308769138242388008) (lf 8855256906177794457646) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 53332555767885) (lf 90166329573412) (lf 53332555767885) (lf 53332555767885)) (node (lf 3424585) (lf 6789203550022498926628) (lf 3424585) (lf 3424585))) (node (node (lf 1826971) (lf 981902372551442448) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 8265105215404137693238) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820872) (lf 122607492595762) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3506559) (lf 7674728333653995716650) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1409392645) (lf 107214061273134) (lf 936857580318883910) (lf 1409392645)) (node (lf 129204361732267) (lf 900812289283096616) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912858267791) (lf 8265096221399022469198) (lf 114912858267791) (lf 114912858267791)) (node (lf 13872528070710259286072) (lf 945870277333106768) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 774704907278172292) (lf 1080977171206242382) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 102816619585683) (lf 819749695282135084) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972369429) (lf 1004393986301149204) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260711) (lf 76971988680716) (lf 3260711) (lf 3260711))) (node (node (lf 1319061) (lf 927837185984806928) (lf 1319061) (lf 1319061)) (node (lf 104466155389082) (lf 8855392014166615818286) (lf 104466155389082) (lf 104466155389082)) (node (lf 1827023) (lf 891803992060379174) (lf 1827023) (lf 1827023)) (node (lf 3195219) (lf 7305793448880598712356) (lf 3195219) (lf 3195219))) (node (node (lf 1843361) (lf 8264916049926136627228) (lf 1843361) (lf 1843361)) (node (lf 7896134315035445444742) (lf 1008916274136809536) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 1004418177973239864) (lf 1925227) (lf 1925227)) (node (lf 109962102112272) (lf 7674737345251296985138) (lf 109962102112272) (lf 109962102112272)))) (node (node (node (lf 1105927) (lf 900827140072210486) (lf 127550328897624) (lf 1105927)) (node (lf 4094009381) (lf 1080956277062369320) (lf 4094009381) (lf 4094009381)) (node (lf 62127843434569) (lf 122607492390962) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023663) (lf 14966030424) (lf 2023663) (lf 2023663))) (node (node (lf 13892706439) (lf 1008926176385433690) (lf 13892706439) (lf 13892706439)) (node (lf 33538661720085) (lf 900814488574951468) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951430) (lf 1004417076045676564) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3359031) (lf 828743701202665492) (lf 3359031) (lf 3359031))) (node (node (lf 14698373275) (lf 1080963973643681808) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 116553870213172) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 860285396771553322) (lf 942187) (lf 942187)) (node (lf 3375457) (lf 90166128214052) (lf 3375457) (lf 3375457))) (node (node (lf 95119098552453) (lf 819740899189112860) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455614661) (lf 1080981565829988416) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175194347) (lf 6376095804) (lf 16175194347) (lf 16175194347)) (node (lf 878296495806578716) (lf 882806687940509752) (lf 878296495806578716) (lf 878296495806578716)))) (node (node (node (lf 13490266247) (lf 113262784528448) (lf 13490266247) (lf 13490266247)) (node (lf 1071961176664260774) (lf 8265069178910537269288) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 101553901350691461164236816) (lf 1004400582834143244) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3260675) (lf 738667310608580620) (lf 3260675) (lf 3260675))) (node (node (lf 12013756563) (lf 1116978477548142608) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 8855364991469339918380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900403601495457864) (lf 860288694903832612) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3375425) (lf 6789149506826970382372) (lf 3375425) (lf 3375425))) (node (node (lf 86321998758028) (lf 927851479636181008) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613893) (lf 1008923970718318644) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1044940128319766570) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 8560199068592405823526) (lf 3285391) (lf 3285391))) (node (node (lf 127005875314855) (lf 981870486714155036) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291179273090748661770) (lf 7896161336625625464904) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145169) (lf 107758515617860) (lf 16175145169) (lf 16175145169)) (node (lf 878301994170105896) (lf 101161244491832) (lf 878301994170105896) (lf 878301994170105896))))) (node (node (node (node (lf 1204357) (lf 954870334929666092) (lf 909834882774548548) (lf 1204357)) (node (lf 15637749927) (lf 7895981175048344272936) (lf 15637749927) (lf 15637749927)) (node (lf 51132458639373) (lf 981901273039798348) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130775) (lf 1044957722384859206) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155085) (lf 116553870311459) (lf 1155085) (lf 1155085)) (node (lf 4362412049) (lf 7822203208151649861676) (lf 4362412049) (lf 4362412049)) (node (lf 120410953392339) (lf 122604942458892) (lf 120410953392339) (lf 120410953392339)) (node (lf 3440927) (lf 1044912086343712780) (lf 3440927) (lf 3440927))) (node (node (lf 1237139) (lf 927836086473162768) (lf 1237139) (lf 1237139)) (node (lf 16711622825) (lf 900815587818078254) (lf 16711622825) (lf 16711622825)) (node (lf 12839366271999406669900) (lf 1044957720103157796) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3195211) (lf 7231952429390097743908) (lf 3195211) (lf 3195211))) (node (node (lf 1564815) (lf 1080987063388209168) (lf 1564815) (lf 1564815)) (node (lf 47834057990151) (lf 981886979388473402) (lf 47834057990151) (lf 47834057990151)) (node (lf 132506789404873) (lf 1044957721042681906) (lf 132506789404873) (lf 132506789404873)) (node (lf 92369915805712) (lf 945849386142416938) (lf 92369915805712) (lf 92369915805712)))) (node (node (node (lf 4630683653) (lf 1008901984982138926) (lf 1044943972181147718) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 1008898681950601256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131405532684431) (lf 8265123242996786741326) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130793) (lf 114362027835472) (lf 16712130793) (lf 16712130793))) (node (node (lf 774704907278172292) (lf 981901280086278228) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1089973376620322978) (lf 7822257251347178405932) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133264076869) (lf 828743701672427540) (lf 51133264076869) (lf 51133264076869)) (node (lf 3195179) (lf 738671708655091732) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 1080959575597105168) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 837769590141796404) (lf 33539064504365) (lf 33539064504365)) (node (lf 106389051217826615441096736) (lf 1004417077253636134) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3473751) (lf 8560172045895129923620) (lf 3473751) (lf 3473751))) (node (node (lf 417827) (lf 6862972507520915324956) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 116553870311488) (lf 1646665) (lf 1646665)) (node (lf 1925291) (lf 107758515421244) (lf 1925291) (lf 1925291)) (node (lf 113260637044752) (lf 936846584934170674) (lf 113260637044752) (lf 113260637044752)))) (node (node (node (lf 9666409167489918418951) (lf 1080963977066709046) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 95119232770189) (lf 7822320299542938452008) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434513) (lf 122608834625599) (lf 62127843434513) (lf 62127843434513)) (node (lf 1958079) (lf 127550328922204) (lf 1958079) (lf 1958079))) (node (node (lf 1204243) (lf 1080987068958376032) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 8265042159511796252716) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 81370236518420) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522871) (lf 7674728321559367811092) (lf 3522871) (lf 3522871))) (node (node (lf 33537050976269) (lf 102259682131984) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543137) (lf 1008916274136809524) (lf 4362543137) (lf 4362543137)) (node (lf 1892547) (lf 122606955495466) (lf 1892547) (lf 1892547)) (node (lf 3490145) (lf 7305739406784581795878) (lf 3490145) (lf 3490145))) (node (node (lf 94569074278532) (lf 900805692213428252) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638012103) (lf 927851479636213832) (lf 15638012103) (lf 15638012103)) (node (lf 16040943823) (lf 891820484734795844) (lf 16040943823) (lf 16040943823)) (node (lf 107212853215260) (lf 891813887195267128) (lf 107212853215260) (lf 107212853215260)))) (node (node (node (lf 1646761) (lf 123156241842240) (lf 1646761) (lf 1646761)) (node (lf 3154485289) (lf 8855392010868080934952) (lf 3154485289) (lf 3154485289)) (node (lf 132506252353737) (lf 122604942229516) (lf 132506252353737) (lf 132506252353737)) (node (lf 3326211) (lf 765688906493804556) (lf 3326211) (lf 3326211))) (node (node (lf 1220629) (lf 819747494782369808) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 9150548925446248644652) (lf 35737953558581) (lf 35737953558581)) (node (lf 50033349713947) (lf 882810541331480612) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522881) (lf 7453232293481722200100) (lf 3522881) (lf 3522881))) (node (node (lf 221207) (lf 1080973869248479248) (lf 221207) (lf 221207)) (node (lf 55531042054213) (lf 1080987063388209204) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577798375) (lf 97862910705714) (lf 16577798375) (lf 16577798375)) (node (lf 3506545) (lf 1044926379995103270) (lf 3506545) (lf 3506545))) (node (node (lf 8486285992611741450374) (lf 7896134290838605381660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129206509461643) (lf 9150539933640156676168) (lf 129206509461643) (lf 129206509461643)) (node (lf 7718199347) (lf 1044957722250641476) (lf 7718199347) (lf 7718199347)) (node (lf 107213658619944) (lf 936856480001851452) (lf 107213658619944) (lf 107213658619944))))) (node (node (node (node (lf 1204359) (lf 1080958479508570156) (lf 936856480807256132) (lf 1204359)) (node (lf 1044936279962468516) (lf 783718697629237288) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61028197556295) (lf 981902372551442508) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781975) (lf 111057050468426) (lf 16577781975) (lf 16577781975))) (node (node (lf 42334217805837) (lf 123156241842252) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215908652483279650832) (lf 9150368781461153497132) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 8929206034056162730178) (lf 1044940126306500620) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 3195173) (lf 882782498953134092) (lf 3195173) (lf 3195173))) (node (node (lf 12282159251) (lf 1080958476085461008) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 963865983540789294) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 860288695038050342) (lf 1826911) (lf 1826911)) (node (lf 3342667) (lf 8560118002699601379364) (lf 3342667) (lf 3342667))) (node (node (lf 2214830097) (lf 8855193845887406506012) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821732469624815622) (lf 981886979388571706) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803241) (lf 882806688410271800) (lf 136905372803241) (lf 136905372803241)) (node (lf 95668450738192) (lf 7305739413381651562546) (lf 95668450738192) (lf 95668450738192)))) (node (node (node (lf 1351813) (lf 109964249595956) (lf 111056849141834) (lf 1351813)) (node (lf 8633913991695749628042) (lf 9150404808059149271080) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125265038) (lf 9150548947436481200212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255332443) (lf 1044949469739343952) (lf 8255332443) (lf 8255332443))) (node (node (lf 3154255887) (lf 1117009268907638868) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579237) (lf 94563100786732) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916741) (lf 882810540257738772) (lf 14295916741) (lf 14295916741)) (node (lf 3211569) (lf 6789203541226405904404) (lf 3211569) (lf 3211569))) (node (node (lf 10537361555) (lf 109955995041808) (lf 10537361555) (lf 10537361555)) (node (lf 35738221912093) (lf 954863182198259764) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101313232) (lf 105014501244966) (lf 15101313232) (lf 15101313232)) (node (lf 3211609) (lf 8560181053094384680996) (lf 3211609) (lf 3211609))) (node (node (lf 1466531) (lf 819740897712701468) (lf 1466531) (lf 1466531)) (node (lf 48933703852103) (lf 131948912148544) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175161517) (lf 122608834625596) (lf 16175161517) (lf 16175161517)) (node (lf 119857706909712) (lf 936849882932019256) (lf 119857706909712) (lf 119857706909712)))) (node (node (node (lf 1630343) (lf 900827140340645946) (lf 1630343) (lf 1630343)) (node (lf 95119165653132) (lf 9150485872852442087464) (lf 95119165653132) (lf 95119165653132)) (node (lf 62128917192781) (lf 1004384090159480844) (lf 62128917192781) (lf 62128917192781)) (node (lf 8658034785) (lf 666609716570521612) (lf 8658034785) (lf 8658034785))) (node (node (lf 5570256915) (lf 774704900767711248) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407855654) (lf 954857684640301100) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 1044940126843371540) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326265) (lf 891794095985967124) (lf 3326265) (lf 3326265))) (node (node (lf 85837127663781805736280084) (lf 113254932676624) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 117653516156980) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 891817740988891178) (lf 1925283) (lf 1925283)) (node (lf 3195235) (lf 91265371176998) (lf 3195235) (lf 3195235))) (node (node (lf 88858040197222780681601030) (lf 7600959364060951412764) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638077641) (lf 1008916274136842312) (lf 15638077641) (lf 15638077641)) (node (lf 16040714415) (lf 1004413780731969604) (lf 16040714415) (lf 16040714415)) (node (lf 954870333855924252) (lf 909828285973217336) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 5033271307) (lf 109962102145096) (lf 5033271307) (lf 5033271307)) (node (lf 4362461225) (lf 8855401018067335692328) (lf 4362461225) (lf 4362461225)) (node (lf 131956429430990) (lf 891817738975625228) (lf 131956429430990) (lf 131956429430990)) (node (lf 3293453) (lf 7231952416195958210572) (lf 3293453) (lf 3293453))) (node (node (lf 10182981059645083369476) (lf 927833887449874448) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023607) (lf 9150666019036560490540) (lf 66524816023607) (lf 66524816023607)) (node (lf 122060489244826) (lf 891802892548751396) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260741) (lf 8560036937906308562980) (lf 3260741) (lf 3260741))) (node (node (lf 1319067) (lf 119852807847952) (lf 1319067) (lf 1319067)) (node (lf 97926681079912863791333380) (lf 1080963973643763766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 891817741525762098) (lf 16040911015) (lf 16040911015)) (node (lf 3449251) (lf 828755795830571050) (lf 3449251) (lf 3449251))) (node (node (lf 2751782949) (lf 8265096193911231774748) (lf 2751782949) (lf 2751782949)) (node (lf 1053955576127045770) (lf 9150548940839411433544) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880275) (lf 936857586962661446) (lf 16577880275) (lf 16577880275)) (node (lf 1080956280485314600) (lf 108857557303356) (lf 1080956280485314600) (lf 1080956280485314600)))))) (node (node (node (node (node (lf 155653) (lf 878301994438541356) (lf 115454627168316) (lf 155653)) (node (lf 57728185999399) (lf 6420241649148895789096) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388921869) (lf 9150666034429723279432) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040021) (lf 108858027212870) (lf 2040021) (lf 2040021))) (node (node (lf 13624254603) (lf 981894683016511560) (lf 13624254603) (lf 13624254603)) (node (lf 7583686673) (lf 783720896652492844) (lf 7583686673) (lf 7583686673)) (node (lf 63228026216531) (lf 1004413776973873164) (lf 63228026216531) (lf 63228026216531)) (node (lf 3293461) (lf 828739303424589836) (lf 3293461) (lf 3293461))) (node (node (lf 10537312389) (lf 1116985074618007568) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023593) (lf 1080959575597154350) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398294605) (lf 1004418176631062564) (lf 51133398294605) (lf 51133398294605)) (node (lf 3227975) (lf 7674611236765148987428) (lf 3227975) (lf 3227975))) (node (node (lf 1269911) (lf 1008919572671741968) (lf 1269911) (lf 1269911)) (node (lf 954873085387358340) (lf 981884780365316150) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1908841) (lf 945860937054306354) (lf 1908841) (lf 1908841)) (node (lf 3416479) (lf 93464394432554) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 900815593925050414) (lf 1044942872669519940) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 8855220874082240544808) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405666967755) (lf 1080987063388209228) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528440295513) (lf 1044946177043005514) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 81000834017453136398098436) (lf 963883583041880142) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 63225878470707) (lf 1080958476085526572) (lf 63225878470707) (lf 63225878470707)) (node (lf 1744981) (lf 1004392886789505044) (lf 1744981) (lf 1744981)) (node (lf 3162407) (lf 936825694213242892) (lf 3162407) (lf 3162407))) (node (node (lf 1237141) (lf 95661806960656) (lf 1237141) (lf 1237141)) (node (lf 855786745484361882) (lf 981880382318805038) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843423) (lf 882796792805621798) (lf 1843423) (lf 1843423)) (node (lf 3490127) (lf 90165859549220) (lf 3490127) (lf 3490127))) (node (node (lf 6510092321) (lf 7379472334386467536924) (lf 6510092321) (lf 6510092321)) (node (lf 118210990497927) (lf 927851479636181056) (lf 118210990497927) (lf 118210990497927)) (node (lf 1080992019110232232) (lf 1004413779926663224) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 102265520603152) (lf 7305793456577180106802) (lf 102265520603152) (lf 102265520603152)))) (node (node (node (lf 11074183301) (lf 119859854393396) (lf 1044949469739286608) (lf 11074183301)) (node (lf 33538124898341) (lf 954855485616947240) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843434573) (lf 8855446079352376918102) (lf 62127843434573) (lf 62127843434573)) (node (lf 1007735) (lf 1044957723190165586) (lf 1007735) (lf 1007735))) (node (node (lf 11745222795) (lf 1080981571400237142) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286629) (lf 1008900880973955116) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106587207) (lf 909808494965243924) (lf 48934106587207) (lf 48934106587207)) (node (lf 3309875) (lf 7453313349478921994260) (lf 3309875) (lf 3309875))) (node (node (lf 14698111123) (lf 100059853537296) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 1080966172666970164) (lf 516155) (lf 516155)) (node (lf 942181) (lf 122606687322150) (lf 942181) (lf 942181)) (node (lf 3178845) (lf 8560226089090658467876) (lf 3178845) (lf 3178845))) (node (node (lf 88255274378863047984037892) (lf 954848888547082268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 1117009263874179136) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584211023) (lf 12818513980) (lf 7584211023) (lf 7584211023)) (node (lf 131954482479120) (lf 7453367412465659838520) (lf 131954482479120) (lf 131954482479120)))) (node (node (node (lf 13356032135) (lf 10939367488) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 1008898681950797864) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843385361) (lf 1004393985764278284) (lf 62127843385361) (lf 62127843385361)) (node (lf 3162371) (lf 7231862344203410636812) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 927827290380009488) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 1116987273641558060) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426865737) (lf 860280998322323492) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522875) (lf 945837291782946836) (lf 3522875) (lf 3522875))) (node (node (lf 720662262378037388) (lf 131948912050192) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630403) (lf 1080977167783411764) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 105014769680426) (lf 7047258149) (lf 7047258149)) (node (lf 3260777) (lf 8560172046994641551398) (lf 3260777) (lf 3260777))) (node (node (lf 96218610196615) (lf 927827290380402716) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829979623499) (lf 8043708267617806041160) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194345) (lf 107758515585092) (lf 16175194345) (lf 16175194345)) (node (lf 1116999920441557020) (lf 945857082723811384) (lf 1116999920441557020) (lf 1116999920441557020))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900827139401121836) (lf 891820484265033796) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 7379472340983537303592) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140421) (lf 1008919572671742028) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986667575) (lf 122608834805830) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624369291) (lf 1080973874818842696) (lf 13624369291) (lf 13624369291)) (node (lf 4362444817) (lf 7379481350381815316524) (lf 4362444817) (lf 4362444817)) (node (lf 102158438002440724053245970) (lf 1004418175020449804) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 3522845) (lf 909804095509331980) (lf 3522845) (lf 3522845))) (node (node (lf 1237015) (lf 94562295316496) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 837765192497971246) (lf 12416639145) (lf 12416639145)) (node (lf 53332555767837) (lf 122606553104420) (lf 53332555767837) (lf 53332555767837)) (node (lf 3457353) (lf 7674647265562168016932) (lf 3457353) (lf 3457353))) (node (node (lf 1237135) (lf 1008923970718318608) (lf 1237135) (lf 1237135)) (node (lf 47834058006599) (lf 900822184887844922) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205487820840) (lf 105015306584114) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3539327) (lf 882798991359115306) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2483134469) (lf 954870335063883822) (lf 8560226107782356140102) (lf 2483134469)) (node (lf 102815948431499) (lf 927833887449972776) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717255) (lf 8043744299713359953998) (lf 131405532717255) (lf 131405532717255)) (node (lf 13872496543862660726840) (lf 1004418179583852624) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 85771370446980) (lf 1080977173353726030) (lf 85771370446980) (lf 85771370446980)) (node (lf 133603213631667) (lf 8855256905078282829868) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995625029) (lf 860280997248581652) (lf 51132995625029) (lf 51132995625029)) (node (lf 3309863) (lf 6125057704176870785044) (lf 3309863) (lf 3309863))) (node (node (lf 1515669) (lf 954858784151683088) (lf 1515669) (lf 1515669)) (node (lf 35738222026805) (lf 8855401021365870575662) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 1004411579695415334) (lf 1843297) (lf 1843297)) (node (lf 3277139) (lf 7674728330355460833316) (lf 3277139) (lf 3277139))) (node (node (lf 303139) (lf 8855211860285916020764) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 1080973869248479296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 122607895281720) (lf 7181262891) (lf 7181262891)) (node (lf 109964249595920) (lf 891810588660383794) (lf 109964249595920) (lf 109964249595920)))) (node (node (node (lf 4764852231) (lf 954870335600754742) (lf 4764852231) (lf 4764852231)) (node (lf 3020201997) (lf 1116985074618204200) (lf 3020201997) (lf 3020201997)) (node (lf 44535523123217) (lf 14965792828) (lf 44535523123217) (lf 44535523123217)) (node (lf 2023647) (lf 127550328922200) (lf 2023647) (lf 2023647))) (node (node (lf 13892968591) (lf 1080983768276009050) (lf 13892968591) (lf 13892968591)) (node (lf 11363464596172608782356) (lf 7600959372857044434988) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 999917328870719638) (lf 945837291984273428) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3408183) (lf 828743701471100948) (lf 3408183) (lf 3408183))) (node (node (lf 1286173) (lf 1116992771199516688) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 131948912050228) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 1004400584847409194) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408225) (lf 1044925280483475492) (lf 3408225) (lf 3408225))) (node (node (lf 94569275629730) (lf 7379535384781250838556) (lf 94569275629730) (lf 94569275629730)) (node (lf 128106595147973) (lf 1080983764853276736) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194343) (lf 14966030396) (lf 16175194343) (lf 16175194343)) (node (lf 878297595318222876) (lf 882806688208945208) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 1384581) (lf 116561319460928) (lf 1384581) (lf 1384581)) (node (lf 1071961176664260750) (lf 8855364989270316662824) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123709085573321) (lf 860288693293219852) (lf 123709085573321) (lf 123709085573321)) (node (lf 3285391) (lf 8560027917512914272268) (lf 3285391) (lf 3285391))) (node (node (lf 14161240211) (lf 774711497837576208) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 8855392013067104190508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278219) (lf 1004403882979688484) (lf 51133398278219) (lf 51133398278219)) (node (lf 3408193) (lf 747687702123823140) (lf 3408193) (lf 3408193))) (node (node (lf 87971467526284) (lf 954873077803057168) (lf 87971467526284) (lf 87971467526284)) (node (lf 46734412161093) (lf 1080981565829988404) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 1044928579018416170) (lf 7047274535) (lf 7047274535)) (node (lf 3441009) (lf 936839988132839462) (lf 3441009) (lf 3441009))) (node (node (lf 100617059360903) (lf 1008892084881031196) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233316286277107722) (lf 8043735289215570313288) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132507124957392) (lf 122608700588100) (lf 132507124957392) (lf 132507124957392)) (node (lf 92369916002344) (lf 1044936275599753272) (lf 92369916002344) (lf 92369916002344))))) (node (node (node (node (lf 1335429) (lf 963877534184423468) (lf 909834883042984004) (lf 1335429)) (node (lf 12416524453) (lf 8264916056523206393896) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 1008922871206674508) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 936859779543466058) (lf 16712130743) (lf 16712130743))) (node (node (lf 24740957921293) (lf 116561319460940) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583834153) (lf 7895990184446622285868) (lf 7583834153) (lf 7583834153)) (node (lf 133605092925651) (lf 105012756447244) (lf 133605092925651) (lf 133605092925651)) (node (lf 3473695) (lf 7453367388276404027404) (lf 3473695) (lf 3473695))) (node (node (lf 1237127) (lf 954857684640038928) (lf 1237127) (lf 1237127)) (node (lf 136351858475176) (lf 95662612414510) (lf 136351858475176) (lf 136351858475176)) (node (lf 105180088500219139439820828) (lf 860280998456541222) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3244363) (lf 7674674287159932289060) (lf 3244363) (lf 3244363))) (node (node (lf 1826959) (lf 1117024657037197328) (lf 1826959) (lf 1826959)) (node (lf 98531217821735768226848834) (lf 1008908577555349562) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132506789404841) (lf 105015708975160) (lf 132506789404841) (lf 132506789404841)) (node (lf 107213658325008) (lf 1044928579018358826) (lf 107213658325008) (lf 107213658325008)))) (node (node (node (lf 4630814725) (lf 1080959579020197934) (lf 936859779073704010) (lf 4630814725)) (node (lf 8633913991695816810658) (lf 1080956277062271016) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092566125297862) (lf 8855446074954330406990) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130745) (lf 114355585384528) (lf 16712130745) (lf 16712130745))) (node (node (lf 94568470126724) (lf 1008922875703066708) (lf 94568470126724) (lf 94568470126724)) (node (lf 1089971177395601554) (lf 8043618180232095678508) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133264076821) (lf 105013293056020) (lf 51133264076821) (lf 51133264076821)) (node (lf 3260715) (lf 8560027921910960783380) (lf 3260715) (lf 3260715))) (node (node (lf 3959660571) (lf 1116988373152940048) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504349) (lf 100059853537332) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095537184) (lf 945860936248999974) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3490135) (lf 7674737337554715590692) (lf 3490135) (lf 3490135))) (node (node (lf 1351843) (lf 783712101364776988) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 117653516156992) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 122608700391484) (lf 16040943819) (lf 16040943819)) (node (lf 113262784528400) (lf 936846585202606130) (lf 113262784528400) (lf 113262784528400)))) (node (node (node (lf 1171591) (lf 1080971125167358006) (lf 1171591) (lf 1171591)) (node (lf 11611234469) (lf 7896107275837910876200) (lf 11611234469) (lf 11611234469)) (node (lf 53331750395977) (lf 127556167467103) (lf 53331750395977) (lf 53331750395977)) (node (lf 1827007) (lf 127558314950748) (lf 1827007) (lf 1827007))) (node (node (lf 3422724115) (lf 1117015865977405536) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796951) (lf 8855337969871575646252) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348821) (lf 122605479329812) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178809) (lf 7748515297854340235284) (lf 3178809) (lf 3178809))) (node (node (lf 51129237020685) (lf 1080966172666970128) (lf 51129237020685) (lf 51129237020685)) (node (lf 8657575993) (lf 1080973869248479284) (lf 8657575993) (lf 8657575993)) (node (lf 1892515) (lf 882810541734133802) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 828753596807315494) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 85767007764508) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 954873077803089992) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943791) (lf 1004411581708681284) (lf 16040943791) (lf 16040943791)) (node (lf 900809546141335580) (lf 891813887463702584) (lf 900809546141335580) (lf 900809546141335580)))) (node (node (node (lf 109962438164612) (lf 123158389325888) (lf 109962438164612) (lf 109962438164612)) (node (lf 4362461229) (lf 9150539916047970631720) (lf 4362461229) (lf 4362461229)) (node (lf 1080987069898670280) (lf 882810539720867852) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3350935) (lf 765688908372852748) (lf 3350935) (lf 3350935))) (node (node (lf 46732801187861) (lf 92363272028176) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 8265123224305089069100) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357895706) (lf 882795693293994020) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3547567) (lf 7674593222366639472676) (lf 3547567) (lf 3547567))) (node (node (lf 188431) (lf 1117002666804314128) (lf 188431) (lf 188431)) (node (lf 46734143692805) (lf 1117024657037197364) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638257863) (lf 122607492366386) (lf 15638257863) (lf 15638257863)) (node (lf 3252619) (lf 1044926379995136038) (lf 3252619) (lf 3252619))) (node (node (lf 8486322021408760414342) (lf 8265069172313467502620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314768011) (lf 8043744296414825070664) (lf 129207314768011) (lf 129207314768011)) (node (lf 2023667) (lf 909835989198389318) (lf 2023667) (lf 2023667)) (node (lf 954870334661230632) (lf 107758045659196) (lf 954870334661230632) (lf 954870334661230632))))) (node (node (node (node (lf 1335431) (lf 1116999921515298860) (lf 8560226106682844512324) (lf 1335431)) (node (lf 1400875) (lf 783718698434543656) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 1008923970718318668) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577781943) (lf 122609103208522) (lf 16577781943) (lf 16577781943))) (node (node (lf 80999653353768227677749252) (lf 123158389325900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124835161132335144) (lf 837764092583641132) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 8043744303020015894674) (lf 1044912086343999500) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227941) (lf 7674755338759085572108) (lf 3227941) (lf 3227941))) (node (node (lf 14429642899) (lf 1116987273641295888) (lf 14429642899) (lf 14429642899)) (node (lf 67623924949035) (lf 1008901980485582894) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 1004403883113906214) (lf 794719) (lf 794719)) (node (lf 3359055) (lf 882795691481989156) (lf 3359055) (lf 3359055))) (node (node (lf 4362346525) (lf 6420241642551826022428) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 1008908577555447866) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789159081) (lf 1004410481391730744) (lf 132506789159081) (lf 132506789159081)) (node (lf 107214061027344) (lf 7674674294856513683506) (lf 107214061027344) (lf 107214061027344)))) (node (node (node (lf 1613957) (lf 13086851124) (lf 1044946171204403274) (lf 1613957)) (node (lf 1417261) (lf 8855274917277769089064) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 8265123246295321624660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255135803) (lf 1044957723055947856) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301739535) (lf 981902379597906006) (lf 5301739535) (lf 5301739535)) (node (lf 31339638579221) (lf 927836086473326636) (lf 31339638579221) (lf 31339638579221)) (node (lf 117112149942421) (lf 882786897200971796) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244337) (lf 7674647256766074994708) (lf 3244337) (lf 3244337))) (node (node (lf 10537361547) (lf 5100699664) (lf 10537361547) (lf 10537361547)) (node (lf 33538661785629) (lf 102258876825652) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101313184) (lf 91265841168422) (lf 15101313184) (lf 15101313184)) (node (lf 3277145) (lf 909817290588504100) (lf 3277145) (lf 3277145))) (node (node (lf 1351717) (lf 837755296490618908) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 136347495530560) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925293) (lf 111063492804668) (lf 1925293) (lf 1925293)) (node (lf 119859854393360) (lf 101160975827000) (lf 119859854393360) (lf 119859854393360)))) (node (node (node (lf 11208351879) (lf 954870335869190202) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 927833887450169384) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 860277698176778252) (lf 53331750395921) (lf 53331750395921)) (node (lf 8658034753) (lf 6125057699778824273932) (lf 8658034753) (lf 8658034753))) (node (node (lf 5570453523) (lf 783712100156669968) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 963864884029259820) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 1044916484390510612) (lf 66526963769431) (lf 66526963769431)) (node (lf 3359035) (lf 891794096254402580) (lf 3359035) (lf 3359035))) (node (node (lf 85837127663781805736280076) (lf 116553870213136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 119852807847988) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 891806191083634730) (lf 1990851) (lf 1990851)) (node (lf 3309923) (lf 1044926379994873894) (lf 3309923) (lf 3309923))) (node (node (lf 88859811120685952419553314) (lf 7896107269240841109532) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1044949476249747652) (lf 1080973869248512072) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8855513644349823500462) (lf 936856481008582724) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 963877533110681628) (lf 7748569360841078079544) (lf 963877533110681628) (lf 963877533110681628)))) (node (node (node (lf 5033517067) (lf 109964249628744) (lf 5033517067) (lf 5033517067)) (node (lf 3154452497) (lf 9150548923247225389096) (lf 3154452497) (lf 3154452497)) (node (lf 1080987069898670280) (lf 891789698409218060) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3326221) (lf 7305739392490930634764) (lf 3326221) (lf 3326221))) (node (node (lf 83418980840616371454885892) (lf 954855485616750608) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279136297) (lf 819750793317351470) (lf 66524279136297) (lf 66524279136297)) (node (lf 122060489179290) (lf 1004411579561197604) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293509) (lf 6789167521225479897124) (lf 3293509) (lf 3293509))) (node (node (lf 1319063) (lf 123151745384464) (lf 1319063) (lf 1319063)) (node (lf 97926681115941660810297348) (lf 1116992771199598646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 1004411580500721714) (lf 16577781959) (lf 16577781959)) (node (lf 3506553) (lf 882798990016872490) (lf 3506553) (lf 3506553))) (node (node (lf 31338833174565) (lf 8043744272225569259548) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173196812426) (lf 8265123239698251857992) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880243) (lf 936857580520210502) (lf 16577880243) (lf 16577880243)) (node (lf 1080971124227833896) (lf 1044943972181000252) (lf 1080971124227833896) (lf 1080971124227833896)))))) (node (node (node (node (node (lf 90119) (lf 94568939257900) (lf 6174736444) (lf 90119)) (node (lf 3825541157) (lf 774711498374479912) (lf 3825541157) (lf 3825541157)) (node (lf 51132458688581) (lf 954876376337989708) (lf 51132458688581) (lf 51132458688581)) (node (lf 16644980948) (lf 122608834773062) (lf 16644980948) (lf 16644980948))) (node (node (lf 11476787339) (lf 1008916278633300040) (lf 11476787339) (lf 11476787339)) (node (lf 4362444841) (lf 6715398563727063498796) (lf 4362444841) (lf 4362444841)) (node (lf 50033618214931) (lf 936825694683004940) (lf 50033618214931) (lf 50033618214931)) (node (lf 3326229) (lf 8560117989505461846028) (lf 3326229) (lf 3326229))) (node (node (lf 14295474325) (lf 783720896249823248) (lf 14295474325) (lf 14295474325)) (node (lf 94300641436780481776877608) (lf 6863008546213539004462) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 51133398294557) (lf 105014367027236) (lf 51133398294557) (lf 51133398294557)) (node (lf 3260743) (lf 765702102512386084) (lf 3260743) (lf 3260743))) (node (node (lf 1269903) (lf 1080977167783411728) (lf 1269903) (lf 1269903)) (node (lf 109964384813188) (lf 1008906378532192310) (lf 109964384813188) (lf 109964384813188)) (node (lf 66528037642313) (lf 1004418177570586674) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359103) (lf 93464662868010) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597587) (lf 900827139535339566) (lf 909835982286176326) (lf 1597587)) (node (lf 102816082665643) (lf 819747494782468136) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912858300559) (lf 1117015860944044108) (lf 114912858300559) (lf 114912858300559)) (node (lf 70926621024345) (lf 1044946171204460618) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 95118293049483) (lf 1008919577168183374) (lf 95118293049483) (lf 95118293049483)) (node (lf 92487031301390908245950482) (lf 1116987273641361452) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133264076883) (lf 860278798225293332) (lf 51133264076883) (lf 51133264076883)) (node (lf 3211559) (lf 936825694481678348) (lf 3211559) (lf 3211559))) (node (node (lf 12416376981) (lf 900815587817930768) (lf 12416376981) (lf 12416376981)) (node (lf 104466155454634) (lf 1008901980485681198) (lf 104466155454634) (lf 104466155454634)) (node (lf 1827035) (lf 1004410480183771174) (lf 1827035) (lf 1827035)) (node (lf 3211601) (lf 90166127984676) (lf 3211601) (lf 3211601))) (node (node (lf 1319069) (lf 774704902915325980) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 954873077803057216) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129196200) (lf 936853738202202168) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 10939269136) (lf 7674728338052042227762) (lf 10939269136) (lf 10939269136)))) (node (node (node (lf 13221666949) (lf 123158389325876) (lf 115454895652946) (lf 13221666949)) (node (lf 24741897609229) (lf 963862685005905960) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523155985) (lf 9150593984532266614870) (lf 44535523155985) (lf 44535523155985)) (node (lf 1007727) (lf 12818546776) (lf 1007727) (lf 1007727))) (node (node (lf 13892706443) (lf 1117010368419266646) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286613) (lf 1080958476085624876) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215052822) (lf 1004413777510744084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3391797) (lf 7674674278363839266836) (lf 3391797) (lf 3391797))) (node (node (lf 12550627467) (lf 900819985864507408) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 109955995140148) (lf 516151) (lf 516151)) (node (lf 876647) (lf 1044940128051331110) (lf 876647) (lf 876647)) (node (lf 3277149) (lf 945846087607533604) (lf 3277149) (lf 3277149))) (node (node (lf 88255274414891845003001860) (lf 1080949679992504348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333810761) (lf 981902372551442496) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927759) (lf 14965997628) (lf 7449927759) (lf 7449927759)) (node (lf 136352529055760) (lf 7674728341350577111096) (lf 136352529055760) (lf 136352529055760)))) (node (node (node (lf 1384583) (lf 13086851136) (lf 1384583) (lf 1384583)) (node (lf 131403384971407) (lf 1080956277062467624) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192721) (lf 860280996711710732) (lf 62128917192721) (lf 62128917192721)) (node (lf 3187075) (lf 7305649320498383061004) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 1008892084880637968) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 7896134299634698403884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 860285396368900132) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277117) (lf 81370035191828) (lf 3277117) (lf 3277117))) (node (node (lf 87971467575444) (lf 136347495432208) (lf 87971467575444) (lf 87971467575444)) (node (lf 1663171) (lf 1080980466318344244) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 105014769713194) (lf 6778560549) (lf 6778560549)) (node (lf 3309929) (lf 8560181054193896308774) (lf 3309929) (lf 3309929))) (node (node (lf 127005338443943) (lf 954848888547278876) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829979639883) (lf 8265069196502723313736) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194321) (lf 122608700555332) (lf 16175194321) (lf 16175194321)) (node (lf 774711505823563816) (lf 945857082992246840) (lf 774711505823563816) (lf 774711505823563816))))) (node (node (node (node (lf 1106053) (lf 107213927055404) (lf 8560181070686570725444) (lf 1106053)) (node (lf 11342766245) (lf 774711499985092648) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 1080977167783411788) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130803) (lf 1044943978019749958) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624500363) (lf 1117002671837872200) (lf 13624500363) (lf 13624500363)) (node (lf 7583834157) (lf 783720898263105580) (lf 7583834157) (lf 7583834157)) (node (lf 102158438020455122562727954) (lf 105012756414476) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 3359007) (lf 936825693676208140) (lf 3359007) (lf 3359007))) (node (node (lf 3691175943) (lf 900814488306286608) (lf 3691175943) (lf 3691175943)) (node (lf 136901614297257) (lf 837765193303277614) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555702301) (lf 1044940127917113380) (lf 53332555702301) (lf 53332555702301)) (node (lf 3490121) (lf 801730899531415588) (lf 3490121) (lf 3490121))) (node (node (lf 1564823) (lf 1080981565829988368) (lf 1564823) (lf 1564823)) (node (lf 56630687899719) (lf 102259682181178) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807456308923179341512744) (lf 122607492628530) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 89620666875920) (lf 891806190613872682) (lf 89620666875920) (lf 89620666875920)))) (node (node (node (lf 4630618117) (lf 963877534318641198) (lf 945864779305205830) (lf 4630618117)) (node (lf 129205167038635) (lf 954855485616848936) (lf 129205167038635) (lf 129205167038635)) (node (lf 113813078204559) (lf 8265105228598277226574) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643749955258445145505848) (lf 114355585351760) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 94567463469188) (lf 963886874261880867) (lf 94567463469188) (lf 94567463469188)) (node (lf 133602945163411) (lf 9150404810258172526636) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995624981) (lf 1004396185324437524) (lf 51132995624981) (lf 51132995624981)) (node (lf 3326247) (lf 6789140490831622602772) (lf 3326247) (lf 3326247))) (node (node (lf 1515681) (lf 963865983540641808) (lf 1515681) (lf 1515681)) (node (lf 35738222026797) (lf 8855446057362144362542) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555800657) (lf 1004413778718703654) (lf 53332555800657) (lf 53332555800657)) (node (lf 3359063) (lf 7748515306650433257508) (lf 3359063) (lf 3359063))) (node (node (lf 319523) (lf 9150359765465805717532) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 1117002666804314176) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958123) (lf 1044940129259290680) (lf 1958123) (lf 1958123)) (node (lf 10939367440) (lf 891810588928819250) (lf 10939367440) (lf 10939367440)))) (node (node (node (lf 4764917767) (lf 963877534855512118) (lf 4764917767) (lf 4764917767)) (node (lf 4094009357) (lf 900812289551695912) (lf 4094009357) (lf 4094009357)) (node (lf 62128917192783) (lf 12818571324) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023615) (lf 127558314950744) (lf 2023615) (lf 2023615))) (node (node (lf 5435957261) (lf 1117012567442522202) (lf 5435957261) (lf 5435957261)) (node (lf 11363464596172608667668) (lf 7822320301741961707564) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1108007568553951382) (lf 1004418175557320724) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3424567) (lf 8560117993903508357140) (lf 3424567) (lf 3424567))) (node (node (lf 18143888187405) (lf 102258876825616) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564847) (lf 136347495432244) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 860288695306485802) (lf 1925351) (lf 1925351)) (node (lf 3440993) (lf 1044925280483508260) (lf 3440993) (lf 3440993))) (node (node (lf 774711505958748292) (lf 837755297698627612) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13490512069) (lf 1080987063388209216) (lf 13490512069) (lf 13490512069)) (node (lf 16175194319) (lf 127556167467068) (lf 16175194319) (lf 16175194319)) (node (lf 107212853116956) (lf 8560172056890246201400) (lf 107212853116956) (lf 107212853116956)))) (node (node (node (lf 1646725) (lf 119857706909760) (lf 1646725) (lf 1646725)) (node (lf 1071961176664227982) (lf 7896161319033439420456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132505178595529) (lf 1004403881369075724) (lf 132505178595529) (lf 132505178595529)) (node (lf 3293443) (lf 747674507984289804) (lf 3293443) (lf 3293443))) (node (node (lf 14161436819) (lf 783718697226534928) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 8265105209906579554348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626206978123) (lf 105014366797860) (lf 67626206978123) (lf 67626206978123)) (node (lf 3440961) (lf 7231871364596804927524) (lf 3440961) (lf 3440961))) (node (node (lf 270359) (lf 963880277192015888) (lf 270359) (lf 270359)) (node (lf 55530505183301) (lf 1008926169741606964) (lf 55530505183301) (lf 55530505183301)) (node (lf 6912794663) (lf 1004403883919212594) (lf 6912794663) (lf 6912794663)) (node (lf 3457393) (lf 8560226090190170095654) (lf 3457393) (lf 3457393))) (node (node (lf 6715398561535624495238) (lf 1080949679992700956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233317385788735498) (lf 8265096218100487585864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 1044942878508122180) (lf 1990771) (lf 1990771)) (node (lf 107213658521640) (lf 1044936275599786040) (lf 107213658521640) (lf 107213658521640))))) (node (node (node (node (lf 1597573) (lf 1008900885470511148) (lf 7748569367438147846212) (lf 1597573)) (node (lf 15637749925) (lf 8855211866882985787432) (lf 15637749925) (lf 15637749925)) (node (lf 44535523139655) (lf 1080980466318344268) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880279) (lf 1004417079669555274) (lf 16577880279) (lf 16577880279))) (node (node (lf 42333143965709) (lf 117660831105100) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583637521) (lf 8264925065921484406828) (lf 7583637521) (lf 7583637521)) (node (lf 120410953375891) (lf 76972190040076) (lf 120410953375891) (lf 120410953375891)) (node (lf 3490079) (lf 7674728317161321299980) (lf 3490079) (lf 3490079))) (node (node (lf 1499287) (lf 963864884028997648) (lf 1499287) (lf 1499287)) (node (lf 1531963) (lf 927837185984954414) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406604316) (lf 860285396503117862) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3260747) (lf 828752497295687716) (lf 3260747) (lf 3260747))) (node (node (lf 8191210140627507527822) (lf 6346436651858344083484) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98530627489893313900199942) (lf 1080966172667019322) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915945) (lf 122607895019576) (lf 136904835915945) (lf 136904835915945)) (node (lf 94568939094032) (lf 828760191998033970) (lf 94568939094032) (lf 94568939094032)))) (node (node (node (lf 1155205) (lf 1080971124630487086) (lf 936859779342139466) (lf 1155205)) (node (lf 8633859947400709554314) (lf 819747495453573160) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8191291231262545068174) (lf 8043744303011894837332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712016057) (lf 122609505894480) (lf 16712016057) (lf 16712016057))) (node (node (lf 1171471) (lf 1008922877850550356) (lf 1171471) (lf 1171471)) (node (lf 1089973376418857106) (lf 8264979109117012951084) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48933972254741) (lf 81370236289044) (lf 48933972254741) (lf 48933972254741)) (node (lf 3309867) (lf 747678907909849108) (lf 3309867) (lf 3309867))) (node (node (lf 6107144219) (lf 100059182432272) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977645) (lf 900819985864507444) (lf 35738221977645) (lf 35738221977645)) (node (lf 106390194929471084095471648) (lf 945847187588923430) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3539287) (lf 891802892078989348) (lf 3539287) (lf 3539287))) (node (node (lf 1368227) (lf 783712102170083356) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 119852807848000) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772246187) (lf 108864469516348) (lf 15772246187) (lf 15772246187)) (node (lf 116561319460880) (lf 945853784188928050) (lf 116561319460880) (lf 116561319460880)))) (node (node (node (lf 1237127) (lf 102265520652346) (lf 1237127) (lf 1237127)) (node (lf 11611234445) (lf 8265042157312772997160) (lf 11611234445) (lf 11611234445)) (node (lf 62127843418185) (lf 860268902083624972) (lf 62127843418185) (lf 62127843418185)) (node (lf 135255903944894) (lf 6789068428839538032652) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 5570207763) (lf 1117024659922944112) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 9150485875051465343020) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603593) (lf 81370236551188) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211577) (lf 882786896731209748) (lf 3211577) (lf 3211577))) (node (node (lf 51131384569877) (lf 109955995140112) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 113254932774964) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 882798991828877354) (lf 1990891) (lf 1990891)) (node (lf 3539297) (lf 8560118003799113007142) (lf 3539297) (lf 3539297))) (node (node (lf 30239724199943) (lf 1080949679992602652) (lf 30239724199943) (lf 30239724199943)) (node (lf 14027399365) (lf 963880277192048712) (lf 14027399365) (lf 14027399365)) (node (lf 16040911055) (lf 909834889686761540) (lf 16040911055) (lf 16040911055)) (node (lf 900827138327379996) (lf 8560181064089500958776) (lf 900827138327379996) (lf 900827138327379996)))) (node (node (node (lf 1138699) (lf 131952334995520) (lf 1138699) (lf 1138699)) (node (lf 3154485265) (lf 8043744278822639026216) (lf 3154485265) (lf 3154485265)) (node (lf 123159329751240) (lf 882782499154460684) (lf 123159329751240) (lf 123159329751240)) (node (lf 3457287) (lf 7674647252368028483596) (lf 3457287) (lf 3457287))) (node (node (lf 10182981046450943836164) (lf 900812289282998288) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279136309) (lf 8855446056262632734764) (lf 66524279136309) (lf 66524279136309)) (node (lf 122060489244874) (lf 1004410480049553444) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178821) (lf 747687704002871332) (lf 3178821) (lf 3178821))) (node (node (lf 778263) (lf 113254932774928) (lf 778263) (lf 778263)) (node (lf 97926681115943860034904130) (lf 900819985864589366) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257831) (lf 882810542271004722) (lf 15638257831) (lf 15638257831)) (node (lf 3375481) (lf 828755793951522858) (lf 3375481) (lf 3375481))) (node (node (lf 8486322024707295297670) (lf 7896161312436369653788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 8265105225299742343240) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990867) (lf 909835982755938374) (lf 1990867) (lf 1990867)) (node (lf 963877533915988008) (lf 1044942872669356092) (lf 963877533915988008) (lf 963877533915988008))))) (node (node (node (node (lf 1597575) (lf 107214061076526) (lf 945863679793578052) (lf 1597575)) (node (lf 32438747504683) (lf 7379481348182792060968) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929465358) (lf 1008926169741606988) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577650871) (lf 111063492952138) (lf 16577650871) (lf 16577650871))) (node (node (lf 81000834017446539126980612) (lf 131952334995532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 94562295382060) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 1044957718492545036) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3260709) (lf 909804096448970764) (lf 3260709) (lf 3260709))) (node (node (lf 12282159239) (lf 95661001654288) (lf 12282159239) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 1080959575597252654) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778331) (lf 105014501015590) (lf 778331) (lf 778331)) (node (lf 3408207) (lf 891802890870947876) (lf 3408207) (lf 3408207))) (node (node (lf 6509830173) (lf 774704901304713244) (lf 6509830173) (lf 6509830173)) (node (lf 118211393167559) (lf 1080966172667117626) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835670185) (lf 891817741928415288) (lf 136904835670185) (lf 136904835670185)) (node (lf 13086654480) (lf 828760193877082162) (lf 13086654480) (lf 13086654480)))) (node (node (node (lf 10000375941) (lf 113262784528436) (lf 1044946171204436042) (lf 10000375941)) (node (lf 3020251173) (lf 900812289283194920) (lf 3020251173) (lf 3020251173)) (node (lf 1712209) (lf 9150593983432754987092) (lf 1712209) (lf 1712209)) (node (lf 1056891) (lf 115461539430482) (lf 1056891) (lf 1056891))) (node (node (lf 5301723147) (lf 1008923975214694486) (lf 5301723147) (lf 5301723147)) (node (lf 33538661834789) (lf 954857684640202796) (lf 33538661834789) (lf 33538661834789)) (node (lf 14295916693) (lf 1004410478975811604) (lf 14295916693) (lf 14295916693)) (node (lf 3162419) (lf 801722103438393364) (lf 3162419) (lf 3162419))) (node (node (lf 12550643867) (lf 116553870114832) (lf 12550643867) (lf 12550643867)) (node (lf 11658617006051033448476) (lf 900822184887795764) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 123709957996704) (lf 122606687289382) (lf 123709957996704) (lf 123709957996704)) (node (lf 3342681) (lf 909817290856939556) (lf 3342681) (lf 3342681))) (node (node (lf 29140078370853) (lf 85766202359836) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745223) (lf 963883575726948416) (lf 57730333745223) (lf 57730333745223)) (node (lf 1974445) (lf 122609103093820) (lf 1974445) (lf 1974445)) (node (lf 123156241842192) (lf 101161244262456) (lf 123156241842192) (lf 123156241842192)))) (node (node (node (lf 13355835527) (lf 1080966176089964602) (lf 13355835527) (lf 13355835527)) (node (lf 3154468903) (lf 954855485617045544) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418129) (lf 738667311078342668) (lf 62127843418129) (lf 62127843418129)) (node (lf 8657969249) (lf 6272631652368769122316) (lf 8657969249) (lf 8657969249))) (node (node (lf 10134659219) (lf 85766202163216) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 981879282807177260) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882121) (lf 1044957719029415956) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391803) (lf 909808494495481876) (lf 3391803) (lf 3391803))) (node (node (lf 86322065875085) (lf 117653516058640) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 123151745384500) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 1004413778987139114) (lf 1597603) (lf 1597603)) (node (lf 3342691) (lf 7305793449980110340134) (lf 3342691) (lf 3342691))) (node (node (lf 88859811084653856798556166) (lf 8043681221830785957916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1117002666804346952) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 1004417079266902084) (lf 1974385) (lf 1974385)) (node (lf 1008895937198424092) (lf 936849883469054008) (lf 1008895937198424092) (lf 1008895937198424092)))) (node (node (node (lf 9597722763) (lf 927851487487967304) (lf 9597722763) (lf 9597722763)) (node (lf 7583686697) (lf 8855446054063609479208) (lf 7583686697) (lf 7583686697)) (node (lf 131956429430984) (lf 1004411577950584844) (lf 131956429430984) (lf 131956429430984)) (node (lf 3457297) (lf 7453313345080875483148) (lf 3457297) (lf 3457297))) (node (node (lf 10182981059645553156100) (lf 963862685005709328) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 35737953542185) (lf 837765192095268910) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555817045) (lf 909817291058266148) (lf 53332555817045) (lf 53332555817045)) (node (lf 3342661) (lf 765702100633337892) (lf 3342661) (lf 3342661))) (node (node (lf 1319055) (lf 131948912148496) (lf 1319055) (lf 1319055)) (node (lf 97926681115943859833552900) (lf 8855337975369133785142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 1004413779524010034) (lf 16577781927) (lf 16577781927)) (node (lf 3539321) (lf 891806189405831210) (lf 3539321) (lf 3539321))) (node (node (lf 57727112241189) (lf 8265105201110486532124) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 9150566955237920948296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 1004417079401119814) (lf 16309182643) (lf 16309182643)) (node (lf 1116999921246863400) (lf 111056580591676) (lf 1116999921246863400) (lf 1116999921246863400)))))))
set_option maxRecDepth 524288 in
private def p26292 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x69488f453f8a4a14fa87dc1b721f541561b19054a2070d8c88150df8a52437a883c1b9220d43fe1b490fe808306d402046fd8b5a1bf2865c3672195433e2ff90cea1830d9c8605127835242da85dc345217543161b390c4a1570d7485550b186c642c2841c363210541fe1a7907e84d70d3c1354271869e09c20e6c1b5039910f6295843c846706e41194237837208da11ac1b904690e1e1b1838689ef149c27b438586c60e121c4c36307110e0e1b1838287ff0d9c1ff43f986ce0fe21fbc36707ed28ee0dd8a3a886f14ac21b44358a5610d221dc52b08750ba61a682e885db0d3417642ef869a0bba24dc36909350c9e1a58326864b0d2c19241f5836e07d20fbc1b703ed08e60dc8238856306ec15842b583760ad2251c369094512761b4849c83df06dc0f743af86ca0eba269c52909a5134629484d0899f14a426742eb869a0baa159c1bb05650ade0dd82b6847706e411d43b186ca0ec21d6c36507590ea61b283a887570d941d543fb86ce0fea1fec36707f912861b484a0899714a426544cd8a52133227dc52709f513e629384f889fb149c27e453b8a4a14ea890c365224d44161889120a1f30da487c50eb837243aa2afc55f220907460da81d0a11714a484550af837642ba84bc34d212d2e4e0218b928e33011c38c512f8ba217b2348c69102f144b6019837c8e6b1d5439a46cf8ef61b3a895c5b90ac144a60a484faa24f01942c083b0a24b0324062802886fb0d6c1be51238aa6007c0f95121869a185408b82eaa23f14743318534a193116c864511d85120a2c4b2449f86d2127a88dc119221144660ce8331026a056a88bc65b09c61434886868d833e1d5c0ad86f50d1914e628e8538a22b138c26c8a78a22715dc2d351118b9a172c2b042e7869a045c173510f8e9e1de63bd8778a21b14740cf850d0a6943761ad803301f643741be449f8bfe127a885c13d014e058a884c5290c360e8c268449f81de127a85cd0b90afe1582883c3670b6e1582882c553003e07d229ec5250a790ca61a583288a7b06ac29e510380920e22880c1a7030a059a87fc0e5094143f62bf90fa9e5f3cbc25684a71e613cbe7a384b31e5d43ee02c81f4a1f3149c294849a8aff15fc2bd8656a1ef089c19342a783660a9a87ac285164143ce1b480e5093d43c61b4849ea1df045c17641f1836e15dc0f8432b86960caa876c13f02d143ae2db808f047109be1a7826ea1d3158c2c850e784d643962ec85d50ac113ae26284ea86f30d6c1bc453f88e614fa871c96913b2025456550e18822103c2029014a1bf046426746fd836201f411246858e921bf20e8c04903a1074e3a48684808301040e950dd8dfe1a1e3748686956b160455a50db81ea056a86cc3650a5614a41d850d780fa088a35fc7810d7d43560da804503a1434e13f8295124943463008560a19f03bc25142dd868e0b72866c36500be03341d850cb810a0fe2864c467089e25da863c74d0d131e1434441cf8a062b7a05ac1b5039d02c60588011016907ce0db81f2a18b02141fd4ab5836e2ad2861c6370b4541e629580cd20f1430604283fc88730d94137843900ca0ec285fc5b10b8142f637887538eaa1d4a85dc63d02720c8285cc5cb0cad42de292853ca16b149c859c34b0cad42c60238386a15f17fc07782b482db17d42b086110c0d05ae0b5817b02d942b62b281c6a15715bc028839aa1530f6c03a50a7806e02b2852c6670ded428e104823f0389428625280faa13f082478b509d834e04c2849c25f1ef51ac684986b0a13708240e25099807e02b284bc61f02460baa84ac3c31fd91c4638890938f021bda848c08100fe423e0958125032d42362f28656a117187c09184cea11303f4843c69f0d071dac341466d8d3e19b434180faa10b18cc32b508380860e1a840c17f02fa09bc32582eca0ff1744137507d8a4a14fa83dc3670b6e023c1fd40df81c2037c0cb50798bb610e2136c34f04d941de29585db087941ae0dd906a8d5f14ac21c46758cea1aba83ac6ad0e131d2438447018f021c42333c6670e0141ce0da81d08e330d8c38c50718f021ac23b1c119032d1b6e33a86da8e5b19b439646698cd21d8a361c66d0d851c0e33487028d4f1a9c3c186c0a0df19c435b4b958f061a9a5c9c36307aa0e1a38cc4c1071109a61a782688ce319c438c46b38d4e1e0c35946a58f021a925c8c1b503a52df63a8867f8ee219fa090c11d024200a208dc11f023600a208ac115022600a255bc14109f52ad603281f49477038c15a4a37946e0c0417982ff147528de51b8b7d05ea293251bc2f7060628da559cb91066e0cb455a8ab709fe2aca5c8cb9117260ccc56184ff15892e4e5ca84ff17252e4655f8333172141b683684a709663f22836cfcb095a3f92835c0e30bf20ad2834c17d030a05a27edd0691f9a10247ed50698816104c7e25067836e007c2a981f6a0c705fc0c38168838b06b40e25059836e154415681f6906f20dc43c87a9050a208a41bd059106e0a043e2506189da2262491c2830532248a82dd06120b6418c832cbdb08ce25a2831c46108963032830d061184a25fc2318bdca0c3417482fcc0108ba25ca82ec45508b211044c2505b88ae116c2228be6a0b30a0c14c879ca0af0a0c14c8934a0ab010c1c45053807e042a828c4a909663b92827c35b096e0de2826c1a506ad) (q (ReplayFast.packedGroup 6 0x15442fb8d291a6a12a41be4d31894a12fc1be8d3509be17cc06e848c9a3728bc68d81f90c460c2c1a88d1e9a5334ec0c781890c9e0f041db8d311a520ebc1d684cf084617dc27e90fea3ff19b40e34a2f86960d3451791f9a3de345a517c78719c247d41a68a2f166a289c1a7827b15f947de01e91f187b20e1a517d1f90f0e33845178d3b025a329c8ff91f70aca47c28ffc4a5096e348c8fec03d071147de517812d194e47f43c38ce1006247dc07d86830d3e071c517878719c247e431b82091a8d47f61a5834d01a603541588d16945f346c3c38ce1040e47dc8fc81810c9e18e451790b7146547ee2fb90fe945f34ec8fb818f0c9e47ec51784e109aa28ac51883d309a147ee30291f9a3ee0d344a183151a360bec17e8a28a3ef47dc3c38ce0a3ef47cc68b91f585760b0c68d812d194d47ce1a5834d23dd47c631b8d46a3df17e415951ed869a0d3c02c81eea3d711c483e51e9a2a207128f2c551075a47928f3c1b9036e09aa8f2c49909a5478e30582a105ee0b6a8cbc029224a465a8f0c0310381477e30190e4a2c709b4137822b03ce1582399c0c322c5190e05e87330e5e1c8c3a584210c86475a8eec3c521d1476e0a584faa3b314041f08443206d475e0d184630a710b7e306811105bd1b8636786e0a3ab1a8c34a51d38ace0df2898c12109a114d60cf81370a0644c429a4e5b82ae056472d51d18246134a8e7c6090c5503a607680e9032d473624984caa397003c00c80b2a3930d2c09f8196a38f176c066843aa2ab04448aa51c58106470e2d98236a383110c22e845512d546fe09f8328a37b0bcc4a651bb8bf2181a8dcc1110c1a05e436882dca36f03240f6826e8213040c0848028815700dc05551b58926133a8d9c08522fd46c612b832aa35f11e48cec5db233946b6134818d05dd46ae0838166a3531c8c3a851a7854242ea8d2c0e30561468e09184d0a3434494137519f86d20d9c27c519d819a09ba8aac60d05b91c868aa8720a33705140cb519989fa061c3575197845209b28cac1192099464e0c384fca31f078c13582690c96463a8c8c1e304de463e0c682eca31b089c869c0cd21a5462e33486f8a31304040b35161869645828c3c039210200a2155c22d0555461601d8b90a3071cc43a75181834e05a23a0c7410e9945fe01b80aea2fb45441be517b834e058a8bcc17f20f945de397874b0a7145d60f682ab855600a28b9c13b027a00a28b8c143032d45be08c84d08e3f1d0438f516d827e0caa8b5c107026145a60d390eca2cf185c32b516587c2458e2e4841ea2c30ca42fec5fd0cad457e0228b90a2a716445bac6690d352d3e37887530a712a9e09f915a9287250c5a7915316ea0a342df8aa6a2bb089c8a181870655456e113832aa2b316cc11a47638a521d8a386c70d0ea1455e08281010051455639884c6a2a70a645a751518d461bfa8a7c63d07c213d208dc11b05d945360618420a297136c8a4c38d228f183408884c6a28b045c17550fd8b8a43f28a1c22704d9450610c85eca27f02dc0cb513d80b207ca0d4c1a920f944ee0a084fca273171420f51378b020eba89ac1a7020e0592899c64b09a144c6863815ca23b42f41f550fd817a107a87bc5c5071a1082877c38d0791439e8408074a1af174413650d38bb609b285cc05b00e942b62bb90faa1471cb437d508180aa015c0cb504f82f21d6a826c39f09a11e3606282688f171744135478981de17fc15b4787807641ca3c2c00f0036042a3c1c1b7217110e61a784388f030d34877477b869e439a3bac1b721f91dc6143911c8edf0d3c87b476b852e434a3afc5ad21ad1d560c090808e9306b485645378aca428a0e0c1ad038108960d88224844706c411143ef86be0fba1f5c51d0a6d0e561ae839487370d741cd42df868e0b7a0f0c1af03c107760d781dc83bf06bc0ef41db835e076a1a4c35f07d50b861a382e085b70d1c16d4261869209820e3c1ad038d070e0d681c2839306b40e442a983660aa2392c34320990d5e1a1835686f70d6c1bd46f58066413a1bbc35b06ed0dfe1ad837e891b0d84246439786ba0e5a1ccc35d07310e761ae839c89130d84244449186c21242245c361091513d628f84f4883f148c20f46f38dea1bca372c6f50dc91b4e37a86d282f31d540bc468b8eaa1a2a387c7550e491ba63aa870e801b1ba400646a38dd21a8a33ec6e90cf919be3a4866e8cf71d2433d40538ee2014a3aec7710edd1c8e3b887228e1b1dc438646c98ef61b22398c77b0e611c2e3bd870a8e831e143a046df8f0a1b7a363c7850d8d1d663c487588ce71e24339472f8f121cba38ec7890e391b763c486dc8d971e2436547478ed61d1a39ec76b0e791b9e3b586e68db31dac36c47158eea1c5235ec7750d791cee3c1873a8e4f1e0c39346d78f061b5a35dc7830d751a5e3c086968ccb1e0433247298f021ca2324c78d0c911d6e3c586488eb31e1c324454d8eb6153234bc7590a991a563af854c8d271d742a641798d2e05e2347c69502f119de34981788ce71a3c0bc40538cee014a006c673001919be337800c8cd719ac00646658cca003218fc345063d0c861a2832086470d1419144c78a42131a20ec52308391086291842087d30d7c1f443ed86be0fb2247c361091d14d628e85348a63147429845338a3a14ca828c4b720a144a62939128a23f) (ReplayFast.packedGroup 6 0x319e08c84cc98af187c8e84b4380320fea59dc05b07612cce01a81c88d6b037415f82a9138a0722354c0310632035411286b520e21b0c34c82a90a8a0722336c6bd0d5102ce01080b283e331a40f882bb025a31b2119d0a306fd08860fd81c483e331c40f88c8f096632520f8c0350ace48a40e486990d7e1a8434281f106b6088401a856706fe32042038c9483e3129425f837f191632542f980dd080e0aa418c8c8083b32bf48f981d9094a08cc01a85670cda31a462b8c7124520b0c06a81c90d42074c0f880fc8cdb2cec33682bf058632d2336cb3b0ace00d42528b330cda32d2599cb3b0ace00d42528d670d42074c59980d501f52cce0f7834b069e2cca59dc567006a32c46b882cb1ace1a840e98b3b02ae3632599d217166632b2336c0d50cda359a59dc4a501fd08ce0ec8afd23e631d46bb8cbb03de07ec16180311b622cec11981c09677035425286a103a603f40ab8de89607008405749c58d7e1a62353c9c50d32071c2a28541054e1a9c0ee49c58d4a1afc91949bb9aaa097c0f742a581ba17cc24741d995fa47cc0ec8db118e200d42b38d71196a0b0c6b3869906b6485c6a8822109723722110c1ef035e0d2c1a6834f16762d0c58182a50441076657e91f3030206246738c7518d2315c0b180350ace0afc91481c90d321a8c0ec41f182ae32520ecc0d506b626ec54e89c503e20c640ec8c6683e30d6c0f781af06960d3c57f81d70cca01dc0f841d983de06bc1a5834f054a0cc458081d903ae1a5433285ab00ee08ea4e2c9c5096e323a54ec34b153a2a7c198899ea45308f41228b0518cd339e57e91f319ce48a2119c23d048a08cc6aa5229a3e635dc15f81ef06960d3c90b8b331aa9365616983089acf48a40f74ce78696339c6b38cb1057e2d0c18c8d949acf159c01a834b05962d0c5a5832f0662072435081d301fd339e6738cb1096e3622673cce71b2a12e490b8d669b2b485c6564ce7857e07bc1a5834f16651dfe379877e95fb47cc6738c5d15fa328467782c103de0d2c1a7921719ca2cce18c8b3295fb47cc57e812d19d52cce12f8afe93770d2c1a68b33166a0cc44dd4afd99ce36540f782d3069a0d3c59a8afd050224da33ac6750dfd48ce0ee8549054d48c61298232a45f1a940ef522d803202ba915c0d321b946961a5834d234908860ec82210d2d48a60fd81c6a44f004c01080aca42f0d2c1a785b3242d489627683eca44717842c7522184ee0a3458f4c8198ce4844640433b8ad6163a0f8c34b069e484a0f7c33b03e207ba90dc34b069a0ac2909c25b0b6608ea0f8c34d069e084c0f84c7b8bd616820f7c33b18f607ba906c909150a0a0454f4def84aa2c1263dc20f23d907be0f78c7b1b6f36dc2b2856319e536de6f785671a1d31ee0f78c7b067536165028281141535ee14c82851631356e2ef858e9a9716c48624c7b8c9e31ec6a58d7b0c71352e6c289431a1e35ec67586291a0d31ee6c2921b1a9647e41a59213241a35ec6cf8db71c12092c1a88b3d153e2d2418c84131ab6095c63d5213869635ec6d78dcf1ca2092c1a88b3d153e2d2418c84131ad6095c64d520da436484c1dc8035069a0d3c0e386a10d361a14334837d1a52129431186070aa2483290dd21b069635dc6d88de923da35ec0fc8d9904960d440e18b3d153e1a7c18c86e71aaa0d0412b815918e9361690d8d8519e635dc15d8d7b1b31361690d8d8519ce36546bd8ceaa43f17dc07284bf21e1365615c8cee9b0b352c15f82bb1b2a35ee10891ec9a97486c8fc8d7b1b22484c6a580351b0a07126a5c23d160a352c1228d709b0b0ee4350869b0d0a19a41be8d29094a188c30385f71b0a12b46c6521da2fa071a90dc34b069a0d3c15982b10aa2006c0fb4d7b86960d346bd521986960d348f78d769af747bc6bd5217810608ea90ac079013d484e0fc91eca4230d2c1a7920f8b6e023c11d520d80b207da905cb750b1d07be69a833b069a0d3c905807303dd482e02c833aa4130a641428b14a40f2564494828312fd481627689eaa4071cb438347498aca454c3a451c1a38241745f3844712e148060c484bb09f547e61a6834f23eb160403281f6a18316c48604d47803202b26a0c07b0d4219ec0514d3b884641ea68fc56b0729345602d83ae99c301f42d683ec994f0f641c143d587aa34d2631c96704ee2c82119c34b069e08ca582c34b069e456219dcd15067528be5a6828116090cee653834b069a347c19d82c123f10cee5178ce11a36318c6538d1f02a606040c48163137e28bc6708d1b194e0d2c0c08189069e347c19d8163136226f4197899f0b7e0a0c4e34d1b84b2010219dca2f19c20d2c0a983310676318c12c8a9c9a2f0c4c31c4d15945e33840228b91069a0d2c8d28d170302062468f825504b2345463183191a3635040b48159139d346e5178ce1008a2e4412c8c631a363502691c0850159346e20987191a4528be8f98d1723ea346c5178219145e07e46a385652402348c01a87490d421a1490183c51a75480e1be8d3b09663502900ca2f00e634d2119c083046534d601e83869a3728bc68d8d231a6a01cc1c150ff806247fa69ac18f030213040984d318c9e18e268dc18f0302346c0984d29877215ac8744d1b945e07e401a8567038e1a7c36c86a10d0a1a6439491f31a2e28bc03380731a76346c4a18d310c0e))) (q (q (ReplayFast.packedGroup 6 0x307a006c481094a003466c8cc7081601ec06c8555097632fc2b1802f24821bfc33e83610145155666c80930306062c0b2840b0a4e333c2768cb902b227aa1b0c1591971036600680d8854b090c65740d9849e32e2048c4ed0549003624084a5098212fc06c8a0300f206c40488e4b1c86388c6f683610b5a158c017840906fe1bdc37f8729166635346c780dd0be612340068697098a012c28cc56921b23832048c481094a130425f80d9140601e40d880930316065404886fd1c3238746ed8563005e104c1bf86f70dfe1ca46d2854b0aaa14646bf4555897e38641b08e1d094a0374246800d098a012c6fc90d906ca15540844da58e520d8403c81b1166635346bf80dd0be612340068697098a012c2b490d91bf11bf60c585ad0dfa378c27692030e2e1cb415285191af11bf62d6840b0ac600bc1bf86f70dfe41c438086a324062ccc6a68d870dfa14dc68246fda2be08f46e183190df935362fc8c4d81c60ada599c18b0655280e0c58d591abe358c6b48563005e13b492b86f70e520a946a685198bf2038c19582b681b312fc26084a5090203643638cf71a1a34146808563005e104c92084ed0df61d1c67881590a311b1e12a915e81b3120425284c1097e38a404985290306062c293816901b2379c6f18ddb1bda36d4276815913fa181450140d9805a159406c837d24821a461e28e4a81b300b42b286f70dfe1c04394867d0d462ccc0e2820b03fe123c204807b01461b1c6e68dc309da0362247cdbf057e123a06cc2a501b2123e6978da51afe036e171906a81b30a94204807b07d2028c1f6809f0a96066c05e848f01b2036c34886c782b204b46d646918a36313416686c70d2138a601685650a5214ac1288db51b9a371c6e18dbf09da490437b86a50e021ca490182a50a8e152c6ba848f091241ac00484c505a236ec890920b1a41384e10a87869be7159c5994d938a4e14ac8654d138cce1ca4246848b0a920f841ca439980a215bc1cc4cdf8be61232335c72d0cd5327e887862e8e631cc433b4bbf80b64362530c4bb21f11276294852b24b512065308481193e12745df8df3210612ec7228e4f098a49525dfcbbf1c7a393a5dfce4f06d612742528481193e493471485290a4e344c66f803309860da48678d931caa035420386f50dfe1a1c07d82c3177d344e24e84a50902327c9268e2914c20644294864d0a5612fc72a8d1b1c8a101c68984ed098a00d4709837922421bdc39482a51b264976835812d05d938f606083b71c253746201852f082e3032341cb5f1386140c5ae449d893a43e4722449da49a38a453085250a4e39542768e4f094e131461e8e130a5e136c71e8bed0796304c2038df28903493471485271caa102c24e8df3090243e472284ed0d0312b46094481893a37cc017924d1c523954205807b06be29842948527094a12047228369219e12fc6c98cdf036603540aa80f70d021a0c33286fb06f203041c88e128903024c0c59135094a12746f9802f249a38a472a840b14c20644294864d0a5613b42408e4f098a384c89080c106f21bdc39482a51b2641ac1768311140605646e844818902130a24eca610a5214ac24e84bb1c8a393c2628e1324b7016c1e783aa893b49347148e550816024c29481830316149c1c487190026337c0b2849d02aa4814722525788120dfa92ac3cf1c25493e1eb8d34940714942938a0109ba280a25ec4bd24a545461bf915116654916096864d0c7116de293852b011e16dc1ff40c18a5214ac92240bf817e030433252498a52149c9285247806a47a41bf524188260dfa5dfcd1b1a2529a6274873b0df12986920852b0a4a31bc71e84770a5229840398a6905262efa530c529248e4904295852518de38f423b807314c20a4c5da5247a48214ac2928c6f1c7a11dc294852700e6493471483e114ee0a4c5e352418a5614a429389791306262c1f0924d1c5131be29285290a5631bc4c689790886260a637c5290a5631bc228845d181131be29285290a5630bc2238c1c81fb327c64980fd248218a40968c6ea483324c07e9255249e327c9248563248e1d9c3428377249a490464c5255894a12a49298c8ca49f327c0fc90d5249d03f662d8c9f192612dc92a8623006649242b1837d0df219a492386ff0d0e495c639925918c20b2c07e8157193149660fc8786a4ab316c01992490ac6324c25b837d0dfe1a1c1b58c5b24ae03ec6398c5b24aa316c2948527058231ac2fc84c301de128a92bc5290a4e034c06b80d5191a31ac2ff84a2a4ab181c2fb85f919323234635815701ae0b0407e52538a52149c92950f98bee43e2929c0e5093949461b490cea49f08246304c7f98fe4484632524d8a4e14ac925c5b107ed4926294852b07660ee49218c7ea48f158c294852b1a5231fc8908c650ada1644922c3b32487016c1d55241880e104c642523f82960caa91ec1b7036a086a89bc065226d48ee887862aa47312ec1c15237861a0bb291ad18b0b1d48ce1e28563245318a41028590a44b0c5c11c521780a2077a905c1ff03c1480e03d840b244935c62ba83ac8d1f09446b8405380a61a3a8e8c48d214700241cd50898412482a6f4c48109ee13b42058c129b9313b46094d8d8b6617026b8c2cb02a642240e44ce78b620fea65ac54f03e532c62db83fc995b0b8c0fa4c8ba406122a640c2e30569) (ReplayFast.packedGroup 6 0x7e41078cfd04da159415d85b71bf20d7c5f680d50062071c34c86a10d7e074c33d86fd18f217cc34b82a705522da416a8c07049a01ec33283e30146027c09a814f0172014a5b4c29f03662da26b7c6bf03661a5c15485ab24492fb6696820f19fa15940fc829f03660d842c2800d0182301c5b18c790be62da604185b71bf20d7c0c58dbb0652092c0e186990d2e16ac12b8238870b2efc6968bed070a2cce63f8cfc870b0e1406a8d2d0aca0b0c0188209038e1a6435086bf03a62ccc2f98c790dfb428487c45558aca08249118b75038d0e162c28b6886c316142b4856d0ad62efc1c280c106c2314c2aa812d18c10d862c285690ada15ac5df838523161bf41b0853718c2344e1628dba8a6f2efc29b43858ada15ac1b085691a5a0e1463f86fc870b0b0c1648c53070a318263fc20f0f0d15561b0858505760af42aa4c538a5214ac63f43618ad615b41b0839296670b441718d7d01aa0a9a362c5290a56314c8908c488aab462c37e45379a5a0e16108805919590d861b0856b0ada15042948527070a31e45b190f9097617dc599855509460f1491543859a260d841c2856b0ada15242b48585093a34b45f6821100b232b416881d11afa1bf406e82a70d8a074c29b8d5b806203ea68ec12d0985344e2aa83c506c20e142c28b690a82035c86e4361894a15ac2b690f906c231e21c2c56b0ada0e4c68e8c79070a0d862538360870b15b42b58c610b0a344c8c586fd041603040068c07007e0e4c314864d0c7215046ad855509820e140398a749ab700d41e2921c9a3b16146898b630181344e0c8818301e604c263fcd7d2242346263cc5290a5634e48908e0298c314a42958da322423472603c5290a5631fa5ffc25704de47125f6c21121f52da609680c08dfb14a42958c06891f06c4120825f0ebd0776060918b001a12040c5852716c607746828c6121821c646808cf71a1a158c20384ad06ee1bdc394809119d2353424786fd2362062c8e2832a8dfb41ac17186510cd70654137448f818241ac6a681bb001a462c630803f090219440c8818b0c9a33b41768cf1065616cc12b8083046e45d48c8820d06a21fba0eec0c109022da40ee848f0cd636b41628dcc8cd71c646f6803516c6390c2b28e4b09520df437b86a506c2062c6e682bf1b1e3534835832b05a20b8c2d98257010608dc5f68d44891f003464c41dd96d212042b280c1001a149c29b80fd21822ffc37e866b1bb600d4256837d0dee1bfc35286a318f2123c6df81ff057e07146bf823d048a41ac6af82d10b66020c0ee823698f30b146df4bff96c604b46d582c51b852fb60ff81dd84ba077237ec5370dfa13b424085650a4a14ac63c8bed07a211ec2ef820918f213b42408bff080e15546f38dd50b1e13143b08ca59a26199c8514bff8a4e01cc5314bed8a4a14a42938bed17fa2fd45ec84071bce13743028bfe8dfb13b429b8b690902030429285290a4e32945fe8bf519aa13b437e84c50a5e37fa37ece310dfa381a66ac5290a56490a652c5290a560f748908caf025a3292657c1910c9a497263cc4ad18f1329665282bb058a35d2652cd97057e35ba63cc4a71bcd2da65b4924501812dbe25684071b912da61f284810aca03045b1800d0a4e250c29b80fd21822da41ad8035038e1a64350868506f60df425286070bde2dbc20384ad1c312dbe2b281ad06c2388c1f1869696d3149c8608b630a4a14a46ed8de31bda13b45b78b6909ba379a5b1c4bf24a503f607e8c788a6f1c6406043e584121202060d18b001a120462d8ca50aca03041f28cbf006a2d8c37c86690dfe1a8c6ad8537195d2d8e29390c1198e0dec2038cd887cb149c8608cc70086336466a910f249e332a060c3b30182420c65f43e38a4e14ac1f283e316c5488e2b282092445356e2b28b330b66095c1048d5b0b8133561c484bb19aa333a905c5270a5602141ff4cd589da14942948527070e306c60f8cd50a5e131466583cb198547461df83b91bcd462e006918b1a36316a8c5cd1b01fa1c6463c510f99b2100c663509b849205640514e5583f20742727c3c523ba462c1bd40c181820ee4661400da49a0032722c6a31c7b00b42b2824d213538a65cb8285161937a6292852b08f536962b281c4995716cc11c4c11878a0f0c7184c078ada15ac671912119f92f96292852b08ed2cce294852b0ada15ac65591211985224e4f88503184d1bf6293852b077a105c5f2466b8a5214ac2b6856b1a5e44846fc454b8a96151c8e845558a5214ac2b6856b1a4e44846ea451986be024406e866a89e313c4277904e872714a42958d3f2242381a023c04707110d86294852b0ada15ac6a291211c19003600683610e321bf42aa83931bd9121e02585290a560f441d54393881200bc240856321f2390c03d835f0a52149c2958a031822304c603889306fe121424383e70dee199434b804b07261462501d0f91c8612a472545558dfa280c5998da50aa9036629285270a0e03626d2d0f9096639022aac40b01261552599c4ad1bd1280e20590f9012614940c1818b0a4e378c2768de9183e14340b489ea8dfb43e40498e191c46376c20984ad0aab14940c1818b0a4e304c60a850302d2279a1b0d0f90126060c0c5852719b2331c0b28ccf09da0d844fc84a719a90d866638cd921f2333c276840b1bd2149429380d98a1a)) (q (ReplayFast.packedGroup 6 0x13c0298e4b14c239046c98e1d09da02fc293852b082e013207bc257015d02fe9278e30809f014c2c291d103ba0e1402991d1000e0b540278c7f2492053c2b1803306fa1be433486fb0e7a03cc003805302f206440c18392809f014c16a804f070a053c8e8856300660df437c8669000e02fc86e83ff18fe03da1ffc3610586488c6c140bf81a617c405f40f780a60e2c2c282d5009e0f740038059070a053c8e8856300660df437b872919d2035415e80f685ab053c1c2856300a6474400382d51b16035486e82c318fe342216ac007070a053c02991d10ac6492463f8e411a12035c16a90dc809f013c5f243938c460e4c09841799a5213ac27940f781ee33b42f88211002601d207bc2c31a0a131466f40bf81ae03546c3404f870a053c02991d10ac603cc00381910a52060c293813100e631fc0278369219e17c406983ff21b9013e003814f070a00cc02991d10ac60df437f868701ee31fc37c86690df61cf437b87290cce03cc1ae83610a52146c261862709e6131406b84eb072a0e6c274848b091a27dc45780bf0c461894027863b0be6140c1c98c4b02f1189e1b085250a5247742a5ca6f09ba29c207bc14d01ee034c06b80d50be2152c6c345f18a52149c2c5c5f7094515563bc862a8a9717e464043858a96001c29485270b16378c2fb84a3070a31fc67b438581a6053c2b28031070a15522c5c54b029e001c63f8cf7070a159406b80310aab08248ff454b9bce014c2c2918b018233dc5b18de3098a014c8e88de70a5219342c2812d0c723674314820b14fa01cc5fd44f38412341220dc2c9038d0ffe1ff8ce9059635d21ffc2c3058233c21f1c20f00e9001e0038d3e809b100c605400780a616141df8007009a349c1ff85290a4e14ac00680c118ca12f46c98d391a5e13145f18bf507c22f5a026c053077e0d842c28563009a0f8c8c580c119c606b420d8b631a71106e1ae84c509520df437b86670e52152c34b85f3195e34621f1c3e31a8905e61df80f709d6189c09b819f02f219cc3ad874b08320faa1f1c053077e001c29285290a4e0f8c5fa8bf70a022f5a1f1c585009a014c1df8563029e0df437f86870a52149c2628d3906d2433c68c841b01aa03da003c527000e14a41b490cf1a3215542528053077e0f8c69385630b0a01341be84bf018203546a286ff0d0e03dc20dc1571a41013601980352316338a003c555094a0f8c693856300a60efc1b08d39098a001c395872d0e061bec1cd800b80020df2003cd3900a613142aa84a507c6349c2b18585249a34bc1df8361000e329437b837d00660772003c053071616141f183dd098a15542528d270ac6493469783bf18920d741b085250a52146c29583770dee1be433387010cd20e6c1ca854b0016001c027804d08361a5c1f685f10c7613cc23d8979183a177c0d1858b02f2189c3ad455587c6349c9268d2f00a614a42938d45096643e469c84c509da30da1f1d24d1a5e014c1f18d448a6f14bc20889ec87ff014c1df80f30a52060c0c58d4507fe48e463281651a72055426289dc87ff364c69785290a4e35141f192391a7213142768bf487c7149429583d71ba234ca1c9c21105c60c521c2c2cb05aa36d40798191030604c401e838900a60efc16182cb0a52149c29584bb070a17e46908dcd1b86016410882e3195a131415a854f00420ffc6df820909da29da1c2c0f30a4a14a40c1818b1b1e361c26283851afe364c0b28c6b02aa27744ff83d70a5e360a1c2c5290a4e14ac2768c2d17ea105c1eb8d8285ab0b2c6e341d3888a29aa0a7c1d3029e129487c8de3096e39020e9c14f096212ac6f3414f894a47f206dc0e3021502e68438d5a80a7053c6dd814f00a637fc292852b08ee053c05c8cfd0aca092c1048d2d01b6084463082c503861a6c334836107661644314839281b7053c05c8cfd049608240298dff03a6301c01b85651a5a01641b085250a5201d41d983d71baa0e4c01a81c50d421a6c342866906fa445487440b9829e02e2029c14f1b76178421f85850ca217b469680530a9e0d8463f8cfd0aca074c104824b180e482c6fc80db018200c416582d481b70d7c0d685290a4e14ac5b18c7901b62d945b68b7103860f9c24291d481b70afc1628c5301b6318216ac5e106c214942958b6516e611242aa41d380a615442c28565001a074c018868f094a43e463c84ab0725074e294852701a6035c2518c78829f14a4295912119aa0f4469985e10a5614a489081d319c6127469383930b0a053c06084b719aa0ecc2b1803306fa1be4334836124b2163a0e9c52b0a52448424e8d27072616140a780c1096e33541d9856300660df437c866907a234cc1b09222829f33541d9858501f703cc0ee40b998fe34b2029cbbf1a5a2ccc0298c530a6e31845df8d1300a6314c29b8bbf0b0a02e46ea80fb018219342608639237502e60298c530a6e31841058565249231e45df8585006a071c350869b0d0a19a40a78c07001a02e49268df8829f00d40298c530a6e31841058565177e0d8429285270a56053c8658df9080237fc23d84770bbe0ecc2c7414f80a6314c9248c7906fe12a41c940fb80a6314c9248c790a6e3184018820b0aca071c35081d30726035c25580fa817312c492b4053977e34b402c86c506c219440ca81910a3619340d9829f070a318417581f503ee) (ReplayFast.packedGroup 6 0x44ec4b0521d833e237a7b7c65b0a163dba483c52d120d485e589828d124d44760d283392239482e30580a10542344c3bb816f0d9627f28ffc119194a13428eac50b0a1a269a814c9130892243a483c90723a9014e02985328a6b026c29a4a1584f6349c50a4c49a08a40641dc90288e3f1c7c62451fb81861c8608887208aab182c2aa4721871a183439051f1a3f647c4574844115c147c622a91f09fa33f8c7e883b91f8d47ee5698acd08862b2a7b7d23b0a613bd677a8f6ea3e3112456c4f6f9e8a07ec7b74ef58412080c77a51ed92c609d449851e595760a045474a91957a0a045484a97958a0a0454b51d5922624442218918a3a32df41f54d858cb614e2503c0971349241e228845d15b109ce5038d85120e0a1c1398924920f243413d89069b0b281c47688ef04ea23d2503ca0705120a4c13e8a8a940f36141468277143924264848a0704fa2a128e2c8db04fa26728dcc50f012e3a9a3b6c46109ce1db28d8c50f12fd1a3634683eaa337119c8cd51a383c6086a8cdc44f1225014e86380528edb161c3b650e988c243a2384c709210d465e0bd84faa323176c50847218e421082374c24b049e39aa2f1c44b0cb2161c26f85e30dd243ba68cc2791a3145d62c384e72089459627e84f7028a43c28b1c94b051a2dea8a8c33714254476287911ca29f198c88ed11d0e4944b632f8538a1d3161c87451178672284a887c2791a3233a648d8ce9158d43de2248a12a1d3139c3ae47498ad61d2286ec03506fd1d7632f875d0a71433e0758196a19b0ce469350bd8ade0e72851c12305d9428601a81c68ee748bc34c46e98dd21dca82ec03520b9426e0d184e70a722df65be80d0a10f15bc90b46bb8d761a6c0e2505da3d217c279ac0310389360e07a91169afb025c5074ced99c635f450b891b04fa2a623b8c77119da360a75fcdd100ca176c3394e4f928a0bdc49c4e07851e0a444ae4de3851e0a444b34a3994960bec51c4d97841a080477d42799b2e0a3c1488279124937565368dd514fd018603081f49b4704a40cb4d9d9b3a0a3c148895699e302140574ce39b460a4413c828b11dd1dc66788771051e338a6eac44314cd374603281f29a5f02bc0628d2e9b93261c4c9844312fd371e220897e8eff0d5c3bf862e9b5748ec29c4da39b46240c13989329b4709dc1448a249b3b25cc1468bac9b2f48844b28275126533c667887711205365632586389b27033c7354d8b9e9a080c77b4d83942e2b1c149891a9afb35f413f8297120d1ace35981de8e131ab438490aa9afb23b41428a049ab70edc79a4a13834a2d3a508c4790a7528365088a1314191c3638685389a93199c1cd476d8cb21db2509c38d142534fe37983569a730bdc1808aa89a6706946894d2f810609a2263c38d098d34b60d284e7169d2a7e4848299153d349e88f90bd0e492d3e3318b4f0e49348614c891c9a3334641428283121934665458299120d344e2738c9f993e14e2684c1e31861029614c89108143182c3174003814a000c0504cfd87a6016c6b84cf1851a0a245254aeb88a22baa676cced121a0a544764ced852e0a64505476d8c16178c31787790ed91d763a8875d0bc533a61408a9899c70a4447a4cdf810602ba657c3b91d15329602d83ac992748d41bd4519811608da21cd0cd087106ce0d98518991b158c72746b58be61ad2354c2c10d5132068f3919698f343948b14c6f8a4246e20f8d1f303e131ae03c909a8c8711343214775a3da1dd2632c5710d1d0e162b38384883700c420d4c61805e495a027c563009d314e2b69232989700bc9204c498186459261bc139229d2dc622590f68be3159c5b8411f823e17c206cc51101b130c608b9236980f010c8f8475f83621d7a392c6630e491d6e01d875a97db095c8e24bbf81e6462a5b9c4bf23f52ade2938ab6800f001c6a44b71806a0dea5b6c24b047e3e225b4c24b047e3e0a5b2c56709720e125b1c61f23452cce2b885730cad29de0fe82bb1b2927f630582dc93ef020c03f826c92f30fac457d1a908411d6e10b80b48dfb06140be81648d8b006c08e91e48d1f16bc2b046738af20eb231dc05f032d189e82e862712fa1134606462788c611244bb46258c4a118c230845512fd1896312899308ae25f2312c46508b230922f8c1e905d9107605e8451083914de29b8ebf057e3aca29bc2cb05823c3a279c29105322ae2275c2170f0d07c60f88c74891b14742908c4687ff174c2b04393817a114c2e28420870b00d48a842d5810608e20aec527233502fe0cf815a80a7067c0ae404f877244b2026c1830316149c2c2804f14c201340298c931c82003407981651c96055405f924d1c3902fe276840b13d5014e0278a61017e390c05f8053009e13149278c6f1c6d02fe029804d009e149429481830316149c05f84c50e3205940a78179183a142462041798a52149c28785031835053e29285290a4e27a44fe850113fd02fe026804f14c2060c0c58585191a0034079816502aa149492785371c5901360278a6100a6149429585851b26013405f814f1c32493c6e88e2c829f298438c80bf1b26149429481830316149c262924f029e385c2768c411836143c0b389fc829f194429285290a5614bc60e8c2f088a17b462240bf9b26390c71184c5249e194429285290a5638dc20b8c2f1812116c2f68c30809b)))) (q (q (ReplayFast.packedGroup 6 0x16d41fd46b997822f2c5bd87211759175643187d7067220ea08fc5d5023d18be040807f032d047e08f82728893240422488fa8b97017c1d6453185424552263ca8109b629f208fc073023e0b342e5828f051a265432582791a12252c2ed8d9d0c160bec32e89870b8625042988337131e137c6e384c68b970b3408f82790c9634242e582911bc62514039829112720bdc305865904f2176c4ad8d9d0a62161c4af84df0c5d172e166811f04f2192c6848bd122c601cc4b282790bb62f0405e85c31b3a14c422692211795131e39084c702e234fc39b45318c9645bc220c579194909862bf81f6823f0b342e8811f0e3e098418685cb0b9a192c08b82eb05d21744166844112161b22220c64b022e0bac174891684c328542e8852d245e173c130828d04ea205c32e8921125624bc30584df098e1cbc3bb91ce84c31744296922f0b9e170c130892516122c5c58d844d017a4882130c5d10a5a48bc2e785c304ee256c4a2895f0186137c390844112b1047e2e885cf059a192c38f853118620c34130890900e6485c08f84e7051a247c4958337060243da08fc5d1124a173c58b8451017a196c2e585cd059a170c08f92171636139c8eb838d115d09862e585cd0c96451440c829f03aa173c32986510b8609dc13a895b0f52030c3c182ad1272253c199821f04c21ae436f90bb063e258409a8ab711bd14c6166853100e6174448485cf242e139c49a828d102e247c495844922a124d6273865b0ba224945808b0923ae0bdc305923a8a631744166827704ea47b449c894500e6182c17b865b0b9e256c2e1895709ce1124405895f140a14c2315c4e31edd14c64ae85310efa18aa48bc5cb0b9a0b3413b82750f521b22485c823051a1e72484c931051a488a40bc28d05f624823fecb691e46090478247cb830e0c9238fc71f126a0a34590471f84ee09d44b346e18dc20c7a145c28b10f20a1c3fe428b85160a3c3f744438f2a0a443fe42cf837206dc0dd91ac859b0b3422182cf0b36345a2b8cb3b07b9047e325811f212e048c339881909a514fe2b885a4859b175454d853d059a192c22185cb0b9a0b3c48b853f140a173c2ea85c30c962a5c2aa88170cb62a4438f89090f9518be31784c68f972a2c55e890d071a1f2c8d4914c8e3f175440b85cf0b86242c38f4a9188c640a2502c5cd0b9e192c318811924c21344888801d0759245e03982ce9217499448548179582245c1408a949017030c22487208a7f14fc27392550c62205a29fcad3101a202c26e85610c622b42166c5d515360b340d585d5088614fc5028a9309ca1552543d1e5122128162ea82cd0356110c29f85550b9e170c9068a15150e34e45024a878b86175422185cf059e0b340d5853f0aaa2854543864b23764512543c2f1061a281250ac1ab0a7e17342e791fe940b281438fcabd121a113438f4a058cba242c305862b0efa1cd45028a910502131c54a4a059226131c48b4907833a0ce41ab471f95162af456091fb155115569128ab8888734642ea8ce8859b175454d85d524ee0b342718a96859b175454b85d5241a0b3493392770b9a173c2e585d50c96155417883011a720ba48a28a8b10122af440c8561055a2ac455b8ac3157613fc61b84430e3d1556167926724ee155450281a50cb6173c2ea890b0c1618ac3be8753120e14e2485ca870502242a502d2670c96242608b830d05d617e491b45558b9e2af42aa8aa90c162aec2218f6e8f97068c22885388aab201c2e685cb101215843258117061a17e417542cf8baa09ca166d26724ee1754167920d0b9a172c32582cd05e20c0469c914505d2047c40489a31862158493790591b0604d455842cd8cb60b342aa89a11346182c315877d0ea6475488f45558cb614342aa910c859b17342e5864b022e0c3417582e9053e0b343e586c98bf21582166c65b0a1a03d488690cd0e9e2024364856124de0b32167c5d51212196c2ea9279140a4714286910d059e1556866874f0aaa2aa2167c65b0b96175428680f5221a43343a7880710121b243bc91110c5a49bc10482ce940b265c5058a050a1a0ce450a527986060c0450552778baa2a4a866c301219949d612f8a8ea4e715442ab85dca46f17342e585d5246e49cc1408800a4e717342e585d5246e4444401c28110052a4e55f8a9305022452938c17d099d49be19a8ab1055a14661938519065149b62878ae295372a6c5644495892a133a935c42909a10ba60db81bb05d149a62b885a0a4cf16bc2e04d198bbe175468c43ff8bae0ffa932c1a50cc60bec88bc4dd0a72445c3a744c78222131a88bc779239d20561799116900b0da41b2881518ae2012931d2610ac117562e885d50b8149861b483650995497e09182ef211620660dd83690bfe158240bc817103215828ffc64b23fd4976325925b823217dc267525785f6028284fd09f1fd92be613282ee95e7495457c84db15e5495627384df15dd18be39787770c5d491622680bd0e41362e6c5820903f63dca920c5f70c0d18c624a90de8c5b18c4320862ca46f1e643cb8560a46b1254265522fa45e0a3413a91ed242e48ce0d5853ea45f488c0d5853f24572c4c13b8956953724741408a9aa44b2a34140890e952f2a5c48c5223a3da09dc58e522189be1c8268bc64b1a2d1cce8b78a468a631d4c3878531221a1ccc27f88df07be) (q (ReplayFast.packedGroup 6 0x2a562098ea495230edc1e283c120591dde7529035081240620ffd0091eb607fc792427f8eee09fc591827b175909fe13f8295162507ce02c81f294bb101c74e4a0b8a12143c61e41d39baa297422d81d29413282c50c82fb14112976532844f14b9296e7488f25048e3e1251ccf1d08123c824c7d12919cd24de6f98567006a45f2492c30505fa2aa20f9c57b03e502ce00980b28efb13645fb4777943e28fc1418a588edb28e454146e58dca1154230889e8dcb226c22b88d08d1f296c52b84dd14a9131e26384df09ce29e2315c1bb124912862ff84a08bbb140c60942ad980a0bec5bf416f9fa20f0c1de8fc2817f04dc28180be821b159c82e40c38c160b6a029c53d023e16fc029864b186207ac18682e9228a20dc2fc868e80a7014c4988a150b5e192c3a880c3145e2a442ee82ad05ee068c32d864b169e14e4714874f05421b3c4fe9155021a263c88d816e8bbb24c45488751142a28bc17b81a30c160d1c32d851d0b86192c55e8993169e14e43b68e290e9e1d2c31582a10d9e1d644fe91550c7a04344c791b517990ab626e8b29131e15e48ca85dc81871d4402985c3123e24dc0398931142a2af44af876d0c4a25940d28b0880a720dc2d7864b00a60c346189145055a0ba40f5856080a7285449888370b5e014c08f87510dca28bc54a87770bba15e4548807305ee192c59485c313261db43be916f01852ca626e916f131d1dde4988751142a1b9451782f70346192c3bb8a910c922ca254aca95037245b2594d195131d1dde3a88a150dca24c451782f70c16196c55e89932476475a372c751126e01cc48f8931106e2854029811f0b862af44af876d0f86259454a87770c4a2052369c63124c5192632d9116868b0d1430582f70542192436986e513fa05ce0b98320952b194432581a7027e45b40b18329045a04140809157022a472402e80cb186249cc15a47778eee23a2549c3e11d39258e0dc81b504b5248602881e08eef237446f4751952a2482029cb3100a519fe2238c3480a7014c29e893082df41342ee413b9af62f0c1408b2a81a325744c482831259029e0d2853880a72cc459d865b165a024c08f86530ca220dc0b7923d00a6034405480a7034e0454548807300ce264c014909b027644fa068c0531522258c02981a31676196c04985390eee1d4433f8a2f01a20c045be40d180a6258c3bb81a31676196c29c87510cfe28bc3ab86f30126034405d8b1f120e26e24b1c52d17951dde03980530a5a2cec4c98587165a11fc8224053965a05bc91e8837023e014c05480a7034e045403391570261014e2968bcb00a62cec3bb89650602247a3bbc0730b86258c59d90e912bd014e59d8053152625944748777123d2a4e2308b7a80a7258c59d865b0a721d5c3798a9312c62cec32d85390eae1bcc596816f247a20dc325891f17022ca449088df1862451402981eb0d1d05be59d852d05e20c340b78a951796182c0d1865b152236aa5becb1f017603423bec281102a26e20b7c16f0a5a18945bd4777a36243320b7cb3b0a5a047c5e08bcb123e0bc40b78965034a2c2412b916c82df0c34490891f05e2196c5be877d0eee1d4c365912d02de06944fe829f054246fc4a74b7d861a24841788b7c97832cec2968bc1179701cc55e4bc192c60c3449082f10cb614e43ab8b810de62a4a5c0c74f0ef22df6050858716f701cc4af4b4f85320a045a7832d16212c265a7832d1246255254acb0905322a52492c92500512da610d806703ed2d16331911c96772854598c5bf023d2cbe32d860909ba327a029c19f01260ab44ac894f08b6143c19a8052965b01cc5904b29920e237614188dc894303bc250453396fa14ca584cb0916f52c862f29268926f24dc7278966926f2c8418082fb126d2c868de8942963b4704313896896370a144da494b80a242f2490c9451242252a584c28516112c2e0d18b0a962f19746994b0b8cb6118c6894ac3802e0094056486382f641f2413c8270502218a560c7c305061e9a54ac281161524861418920923f2a5448f4a2f945e0a641428b00952b25041418938952311742338a0596520a045dd49c788da14ea4c9ca05138d1ae60ce86b892bf255c54a8972925f263c4af892e9263264c498498f931e0a141408bca93272b0c14c8a90931f2c6c14c8b2c926324c44c9495f92be0a0c4c74abd942a2af45608ac309ce271a561cbcf05022cba560c299050a2c742738b12957b2af44c984e712e52af649884e712ae2a561418926942b285454a8bd105022cc254ad05721e9285650a8994952725944a0890711d12a461428b1c92c7069490e46b986721ae2498c9310506258a50ad05712cd281614c8285162527460078d46938f2c8c1408bac930f0ee419d4053826a014a4b0cfd31fda0ee47e5493587723b02495c33517192496329865101ce433a330c66106ad1c36175821105dd0f2638683c8922f0a845c3490b8cba0d5a484c57907611dfe2fc82b48e431c845a68b97066a275a35cc65d0efd030e5e08b1f01861ae23ebd26122611e0e3eb87831212137444147d78fae2352484c4e70f0522be1808b80902f19743308c048faf231c26d888e8f07230426f88888e6f139c26e8ba88c572dec5dd8bcf1786182c315472f86720cb44d947218e42271c1988b448e430ce419689d084c3194c32882608d93) (ReplayFast.packedGroup 6 0x10fc21b85f7226110de21f851f10c2147401188cb119212341ff843b031a10c470386e48863218428e851f00462324465848d087e10c421b84350bee0ffa218c51d0046218428f848d073e1162011c48d10c2008c28e843f086213dc88b85f70926132445a86170f561aba30bc5d3167510c624688610046146c28e8617030e064c2188d7b0f56186c27d8493116a1b9230bc51b091a22fc21f861710c2008c28e86e5110e22d245fc5f709f606140c490e91af5221e246851b092613ec0c2818921d235ec246843f08760e7c30b83f106ce218428e88870ac1123643080230a3e146c290851d087e310446088bf1872180c1ff919907e21584246843b074215f462a8bf70cae0f0c9008c50891b14742908861118222fc0118c390c06147c620843f07fe46641f885610a36061c0c9842f09f62ccc87b84bb07b9008e21f853b00461234311843f0a3e14742908c41117e2304252851b189e0fc460e8cb713fe14446e58d7323b62e8419a8b6a9ae712949204cb782822adc2fb921f0ac20ffc0b3817f0302300c21d4c4fa2ca17dc27b448d90c21484011851d20b227fc5b580f5091a147c620851b2136313c65b921f1ae604ac85d4d738a3e14742908c41171641ac6b982a11742052c19450bb8c2a441408b85f9189a052c88690b50862065a84dc3391791416601188610a3a148428f8c41034e050455b921f02cd218621f853a9067184c8264433a3fa0f72011c02308661eac30981930a3635ec25286068f57064c28d86568867008c0c6864b0866134230bc5d7074e10ea011c6170046192c92d864b24c21eac1ff40238c2e146c21f86af087621ec1d38022904b426c82c47ab8a3e147421f853b1191008e1b385b100451b961b390ba8c2f129428d851d087e1b94357843b06ce0fc41cf83a70706185c43d8561220e06dc13887ab1aae349429d825f10651eae1b6882510c20a043d5487b9af617dc8d64617887e10ec1d3839f0d5e0fc41b3851b0a3a44fc43d85610c2e46b62fa818f099d21ee28e887b113645f60d591eaa27f0d9c2fb85610a76226a372c43f227e17dc32592610ba6175c3728560a27f192c89884cf085a44fa372c43f0a76173c325851d232a1b9243dc89f10f611943d746178cae1abc30b83f10ac1453e67e914e828b0514014511b8a421474291911b185d2dee2498b7b239a133430d8185024215841fa84f8a2c734d48a7d14f1bca0ed4702514f87760f046e9514d8aea345289fc18509f1116622c8bfca2631334265818d0c9610ea894d07d0c2649c2011c0230ac144762e78656932316c41fe44599322116460f4437886a10dc325818d09a5445e8c98436a21b052c27c4887910e1efc22c889a90c7218c27e50f78a42147460e8bf708b2263262ac51b0aea15f462a8656a1eb02341fe50e98c9610b426946e58dca221a867c5730c2e158285ec3b31a6942ee2d8856087df148c28f807d0b5a0fba851c54f0b810fa6291851f07d1426e1e183c11c9941666f883c71bc9348e01b8d22a0af021401450458a42147425584e920521ca439c503b80fe02143574d1f8a46148468f441b8416106a1f4c07b07d140b60aa8514a053147c29080d709153f461f487010e893dce07280289edf184c86f475b84b21d6a153c5f3054d0e1625683848443159c1104bd3834a453a1f1c03b00b20f8a58ecb1d23822f6c2288bd29eaf18041ff4ebf8b76158274ec5d1179532c60478cb09c5301947144e4f8b9e41f40bf843a9607004c5814a078132281a714c5810759381e30d84d09b57174483f8dab04d5374683d8dd107f537562fd86569ba303141364dc7849a38f4104869d0d7a0a726d5c0c504711aee35d829c9b0717444fbc9f722fd35ee2fa86568c1f184430785609a8f16f42b04d3f8c0244aa69cc1e3231e095410d4d3386221e0268cc5990c71345e30a8d089a27173c2f64ce9887e17b261ac65f1869327e1cf91c6987b0f4485c4c358346119c29c402380460ff2618c16501260762512c4bb071123be30984d0827723bc51289030502292a068c13b01a1300e2be8656945f2ccc2d04a1d842a07424c9c2f70ea1257e4c9895e923f28bc48f48ef943a0a6414188ee943b287414288f4820b0414080834f224a065c09e915697f7479c014912500b209ba526ca4d120a0a645414aed83f6081c7ab401d836e09c200ac015003a01d22c5c58b09852a7e54f8aa4893717dc24d4abf8aa2168248ac915157e0a641468aec922b24544ae44f39b3a243c2798ad497e726541468afa922b26241478914957f2afc7038bc297d72b246f18bd08bc717142f145cb8aa2172a0b9c6ef0dd61b3c36e817305b92f3e08b82ee809b01342404bcb8b3617b25e0c5670962035c87f4b8180b20f6407fc03d00e903e607f800501f12cee1b28b3a83e709940f94b7d9f8e0f147f1416f9fa205bc7e783b51fad125630b849496f7185c91a46c58c2e1b12318c6170c612d3e30f90a2965316046e844f18a3e13c23becb290efa300c26a8bfa8d1f15ec75f44c7898e1a3a214c4290ce508162f2853e83fb07f410582051ded07f67a681fd1ee52cee2bc85609663408c755840920752cb6209840d1d012cae4498c228efb2ca4271877c96532fbc5f984dd17d52c8e52c8a5708b6293a584cb0920160efc80e4b09878a0edc8164abda032))) (q (q (ReplayFast.packedGroup 6 0x1c6404e40a380f6056420580a283930724129d1f31b1107260e48dc51bde359418c838519a20cfc049834b030206246e2816304a50e1619f8093039237bc6b281ef069606040c4834f234a37146c4831904be2bfc58681690e5d0cfe0e48d1b191d072668391f31b12371415f80350ace0dac1a781c9191e07645f68d671aca1a7c18c82450dce1ad419f8e3f029a039425f90528393391c68391f31b120afc01a85670312094420981c9070a2d943508e3f19a219ec5b98c6b09fa48446b247aba46207623a1c2a11f2d1c8e8bb914a87d714a48b3417187c218f409c8c3707d61d0c0b88723083d1dce09a831e8e8312b42b38c4a8d7b00e47b946b3879e48e2353c02100320adc15887890aa2422c1d783b107a241e234ec4e70cbe118490544f58a020f841f5c3eb0e8213d2348c645064119be3288b33218516de30a8638854f037415344bd8b2e15820f8c1f118b912362b385651f9d121e7e58fe509623b2a22cc54f0b450f962a985a2803b06e400e439ba1162ad21aec59b061e18e21adc6150f010a6e8b9816284a70b040a989bc83af108c67e402b8056054c05141af95562aec17d8ae4813b0d2c1a78db1013a2c146aa89bb04822a2c544832d150902766d8809d04aa09646aa89bb243231d40f7834b030206241a6834f06322c1c1698d99042a435465d816302a626ca04ecdb106960d3c6798253137616cc12b823b18ea0a6c04e82bf24310276679802d004207bc0fd823d03821a64350867b243635dc096834f069626ec9078dd700f60d7c11e81ef035e06041a68cbb2216054c06a809d0cca0a040eb89c88537094c6798db11b320b141a8834b069e26ec2d9823b0042486c6bb81ef069a0b4c59a425399e636c41a5834f04a6355490785b304ae375c11d8c7500f60a6c0968d9906a20b14580429b805a07bc0fd823d069606041a78cbb22160b2c0a981c1136a26cc14d82990b7e26e20edc6a70d32002435281da85371a7435e86a10cf60a6c198809c84a733cc1a5834f23e635dc18c82bf15fd06c60d883e509021784328843f0bda094c1ae8d0d0076065405a820f1a8a09bc1ad8bed1ad2097c13c8a9886b70d7468681950ca2083c13781b107ca12042f0843f0bda094c64c80cf04f2246a129c35d1a1a0f945df918b090206c421f86510306062c2f685e104b232640b28dcd019e054c474404980920e1a0d8ce37249e37b41f284810d2238dc129924f1bda0d7468683e5231600cc240856306fa06c437b804d249e37b432881950a4e14ac0ea835b00ee0fe4711840900fa32645ff8d6884a70d7468683e52316493c6f684a509620e6a0d8ce37249e37b41f284810ac60d74686918b00660dec37b924d1c46116464c82531ad201f40d8425386ba3434129804088b3493c6f683e50902158c1ae8d0d231600cc1bd86f7249a388c01d807b036235a41ad8d45041e095405a435ba49e37b41ae8d0d07ca462c019845906b606bc332848700a238320d8d24f1bda0d7468683e5231600cc22c835b036219942438e0d00a201321f2c35d09d634321cdd0f91c850d762db84810aca0f941ae83b3073612342f08e36891b12341eb8dec86bb0d7424690831bd90e6e2468ded0ee60d842c787610ed2199c35181c5000200c466c849d097a3834721839b098a392a2dbc48d1bda301c1ae448d8ace00d41ae87730a4e14ac246848107ca0d840e286a10d361a14334869106f6163c2ef8de9219638dc2008e22891b1494295848d07b611da246c52b06ba149c24690cb1c4512363598e370a5633f47068567006a1dcc200841706f6417437b86ff03f2199c35183991be6351402c8577040e36b40968cad091a33621aecc99005a1dcc1ae83e5104a0f6c71b866f1bda103c2b387ab07660df437f867d019e027c90a807b1ad216dc71148258cde2f946f685250a5638dc3598b1c8cdf0d748fb83e486bb20944308ded093a3834294852b06ba159424083d514c20f6471b8e431c96105c1dd84c517c50d7664c807b10c237b40168773035a0714350849d1c1a0d7444384590cde01440268d4504262e02443ccd9001a13046534861993200b43b98567038a1a8434287ab18c220969268e228f571294501477384963732359c52b1c6e30441da848119fa3832246c2c31b1d116606b80d51b1e4924721407980f211642a185410d66088a22cc1c507ea1a642a3907104450fd63b981c4874b2ca40668e2882930d3c2ec8656804710fc29d85210a3a148c0118c2f0292184c92d85210a3a148c0118c2f0a3e30cc22c81490c26437c24b88a7091a0e8c4548561074a1eac037802907ea13f23d5c06f02890526290851d0a46008c61781490f56061430385f70bea133a3d5c1492482147429180230a3e13ec61941498046148c28f851d186622a44538521185e123422c83a3074a124c318806f028a1b9427c41458292051230bc03720ad116628e852300462f9c69a8458891b148c28e8023091a458c5f3448d8a3a008c2918521185e12342fb85f50995123628e80230a4622a44538521185e147c619848d0c2e046447786068c2f0e045bd448d8a3a008c29188a9114e1484617843f07ba446c08c807311de44ac2d144598046453c4124437828245ea218c6670729008e24688610a3e146c28e8023119210c421b83a7085a21ec3724437891a) (ReplayFast.packedGroup 6 0xd940f7809d04e61dac10181fb1a1e32842ba81c91a2a12dc00386311d7d1a9e35382728e4328fc1408a1e887310e447c46a78b7e04ea335d1eb194916be27383011425123e2be861f1a290f2632f858709ce0f2220ec5010a1e142c4fc43b19c2618e21d1c57d0c2634521cfc1c9078a02721cdca851b2e2bb2157c2af03f624ca157ce7104123972047c4130812387a030c5cf0881000e04783d100c2000c1e985ed00b624fc2e685d10b5e0d941cd925d0ac1023e03080030276023c02d8061233a123c300800306ca1dc41578d4721ca19ac0a442af855e1fea062c5af0cad027e54a8abd08223a62047c08f00c2000c1e883b1013e14ec53f409f80c2000c04783b112062a0c04f83d1079e0e2c0628a67073e22d43bb874b07be1c7420e8a6d233a04ea1cfc0610006023c1d88a830ff60d9426e84e314f629cc1d18119092a351c3b840c580c2000c04783b112062a0c04f83d1079e0ecc22880cf08ba29b41cf919d14f6338c26e8e990f0e043406243b18b7e0ec221cca41050228821d8c3d107a62a721cdc7ed0f260a043f4409f813e16fc01b80611a5e09ca04fc037011e018400183650ff6027c08f8ced1606468204fc0610006023c02d803704ae04ec3fd809e81d3159c53e408f8bbe0184001813b01d2177c0308003233a1dc411e81f307360c5404742af8fda0a643c9408f8bbe018400183d1079e0f4c1d98787011e28dc15789b48737117c22288fa855f3c547e38fe30aca29f42598fe083e7177c4dc829911f103a62ef8061000604ec030805b0ee216f407483a30c3e497a074d19d069a24241d8826f0afa065432b408f811e2d345268940811f22a414a829911e10186047805b0b02436459491f9036e0f441b2806f00c200a40f9812f055e098c07442af855e0d9402d808f036e01bc01485811652434c1cd91210932351a157cab503e60c441e883d3153a1dc20f9c58100c2016c86c8ab5165206dc1e882af1376425c17581f30872186437242af86ca016c0db858116520184047806f00522ad407182af026205fc59a40c59b263d0a047c58100b6018459480c50042436455a91f907a21c841368231011e022c35382b70872065c09790968e430d940db8b290e4243924aec29512b91c8659485db0bee0e6a353c619018a08c4047808b0d4e1c8259ad0e50ac216cc13643fd9e4a093474840e982ba03a41fe907907352bae48d8aeb15ed2c068ce86c916012c6614a829312fd26e64ac8b35148123a64748281137103be077908a960341ec13543f3818e0fca53ec03523d20df2526c293146926565268995052e0a544b34995932a0a4c5e84a0582fe04c24c4cbeb17e6378c6904937931229cc1498bc2925b0a5c14c8a449053138c26a8a7c8d6328144bf448f8afa184c1d8446b881e00bc1bd4003879e0f4c00192591b162dc4259842f885e080c0fd8f4e885f3be41048f74800707e43c38002813f0d9413590d304d2221c325890916024492003c00704fa09ec4ae400796320a4c4964003800e24dc10183d31b1608045768003085e3c2412f8b7b079e2dc41d98f29013e434c0968d4b1d6a259437a86b1091d027e4948b148007001c10183d3126e0f4477a83cf16e22dec73683b3005e0de437f867d1e52033c127800302b23d3a003c93716f60f4c1e78b7107663bec2b183770dee1bfc37c90710cfa1c9c1e883d31dea3bec2f08d8b0766001c144846a800f0f4c77d83d11dea17841e78b710766001c774842f1cba00bc067809f08d201ec20a907b12c910be0dc805b06ca00dc0418257160600a2003c3d31df60834576800703de0f3c5b883d11dea362c1d9805b06ca08745c08e5d006e2efc13e875f025e04a44b28d4b085e43048698197105205125dfcefb0bc211ae235852f1df12e060178b80926f0f4c1e78b71041207ec542893704963d7249bc3d3076624dc7ae82cb025a3ae24dfc5b3137d2e06067921496f70f4c1e78b7107a23bd42068b7b041207ec7ba4b7b87a60f4477a83cf16e2103477c83d307a23bd41e78b71081a080c7a74b7196e23bbc1018f3296e308240fd8f6492cb259410481fb1ed525967a082031de5221e2ab88869267080c736476b8ed625944994b6590ee0a5c3d34b35852e2eea494c29304f624a24b2c27d04f62592499c93305262c7a583d0931ea92c061b283a3023a2c0205ac20f01692c0626784990ac12bb65428eeb04063c6a54ec11f0bd9283e5078abb05262442542c20915d9281e5428a06952b103454a4a998bee1b92545c5d100a523ce47a82fb11e52a1620084091d49281e81a840f1d3d280e127802a9393192c2f649bf995608d4043826e87e70fcc35749bd9cda055475a49bb96522ad48699097224126d67ef85e11fd926ce10682071e9922a64548a28936301cc3c3493f8b9e242249cc613099d232605e84db16e246a461a42d58b66095c16a48bf85fa2cd245ac1a31b0922a614b893880c3045c030469d8b0e1a72443c22b0ef521862b6922887370e6c8904825940e243a390c197025e0baa1fec3fd0e4232d2397c4231c511c8665890d307f11ad67228768870b078c137433f8c2a34ca141c07311e1094e14c893e839337140c08189039233440b3825302ae391a129c25306960d3c4de89b1137e0cbc54e85bf05061c82129c1c919a20b0412941c98392)) (q (ReplayFast.packedGroup 6 0xb44169906b1f6d06ce00b802b0766007c03a81f901760d9c1b481b320723d1c20385008367005c01583b3003e01d40fc80bb004a0d941b381b3204e3cf41dc8567006a40f40e282130d423da434280510ade0fd43a0825f1d3e3e4412b917e8367005c01583b3003e01d40fc80bb080e06cc280c567248d06ce1d9801f002e13b4111836906c6130c09680750aba009c2a983651e6e0ed41dc8f431e9a084c77b80510a0239ac017807b03663c3c15a835b18f51406276822306d20d8c261810715850b8e7c682d51d31088e43c88b2817700ac1d9836306ca408c81883b92096007c00b807504323fac43a9006805700ac17185430ce202ec2808223200d1406401836306d219e4280850b0a6622ca33cc80306c60da489388cb0a0a13d4299c107098502ee4018093108a1e7c05d85010cf102ee05d85330cf3449c423453388ba068c29940bb817a02ec41f886d103d19c6171836306ce1212202c36306ce281c3bb9013080a3a622a1c2e3004a0d8c00b8367015a1216598885b2026102c74c42e385c60da480283671ffe401c43c906087db3ef40968ed087cf0ce43ce40bb81761e7a171c83d05c60f9a1ccc36907310f9e40787d9067206a441587b10b7e0a1445042e380560d8c1b383e705c6404c2f886ff0d4637cc16282cb1fb204b476f43e786c60da480f85f10dfe1a8c6f982c505960e667f2812d1dc50b8e015883d035a1574013835906c60d941b38369058a0b2c1f68ed70a6e3b2c76d85670be20adc15a86f70d0a443462b82e30cce226444b8eb7090a15bc1cc83e70d250fb61b3810710ba225444b848322762262111c2c505963fac0968ee68057223c407888f0ce23c941b48f4706ce3cf41b18f31044639ac2a1802b07d9150e33c867d0e021bfc1bd854324063d2a015c3671e7a01ec015812d1d65088e11182571e0d19c679283631e6200cc759812d07db21d478b4223911e0d9c79e807d0b5a0fb435b822304ba097c77b912300e6209c3d643ed86ce3cf42d6807d06d23d1c33883ed09da3d2a447c3671e7a0d8c79884071e9501e6016807890b7101c2098e9e8bab20ec3ce88270baa0cb4553885a90eb0d443ce48718bd61702435c61506b9212e179830110960cfc4474867802e41ca42cc567038920767ec83511ffd2026852837c900b15bc49046758cea421a385c70b0a5a21b423b470b8346198c40485390e9e1de43858073086a16fc3cc85d1179644bc2c28805051a2042402c28d103a203492b90ef1009202621f845108ba10d4448479d835220dc0d485bf0f3910d61b2836708691f4e1ed847c87cb01cc1f247a986c60da48259049095a409235dc5590b8106a60d4853d10e906a63d4886d10d6219c0d4825d004a0d8c00b836710b21f4c05780ad100621c428083e1202a08f42ef85eb04b240fc79f8563041200d435d47d390da21ac2ef825d06ce17ac43c88710a020f84750903f012e02646e387d310123cfc12a906321ad21e61b3836909ed21663d48867088e009400b836723b221c440187d3015a46e23f7c22704b506a643c87a90522202445187ef10da21ac2e2845310ce06a443a865f115221b44358369156e2a9c438885902e314040b848a98cbe1ea40d1886708a602f43e9850f012e47420d4c0730f5221ac43c845308f2219c3d48025002e0d9c0d488630fa602b443880971525228e43c82970f5121b62ed886c8c870e348a584db0c8521b61b28367019a10f242ec36506d2319a416c36909c2139426b88d51ede2302411c36306d2411c81184b11dcd10d62e78434900705048cf479d8f52202413b88228f33200c3cc82750f39200e146880290271f6c27ac813028222cc09f885d030e04cc89388b710da1edc33181a50c7a20b4451845109ea2252416c36506ce10f42ed85cf105a0a1445c484d819a41da409c8410aba181c8cf88b30aba009c409884d056a46fc42e863d05420da40d38f6f10da42dc45882f3065a22dc30681730e49204e2ae80270c2a21b488282b722da45a412b8bed1026342414387f48f271ba479243a5956a467200ac1a72391000e3c98003002a0e940308cd51152153c2be8581216636aa478c9a30526236a454c01500060e9403091e70d1e32948ce8ab50246123c06683651152133a3c9c5bf07491e2627384e117891a3e89b919d24850e9600a8003074a16a42ba8cfd1a2a467406685db215a1dc48a18788874b000c00a8cd500b60e948ce83ad0afa05221d2c00312121e4c0019137156a005434783a5071614f447841f383e6299a478c771228623d447887899ede1e2488248f58c4a2c8a478c771228623c453f890105322922478c99511e224cc49488f711ea06941e4493394b2292c51e8301065a34b2494c1a305320f2451f48f191e228d4515894303460f22484c03b217119ce8ce867304dd22a62fb8b348f27000c3c98ab5091e0054347834f19aa195a3c9c015069e000c66a805b233a19cc137818702fe439c01b803d1b160abc5b884790f251a9e79482031dd9005635380150ed51fb62118ce6802b000c59486a700b601d401d80151b1600f45b880370fda09ca3c9c7931de91fb6157825b0f263bd469d896508121fa64948b1504fa25623c9c3c1019e103c4b44015802a000c67e857519aa169c1d1911c802b1a9c02d800300ea00ec01e8039002a) (ReplayFast.packedGroup 6 0x161431683010f3907860d28b17165e182c427419f847a00aa0adc02b017f21740ad8605017e14f445b82f50fc2009c00b88791196141c1f2415b817e056c29e884682b7056c29e839882b7078405f82f506c60da40cf84c30a7a03cc3f087f910f21e744658303033a0ce448586f10d16056c284889c833f067c26c80bf0a6507860f080bf833e0bd41b183690a5a135426e848311761e0c3f284c301e6250c43c88cf07ce02fc34486ed0f3a088c17f80730ffd120e0cf84d505ea120c30287da8907120c2818605033e135426d888100e61fd417a855d004e005c085884120e613d424882b50622185468c87b7052e22e227ac36506d213d42628ee505863d2227acedd05863ce2248c36506d23ee42628fae8907067c26a88790c0a22ca0cfc4831162181417a87dd090622c429e88c1033e0da41b184c3108603cc46387830cb621e445e81370a0612441f3868c892310fc15484350921120e241853d1181120e25282f50fba009c00b850d07cb042c1b1836907c90bd61b183691006142c2a19127090622f445888c109fe0bd41f2d0511db212ac81042f58a86142c893848307ca01cc4608803117a22c427f84f5109e1fdc42182f5025a0d8c1b48fe709523f3227ac0730fee0c4430a833f1a32448c46282950351120e893850b1006053427a881306c60da426a84d71196211c444848300e61fe42ac8311067e448c0d482ff20da3f9a2acc7f906d2214417a8559025a3f9a2acc36306d204b483644f5a24e200c1b1836909ea135482888cb09063b5425a902089eb142c27a45438a1608ca299c53d116d142e1b183690a650aa61b18365055112463dc845111490fb60c2813087cb22c44168882873301cc3c1439190ba23021acc3c7201d0c26149879c860f0f8489c42a987ca0f72141c285053206a441742398f7208de4368281105d08ce2ae860684471c940f0c53d11a9056e0ce813702b5037614687c08177062c32b409186e60d8c05d80dd03c23c5c7e58567006a02420f0c1e106c60da468e884083c304b41b1836903c2208c25784b9203d037605d80dd057e0b0c1f6409186c60d9c1b48fcb1fca3f647f5906d012107861b1836706d23b5c2618edf1dc63b9c27684ad0445024620382330121037605d829f06e63c5c792812d0a6d02ee1b980bb05720aec79240bb86e602ec06e81db840e080477b40dd817607e41c8802a81770dcc015823d004a15641b481e1017606a418382370daa1afc1538f47047e3e4a05dc1e106b20a7c015828f04ea02ec11c81db01ba084c24841db83c20dcc1b48f47054e1b0436b830881770dcc1b2836903b63d1c05d8f3683b7159c01a81db214108e61b983691dee3dc42b382a7138a42820f0c02b05a20b4c11c81a9051a07843ca423986e600ac11e80250ab2419c11b8ef7047e3d420f0c2d306b200ac146828f06a207841098f5a83c30dcc1b280dd03c20a0c41d40dd805608f4012855906d2159c11f90a10d321a6c35f8669055241247ca80dd0be608e2154c02b047a00942ac836506d234a42c6902f1f1e152406e823984720c5c154435986e600ac11e801f004a0d641b1855306ca0da4806901f1e6203742f983990a160b441698f630abe07dc10981a9204a08fc147856b0aca3e342c68d6f0ec1142e1b1839906e63cc41b4901f06ca403414f802b054e1b045ca86690dae20141838f630922084c812856b0aca0a3c2c644918ffe44143f5439986c60dcc1038f308723448c1c7c28703510dd616980bb81760a9a1b9c02b047a005c5c840bb8d822e54402402b86c60dcc0158375042a02ea1b9c37300560d9c709881d0f390dce1c7802b06e61024017801706ca41cc5c884eb18fe07e412a83911ff640247ad8f850772097c33a837a872300ac2758e13071e0dcc01783910dfe19f4051879d06a23faa1c8c409005e0d8c1b2837b10ea25821c7c02b0ac60dd410b82151fda21d4804437590ce00aa1b9c02b002e41cc015802506c6005c1b98e9904b202ba1b9c37300e600ac1078215101a1eb441d85d51f7a212c3ce43738056085410b836306ca258443a835d9ff60ee4804435b98920ed41e1903285c7007c00b807483c33cdc1dc8f4c83670a643ce40bb9f9621d47fa402b80560d8c1b38369017606cc809901f1e6213b40f08223098604b47e582e3058a3fd2171c36706d213dc42241e186d20d8c80f8365201a005c1d9801f00ea07e425284af1dae04b4836835b1f520aec1718565204a084c7b181e105a61aac36182a685c70da41b1901f0766007c00b8075094a12bc76b835b1f520374096906d06ce404c27681f905c600b41b98e9886b704b48dd906b06ba0d6a1b9c1ad06d20d8c80f8367202613b41b2900d003e0d642a982bb0be6070c34c86a30d4a1afc39481e1054e12447b182d1071e0e340fb869510da16b440882571f190b8e1d9801f002e12941b48363203e0d94806807503f2071434c86a50e5207847b182130f5215ac1ae8fa90be60374171839109210d768dd906b05ca0d7468b883685c71afc0d6836906c6407c1b3901306b20aec2f980dd0d2e0aa433285ad062e01ec17141e180a215bc0f082d105a641ac7d441b3802e00ac1d9801f00ea07e405d836306ca0da40d98f2f095a12e41b98375205e3b8c1cc81c507721a6482486a504263dc4028856f03c2))))) (q (q (q (ReplayFast.packedGroup 6 0x195a2b0c043015d157e2fb84bb21e115762bb821307b616922acc5791805154e2b7805104be0e7483a9086802f005c8d0454b802e221a2a1c0170d7912f600b84bc8a6b005c30b4533802e351a285c017219d051600b81448537005c14d44f5802e2fea278c01722e5124600b8d3e890b005c3074105802e041208dc0170235120e00b8f568887005c75f4435802e18aa155c01705550ffe00b83fe8843005c632441b802e477a202c01719010fce00b8c7887cf005c8ab4109802e04221f2c01721c90f8600b91868733005c8954391802e44421c7c0170ef50e1600b90d082db005c0b64115802e0452090c017024100a600b802886e7005c2b041f58dde1bac36786dd03e902ee0c480ba86d3194c33743678a5221ea110c03504410d963138b1c83fb136c0fe4363806a2162053c663014d0d562e8838486a7159420d432f88e2393a192c5d307e5008e0118cc8863b008c6ee431b804638ea184c0231c690c1e0118c868607008c70a42f5804638aa171c0231bf90b660118e2e85af005c12e801d22490b3e18086b885530914354428b868e31ba13bc5111415088e00e8277003a088c2df801d05520a0414542a995820072145c28510ed088e111880684ef09d413b87a685070cb4179874284470a043cb41a38282069c8d54171823223ba00ec17104460074141830908f505c611182d902e20bd418d845106121f0a0b8c2d90446068c00e81bb036e06e48f3878b04d2192c2e187c3016e061c16783250cbe1e9c0b8828f0f2d05c63d381a50f4a1e8428e8171068e06ec0db81b91f423e0c16b8f5882e31e943d9830312c6352c3d7913b02e21eea0d1c223003a06ec0db81b903460c1c15491e70f160b8c32582cf109221dc42b828b1072258c19a82a11a961f447d8913b10de0f8443243078446068c8f3864b059e212411181b70372068c0dd8269030e0c9442b883905423e82171c01d10d1068e16c830704460c7414c83170cc6007418d83090ff6068c19882e30fc6258c8f38d4b113e170c89d81711199068e05e81a3003a06dc0dc91e704d2192c2e18187031a0b3c429832f05e20bec91e88d700e633f4477888b0c86230a197c66306861c945e986f10e1e108420f838b07be134427e88c3119a183408884f0863b088c14c81bb036e06e43c582690f96217a18dc01d036e06e43c588aa85b30a0c111830911a21efc14c887285af0c6c18e82d705b2413a184c1b703721e2a183c223036e06e43c583070f860a4c43b4307852a2d9217ac2830446007418382f50f7d0c1e1418223003a119c22988a6857b3c3478a82bd1d610c0e3d387a506621e3a17ac44f0f650b8e40d8877065e217a154c1bb03720c9a00ec0cd0bb60072145c29105990a0e0dc81b7044609a40bf90b68447088c4008821051a1e6a11cce6304863bfa11bc23f049a39ca111c5bf044508ce22d8bd28447208441a82990f3507d634882dc83e707cc25484ab1d8107ce7f28ec9096e3f22050c65b014106ce2ed86c882b715dc10990fa8277021484c40dd8bce35ea05fd1150a950246233845b122100ae3088582804f1dac09d4025926e24b44ae88fc803f26e458c81f2802f02fc015823d002e177c35d40178366157401382b501ba188c05f8091002e056c1898f9e802f005c00f81b30aa607d4111802505c5088e3e28309002d009605f80dd06e616646c54017817e00941b1801706ce00ac11e80af046507f62e4880a8367037430a801f002e0c440d98d1910d601d20d9c0bf03662234039828b005506ce06e833f06220d940ad80bf06c6154c1d98961042616920adc79d002e007c0fe83b300ea14f40ad886d06aa0d4c0fe83b301ba0da411b905b044606cc4568f6f1a2e08e2111c86d03fa0ecc82d80dd017e0da43da87c10f8a3dbc68b912d0f72088c3d1423782b621b40fe83b3046e037211cc0bf10aa234c39188c48447460c8a541fd83fa01cc111423788ee3a72111c7ad017e00ac146879c83fb007c00b8075044603742cc82f1017e007c01283630aa6005c1b3802b06e6346411e861503ea02bc0fe8233890a1fca111c0bf0056110c11180bf06e6448c0ed4223817e0e3c01541e18dae1a6a0cfcfdb1d09037606e823282b702fc0cf879881bb1e7405f802b01ba0a343e340dd817e037442e815b00561ee403982890fed056e42e80dd0f721e7411b81e110ba037429e815b11060bd405f87b9116a1e7414987f7061a1d3c3bc836306ca210c180822308ee05ba0f0c0dd0a7a056c42e888305ea213c0f082390c16220c3dc82a90fee0a0c4628a8b08ee17b217ac4630f7108e611c879c83c316143ce82fb03c10aa62c482fd161506a611e85c082b70e4406ec15b0a7a02fc01580dd0f39056e154815b08c611543d8415b8cb60c1c0ad823d10f2009400b80af03520c0c083816a835309dc17a828d03510bd605f882b103e0bd44184303860e056c3e78303035209dc3e6430790f21ef405f879f0a161e4428190cd0f390aa6154839910fa02fc3d688b50e961c7443c8885104e06a418382930fe10c1e3d680bf10da06a4385887f111a02f41834399817e00ac11e8073004a0d8c00b8367015e12143d882890fe50aa605f8025002e10fc1cc802b055208f421a80af080a1ec4228889087331eb422e887c86070694180864885eb0cf429a4223817e) (q (ReplayFast.packedGroup 6 0xbbc2858398829f14945708b9d06660a846ba40fd8182149403e800d11362b8405986550322062c32680d913da180c1cc833d1aea0ca42858b9d05de245a060c5270a56492c292807d001a307c57080b3032a14a40c59251029e457c6a6906b01fa06fc532835502f227b419e80c106562fb46394179816606541aa8183031645b45f68168829f149c2949251029e149c295924b0a4a01f40068ae113da0cf465c81c31b7d053e0c1818b02cd03f668084ed1a0903ee0d0897c81831494060404d9c3a13b4720400d831603ec00682ff001a05e403e89a713320a1c4ea400d81f600340bc80b301fa01341b040fd80fa19440ca85250a4e08940a789eb13aa18142e48893136e13741aa826f1396075417d82df0da21d4c39a80a70832451a07dc0b301b201341b0852700fa0b3c07e80fb039a43e40ee40fb879e0362006c28f06be0f3c293807d06be062c14782cf07b203f40c1800d039a03ec0b2925303bb49340ee40fd81fa13fc56f81bf14c503f656d81bf14bd03ee32885250a4e14ac86580fb24a60adc1118ab322da46fc5f6808320d646dc1f340fb80fa149c87c81dd04e20b0c07d86070bf2361c1518d7e81f706440c186370261003614780fb0306062c0b280fd01e6003207dc0fb07b20c5a07dc18b051e060c1d980fb02cd0f66147804d06c202ca1e7c18303164154023816486bf0a3c02680b306be0d8603986510a4a14ac1b28477228236a21afc28f03160bfe89a82ff062f00dc916807485ff062c89a81070a4e02cc32885291606162c8fb83d70bd90a9600c8074809b02cc03e8527054a0b3c18b84ff17660c0417982ff18322e0c0268a5e862f149c5db830105e60bfc6118b8514c6013619f859b03aa0132167cb5d09fe2d6215bc5271b7e36d45b78dc2854b0bc40c8818322d50a3e0bc807d01b218144f8828f13aa0c0418b428f82f201f44d389d5051e0cdc18b428f8686053c03e80d90c0a27c4304865b09ba149c4f5851b0a561c943758759249613bc70e4179816601f4293814d0a0605e406c8bb7051e1814611428f8a4e13743048b5d0a4e2b7c3288301059e45442c28ce8816701f429380b3054a0a3a060c09512f902ce05980c083bb149c6828cf716de3402059c0b3020e01f414781dd15b60adc60b41dd80fa149c27f81dc851f14946128bb90a4a0a3c57040c180fa269c1af89ee816701f40c1818b0166059406089a713de01f41afc28f13a90306293807d01820a9628181dd98422b7c1478bb68183062c0c180b302ca030403e852513da055c0aa8c72818303040c5818301660594112807d0a4a149c29582a5043e0772152c0b318b601f42928ae10b8216cc152431780fa14942938682856f0a3c5d942a389da12bc60942718a4e331c6678b6f197d087e22789ef0a06308206cc07d0a4e03640d6c1ad0a1a17720d6c9eb09fe279a0a8c5570b8102ce293852b219601f432881950a52060c0c585c102ce153c2ab85b30166472c19584a321b20544060804d03aa09c40d68dbf1abe055c10f41ad835a062c195807d038613b42818d63043f273c4d3821f136d06b60c5832b00fa149c4f58adf17362c940ab821f1aa505460c1818b02ce149c29590cb00fa06b40a88cc31b76380c0ab920482a3060c0c58167044a105c0a8422580fa1494293852b1816303428189e482a31494295815103bb1f4c66541518306062c0b381c302a2183a0e1c07d0a4a149c60f89ed09da055c6e141518b0a149429581510fa638b20a8c07d0a4e14ac27684c5184227ac60585c502a21d720d6c18b0306059c03e8cc71b7e357c0ab8241134d01f6292852b00fa49340e181ad03ba376c20687d31c2d07768fb81c2835b01f4292852b0806102c20381dd08ea06b20eec4070806070c8fb83db1bbd070e926807d0386100c20381dd1bd2377a0eed24d0386100c03e81dd044a12746ff42258a4a14ac11241dda49a070c03e85250a560774112c3d708e9077620584031912420c82a83b3094a38c402681dd14c238b427680d7098a322c85541c380fa070c6ed840d1bd2385a0e1c07d0a4a14ac0e184751c2e420c2088c84838712040e183d70bc2385a0e1c07d0a4a14a41eb83cf007a385c6fc8e1d0a5e0e2462284c50976386203ec1c30ca217b403e852b0a4e156c1fb861700fa14ac293855b07ee070c2928413190a11dc24085630a56149c1fb83610bbe0ecc68d8d01041200d42c787670d0a0df425c81dc838701f429585270ab60fdc8fb8ddb081a17ac70b41ad835a377a03ec07d080e102c20185250a5606b423b8dde835b1494295908308ee322203ec6550ca219341ec85eb00fa0f44285858280fb0f642f5840b00fa493c07e407d87b217ac240836104460ecc203835f0bbe346c1eb803719ee03dc0d68565041235642c785ad00fa08fc3b087690cd2153483886a30bde08940e18443062e0a8c58182b71af10f6620384030ca2377c1ec85ec8ab7153c2ab855b0731185e9278dda81b3149429380d913f627b42828a0081b3149429380d904ee3052307c179029d17ce1a585250ab117561f280168ba701a4037812f025245c4014458d811604bc6d1458985ee1a722bfc189030230c2031c0630c75142e0ea857f0aee0132065c0cb005110b614688f681ef020c07b43cd8b6215d41e68387001e0eb41d7842d0a16) (ReplayFast.packedGroup 6 0x8e40358263069e083478882eb1956088c17f41918ac61784067840f08d61be4334872708d210540c8833b1e3e000c0398e28832310540fc800320f6090a0adc42d050e0a244ab40af846e0d5403581a90ba208dc2d9824d0496088c11e815b1b5641fc8ce8e6f0462061c0fd81910bd6149c0df83730ae615d485a83f9015e23ec1468a428323092c126815b1cde07ec03581a920fe061c8ce82370b6608f46d585d104ba3a4c2b28191037e14bc1d984770766088c1cc8d350be632bc744452f8ada177c2c787610d4a421c74583d1194a15f40ee4191835244bc035415b80d606a411b85b3069e088c297857706e6064430c815a839b16cc2bb8373039a056c10991050b4d14be03581a9046e16cc1a78223225e146e06e852e885b10b451f43c3869e09942bb83c2882f00dc0bf918905ad0f0e2d0823f890a060a0d4c2370b6606a211bc23f049601ac86982371a963e0428d90831efa0f0c3c58e291efe15645b685eb0ffa0ed420b896b051a2e922acc5df21063df401a8d4b1f0208242b583b90482101c7c343c3849608fc11b851b21063df403590d3047a11e43fe83c316da13cc1da8cfd1efd0f0e1e184f28a37092c11b806b047a360c28d454d80e6000a28dc23d00e61dc213ac23d1b1a08e2121cf21082e3c7a120c563192508e611c8241049e397a035c27500d608f4121809315fa45fc277c12f02520a9a121c27500d608f41218241049e397c62e851a848709d4035823d19de398c121851b1dfd0ff6097812902f109d613a83fd00d509d613a84ef047e092c5f6858d1f1109d6125824d09de08f411b91c300220e1c7448e93011609d228dd1c3010e0baa277c0730a350ff611e821904e509e61e28792823f1794293408b878a0ff2035c23d011601aa057ce8d1d16105c747406b80d6156c08f8eff0486398c13c90831e3a08f488782750bca17ac79180af076a3c7a13cc55b023e146c794821b00b213ba035c51b04f2156c08f851b1e52086c03584ef847a443c08f855b19de146c277854d0ab23c922adc5950ab6047c11f823721063df411e910f04ea17942f587fd015e0ed47bf45958ab6146c13cc59d04f1163611f823721063df413a83c51f0909d6915828d04ea249a2adc23d0a36443c11f811f043601647c48d5109de153411f8f850ab318a438f4235a146168208fc241049608d4672851b04f2047c2cd821b00b21536435850b03ed047e28d8279049e090412582351cbe13bc1a8823d023e15342f5859d1e0a420c780922b076a3c0c057c03719fa40ec057454d89de0d446318241049608d478486291e0d14ae15380ae846b08f4045c5b3046a470c0458b050446146c13c852b023e149c10d81bf0a5f142c1b9452b8446166c294c4850c71149e11185950a4b06fc1b9451b847a09ca277c4ef049609041278efd17da39821fec6e907f9140e278817889ff038c01444ef9e2208fc1268f7717da39e226fc187031a03c2257c115213902e605c91e0893b051427d4225942a24bc26f895e811b0234044822489373c5c0fd8f54890323ec1c688fe84f7249c4ab827b11ed118e47b845114a10b0e16182c905763af2161cec705863e72227c2c305923e7a224cee11e860b0c7d9441995e62b5c56884dd15a5051e0a3814300510f66224844d08c629aa0d8c03f024a04ac15383d9015a057c0d843f796123122187c30f231d0f86118814706550f6611182a7007e0f9c05643cf896613a21e6c523068e137c088873122910dfe0d58361823204c21afc56721b90d5601b823d19bd0cf61738b4f093d0cce0af8178864715dc0ad83730c32060a18bc08b02f1018e51b8a2712860bec514400d801a018a17fc00d0ba50bbe006855885d700342c642cf801a0f3206ec00d01b9031600680c4802b003400a4149801a052215bc00d145d04160068104854f003431742a3801a3752147c00d1af509c600690e6844b0034847421f801a2cca0eec00d2165073600685fc838700341f041bf801a45820d8c00d2101065e0068774832b00348424191801a42320c5c00d2121037e00680de8307003432b4179801a065a06cc0d914e905060a09180829f15442fd82ef0e1a44f209cc4db187503f634d8669067503ee2a8860681b320a4540400d801a06c2060c2d305760a9a059c6a306c501f631191dc809b158c019837e808f137c61c400d8a4a149c295800d008e492c2df804d0a5e01f406c90f9079e11ec70b8ddf16de38b203ec183031618148d5804d008e01f429285270c1e1374595404d8a4e01f4023804d001a16fc112821f0a56149423d8e30809b01340c1818b23550136293852b249601f406c90f9079e013472086811bcd011e292807d17722d7c0598b9d065a011c2938c1f0a56370c276924b1b7d02ce292807d01662c9c5dc828112f902ce006818b22b5011e292807d1772149403e924901662e745af8529183a0d0c023832d0182309c304865d01fa1bac07d835681fb14942938c1f027218f42958c0d032a146c36e8759064617142e4821d184a435c59340c18a52149c302849a8167062c194404780fa0644292864d05e20bac5c382f316bd003603e8525001a2d7c292807d001a2b8405981830316149c295924b018203f48df8b9d0666053c2fb860302ce011c15b414f8a4a226c0bc814f170d05e632a81910c9a))) (q (q (ReplayFast.packedGroup 6 0x1ac10480e888d31dfc2fc80eb01ce11a4159457b8af608fa2ffc62d1e8516d62da818288a311442ff4497892e24e231ace9708164042228d0c912fe1144607462f841a081c7a242e985d23c52316c10d203118ae22c85c08a5f44cc29746279fb639ea30ec9610c3a3f3c1db8fd68c3b0efc1e28fc28c331a9c10481fb1eb90a261a682888c2f180429943a5874a471a307ceab02a63b9a304d0d321d621322ffc97d181a114c61245fd95c6024457045fb8302058a2f9c9b3213d17be1f2826e8bbb099408d45d380d6283a2c7c75f20de3382123d2330cd501e612380788537088c14d4105834e041206cc43f01b1053e2ff814e802f479c00b43f384460fca1c7c223071d0a76035829c8937163c24d45c9806a474a2cac45321f9088603582208b270f4c8a6458d8b72088c1b9440d83aa10321e4c46107910aae0dd82aa859b01ac16644af9f963f642008fde88731fa421c442d834e442c257427d895e02b2003c007148a23f41408a2284f709ec13e829316250a9600882a481e317e4078438d948e0e3452143f781b240dc7538409203503661fb80d885d308247f1411b85d2046a0e6c1cd05e622ba17bc30105ee2de2208c4d90b1a104473d43bb828a05e2175c3bb05d63d0c15d8fb285d70bac15d8fad076a3ea21ddc3bb085a0aec7d383b71f550eee17583c107760aec7d2458f840207ba023c047187d126e24d81ee8b1b13647e6455b85621b14159409f813e3aac821840f2045146e3c48baf09c62e9a09cc4e109ce04e2128c08f1929036612890e101b10fae55c8ad706022a821ccc3eb073112462cd8491247a146c2ac4491892217b228dc1d503de16e428d44918b9a088c2484559a30a086a13ac2750305142e89d8af4879b0d341e64507839208fa078c5f701e1126e0fd8cea83b7076c24d441d924a2b2417c8aae881b07bc28544038a8e0272128d01b21c23a6a124c18909f907c60f881d8848b296c1248e75048a39aa124c24904a23c1a0a2c14521e90fde2088403081a3a521adc1ad183e305428389ec835b10740d6435987ee0d641ad900d077a40921acca9107760d62235cbd708d62f7a2a3c3c1078a38e2297c3eb1c0e0dca293c3c12129149630d858289b32cb47f0840f1d0911ae26e8bda88d30d2c0bc4063946e018a06fc1150052037c09842eb85d60eec1e08f2a885b356c79641fd9462289c50d8a3303fa28b21fcca5514a6135452b406380c6250c18288be879b16e414443c39382143c5a9435584ca45121a4c18d14090cee01b807481df03bc84b43238aea381a17fc64f031e1342175cf31076a3cda148ce51080e3892146ce09080e37d206cc4011d4102fe05f80d8851309940c1411f8032047a00ec5d104ba00741a7823e850f000c1ee4279a16e11da08fc00f023d09d61f5861b06e504de09b83cc84cb187430c837284c7051427e424da1920932127c25d003a18d40a48384849b11746e4424ba15e319a121c03701ed08e64df826a846f16cc1b942319e263c6425c8eae839b2ddc17b8bae80d701ac11e9184835306a47fb83bf1fe106a61db83c51ff9064604d809911c1056e0628372823f006c27a408b830e05fc0b3406b811601ac11e8d83011601ac11e926713ed02be02d8e290ce5022e05782390b6608f408f8871023e022c12780af02b647dc732415b832202bc045824f1cd2047c11c85b300d60d3c111823d035217440e6826f137e46740c38cfd0a4e399c1da815a8353088c11b919d09e633f41da8e66832302bc08f82390b6601ac1a78223047a06442e883230461047e057808b049e39b408f83b31a6a09e4732411f823e02bc045824f1cda08e42d9806b04ba08f40d48d351cca158c121919d1cba0abc279856d0bbe36ac2c787610d4a421c7338ca50be611da121c1a9023e02bc11c85b300d60d3c111851b1b3906a608f80af0116093c73682390b6601ac12e823d07ae0f447328e670ac606a472e82af210e1a943b0833b0bbe1702120c46f0b8106a6057811f047216cc035834f0446146c0c8c0af04e9047e05782390b6601ac11e81a8811702bc11c85b3047a0644438811f015e0644035808b233a3c8c67e91f71e3e0ed478e411f832201ac04580af047216cc11e824109e641fc6d58187023e056a120c0af032208e42d9823d00d6022c2e082318446174483f8dab0b26061c292419183220ecc0578d351e3a064405782791e510646057808b1dda3ca42b686a700d6467473182390b6608f40c8824104610646794825d03520f4478f90870e121ab435286850ec20f5c78e8f250ac600bc69484d906f9022e057823900d60d3c111826503220ecc0e6808a846f16cc1e1408b815e3ca40c883b3015e022c118cd351e3906460c882310bd61572118c1910426000c0578e631e46033c03591c7047241ec12188fb050e256a0c8c0af047216cc035823d03223c7492781a9a25e17020c8c0af1e5208e4731823d005e064479181a90462093478f856b049608dc4b44241805e0dac27985df048241ec51c424d805e158c1b58d3b1c523c8451c841500f60dec37b87010692151c12085df09e508c60578f29035208e473181911e4600bc1e88f1f0ad608c4125c29101320902118cf2907a23c7c2b58f25005e08c411bc4131e4d08c664688f90c52084478841a9850e0a244ab823d015e) (ReplayFast.packedGroup 6 0x88c12785bd0a1212141aa853d069e16fc283860700c617dc14785db09fe0092283c2230b7a1424242853d0b7e0d3c2d1849708d6467423d83dc890b0e14242814889ff11ec0658506849f01cc111850909fe16f4127831489ff16f412785bf00a60a24132868b022e46ec57c84fe86ab16f41aa82fb0bf21a52284c0730b7e009a283cfe11f8e12b47ee44ffa0aa440c12d43c3a18a0f0a037c06f071113667938fa305763efa250cfeb1d06104c7e544978c061a52248c67f0da5120e2df849088eb088c2f742478356091a22cc5d70a49047608e8496846f088c2a541bb837613fa0dcc1b9046d114e575919b1232114c574423984de08e40c3832888a313c40b440a59576029457144498a1226aa220c5b30a324562048c0910bf90ad648c8af705322b12075c2b501d60aca21ac06b153d0f9633c8673132102461f2809108ba246a1f2c91908be2bda16bcc4d1476045c00a41ed85ae0f94136411ba36e07b4325811a88530a144a7440380de10b21ffc227094104860908692860b0ad415992270fdd0bf618282fd12890e86858816a86d334d4029435d85322c6a07fc05901fd0d6e31286a685370a644ea429783ca101213fc40503ed014e1118053043218dc1b4831508b20a22133c47f06b106a60d4835d1fe908ce4b48ba305322f72086d19d02190856135826f04ae058a0d9c2290d81043614b81b281db016c1e8842881a30f141db8e0e80a703441d985bd0446043432980ed08fe014c2bc835881db0ecc29d847901da176c0134053876611fc1ac84410006176c029410d825e088c06883b30b7a043485b86510a0e11fc201410d825e03441d9810d06b242dc23f410d825e42dc11180d1076616f423f854700060c34147852f09b103b611183b308f2176c22840d181a203b4189829481a3088c07680d10c02120c1ee861700560ffc29e847a81db03b41ad810d12be095c01b8653025204bc15380ad052a088c01b821100ce09a4278841681db04341ad80ed2322257a076c35b021a03b4029827e81db0a542de86a7042a176c23a822307ca194c178825b04ce08a4113812d025204bc033806d053605e421a8233005203b422486030d010d6e29e810d01a20f7423d85db00e6009a086c53d06b611fc11185bd047a0bc42ff812d052a257c10a8211061a4574135826f04522c0412b816304660a3c2978607088a0364086435b81a20f741118073025204bc03780690cea009a068c35b0b7a088c06886530af103461ad80d1044617fc32840d18b7a0f443008223167614cc30286510a0e0e841a78181013a41f40658e33096603421adc00304220d6c2a686c912be46bc8bc826e8a9b0f4429d435b8a9a0d6a364c00308824674029435b86b6095c126895e8bff0d3c4af435b8006085412d86a70d8a08440fc805b047a0bc4096812f061a01b414d895f0d1e08a4113919d0d92156c1198bdb17be17fc271835a8d932c0406c46c587a211fa326c24d23e90fde04e80e915f908ce282823286b70fdc326835a8d830b5c13446a78d4e417c22f845b12e10f0e83d825a852f41ec3c6429587860a5c4b9829512ad1afe8698cb11099094e5b382531695172e5b0857b927a0a645a443c391ee28fc14c8a5884672d445aa8b4716a60f0c1194505967e2d1c19889c0890707540f785bd0af6185a228c48300a509de89b908b23e906b60d6850504ed0a5e14b8293175909368698e29071e172c13440cb88a209340654163830e05fc0b146bd92da1aee5f88299174d1ae616b826c8d6f24ec5a3829916a9111683590af09850fde76980e91d61032e1fb8985088a3722063c0c70195017602e843a8d5b2d244ea8335171d1aa619689cc8d4f18948328bdc8d031a043be469d979e0c5234bc98f2495139627284d7188d14961d385248d2b103429946938cfe133a2d1c21f0b450d6e7f980e91e4509de0d6827706b51a360d3868c894348fc25083268a0b0d6c282851114011a4632582748d1b05ac8768c4c808f011c3be468b8b7a106c144446b8c060bbc299410d88d60432341c02f1cd11a0686f867f8c96193c13a4547813a151c0e446798b6243d2023c139008d19d61a7847b109a0eee2d88427077514de177837283ff264406c410d8a6e3fd479281ff021910e60b0852a86db0db421c4671869e09ca2aac919012e26aa04ac97d012a27b20dfc1bf0ce20caa1d5c06b0aa90bee1328780839b073417d42f7977a0bdc5a44317810e0c5a17dc943166e0bec5a341918322438a1d4c3a90756153c5a141918322209232ac06b150d118e32a8999012a23e21ecc3d908c519ce04481788cdf0a3c177858c8cbf180c1b9427b84f619ba1fcc65f07f119c611783728cdf1c8447b466b8ba2005a332cfcb021a3c5a20ec41d1411078688381bf21d5071e18581e1038d14be08c82750a5e192c92d8b3a88c7118c52b465f8cbe29e426b8a708cbf136c2708a6e8cb723cc4824657843e0dca176c26505d9195604d809911b1188647b845d14ad13660c182ef0c4103ae075832a8823104426c8fc68c9b0b2c1608f0c8c6b39740a98eac87ef117c33f40d981b20fdc326863484ef09dc4fd45798c2e15e411f46518b7a08fa326c41314b919261658df28c871dc483f82728c7707ec75c462783f63d9a0cfcfdb033e189c2038e7e8c7315948a981c48c5b)) (q (ReplayFast.packedGroup 6 0x10345b44013832616fc003810700e606c416685ed0a7a11dc0a585b9027611640c0830d062611140968441002506060d880070b7e041c03982cd0bda14f423b8193061a0c4c11181a3030204a4097806d00ce0eec13140138b16004c5c884ff048906062f68477087e16e42df82230c9e02740e78423092201ac12484190a4a060412841cf8b72160c09d41b18422064e2df91850b72001c111821b081a197a0c7c9bd1e9d041e2df8107008e02c468d857f0ca6001c92785ec820f16fc16685bf01622c0c2dc822300e6420c08384c3034607da083c5bf020e02c20c0c0a70892141c0e7413b8446197a09cc047036103ee4eb835d11bd034690392090d6102fe18c8afe80c704b424d4047808e09648af404780c602fc023812d039236bc338834f0006367c1df802504f5018e05f8047069a0bc46988062817f02fc31b803f008e15e417f809315fa07241a6906b0ca6064c1a7849b01a203ec21d81390b32009a09cc34d069e0f646d38d81057607f207dc3db0c0a0fe2068c181216d02fe0e48047007e024c068857905fe126c05f82a50a1e131a05fc0d1093607240c083b307b641f433880bf047a0fda068c34d20d607bc0ea864f0d39011e06880470c9e03ec2cd848481f7034409d81c90ca603ec30380730b420d9c09c413b830242dc0c7864f097e133c06880470276166c32784848277072403984fe81a307bc0ea812d0435011e0fc8093047a01cc858809d15fa011c25283f70a0207241e2813b0a8e0344148828d810a1fb209dc23d00e642c404e809315fa07e402384a50a0207241fb83b7097e063c32784cf020e164c691828c808f04b40f781d50436019c1118073216202740fc823d01262bf41b1869f0db20d3483586530326060432790b70276011c81d843b0a861252023c1c903de193c023413b830242dc0e480670276092424f8b7308fa33f463381388277088c09d81010a69127e32981930c9e092421e8b73092b437c2c9404799fa45bc02381390c46416c6c08a771b4d0fde25284c107ed10e6893850a85f707ac17d42b78a9a0ada1b2c24b093d0a1e039828686630f5c01541c38446070a151c6ad0546273c19689c285470cc419c8b4083c305fc0c6857082970d3c2dc82230bce10e4348868f21a6467428482a30c12079c0a581e0864732941ac405da26e471c02e42cf8d22132a003c00704461532003d1f70b3a009426f85eb030241f40e48193069e179404e800708760d946fd83b704f5001e2c9859d004a137c2f5818f0bca088c17f83230886125416780068b3b0d3c13984df8bd6060483e81c9069e16742cd85bf00d60eac26f84e7152d0b3e2ba83870706003c6b883af092a06340c782cf0d5d163650a8993123d055e091864c81f312d40ab80f88af30f4c85c457384ae09322a5c2130677016419d453f804a16921d0c27505dd0b5e01283a085a717e416b41498a7e16fc11191270b7a009423f835b07420e9c25e85a116420adc2b98149051202ec0c0834b03de369c0b38d4d1b020b4c3a844bd8c0212f229fc53f0c0a16fc01285a88a7f47dc2df80250a7e152c003c007013906260c485fa8743420c1d0445b8a42147c60d41c5805a35040e24245848a116a2b8c03902610416092810488b705ac22d80a68a9b16e42f2828f0cad137601d8217217110ce219838289af176c83c8cb104d911761eb8382868f0f4489b42df89ae4912053c8db1346029c14c89ac814f236c4d18281133a0d3c1a3853d09ba26ac22e82cd0f920b7c05389a513520464884839889bb26bc189848288bb10fc29d845c814f137405342df9356117427380a78af226b44d180a70e9e1b3c46d82cd0f920a044ce8571135e16e42a684390cfe09944d489a122aa0b7c14f81d5047115e646d8299134515c61a785b9047d1536180899e88bb26ac4d3845d11b5152e2d285730305139600c80112151128e2499197216d04e62ce859b008e17ac29d4047808e1df409c84e4838b00b40e242a3a0f22134237868e83ef0a8c13a84a280bb47d402e81f6800f0d3c003827a8a6f004c00d80748a67179c1cc43a78b7e014a1b6c3a709a1001e1b68006868f01ac2994343868e0d0c5bb4491874e1242299c8f1132d143e893909888c302c4893847e88af1ca4245445588aa115c565445b88b6396c307445b9da23a440aa900688af2b5422d8ad288ab118422a845715ed1186570846115c5141e2878448890f0cd419c8ab083e707cc24342ef85de0eba282c5050a0e0ce4354452f836e06d41cd87e689633b1c7e384b11fb914965708aa31556269c40a8aba8a3306dc032802889a719fc26940eb8bf203aa284c68f0d7d141e49589d28587000c1ac42bd85860af2224caf508922b820fec1fd145513fe035841884972d8c12544df80d62a6a015c0730055125e0f1919c86ef158c1bb4485859a443c21cc34f03050c16058803f087100ae182802b0b320a1e012877080570a1c18280250622065c30083d10ee2179c015858c8807031429b438182a2181a182c305004a18ac20143058702088c182864b0b9e17342f283910bee437c2b84403850e0e0601287710bce0c1611183cd06290ba62508664849f14742908523185d01be31782e8804b01cc012806f004a1c64111824f0a120d5424b8603070212ec4d8840308ea175418284de804b) (ReplayFast.packedGroup 6 0x1a3c46491c717610476057857b013a034414c811d06720cb44718aa712a5047602e853d015e0a644be857b003e01cc119835b0b5e18144c040af80ba14f404e801f01a22eec5b08c25015e01cc119835b0b5e181461440af86720cb44f78aa7173d017604e801f01a201cc1c182330276017423c857b023a04a40898a05015d04a60368067044604bc014864b04523424360820f0efe0af2057c047003e01b403382230042044c05780de823b11942258976815f034400f8073070604ec02e80af08f208cc04e81ab01960d6427582130eaa09bc134864b0b86089c268812916b624f459c825305be2d5a02ec01f00e608cc0368067013a034411190d30bb6125c066919d045208ac11384f503ce083c1098115027e06640d5847f06b60d6402e81290716135c08e894307922d7a09fc047019a176c111817902ba051428486bf0d5e0dfc362413b803e01cc1c1809d01a22eec5b08c170276303c8698497233a089c5c4820f173e0bcc15081f3215e3aec7cc8f0b096e113a09dcc1716c22eec4bf801f00e608cc1c180d1082a113423c813b1a2e078c19e8c29060212c209dcc1716c22e241798fc71d8e12e47f0412f852e005a094d1ef057903be003912e803f007c2df85d281a303442df86548157108c1d44093844610b2034c0470a5500ae05580ef005602ac709842f03f2000c03480ab1c2604a46c580ef16e20edc097812d01260a5415d803720fe0abc0c381650276274c14988e08277063c0aa863a81df03bc69a41298c4e3cea077c3d703f203bc012912f0ee103be0fc802504e501a603480aba4b20e6a049c537027501a602392590412080c0498e5d006e04a4097852b004a01a41018093041249648418e5c80d3011c0fc82030126082492c8e5d09de00dc0978003041a050c077802b0a6e09c403482d504ae04fc0554069844600a436080690575050e92c8d8a81df0efc1e28ef11ea628747af4093a4b2024c10482030c3207e41068eeb025a18d403580ef014e058c32140ef84064964104820d1dd603160c083a680fb011c3198597018a0e1200cce130d8e006403e8ff280333fcc7c58fc722be0d4400c8fa706320ae4077876f167903be2ef891e803343548af8045036a41ac077801903d216f42ee40ef8bf2313402281b5028e0caa03ed0d522be01141118e131f8e03bc1a885f9189a41ac071901b00fa3e2c0f6923f16e6405c0a1821713920e440ee4143808e088c58f8bcd04be3d8427682e503d640442da837280fb0aac0f4807c81df3e9c7e38351057209541938f8b06322cf205fc68d01b5029603591f0813b01ac052408f84aa0f8c3c5407d845e08b42ee40798446089c1f0832b04b6050c0e5802903ca1b02031c0ef0a31011e03180731a6a011a031c047069e0604139404780c6024c0238d1b03b1018e03c8def00fa01e4031858503de07541a5834f043609cc01385bb004a0a9411d407d9c2601e40f781d50696194c1a789bf0056484c04782a480f302fc03181ef04060274672825f00f21d84352908719f2023c001407983de01e4031820300f9027603c806303de080c04e82210d3619a403ec08f03de018c2b6809d069a0c5403e81c880f3053405f806303de080c2c281d50436353c6368ceb0006097c03c414d817e018c0f78585013a07541a782f103e2086c1398003004a0aec1dc83f70d6a33e203cc07900a2367a05fc787011f0d3c04780730575023e1cf8063813a018c04780bf1936104c72840bf811e06240f7834b069e011c21d91f319b635ac6c8825f017d023e047834f088d023e0e282c1029a018c04e834b069e096c907808e838b0b040c4834f23e613ac62e8c69057e001c48f41899b9e0b046e7814d00c602741a5834f18e210242078dbd1b82483c2f5844504b505360a681891b9d05360a68189869e0fe20a6c34b0ca607bc0ea89bf069e35ac035825f15120c648f98d9080c7062420c8d6b0876326c1a7834b241e38946e7806b08820a8c0318d0f1b6e05340e242a3831210646f78d6a829b05341514441831210641a7834b1ad6483c712843b193601ec6e7809d03de336c501867b0d4208846f78d0e8877024c02387aa8583024c02384eb03b106260f7834f00d6097c547843b08820b041a58259031110ee21d8440888f001c222c217004d1106160821d03de0d3c0ec806b0126096c93a42c1843a011c160806b04b607bc1a7927485830b0421dc4eb1b9d0b060f7825f234a0d2c1a784191b220c6458740bf858202fa20cc34f000e034220bc06700da00a21fcc007221d0fde0f7809d18a607220f8c1f1008e07620c4c1890545054e2f8837b0ac63c6a08fce9702a63fca03ac11f00e900062b583f70c721d840008d4887ef15ac1df85908757061c1d543d9800e14a21e9d23d0a5d0c1602383048317011c0c5436d8c360db21ddc3d309b90cce0b08047066506fe11181be8757105c83141ed844607b21b3c22308a10bfe22f844717d10aee4af85bf07550a46179894684f7118c0538d7d11d9098e00385ec84a3133c266857d075909263308725180109165d58467175907f60fe8f450ac63cb20fec5650ace40720fbc037043601d20e7c47f224e06420d8c0350aca01ac1048da516ea261a0d1c06b1431064e1808aa48303009469a413b84f619ac14a401380e634d400941078436)))) (q (q (ReplayFast.packedGroup 6 0x2346ec8223016e2a643728697084a0342025c5230a4208541cb8d250096084c01c90a883df07ec38c8df11a3e02340f78dd8811b1c1438a808c83df16c412985bf03dd094e2d885211bd6088c6d98159048f11fc23c9127084a04744ee41fb8e3237c468f87050e2a02346ec8025033242fa046c3e9081637aa02bc05718b2023438c8c76811b324429185210a3a325c259808d18fa0edc0f983cf036b15042188738811b324464b84b300ae316418385210a3a06d41e7873d0df607ec64e8377080e320c04687ec83f7324425981fa836b324425983c503f6327202bc057036a327202bc05719221bec39e8c97048e31dc290851d078a0f3a0dac05719221bec39e8c97048e31dc290851d04a5015e64b824718ee00cc02b84a50a4214740da873d1922096c64e825384be0f3a0dac25319061c1c6488c97048e31dc0198057094a03cc291852104b6130c64e85f704be0df42e4854118be0e540da86e50aea31f212fc24718ee015c25283b703f631f212dc3c50ac60df2129cc97048e31dc203801c848f493c1834057992e148428e8c91096a015c63b8033048e3274128c563078a29a41be4247860e0f6c648805718ee325c25a85230a3a07ec63e83b717de2f844b6832f0d7507ee18381d70776320c62f840703f60d7a027c3b903b2013a02bc45d060d015602b8055066508fe1dd8cc0847704e466e4203810a020c10141f38a46148428e83b709d21ce439e86670df607ca119c13919a508be1dd83e31c1608546a1422d983a27fc04b898c843f148c28e824f092630aa10ac5230a42252a03dc07b0a46147c2058fd103e10846290851d09d10666291851d033211bc2398c0d01322612101cd5707de37620fdc51f0a3a1bec3a3851283e7002c1cb41f18a3e1474205902c83df0b3403585230a4214742e08223023a2b9c2388aee83db10241f4871118c107ae2098e49076e382a0efc3c51c910776183830908260c720ecd0a51a3d072609c837e8387070c6a581c5a1a6443a0e1c06b0162147c28e843883670ee468f41af84ae11820d6c40900390666291851d08e611bc0128ae8832b148c29081fb0aa5063e1ed847e815304e405480928287050c06c4105844601b403381048313088c215805b0209060e08c81a70ae20412087c5b9021d05ce111817282f30b34136910e82ef029c0ce819b1219011e02383fc82eb011c0e14173808e0ada046c04701190596023831682c7011c1d0415d808e0b3a0adc0470a65053602382ee828b011c2014143808e0f9209fc04708d504ee023866e826f011c2da4129808e0e6208ec04704e9043e023823e801b011c00640dd808e0372086c047054d0346023828e8197011c3b140b7808e087a057c04703290276023818280f30094841405d80d62a34487828515a9007e023833f220a185411185f9003e15dc0ad401f862216da00ec01d00f2027200ec05d003e0844057806b00f2244455d81a1008e01ac03c8acb01a24674166826b20f609bc0c380b715b2032c0948aab044644bc23b85b3224e13f413a801d014e2b7c56e813715c9032e065805c821309ac0ee89be81bf0044010812e80f3017406880df021241fc06480cd0ba201e411183e704290426108801e819b004406640df80f2017416b805280f316fc06f80790b95032e10c801e80f3007c06880cb22ba0f8403c85d1015a017402180528197032c5c78953053216fc5cf40cb819604a44a485bf0239032e168813b0212032c17982f68213066c0ce895881970a8419a813501a209740358145021225644c0860b13fa242c8f1817302ea1bc437581d50c8e18f438786dd233a25ec18f8977043a163c20f878b04d610fc065810d10c5042609a8335028a0a84068825d00d6043c37886eb0e1e1b7418f91a7064208742c7864521a60b6c0ea878b04d609a40868187027e0a64084413f89fa3082087c2a1026a0cd40a2813f02ee043c0a686e30e1e05740a18661121616fc6144143803e07e4068825d177a478c0ea919d1762058c1a286590285058e2e285c7053a19b40ef415d8542455431f86450c7a0d5c16d8bbd176e16fc06881d5233a2ec400f81f904ba2eec2ca839307be1c241d9858908f2218c5dc414d85420cd409a80d1063e469c190821d0c7e19141ab82db176e07541358269021a464a0a2c2a101a2097403586d10d9a1b2c38786df0dd60c7c8d38321043a163c31f90d306ae2ec44ac8595028716fc5dd413f93fa0b745de8641120d04ee02e8313003d04a600f830d00b904765bc8299171104262ca8bb081bf27bc14d88e280bb007c06880df00ba001c10d81e70212091c068805d01be007c00391a300e634d403585bf09062b2c0d7861c8213017400f800700e603442df912f029611da082c047034e140a06fc05d003e0344107878b04aa4612066c02103650176066809d003e0344039806d046611e402e802104521ae436085d9042634d4191405d808e033400f807308f208cc068805d00ce088c082812b024a01b40fc81090a86037c0dd838304a2061c347835909d6084c580853b06b613e40d68f6d1f6a3f84820902b05d60dd2066c04700ba027400f80d10446434c066919d04520794036812b01bd02be039801e80bb027400f80d100ba14f4057811d12b22ee4039823308fe04a41b0863102fe0fca094c0d1176a) (q (ReplayFast.packedGroup 6 0x4410180091bc2088c85380bf197a01542a140bf805e379402b8df1077e347c383873d0a42147425a84e880af004402b85f7000e02bc01b802501ee070a057c0af04461082057c0af02e502de21080ab815e168204ac1390021015e003800905ea0044121875b0aba358468181951a6d00be017804ba1060042017c011008600241eb800b944a0bd2004c0090016493c16c400b8012002c6f240098016002425284a7095600bc38c8dea8013002c290851d00121cac381873b042a015c692804b09d1015e92780090e561c0c008908323ee0ecc68f831a809700441d983bf0a9637c2004c00b0022148c28f85212052122c24480090a920e74383873d04220efc09c8011197a008c5c98cdc805f004482a8cbc8017148c28f8521009612a41db800b09161224002802e8017148c290872b0e5a1c0c37d8395072e1504005404b809612b4724404b809640a4026c2330021012e3958703042a06cc00882d91a7a39341ed854a805f00242a28809072d00460268011029a012c05b8cd3005e0f141db8cdd03ae3302017c02f00ae012c00880b719ae104c05f851f17b100be00880b7017e00bc06e8cdc805f015c0258011016e335c2098cd3017e02ac0268095029a148c29083c5005e2f5466084a308462f8a05bc0b7017f013404a814d08e602fa05bc0ab009a02540a6804b0a46037405b8e491ca60f140278e0b08460ea492584a317c102de04a91270156012c02b851f0a42104c0aa89e713d6128c4f440ab809602ac05b80bb8972392205bc0ab0022334a017c04b0ac6015c01783b903b20dea055c01100f6012a026c0110096036c026807b896e12cc66b404d80ae02ac02683e90e021bdc38987030e2e1d1c06d8011009600bc08e837906be0ecc1db807b047e328a03dc07b045e02da026c0db0156004402580570a3e14747108cc50176055428a87470df61bd4026835f076e389c67f83bb1bed0476025805703da158c0088e5303e2337206dce1b00ae06b402540bb8022012c05d8cc4812b036c0a6804b00ae147404a811d08de051409189ed026e27820a2c14d00ae036c08e846f009614744be8971026f104c0ef85eb1ca5048e02b809700390476291851d13ea303404b8984812b147408e823d0246015c06d8094824742fc055411d81b6053402b851d08fe00942aa8ae081b700440b540bb896e386a008c011015604742fb80db21e6048c29e8011029a148c28e8c0d09fa061405d85f721e6192c93540bb830e148c28e8c0d087a132405d411d823a048a06dc1230022036a091c51f0a3a14f400880ab183d047600884f681b712fc27b40ab8096015c20484131c41014e8938784802300440a680570b6202ac25f80530332001c11180db0d2605740be842304f1036e02580570a42147406d8c1d17ee104c0ef8e5281b7053402b85230a4211c4893824680a705342d8804b06d6147c290851d217e014c34b8223084a0a2408e80db0a7a310206dc5210a3a476c27d817b216e2dac5c58ba105062f22055c5b1015617dc87982230cfe05148b740bf804a42fa055c14d0d2e10942d88223011305b404e4011829a41ac6a680ab0a3e1484008808923b6036c0ac8bf4811341ac6a6813701110046055814d20d6353409b80bf0022048c3f683648247147c290851d23b6036c211846d024504de291851f0a42147425f91db21163104616846d17e902ae6a6906b029a012c02b83b3026e12fc8458163015607aa09bc039017f17e405f412398ae310206dc5230a3e14848458c2c8113048c008808905a6036a091c5f920d643cc30f8123026e108c2684137826e0fea0b1c5230a3e476c22d8c0b02b3108c62b414d80960dac0ee801c816f342c03d8cfe809702dc85e804a816f02dc6f8804b076603760b986010446108405740b7809637941df8dd300ae02dc3a28701063a03b402d8deb076604ec1118479029a02740b18423099216ac6ec92031bc102de18e804b1bca0efc6e980ed0276012c6f283bf1ba6015c6f5831d0766147c28e8db308f2056421181fb0a2d023605780b70b4d012e06e81cf03de02341118057009608b465e8deb0dfa3794826836d096a17d403d86e51bb102361278057011a07bc0cc847a849f015c02580dd03de449c116ccbd0a4608b44e3824f13ca05546f5424f8a46094c12788e484a7148c04d8097004a244a116c01d0a3a08b4473824f81320094053422d8a3a026c0128554839f07bc04680570a4214740e7822d0a461484236824793e6302404b8982839f07bc0469127039d07be02580dd197a023402b85230a3e148428e81ef1bd605544ed89e113be1f544ec8471081637641f8824683f7102c6ec41efa24e012c28f851d086e2ff20e7c5210a3a093c2378c45131a0a645e440dda49e0232051d0451c01023602580570a3a008c0b5830902aa023429d89e0811b015c184853b02aa148c290851d13da27d43ef89ff08160c0c2d8867f2329012e046805703f6012c0f780a319ea1b1c12940a3839e012c0f7802d0146177c2f580dd0b76088c6f883730aca15a48448e3c8147073c02581ef1bd6028c6ec842308f1028e11e840b07d21c6c33e80a31b65094e12682ba839f148c28e806b15a62b3423881ce83f7015c1e8804a83df0f2c858404b8096034638c8dd28097012c046c7190639012e38c81ef0096) (ReplayFast.packedGroup 6 0x1684042912881470ed415d40959eaa09748ce908719fa3f4a047c0410006009401391c70a76416a046c21300a715dc029408b815e180455f40858bee02da034c157226d017e17f897280ab196c17e805480bb001c2d0405980ea07841374055920a259c17c894c80a714fc020404d80960134166804100aa084c02980071b1a09ac02e4055803a012c0268d351d82016402a8ec680b301348c28ecf00be177c026806b07a6007402580411a6a3b04757821b036201647618e29068e1cbc2158ec50812395c0c180b080bf0074025804d1a6a3b042308e5708263b3202ac40f0802395c8d98ec4809b010c01291f7009a3b040fc820500aa17ac0298ec7003a0aec2078075006e395a026c05f1d8e00948fb8ec1009a01a4109801d08020aec762807b819a2c02034c02500be3b1c8fb804d149e14ec310405f804a17ac23c855d004a467415d80539a6a3b04003804d1d8e014c02bc57501da02aa029cec3076e3b2a021cecf00a63b0c02183bd07723b1c9278ec08087009469a8ec100ae010c0d582bb02620a54089806700da4644202405780a63b0c76780250bbe06c415d808f1d5d014e02980251a2a0dfc2df804280a73b3c01280531d861604001821b1a6a0954760824d05760f1476540538aa23b3c01280531d5e34d476081b10bbe015629e804280a73b3c01283e304aa0e3c69a89350575013e111854f05f5013676083c11d95012e012804580e60102021c47f06b63b1a020c771008217ac3b88223059a0f343b882cd003a16e40208023008609cc035841d062a01142378dd107ae067a022c043062a01ac20e8771059a008c00682730446012c09490fb0d1e01ac8ce802b0089012e166802300d60034206919d021200ac30d857d008b283413d8e7c80871dc411182cd021d01063b880ef04e500fe0bd83ec80670114006810a805f081c16491e0804716fc0114029846e1772011c00d016100561ae88dc801b00a401181a7005e00cc006803f024e01a2006d1010116005416a800c8067069c0199101026100ce0178023024a0c12017c1a70052008c831816921da04f4655800c805300a48349063020900a60d380290202057c0174005800a19da017c175024a0432014c08b22020412011c22300460524017806d0052086c02c84f1034e0d9c09c8166805f00a401182d70446449c00e85bf0b7a00941aa802708fe2a9c1d283c301b20b541d5819704d100a60d382d7224e16fc012825908fe00740a090690285008e16b83a68023001c11a400d8ee2435c139400b804a11fa004c5b907b1001600580051c92002400282d9003a00140088407051a386a004c00500123812005c0050012004470282d9009a3792002c00d004600440028d1100520102002c005001612dc01985210a3a0942014c00d0046004412c8d10801b00340088029010a1fb40118005001612dc01740298046001400584b7005200be18d83c50c5900a60118011006e0034002800b096e30f40fc802f078a389c1218d6d07de01ac059871a8047004401b800d000a03cc2bc859304320dfc1098cfd233a14740038930801b00240218da100460ecc008800b078a38442a58d2b044600dc00284b70402012c033821719f6159c164822121fe1a640698701005214d4041800c8097002402180230022002c1e28e1105c6088c01b800501e6139413e404380460ecc004800b078a384417182190c6e16a42f4808c80470024002800b096e008c0178cfa80470024002800b096e148428e8e131b72368416384e90e7e1a1c07c8e0a801b35741f78df68017001400480110016374c021908307120ecc25d80a280170014008800b063a003401b8c3d03f201ac011871b0db61a8c0258cf50776384c6d98df11b360b1c1a886290615012e0fc80311b4a07046f882c90432366a011c31d0022088c01b8203022a429c893818908ed003600583d10639002e00280110086013402583b3208a002a002c009002200140068023197a3304026c3cb210500360958005009a0044111804f00a6057c00683e680a7004484c804f802201fc04280810196487c291851f0a42147427c8c2d131631048be8c4305322f1a026c00901a1001600880050bee013425f90f3009e06ac02a8011007e12fc11180e500a600a202ac07f0102032a027c011097e039402a804f02c2414a02ac011044603945b9803f001201fc0638029043e017c2598e0a809f004401f804f0102057c056404f897e17dc06590f2809b002466080230022147401b83d1187a013466e8cfd0b2608642a5919d06fe17ac498404d80f60f142b18023001233041e885210a3a13a4017873d19461d9470983e31966218465440058a3e148428e8095199a12a40278cdd078a0134274800508ae1ce2027c023001233041e885750b263dbc63d402f8a421474017404d8a42147425484e90a3e148439c873d0e521bec244854506f900be53485c88013015c0088009005e08ea004c0090366199c3b0856b009a00bc0278055012a32cc314820d23b901560088e130272328a027c0090366199c3b086f70ad601341db802f0b9212cc02a804f025a335a02ac62904164772027c02f002204e4659404d809a00be0048057005e393405d804e805f002429185210a3a0edc25b84e9036a07ca004c02f1bd600bc6f280571be20efc68f87050e2a))) (q (q (ReplayFast.packedGroup 6 0xfe403dc04100ae156202ac055161a10a402a8b968097104403d804a80ff278c470829913a501ee03f8411033e16c403d853d08fd01fe208819f0b6201ec21384230bbe17ac30e807f1cf63f0c7e780811e26123410480fd1c7901fe2f585df0b6201ec213842300fe02061f1907f057501fe03f84131cc239f40d88e8680ff3c647ea81b11fdd01ee01282408097012c03cc53d08ed01de07181bb02ca1b0202bc0c500f2015c0038313153a015c11185b900f2004c2f3808880af01dc03d802500ad01ee1b4805700ef01dc6c6807f066201ea03fc0771b1a45e40bc407b838a11e203cc069008201de012836880eb001c02f4071800e01cc045405f8a7a017c00680b1004a022a02fc05f00e2167c0454071831e017c109801d23ee036485f802500f6285449882bb09ce027a02fc05f0115016e03a8a3500b601c4539807714f614f453f84d50a1a240c0cd8a4b223e01ac19c874d142e1a2401390db0266456a02dc07114e601dc53d853d14fe13542868a3d146a03d402d8a4a80ef14f4481819b00e229cc53f850d146a01dc03c8043219a292a03cc903033601c45398a7f0a1a01dc51a8f6f00e229cc07a850d149601ac02d8a17147a0ffc013407794fe04640388a73120613842718a59008620cc309817114da074c525809d071602f433185c312f101c6020802514ce28d403b8071149501de51a853d14fe23d4006899b168a292a03ac00d133501c618086050085016e88c90c7223d005607d801511d101564918b1105022552014d18f045200a200fc01f0a7a2bda00fcac700aa007c0c98afa803f015400f8aad05e62a9202ac055001a49b4053405580b6015457884db008a2b5202ac0551549016e0388aa480ab14b4887805b00aa2f4a038cd2700ab003402a40698b7e010202fc0250081015619c8337014d003e007811a805f01ac0174033897e00ca027c30d009d011e02a891d013623aa021c9950b7e068a018cd23006100f61ac82ba806300c4058802501b900c603a803100ee429c040807f010602c411e89d1044607e40de80250272011c0218fcf03ee3f04165805f178200f430e8fe9049a0d1c2c0806900e21932018c031076601dc2b2858500ea07e405890a7027208f4041807f0102011c026861d007a002c79a83c50d323f147bc90710ebe0974853808100fe274402380830162088c0de81f7068e16048fa806904ee01c60e4814f088611fa02fc07101d100c6853808100fe011c02f81bd0b0a429c03f80830162009409c80430576435c869824d07c211e4282803080bf429c03f8083016210fc00e85e1004a0aec83c90d700bd01de03c80b080eb02c48538025054901c600584b70099005e88782cd0072003400b810b0d7216cc0384017801a0104887801703c6054451d801d086a457c03580a701c20ca42438103122a14441c0831309b1005e1668039002e038c11c407180820b3401c82230206005c0f3865e806b24ec1488956805b01c401a802d1d2d01c63418f2c80c72d3c03187d680af010402b83131311016e21f8455193e114a02bc041086a0c34035805700b60bc40068045014e05dc279845509ce14e43a787570ef21bcc4838aa9158e161c050405b80d60ad202bc65d0cb22b1a000c4c50001012602b804880b315ac31c4031a00201648018f231ff23eec02d82c900621d2202dd0031e46082c7dd40599f7618a4801405780e60742019c0e50065015604b8099014d01464ba8c0505322eba01ec00b16fa149c1e38fce80570104012802b007a17441b4403d805601040128075007a0e9a015c041004a016402080251a6a01042ec823704460e142e88041004a0a54102802b0c961e04001919d132a014402a876d0532290c2f1873280a317440208025052a0814001816f0ba2010401291ae8017015c927800b0082016c02b80850aba3f2c00580771e2e00d40fc806b06c61a843428051076601c40a98feb05d2101c6788fd880a3015c042800b08c20142042cfcb0016016c03b8f17036e015c2ef80071fda06c47e9858102b60d1a03bc03b0169016e02b805b1e2e3d5400581db0082086c1ea80071f96088434c86a5012a443a02dc00b2309015e0058057230a3c5a02bc00b037a010402d8fcb00ae023c0fc806b0cc9016e00580451fbe14ec02d800b0149016e03b85cf00b63f7c00580cf1d0640ec2b0407780d6002c29e80911fbd016e0428fed1fbe002c03582cd0bc2098c48d405786d63f7c00584af081e46cc741400b803a06042508fcb01523ef412b8f7b00ae3c5c0058025214e274469185df0b76001c09c807703ee3f647f685f3009a16b40d882cb17820aa47e98fe51f3e160440c4057804a096469a805189420072005c00b011a0ecc69a8fcb011e11e400e80510c3a016c2118fd908123a0c12c81f7039244da028c08d076634d47e5801d06e20dbc0478479047a157402b8f551fa601442b7919d0ed6009c10b8f1707ea2c1c0d784a0811f3f7c0428526811b007404681811f9502361b584a1004a08f412c825702723c5c7bd8fbd009a192415d869904ba434c838875f1a963f62005c00b1fbe00941ad4085810a47dc7e540859fbe001c0468f55011e07e410b8f1704421a643528095221e001c0468fdf011e07e47aa82171e2e088434c86a5012a088c01280a31fa615d42c9835b000e) (ReplayFast.packedGroup 6 0x2c10d4009800e009a001c007004e015c00d8003233a16dc0cb40038a7a001c0208003004a11f2001c0030036001c004800e803700ac00380528033088c0314017844601f200ac2230241004e11185288017002c27580571b2a461400380130076024c1f1834904de00fc002891f002a0ec40048611074606fc0d4833500a9002e3c3805700260d2401f803b07c6461400380050032285400b837f169e24c42c684e70015005e1f1803b0026015c01f83490f0e461400c800704460d5400b4019844611d4066811501e2105a00bc58d044a002a009d0b122be00142758223002614f4003813f04cd004e86a8067216200cc00681390076042c0108223000e14f424e801d08fe07fa000c00700be3aa40098001004a3a941e28004802700041b5801d217e0362000ce97009239a400b8e591d4a015c7408ea7059212d40098000802f1c6474b40139d2e035c06a80131d4639dc74b86b304950006000806b0171004e06980d70abe3a8a003c0130b9e02742df80410b72088c1328007002611bc2f580570b7e052c8c28106800f001c68980138b7e01040398005002e0ecc00980071a6a0d6200bc3b300f1004e00985bf0089004e030813a801f0d641ee800480130a1c69a4005800a00240344005801e255c00982451756001400d81cd0d6e015c0288b770576002c28d87370c6200bc5c682b305423e74006847d00fe141409a80288027001400d86b700a2003c27982bb224e01fc009918d1421004e89381cd16ee2e3428282a1026a00a45084005801a003c00b8b8d0026075400d8b770686255c15d807f033604d400c800505422d1a00cc29509e60aec00981e70456088c1c24005849a434c0b88ba5175202f43068111000a0b8200bc2bb09e60a5400981e5044601b40a3915a80270a5418984f300260aec11182370a51004e15d84f3046e088c25e8294801f13cc14a82bb001e005c1138012802f005c0118973001e1adc14a82bb12a20cb400c824d061e251c01a86610dde1b3c298817112dd006600b8951043a006c4a380350032008e0d2819d12e2449c47040198d6e0a841968022802f003c35b82950576068414c802f0032005c10e8d17065a2dfc17982a10047003403f87730dba1bac29e8248802f1adc017801905320684007829505760934869830f17d22dfc05e82f3002e2dfc15081350061004e187802c801f0aec14a8013001e13ca009c0230532068435b805106020a540fc82bb04ba2dfc0178019065a0a8448586ef0dd6003402b86cf0dba01fc8f185310ee6004c384821d049a3e6a011c4f30576006c011802da2b605ec0c384690edd008e028801b128e1adc18088170576254419682a1001a015c03f8907026a07d401481110a7a25bc23e905b0ab63e7200dc29509e60aec111802d0046017c8d14017801a278a009c29f05320ab45bf881700a20aec11186b7215e0ce4483802f0dde006415982b10d9e04d429885510aae006c073802917f20eb4269400f8446078c18682e7019a08dc011800f002e004a018c28b02e22fe2017c2bb09e6089c14a8057231e03ac3b7402d861a0a52002c6cf000900a68ce90d303aa087437080c280332e3414c8b988027002415d80130626088c02f821b03ce0e12009c0190432004a00cc0090032017c10d40198012003403f86b70576088c0f181e7039a013407a865f0d79004e02b801d001213cc15d8223002600640148d35009500a60068223244e00dc20d812e8047072c0f18028803307340f18117046e0bb2009c0090d7a007400684f3057634e41c181cd0096346c09c80310461002603582230b7e00340098023014e2b3c02b800907d600740c885111d0900060008e55000247dc02b806e802f00e40dd400180ea005c2df901d0002005c017803d0032015c0128fc7049a09547f98f2d03fa00b401282c506a22d1c1068587038d006602b802f203a00f474b825d1f8e00647968dc706a23fca00ccfc71fe60d4400c8b4c807b00bc0008017004a15ca017c0571f8e00bc7f9891f00330b1c00c8ed2805f015c7968fc71fe60b1448f4001805e001c01e8001004d00f600080170086001c012803c8087010c7e38001123e00bc10b8f2d058a3fca017c001005d010e0008219005f0d641ee82ba8003015c0178787000100be00b800104b2402c12e800100323b4c0fc8fc700d6083c7b090870d561b9c7f9811f06a20b1c1a04001a38e0974805822300d63cb4017804303f2019c02d901d03fa0d6402b8fc700b23b4c0c585432032405c314800080b3407400b806b06a61a64838805880b701c4021405984ae352c7c5875f2021010e0178017004a0cec015402f80ae01647968fc7040e00bc021801700b60094889802a80b7020480e402f9e5a3f1c103802d00d601c480e8081005d01667968fc7040e00b40358623005e01c48e3806b1e5a00b47e382070c4600bc02c806b1e5a00b47e382070c4600bc805800702e2016c1c682990901016600b802500e2001c14a402fa01640741ac8058802f0104017820f00f601dc16685ed002d0206314901880f7015c7e38f2d1da60b2421a8077059a17b203bc041042600be02082cd00f6085c040826b04de05fc0c680c9010e08648ce825d04463cb47b081f91f8e33f480590870d561a943618699005e3b4c01c80770a863e9c06090168103)) (q (ReplayFast.packedGroup 3 0x34004835b08fe0044058801d00d60014000801f0aaa45d4023400980ae0024009800b0006001c23f84850c2644dc00786050865004e00b80098082000e02b8009000616f403880128013009400380150b52001c23f800900090056012805700360064012800708fe001403a806d070e0d64714913700ca16048fa864d004209fc06f85b30372126400a40218bb6098200cc025000a008c0128007003211fc004c2c3001203fc0154019804a001c23f8057004a008c00581e9009e01b469c8387004a015c1ac83af091e425c010801880470094003805d009e16a2010c025000e38a413b881908fe0c9200dc0750017) (ReplayFast.packedGroup 0 0xa7a000c0228003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26292 : (runProg 6 (evenMask 217) (s26292,get4 s26292 0) p26292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h24 h68 h72 h76 h88 h90 h96 h102 h108 h118 h122 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u118 (R u113 Z2572 113) 118) 122)
  have u54 := (R u118 Z2753 118)
  have u58 := (R u122 Z2965 122)
  have u62 := (R u126 Z3177 126)
  have u125 := (R u126 (R u122 (R u118 Z3208 118) 122) 126)
  have u128 := (R u126 (R u122 (R u118 Z3214 118) 122) 126)
  have u110 := (R u126 (R u122 (R u118 Z3220 118) 122) 126)
  have u94 := (R u126 (R u122 (R u118 Z3221 118) 122) 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26292 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4254,(R (R Z7713 u94 94) u108 108),(R u1 Z3 1)⟩,⟨(R u24 Z975 24),Z5183,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1925,Z5783,Z1925,Z1925⟩,⟨(R u126 (R u122 Z2992 122) 126),Z6579,(R u126 (R u122 Z2992 122) 126),(R u126 (R u122 Z2992 122) 126)⟩⟩,⟨⟨(R u65 Z225 65),Z4564,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1190 24),Z5308,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨Z3412,Z6975,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z486 76),(R Z4780 u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1407,(R (R Z5420 u90 90) u96 96),Z1407,Z1407⟩,⟨Z2350,Z6204,Z2350,Z2350⟩,⟨Z3642,Z7192,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4874 u72 72) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1753,Z5615,Z1753,Z1753⟩,⟨(R u113 Z2636 113),Z6422,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3866,(R Z7436 u94 94),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4326 u96 96),(R Z7755 u110 110),(R u65 Z28 65)⟩,⟨Z1038,(R Z5213 u102 102),Z1038,Z1038⟩,⟨Z2002,(R Z5808 u102 102),Z2002,Z2002⟩,⟨Z3068,(R Z6615 u110 110),Z3068,Z3068⟩⟩,⟨⟨Z271,(R Z4612 u102 102),Z271,Z271⟩,⟨Z1236,(R Z5330 u90 90),Z1236,Z1236⟩,⟨Z2134,Z6102,Z2134,Z2134⟩,⟨Z3495,(R Z7012 u110 110),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z556 79),(R Z4800 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,(R Z5462 u96 96),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6252 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3683,(R Z7240 u94 94),Z3683,Z3683⟩⟩,⟨⟨(R u15 Z766 15),Z5075,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1797,Z5694,Z1797,Z1797⟩,⟨(R Z2694 u114 114),Z6459,(R Z2694 u114 114),(R Z2694 u114 114)⟩,⟨(R Z3998 u72 72),(R Z7581 u94 94),(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4396 u90 90),(R Z7819 u110 110),(R u65 Z67 65)⟩,⟨(R u24 Z1078 24),(R (R Z5259 u96 96) u102 102),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2031,Z5853,Z2031,Z2031⟩,⟨(R u63 Z3233 63),(R Z6656 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4680,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1294,(R Z5367 u96 96),Z1294,Z1294⟩,⟨(R u122 Z2182 122),Z6135,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3555,Z7108,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4823 u72 72) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1526 u62 62),(R (R Z5523 u90 90) u102 102),(R Z1526 u62 62),(R Z1526 u62 62)⟩,⟨(R u49 Z2509 49),(R Z6278 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3735,Z7269,Z3735,Z3735⟩⟩,⟨⟨Z885,(R Z5105 u90 90),Z885,Z885⟩,⟨Z1829,(R Z5729 u96 96),Z1829,Z1829⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),(R Z6506 u94 94),(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩,⟨(R Z4036 u72 72),(R Z7640 u94 94),(R Z4036 u72 72),(R Z4036 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4514 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1155,(R Z5279 u102 102),Z1155,Z1155⟩,⟨Z2047,Z6036,Z2047,Z2047⟩,⟨(R u63 Z3273 63),Z6905,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4758 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1367,(R Z5386 u102 102),Z1367,Z1367⟩,⟨Z2253,Z6170,Z2253,Z2253⟩,⟨Z3593,(R Z7153 u108 108),Z3593,Z3593⟩⟩,⟨⟨Z708,(R (R Z4854 u72 72) u96 96),Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5556 u90 90) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R u113 Z2540 113) u114 114),Z6327,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3793,Z7355,Z3793,Z3793⟩⟩,⟨⟨Z941,Z5153,Z941,Z941⟩,⟨Z1873,Z5761,Z1873,Z1873⟩,⟨(R u24 Z2878 24),Z6547,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z4176,(R Z7669 u110 110),Z4176,Z4176⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4272 u96 96),(R (R Z7724 u94 94) u108 108),(R u1 Z9 1)⟩,⟨(R u24 Z983 24),Z5195,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1931,(R Z5790 u102 102),Z1931,Z1931⟩,⟨(R u63 Z3024 63),(R Z6586 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4576,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1194 24),Z5315,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2104,Z6076,Z2104,Z2104⟩,⟨Z3452,(R Z6982 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4785 u72 72) u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1418 u12 12),(R Z5432 u96 96),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2357,(R Z6216 u108 108),Z2357,Z2357⟩,⟨Z3649,Z7199,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z749 79),(R Z4886 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5622 u102 102),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2667,(R Z6430 u108 108),Z2667,Z2667⟩,⟨Z3881,(R Z7441 u94 94),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4334 u102 102),(R Z7777 u108 108),(R u65 Z34 65)⟩,⟨Z1052,(R (R Z5224 u90 90) u96 96),Z1052,Z1052⟩,⟨Z2009,(R Z5814 u102 102),Z2009,Z2009⟩,⟨Z3091,Z6620,Z3091,Z3091⟩⟩,⟨⟨Z290,Z4636,Z290,Z290⟩,⟨Z1260,(R Z5341 u96 96),Z1260,Z1260⟩,⟨Z2138,Z6107,Z2138,Z2138⟩,⟨Z3501,Z7019,Z3501,Z3501⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R (R Z4804 u72 72) u102 102),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5478 u102 102),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6258,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3697,(R Z7245 u94 94),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z788 79),Z5082,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1812,(R Z5711 u96 96),Z1812,Z1812⟩,⟨(R Z2699 u114 114),Z6468,(R Z2699 u114 114),(R Z2699 u114 114)⟩,⟨(R (R Z4008 u72 72) u96 96),(R Z7592 u108 108),(R (R Z4008 u72 72) u96 96),(R (R Z4008 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4426 u96 96),(R Z7834 u108 108),(R u65 Z71 65)⟩,⟨Z1084,(R Z5264 u96 96),Z1084,Z1084⟩,⟨Z2035,Z5890,Z2035,Z2035⟩,⟨(R u63 Z3247 63),(R (R Z6675 u108 108) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4694,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1302,(R Z5371 u96 96),Z1302,Z1302⟩,⟨Z2229,Z6143,Z2229,Z2229⟩,⟨Z3566,Z7112,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4829 u72 72) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5533 u90 90) u96 96) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),Z6284,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3756,(R Z7279 u110 110),Z3756,Z3756⟩⟩,⟨⟨Z889,(R Z5116 u96 96),Z889,Z889⟩,⟨(R Z1843 u4 4),(R Z5739 u96 96),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u63 Z2826 63),(R (R Z6518 u94 94) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z4126,Z7646,Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),(R Z4522 u96 96),(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R Z1176 u88 88),Z5286,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2053,Z6050,Z2053,Z2053⟩,⟨Z3320,Z6910,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z447 65),(R Z4765 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,Z5393,Z1389,Z1389⟩,⟨(R Z2264 u12 12),Z6184,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3613,Z7173,Z3613,Z3613⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R (R Z4859 u72 72) u102 102),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5572 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,(R Z6336 u110 110),Z2594,Z2594⟩,⟨Z3800,(R Z7372 u108 108),Z3800,Z3800⟩⟩,⟨⟨Z951,(R Z5159 u102 102),Z951,Z951⟩,⟨Z1893,Z5765,Z1893,Z1893⟩,⟨Z2891,(R Z6554 u110 110),Z2891,Z2891⟩,⟨Z4194,Z7675,Z4194,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4284,Z7741,(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),Z5200,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1939,(R Z5796 u102 102),Z1939,Z1939⟩,⟨(R u127 Z3049 127),Z6591,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z244,(R Z4592 u102 102),Z244,Z244⟩,⟨(R u24 Z1198 24),Z5319,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2109,(R Z6083 u108 108),Z2109,Z2109⟩,⟨Z3462,(R (R Z6987 u94 94) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4790 u72 72) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1430 76),Z5451,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2366,Z6223,Z2366,Z2366⟩,⟨Z3661,(R Z7227 u94 94),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z753 79),(R Z4894 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1774,(R Z5656 u96 96),Z1774,Z1774⟩,⟨Z2671,Z6438,Z2671,Z2671⟩,⟨(R Z3980 u72 72),(R Z7463 u108 108),(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4352,(R (R Z7787 u108 108) u110 110),(R u1 Z43 1)⟩,⟨Z1063,(R Z5229 u90 90),Z1063,Z1063⟩,⟨Z2019,Z5825,Z2019,Z2019⟩,⟨(R Z3097 u58 58),(R Z6636 u108 108),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4652,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1282 u90 90),(R Z5352 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2145,Z6118,Z2145,Z2145⟩,⟨Z3517,Z7046,Z3517,Z3517⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4809 u72 72),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1503,Z5506,Z1503,Z1503⟩,⟨Z2475,Z6266,Z2475,Z2475⟩,⟨Z3719,(R Z7252 u108 108),Z3719,Z3719⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5088 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,(R (R Z5717 u96 96) u102 102),Z1817,Z1817⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6494 u94 94),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨(R (R Z4016 u72 72) u102 102),Z7605,(R (R Z4016 u72 72) u102 102),(R (R Z4016 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4456,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1093,Z5269,Z1093,Z1093⟩,⟨Z2039,Z5915,Z2039,Z2039⟩,⟨(R u127 Z3260 127),(R Z6690 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z375 u4 4),Z4710,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1341,Z5376,Z1341,Z1341⟩,⟨(R Z2240 u108 108),(R Z6150 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3578,(R (R Z7123 u94 94) u108 108),Z3578,Z3578⟩⟩,⟨⟨Z684,(R Z4839 u72 72),Z684,Z684⟩,⟨(R u24 Z1617 24),(R (R Z5542 u90 90) u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2531 113),(R Z6306 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3761,(R Z7302 u108 108),Z3761,Z3761⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z5135,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u68 Z1851 68),(R Z5750 u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u127 Z2841 127),(R Z6524 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨(R Z4146 u96 96),Z7653,(R Z4146 u96 96),(R Z4146 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),(R Z4536 u96 96),(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1181,Z5294,Z1181,Z1181⟩,⟨Z2064,(R Z6058 u94 94),Z2064,Z2064⟩,⟨Z3326,Z6929,Z3326,Z3326⟩⟩,⟨⟨Z455,(R (R Z4770 u72 72) u90 90),Z455,Z455⟩,⟨Z1394,Z5405,Z1394,Z1394⟩,⟨Z2304,(R Z6192 u94 94),Z2304,Z2304⟩,⟨Z3618,Z7179,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z728 15),(R Z4864 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1725,(R Z5578 u90 90),Z1725,Z1725⟩,⟨(R u113 Z2621 113),(R Z6406 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3830,(R Z7383 u108 108),Z3830,Z3830⟩⟩,⟨⟨Z965,(R Z5163 u102 102),Z965,Z965⟩,⟨Z1911,Z5771,Z1911,Z1911⟩,⟨(R u49 Z2926 49),Z6559,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z4216,(R Z7688 u94 94),Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4300,(R Z7749 u108 108),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),Z5206,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1983,(R Z5800 u102 102),Z1983,Z1983⟩,⟨(R u127 Z3057 127),Z6608,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z263,(R Z4604 u102 102),Z263,Z263⟩,⟨(R u24 Z1202 24),Z5324,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2125,(R Z6088 u110 110),Z2125,Z2125⟩,⟨Z3488,(R Z6996 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4795 u72 72),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1452,(R Z5457 u96 96),Z1452,Z1452⟩,⟨(R Z2373 u62 62),Z6244,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨Z3668,(R Z7234 u110 110),Z3668,Z3668⟩⟩,⟨⟨Z758,(R Z5064 u102 102),Z758,Z758⟩,⟨Z1788,Z5669,Z1788,Z1788⟩,⟨Z2690,Z6454,Z2690,Z2690⟩,⟨(R Z3988 u72 72),Z7568,(R Z3988 u72 72),(R Z3988 u72 72)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4378 u90 90) u96 96),(R Z7803 u108 108),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1074,Z5244,Z1074,Z1074⟩,⟨Z2027,Z5839,Z2027,Z2027⟩,⟨(R (R Z3122 u108 108) u128 128),Z6642,(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z305 15),Z4664,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1289,(R Z5363 u96 96),Z1289,Z1289⟩,⟨Z2154,(R Z6128 u94 94),Z2154,Z2154⟩,⟨Z3538,Z7065,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4815 u72 72) u90 90) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1512,(R (R Z5512 u90 90) u102 102),Z1512,Z1512⟩,⟨Z2479,Z6272,Z2479,Z2479⟩,⟨Z3725,(R Z7261 u110 110),Z3725,Z3725⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5099,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1821,(R (R Z5721 u96 96) u102 102),Z1821,Z1821⟩,⟨(R u126 (R u118 Z2781 118) 126),(R Z6499 u94 94),(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩,⟨(R Z4028 u72 72),(R Z7619 u110 110),(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4472 u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u118 Z1121 118),Z5274,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2043,Z6031,Z2043,Z2043⟩,⟨(R u63 Z3269 63),Z6894,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4751 u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1356,(R Z5382 u102 102),Z1356,Z1356⟩,⟨Z2245,(R Z6156 u110 110),Z2245,Z2245⟩,⟨Z3585,(R Z7133 u110 110),Z3585,Z3585⟩⟩,⟨⟨Z691,(R (R (R Z4850 u72 72) u96 96) u102 102),Z691,Z691⟩,⟨Z1659,(R (R Z5552 u90 90) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2535 113),Z6312,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3765,(R Z7346 u94 94),Z3765,Z3765⟩⟩,⟨⟨Z935,(R Z5148 u102 102),Z935,Z935⟩,⟨(R u68 Z1860 68),(R Z5756 u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u127 Z2850 127),Z6539,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨(R Z4156 u102 102),(R Z7662 u108 108),(R Z4156 u102 102),(R Z4156 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4544 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1186 24),Z5299,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R (R Z2079 u72 72) u102 102),Z6064,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z3372,(R Z6971 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4775 u72 72) u102 102),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1399,Z5413,Z1399,Z1399⟩,⟨(R Z2343 u110 110),Z6198,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3633,(R Z7184 u110 110),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4870 u72 72) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1734,(R (R Z5599 u96 96) u102 102),Z1734,Z1734⟩,⟨(R u113 Z2632 113),Z6412,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3860,Z7424,Z3860,Z3860⟩⟩,⟨⟨Z970,Z5173,Z970,Z970⟩,⟨(R Z1919 u102 102),Z5776,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6572,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,⟨Z4240,(R Z7698 u94 94),Z4240,Z4240⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4256,(R Z7715 u94 94),(R u1 Z4 1)⟩,⟨(R u24 Z977 24),Z5185,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1926,Z5784,Z1926,Z1926⟩,⟨(R u126 (R u122 Z2997 122) 126),Z6580,(R u126 (R u122 Z2997 122) 126),(R u126 (R u122 Z2997 122) 126)⟩⟩,⟨⟨(R u65 Z226 65),Z4568,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1191 24),Z5310,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2084,Z6071,Z2084,Z2084⟩,⟨Z3417,(R Z6977 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z489 76),(R Z4781 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1409,(R Z5424 u90 90),Z1409,Z1409⟩,⟨Z2352,Z6211,Z2352,Z2352⟩,⟨Z3644,Z7193,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z746 79),(R Z4877 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5618 u102 102),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2645,Z6424,Z2645,Z2645⟩,⟨Z3868,(R Z7437 u94 94),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4328 u96 96),(R (R Z7759 u108 108) u110 110),(R u65 Z29 65)⟩,⟨Z1046,Z5215,Z1046,Z1046⟩,⟨Z2004,(R Z5809 u102 102),Z2004,Z2004⟩,⟨Z3071,(R Z6616 u110 110),Z3071,Z3071⟩⟩,⟨⟨Z272,Z4624,Z272,Z272⟩,⟨Z1242,(R (R Z5331 u90 90) u102 102),Z1242,Z1242⟩,⟨Z2135,Z6103,Z2135,Z2135⟩,⟨Z3496,Z7016,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z557 79),(R Z4801 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,Z5470,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6254,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3684,(R Z7241 u94 94),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z767 15),(R Z5077 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1799,(R (R Z5708 u96 96) u102 102),Z1799,Z1799⟩,⟨(R Z2695 u114 114),Z6460,(R Z2695 u114 114),(R Z2695 u114 114)⟩,⟨(R Z4000 u72 72),(R (R Z7584 u94 94) u110 110),(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4400 u90 90),(R (R Z7823 u108 108) u110 110),(R u65 Z68 65)⟩,⟨(R u24 Z1079 24),(R Z5260 u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2032,Z5854,Z2032,Z2032⟩,⟨(R u63 Z3234 63),(R Z6660 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4682,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1296,(R Z5368 u96 96),Z1296,Z1296⟩,⟨(R (R Z2184 u108 108) u110 110),Z6136,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z3559,Z7109,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4824 u72 72) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5525 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2510 49),(R Z6279 u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3738,(R Z7273 u108 108),Z3738,Z3738⟩⟩,⟨⟨Z886,(R (R Z5106 u90 90) u102 102),Z886,Z886⟩,⟨Z1830,(R Z5735 u96 96),Z1830,Z1830⟩,⟨Z2806,(R Z6512 u94 94),Z2806,Z2806⟩,⟨(R Z4038 u72 72),Z7643,(R Z4038 u72 72),(R Z4038 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4516 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R Z5280 u102 102),Z1167,Z1167⟩,⟨Z2048,Z6038,Z2048,Z2048⟩,⟨(R u63 Z3274 63),(R Z6906 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4759 u72 72) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R Z5387 u102 102),Z1369,Z1369⟩,⟨Z2254,Z6172,Z2254,Z2254⟩,⟨Z3595,(R Z7158 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4855 u72 72) u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5561 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),Z6328,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3794,(R Z7357 u108 108),Z3794,Z3794⟩⟩,⟨⟨Z948,Z5154,Z948,Z948⟩,⟨Z1874,Z5762,Z1874,Z1874⟩,⟨(R Z2880 u54 54),Z6548,(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z4178,Z7670,Z4178,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4274,Z7734,(R u1 Z10 1)⟩,⟨Z985,(R Z5197 u96 96),Z985,Z985⟩,⟨Z1933,(R Z5791 u102 102),Z1933,Z1933⟩,⟨(R u63 Z3025 63),(R Z6587 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4578,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1195 24),(R Z5316 u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2105,Z6078,Z2105,Z2105⟩,⟨Z3456,(R Z6983 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R Z510 u90 90),(R Z4786 u72 72),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1420 u12 12),Z5440,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2359,(R Z6219 u110 110),Z2359,Z2359⟩,⟨Z3654,Z7215,Z3654,Z3654⟩⟩,⟨⟨(R u79 Z750 79),(R Z4889 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,Z5639,Z1765,Z1765⟩,⟨Z2668,(R Z6432 u108 108),Z2668,Z2668⟩,⟨Z3885,Z7446,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4336 u102 102),(R Z7778 u110 110),(R u1 Z40 1)⟩,⟨Z1053,(R Z5225 u90 90),Z1053,Z1053⟩,⟨Z2010,Z5819,Z2010,Z2010⟩,⟨(R Z3094 u58 58),Z6631,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R Z294 u72 72),Z4638,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1273,(R Z5343 u102 102),Z1273,Z1273⟩,⟨Z2140,Z6108,Z2140,Z2140⟩,⟨Z3503,(R (R Z7027 u108 108) u110 110),Z3503,Z3503⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z4805 u72 72),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5491,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6259,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3699,Z7248,Z3699,Z3699⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5084,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1813,(R Z5713 u96 96),Z1813,Z1813⟩,⟨Z2700,Z6472,Z2700,Z2700⟩,⟨(R Z4010 u72 72),Z7598,(R Z4010 u72 72),(R Z4010 u72 72)⟩⟩⟩,⟨⟨⟨Z88,Z4432,(R (R Z7843 u108 108) u110 110),Z88⟩,⟨(R u24 Z1087 24),(R Z5265 u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2036,Z5902,Z2036,Z2036⟩,⟨(R u127 Z3257 127),(R (R Z6676 u108 108) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4696,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1305,(R Z5373 u102 102),Z1305,Z1305⟩,⟨(R Z2236 u108 108),Z6144,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3572,(R Z7113 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z660 79),(R Z4835 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5535 u90 90) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),Z6298,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3758,(R (R Z7283 u108 108) u110 110),Z3758,Z3758⟩⟩,⟨⟨Z902,(R Z5118 u102 102),Z902,Z902⟩,⟨Z1845,(R Z5740 u96 96),Z1845,Z1845⟩,⟨(R u127 Z2834 127),(R (R Z6519 u94 94) u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z4128,(R Z7647 u108 108),Z4128,Z4128⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),(R Z4524 u96 96),(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R Z1177 u88 88),Z5288,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2056,Z6052,Z2056,Z2056⟩,⟨Z3323,(R Z6912 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z449 65),(R Z4766 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,Z5394,Z1390,Z1390⟩,⟨(R Z2266 u12 12),Z6186,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3614,Z7176,Z3614,Z3614⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z4860 u72 72),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z1712,(R Z5573 u90 90),Z1712,Z1712⟩,⟨(R u49 Z2597 49),Z6338,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3823,Z7374,Z3823,Z3823⟩⟩,⟨⟨Z952,(R Z5160 u102 102),Z952,Z952⟩,⟨Z1894,Z5768,Z1894,Z1894⟩,⟨(R u118 Z2897 118),(R Z6555 u110 110),(R u118 Z2897 118),(R u118 Z2897 118)⟩,⟨Z4204,(R (R Z7678 u108 108) u110 110),Z4204,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4288,(R Z7743 u108 108),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),Z5202,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1942,(R Z5797 u102 102),Z1942,Z1942⟩,⟨(R u127 Z3050 127),Z6592,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z247,(R Z4593 u102 102),Z247,Z247⟩,⟨(R u24 Z1199 24),Z5320,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2110,(R Z6084 u108 108),Z2110,Z2110⟩,⟨Z3463,(R Z6989 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4791 u72 72),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1440 76),(R Z5454 u96 96),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2369 u62 62),Z6224,(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨Z3663,Z7228,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z754 79),(R Z4898 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1783,(R Z5658 u96 96),Z1783,Z1783⟩,⟨Z2679,Z6440,Z2679,Z2679⟩,⟨(R Z3982 u72 72),(R Z7474 u108 108),(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4354,(R Z7788 u108 108),(R u1 Z44 1)⟩,⟨Z1070,(R Z5231 u90 90),Z1070,Z1070⟩,⟨Z2022,Z5828,Z2022,Z2022⟩,⟨(R u122 Z3099 122),(R Z6638 u110 110),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R Z298 u102 102),Z4656,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1283 u90 90),Z5356,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2147,Z6123,Z2147,Z2147⟩,⟨Z3519,(R Z7048 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z618,(R Z4810 u72 72),Z618,Z618⟩,⟨Z1505,(R Z5509 u90 90),Z1505,Z1505⟩,⟨Z2476,Z6268,Z2476,Z2476⟩,⟨Z3721,Z7254,Z3721,Z3721⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5090,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1818,(R (R Z5718 u96 96) u102 102),Z1818,Z1818⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6495 u94 94),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨(R Z4018 u72 72),(R Z7613 u108 108),(R Z4018 u72 72),(R Z4018 u72 72)⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z4458,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z1108,Z5270,Z1108,Z1108⟩,⟨Z2040,Z5918,Z2040,Z2040⟩,⟨(R u127 Z3261 127),(R Z6691 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z406,Z4712,Z406,Z406⟩,⟨Z1343,Z5378,Z1343,Z1343⟩,⟨Z2241,(R Z6151 u108 108),Z2241,Z2241⟩,⟨Z3579,Z7130,Z3579,Z3579⟩⟩,⟨⟨Z688,(R (R Z4840 u72 72) u102 102),Z688,Z688⟩,⟨(R u24 Z1623 24),(R Z5547 u90 90),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2532 113),(R Z6308 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3762,Z7334,Z3762,Z3762⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5138 u96 96),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u68 Z1854 68),(R Z5753 u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u127 Z2846 127),Z6535,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨(R Z4148 u96 96),(R Z7655 u108 108),(R Z4148 u96 96),(R Z4148 u96 96)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R Z4538 u96 96),(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨(R u24 Z1183 24),Z5295,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2073,(R Z6060 u94 94),Z2073,Z2073⟩,⟨Z3327,(R Z6935 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z459,(R Z4771 u72 72),Z459,Z459⟩,⟨Z1395,Z5406,Z1395,Z1395⟩,⟨Z2313,Z6194,Z2313,Z2313⟩,⟨Z3619,Z7180,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z731 15),(R Z4865 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1726,(R Z5581 u90 90),Z1726,Z1726⟩,⟨(R u113 Z2622 113),(R Z6407 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3831,(R Z7389 u108 108),Z3831,Z3831⟩⟩,⟨⟨Z966,Z5166,Z966,Z966⟩,⟨Z1913,Z5772,Z1913,Z1913⟩,⟨(R u49 Z2932 49),Z6560,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z4220 u102 102),(R Z7690 u94 94),(R Z4220 u102 102),(R Z4220 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4302,(R Z7750 u110 110),(R u65 Z25 65)⟩,⟨(R Z1018 u88 88),(R Z5208 u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1989,(R Z5802 u102 102),Z1989,Z1989⟩,⟨(R u127 Z3061 127),(R Z6611 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z267,(R Z4606 u102 102),Z267,Z267⟩,⟨(R u24 Z1203 24),Z5325,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2130,Z6090,Z2130,Z2130⟩,⟨Z3489,(R Z6997 u110 110),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z550 79),(R Z4796 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1464,(R Z5458 u96 96),Z1464,Z1464⟩,⟨Z2401,Z6246,Z2401,Z2401⟩,⟨Z3670,Z7235,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z760 15),Z5070,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1789,(R Z5675 u102 102),Z1789,Z1789⟩,⟨Z2691,Z6455,Z2691,Z2691⟩,⟨(R Z3990 u72 72),Z7569,(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4384 u90 90),(R (R Z7808 u108 108) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1075,Z5245,Z1075,Z1075⟩,⟨Z2028,Z5841,Z2028,Z2028⟩,⟨(R u63 Z3136 63),Z6643,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4668,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1290,(R (R Z5364 u96 96) u102 102),Z1290,Z1290⟩,⟨(R u122 Z2170 122),Z6130,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3546,Z7095,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4816 u72 72) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1514,(R Z5514 u90 90),Z1514,Z1514⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z6274 u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3726,Z7262,Z3726,Z3726⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5102 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1823,(R (R Z5722 u96 96) u102 102),Z1823,Z1823⟩,⟨(R u118 Z2783 118),(R Z6500 u94 94),(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨(R Z4030 u72 72),(R Z7636 u94 94),(R Z4030 u72 72),(R Z4030 u72 72)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4476,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5275,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2044,Z6032,Z2044,Z2044⟩,⟨(R u63 Z3270 63),(R Z6896 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4752 u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1363,(R Z5383 u102 102),Z1363,Z1363⟩,⟨Z2247,Z6158,Z2247,Z2247⟩,⟨Z3587,(R Z7140 u108 108),Z3587,Z3587⟩⟩,⟨⟨Z694,(R (R Z4851 u72 72) u96 96),Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5553 u90 90) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),Z6314,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3767,(R (R Z7348 u94 94) u108 108),Z3767,Z3767⟩⟩,⟨⟨Z938,Z5149,Z938,Z938⟩,⟨(R u68 Z1863 68),(R Z5757 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u127 Z2852 127),Z6540,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z4164,(R Z7663 u110 110),Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4554 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1187 24),Z5300,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R (R Z2080 u72 72) u102 102),Z6066,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z3378,Z6972,Z3378,Z3378⟩⟩,⟨⟨(R Z483 u12 12),(R Z4776 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1401,Z5415,Z1401,Z1401⟩,⟨(R (R Z2344 u110 110) u125 125),Z6199,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3637,Z7185,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4871 u72 72) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1735,(R Z5605 u96 96),Z1735,Z1735⟩,⟨(R u113 Z2633 113),Z6414,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3861,(R Z7429 u108 108),Z3861,Z3861⟩⟩,⟨⟨(R u24 Z971 24),Z5174,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1920 u102 102),Z5777,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2952 113),Z6574,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z4242,(R (R Z7700 u94 94) u108 108),Z4242,Z4242⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4264,(R (R Z7718 u94 94) u108 108),(R u1 Z5 1)⟩,⟨Z979,Z5193,Z979,Z979⟩,⟨Z1928,Z5786,Z1928,Z1928⟩,⟨(R u126 (R u122 Z3003 122) 126),(R Z6583 u108 108),(R u126 (R u122 Z3003 122) 126),(R u126 (R u122 Z3003 122) 126)⟩⟩,⟨⟨(R u65 Z227 65),Z4572,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1192 24),(R Z5313 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2095,Z6072,Z2095,Z2095⟩,⟨Z3418,(R Z6978 u110 110),Z3418,Z3418⟩⟩,⟨⟨(R u76 Z496 76),(R Z4782 u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1412,(R Z5428 u90 90),Z1412,Z1412⟩,⟨Z2353,Z6212,Z2353,Z2353⟩,⟨Z3645,Z7195,Z3645,Z3645⟩⟩,⟨⟨(R u79 Z747 79),(R Z4879 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1760 u102 102),(R Z5620 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2647,Z6426,Z2647,Z2647⟩,⟨Z3875,(R (R Z7439 u94 94) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4330,(R Z7760 u108 108),(R u65 Z30 65)⟩,⟨Z1048,Z5219,Z1048,Z1048⟩,⟨Z2006,(R Z5811 u102 102),Z2006,Z2006⟩,⟨Z3079,Z6618,Z3079,Z3079⟩⟩,⟨⟨Z273,Z4628,Z273,Z273⟩,⟨Z1248,(R Z5337 u90 90),Z1248,Z1248⟩,⟨Z2136,Z6104,Z2136,Z2136⟩,⟨Z3498,(R Z7017 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R Z4802 u72 72) u96 96),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R Z1494 u94 94),(R Z5476 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6255,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3686,(R (R Z7243 u94 94) u108 108),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z768 15),Z5078,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1800,(R Z5709 u96 96),Z1800,Z1800⟩,⟨(R Z2696 u114 114),Z6464,(R Z2696 u114 114),(R Z2696 u114 114)⟩,⟨(R Z4002 u72 72),Z7588,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4404 u90 90),(R Z7824 u108 108),(R u65 Z69 65)⟩,⟨Z1081,(R Z5261 u96 96),Z1081,Z1081⟩,⟨Z2033,Z5857,Z2033,Z2033⟩,⟨(R u63 Z3237 63),Z6664,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4684,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1299,(R Z5369 u96 96),Z1299,Z1299⟩,⟨Z2191,Z6139,Z2191,Z2191⟩,⟨Z3560,Z7110,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4827 u72 72) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5529 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6280 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3742,Z7275,Z3742,Z3742⟩⟩,⟨⟨Z887,(R Z5108 u90 90),Z887,Z887⟩,⟨Z1832,(R Z5736 u96 96),Z1832,Z1832⟩,⟨(R u63 Z2814 63),(R (R Z6514 u94 94) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨(R Z4040 u72 72),Z7644,(R Z4040 u72 72),(R Z4040 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4518 u96 96) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1168,(R Z5281 u102 102),Z1168,Z1168⟩,⟨Z2049,Z6040,Z2049,Z2049⟩,⟨Z3317,Z6907,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z441 65),(R Z4760 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R Z5388 u102 102),Z1382,Z1382⟩,⟨Z2256,Z6174,Z2256,Z2256⟩,⟨Z3596,(R Z7159 u110 110),Z3596,Z3596⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4856 u72 72) u96 96),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5563 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2545 49),(R Z6330 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3797,Z7359,Z3797,Z3797⟩⟩,⟨⟨Z949,(R Z5157 u102 102),Z949,Z949⟩,⟨Z1879,Z5763,Z1879,Z1879⟩,⟨(R u118 Z2886 118),(R Z6551 u108 108),(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z4184,(R Z7673 u108 108),Z4184,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4276,(R Z7736 u108 108),(R u1 Z18 1)⟩,⟨(R u24 Z988 24),Z5198,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1935,(R Z5792 u102 102),Z1935,Z1935⟩,⟨(R u63 Z3037 63),(R Z6588 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4580,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1196 24),Z5317,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2107,Z6080,Z2107,Z2107⟩,⟨Z3458,(R Z6984 u94 94),Z3458,Z3458⟩⟩,⟨⟨Z512,(R (R Z4788 u72 72) u96 96),Z512,Z512⟩,⟨(R u76 Z1428 76),(R Z5443 u96 96),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2361,(R Z6220 u110 110),Z2361,Z2361⟩,⟨Z3656,Z7220,Z3656,Z3656⟩⟩,⟨⟨(R u79 Z751 79),(R Z4890 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1770,(R Z5653 u96 96),Z1770,Z1770⟩,⟨Z2669,(R Z6434 u110 110),Z2669,Z2669⟩,⟨Z3886,(R Z7448 u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4344,Z7779,(R u1 Z41 1)⟩,⟨Z1057,(R Z5227 u90 90),Z1057,Z1057⟩,⟨Z2015,Z5823,Z2015,Z2015⟩,⟨(R Z3095 u58 58),Z6632,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4640,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1274,Z5349,Z1274,Z1274⟩,⟨Z2141,Z6110,Z2141,Z2141⟩,⟨Z3505,Z7037,Z3505,Z3505⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z4806 u72 72),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1501,Z5496,Z1501,Z1501⟩,⟨Z2454,Z6260,Z2454,Z2454⟩,⟨Z3703,Z7250,Z3703,Z3703⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5085,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1814,(R Z5714 u96 96),Z1814,Z1814⟩,⟨(R u49 Z2719 49),(R Z6480 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨(R Z4012 u72 72),(R Z7600 u108 108),(R Z4012 u72 72),(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4444,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1088 24),(R Z5266 u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2037,(R Z5910 u94 94),Z2037,Z2037⟩,⟨(R u127 Z3258 127),(R Z6679 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4698,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1311 u58 58),Z5374,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R Z2237 u108 108),Z6147,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3574,(R Z7114 u110 110),Z3574,Z3574⟩⟩,⟨⟨Z671,(R Z4836 u72 72),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5539 u90 90) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),Z6300,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3759,(R Z7284 u108 108),Z3759,Z3759⟩⟩,⟨⟨(R (R Z912 u90 90) u114 114),Z5128,(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨Z1847,(R Z5744 u96 96),Z1847,Z1847⟩,⟨(R u127 Z2837 127),(R (R Z6520 u94 94) u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z4132,(R Z7648 u110 110),Z4132,Z4132⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),(R Z4528 u96 96),(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R Z1179 u88 88),Z5289,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2061,Z6054,Z2061,Z2061⟩,⟨Z3324,Z6914,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z450 65),(R Z4768 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,Z5400,Z1392,Z1392⟩,⟨Z2300,Z6188,Z2300,Z2300⟩,⟨Z3615,(R Z7177 u94 94),Z3615,Z3615⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R Z4861 u72 72),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z1723,(R Z5574 u90 90),Z1723,Z1723⟩,⟨(R u49 Z2598 49),Z6339,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3828,(R Z7379 u110 110),Z3828,Z3828⟩⟩,⟨⟨Z960,(R Z5161 u102 102),Z960,Z960⟩,⟨Z1896,Z5769,Z1896,Z1896⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z6556 u110 110),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,⟨(R Z4210 u96 96),(R Z7679 u108 108),(R Z4210 u96 96),(R Z4210 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4292,(R Z7744 u110 110),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),Z5204,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1977,(R Z5798 u102 102),Z1977,Z1977⟩,⟨(R u127 Z3051 127),Z6603,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z261,(R Z4596 u102 102),Z261,Z261⟩,⟨(R u24 Z1200 24),Z5321,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2112,(R Z6086 u110 110),Z2112,Z2112⟩,⟨Z3464,Z6993,Z3464,Z3464⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4792 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5455 u96 96) u102 102),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2370,Z6234,Z2370,Z2370⟩,⟨Z3665,Z7231,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z755 79),(R Z4901 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1786,(R Z5659 u96 96),Z1786,Z1786⟩,⟨Z2680,(R Z6450 u94 94),Z2680,Z2680⟩,⟨(R Z3984 u72 72),(R Z7480 u108 108),(R Z3984 u72 72),(R Z3984 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4358,(R Z7798 u108 108),(R u1 Z45 1)⟩,⟨Z1071,(R Z5232 u90 90),Z1071,Z1071⟩,⟨Z2024,Z5832,Z2024,Z2024⟩,⟨(R u122 Z3101 122),(R Z6639 u110 110),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4658,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R Z1285 u90 90),Z5358,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2149,(R Z6126 u94 94),Z2149,Z2149⟩,⟨Z3522,Z7050,Z3522,Z3522⟩⟩,⟨⟨(R u15 Z621 15),(R Z4811 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1506,(R (R Z5510 u90 90) u96 96),Z1506,Z1506⟩,⟨Z2477,Z6270,Z2477,Z2477⟩,⟨Z3722,Z7258,Z3722,Z3722⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5091 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1819,(R (R Z5719 u96 96) u102 102),Z1819,Z1819⟩,⟨(R u113 Z2738 113),(R Z6496 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨(R Z4020 u72 72),(R Z7614 u110 110),(R Z4020 u72 72),(R Z4020 u72 72)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4460,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u118 Z1109 118),Z5271,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2041,Z5943,Z2041,Z2041⟩,⟨(R u127 Z3262 127),(R Z6692 u110 110),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4716,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1344,Z5379,Z1344,Z1344⟩,⟨Z2243,(R Z6152 u108 108),Z2243,Z2243⟩,⟨Z3581,Z7131,Z3581,Z3581⟩⟩,⟨⟨Z689,(R Z4846 u72 72),Z689,Z689⟩,⟨(R u24 Z1624 24),(R Z5548 u90 90),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2533 113),Z6310,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3763,(R Z7338 u108 108),Z3763,Z3763⟩⟩,⟨⟨Z917,(R (R Z5139 u96 96) u102 102),Z917,Z917⟩,⟨Z1856,(R Z5754 u102 102),Z1856,Z1856⟩,⟨(R u127 Z2847 127),Z6536,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z4150,(R Z7656 u110 110),Z4150,Z4150⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),(R Z4540 u96 96),(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R u24 Z1184 24),Z5296,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R Z2077 u102 102),Z6062,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3328,(R Z6941 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z478,(R (R Z4773 u72 72) u96 96),Z478,Z478⟩,⟨Z1396,Z5408,Z1396,Z1396⟩,⟨Z2319,Z6195,Z2319,Z2319⟩,⟨Z3620,Z7181,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z735 15),(R Z4866 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1727,(R Z5584 u90 90),Z1727,Z1727⟩,⟨(R u113 Z2623 113),(R Z6408 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3854,(R Z7392 u110 110),Z3854,Z3854⟩⟩,⟨⟨Z967,Z5168,Z967,Z967⟩,⟨Z1917,Z5774,Z1917,Z1917⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6570,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,⟨Z4228,(R (R Z7692 u94 94) u108 108),Z4228,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4308,Z7751,(R u65 Z26 65)⟩,⟨Z1023,(R Z5211 u96 96),Z1023,Z1023⟩,⟨Z1999,(R Z5803 u102 102),Z1999,Z1999⟩,⟨(R u127 Z3062 127),(R Z6612 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z268,(R Z4608 u102 102),Z268,Z268⟩,⟨(R u24 Z1204 24),(R Z5328 u90 90),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2131,Z6091,Z2131,Z2131⟩,⟨Z3491,Z7009,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z551 79),(R Z4797 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1465,(R Z5460 u96 96),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6248,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3680,(R Z7238 u94 94),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z761 15),Z5073,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,(R Z5676 u102 102),Z1791,Z1791⟩,⟨Z2692,Z6456,Z2692,Z2692⟩,⟨(R Z3992 u72 72),Z7571,(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4388 u90 90) u102 102),(R Z7809 u108 108),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,Z5255,Z1076,Z1076⟩,⟨Z2029,Z5843,Z2029,Z2029⟩,⟨(R u63 Z3140 63),Z6644,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4676,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1291,(R Z5365 u96 96),Z1291,Z1291⟩,⟨Z2171,Z6131,Z2171,Z2171⟩,⟨Z3547,Z7100,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4817 u72 72) u90 90) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1517,(R (R Z5521 u90 90) u96 96),Z1517,Z1517⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z6275 u108 108),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3729,(R Z7267 u108 108),Z3729,Z3729⟩⟩,⟨⟨Z864,(R Z5103 u90 90),Z864,Z864⟩,⟨Z1824,(R (R Z5723 u96 96) u102 102),Z1824,Z1824⟩,⟨(R u126 (R u118 Z2788 118) 126),(R Z6502 u94 94),(R u126 (R u118 Z2788 118) 126),(R u126 (R u118 Z2788 118) 126)⟩,⟨(R Z4032 u72 72),(R (R Z7638 u94 94) u108 108),(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4488,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,(R Z5277 u102 102),Z1129,Z1129⟩,⟨Z2045,Z6034,Z2045,Z2045⟩,⟨(R u63 Z3271 63),Z6901,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4753 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,(R Z5384 u102 102),Z1364,Z1364⟩,⟨Z2248,Z6159,Z2248,Z2248⟩,⟨Z3589,(R Z7141 u110 110),Z3589,Z3589⟩⟩,⟨⟨Z695,(R (R Z4852 u72 72) u96 96),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5554 u90 90) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),Z6315,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3773,(R Z7350 u94 94),Z3773,Z3773⟩⟩,⟨⟨Z939,Z5151,Z939,Z939⟩,⟨(R Z1865 u108 108),(R Z5758 u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2855,Z6543,Z2855,Z2855⟩,⟨Z4168,Z7667,Z4168,Z4168⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4556 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1188 24),Z5301,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2081 u72 72),Z6067,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨Z3380,Z6973,Z3380,Z3380⟩⟩,⟨⟨Z484,(R Z4777 u72 72),Z484,Z484⟩,⟨Z1403,(R Z5418 u90 90),Z1403,Z1403⟩,⟨(R (R Z2345 u110 110) u125 125),Z6200,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3639,Z7190,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4872 u72 72) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1736,(R Z5606 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2634 113),Z6416,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3863,(R Z7434 u94 94),Z3863,Z3863⟩⟩,⟨⟨Z972,Z5178,Z972,Z972⟩,⟨(R Z1922 u102 102),Z5779,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2953 113),Z6575,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z4244,(R Z7702 u94 94),Z4244,Z4244⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4270 u96 96),(R (R (R Z7723 u94 94) u108 108) u110 110),(R u1 Z8 1)⟩,⟨(R u24 Z981 24),(R Z5194 u90 90),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1929,(R Z5789 u102 102),Z1929,Z1929⟩,⟨(R u122 (R (R Z3015 u90 90) u114 114) 122),(R Z6584 u108 108),(R u122 (R (R Z3015 u90 90) u114 114) 122),(R u122 (R (R Z3015 u90 90) u114 114) 122)⟩⟩,⟨⟨(R u65 Z232 65),Z4574,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1193 24),Z5314,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2096,Z6075,Z2096,Z2096⟩,⟨Z3420,Z6979,Z3420,Z3420⟩⟩,⟨⟨(R u76 Z498 76),(R Z4784 u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1416,Z5431,Z1416,Z1416⟩,⟨Z2355,(R Z6214 u108 108),Z2355,Z2355⟩,⟨Z3647,(R Z7197 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z748 79),(R Z4880 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5621 u102 102),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2664,Z6428,Z2664,Z2664⟩,⟨Z3880,(R (R Z7440 u94 94) u110 110),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4332,(R Z7771 u108 108),(R u65 Z32 65)⟩,⟨Z1051,(R Z5222 u90 90),Z1051,Z1051⟩,⟨Z2007,(R Z5812 u102 102),Z2007,Z2007⟩,⟨Z3088,Z6619,Z3088,Z3088⟩⟩,⟨⟨Z281,Z4634,Z281,Z281⟩,⟨Z1259,(R Z5338 u90 90),Z1259,Z1259⟩,⟨Z2137,Z6106,Z2137,Z2137⟩,⟨Z3500,(R Z7018 u110 110),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z594 76),(R Z4803 u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5477 u102 102),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6256,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3690,(R (R Z7244 u94 94) u110 110),Z3690,Z3690⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5079 u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1808,(R Z5710 u96 96),Z1808,Z1808⟩,⟨(R Z2697 u114 114),Z6466,(R Z2697 u114 114),(R Z2697 u114 114)⟩,⟨(R (R Z4006 u72 72) u96 96),Z7590,(R (R Z4006 u72 72) u96 96),(R (R Z4006 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4408 u90 90),(R (R Z7833 u108 108) u110 110),(R u65 Z70 65)⟩,⟨Z1082,(R Z5262 u96 96),Z1082,Z1082⟩,⟨Z2034,Z5858,Z2034,Z2034⟩,⟨(R u63 Z3238 63),(R (R Z6674 u108 108) u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4688,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1300,(R Z5370 u96 96),Z1300,Z1300⟩,⟨Z2214,Z6140,Z2214,Z2214⟩,⟨Z3564,Z7111,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z658 79),(R Z4828 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5532 u90 90) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),Z6282,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3746,(R Z7278 u108 108),Z3746,Z3746⟩⟩,⟨⟨Z888,(R Z5112 u90 90),Z888,Z888⟩,⟨Z1835,(R Z5738 u96 96),Z1835,Z1835⟩,⟨(R u63 Z2823 63),(R (R Z6516 u94 94) u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨(R Z4044 u72 72),Z7645,(R Z4044 u72 72),(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R (R Z4520 u96 96) u102 102),(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1171,(R Z5282 u102 102),Z1171,Z1171⟩,⟨Z2050,Z6042,Z2050,Z2050⟩,⟨Z3318,Z6908,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z446 65),(R Z4764 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z5391,Z1388,Z1388⟩,⟨Z2259,Z6182,Z2259,Z2259⟩,⟨Z3602,(R (R Z7163 u108 108) u110 110),Z3602,Z3602⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R Z4857 u72 72) u96 96),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5569 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6334 u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3799,Z7367,Z3799,Z3799⟩⟩,⟨⟨Z950,(R Z5158 u102 102),Z950,Z950⟩,⟨Z1885,Z5764,Z1885,Z1885⟩,⟨(R u118 Z2888 118),(R Z6552 u108 108),(R u118 Z2888 118),(R u118 Z2888 118)⟩,⟨Z4190,(R Z7674 u110 110),Z4190,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4280 u102 102),Z7738,(R u65 Z19 65)⟩,⟨(R u68 Z999 68),(R Z5199 u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,(R Z5793 u102 102),Z1937,Z1937⟩,⟨(R u127 Z3045 127),Z6590,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4584,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1197 24),(R Z5318 u102 102),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2108,(R Z6082 u108 108),Z2108,Z2108⟩,⟨Z3460,(R Z6985 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z529 15),(R Z4789 u72 72),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1429,(R Z5445 u102 102),Z1429,Z1429⟩,⟨Z2363,Z6222,Z2363,Z2363⟩,⟨Z3658,(R Z7222 u108 108),Z3658,Z3658⟩⟩,⟨⟨(R u79 Z752 79),(R Z4891 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1773,(R (R Z5654 u96 96) u102 102),Z1773,Z1773⟩,⟨Z2670,(R Z6436 u110 110),Z2670,Z2670⟩,⟨(R Z3978 u72 72),(R Z7456 u108 108),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4348,(R Z7782 u108 108),(R u1 Z42 1)⟩,⟨Z1058,(R Z5228 u90 90),Z1058,Z1058⟩,⟨Z2016,Z5824,Z2016,Z2016⟩,⟨Z3096,(R Z6635 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4649,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1277,Z5350,Z1277,Z1277⟩,⟨Z2143,Z6112,Z2143,Z2143⟩,⟨Z3506,Z7041,Z3506,Z3506⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R Z4807 u72 72),(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1502,Z5503,Z1502,Z1502⟩,⟨Z2465,Z6264,Z2465,Z2465⟩,⟨Z3716,Z7251,Z3716,Z3716⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5086,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1815,(R Z5715 u96 96),Z1815,Z1815⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6482,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨(R (R Z4014 u72 72) u102 102),(R Z7601 u110 110),(R (R Z4014 u72 72) u102 102),(R (R Z4014 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4448,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1090 24),(R Z5268 u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2038,(R Z5911 u94 94),Z2038,Z2038⟩,⟨(R u127 Z3259 127),(R Z6680 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4704,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1314 u58 58),Z5375,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R Z2238 u108 108),Z6148,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3575,Z7115,Z3575,Z3575⟩⟩,⟨⟨Z682,(R (R Z4838 u72 72) u96 96),Z682,Z682⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5540 u90 90) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),Z6302,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3760,(R Z7287 u110 110),Z3760,Z3760⟩⟩,⟨⟨(R Z913 u114 114),(R Z5129 u102 102),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u68 Z1848 68),(R Z5747 u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u127 Z2840 127),(R Z6522 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨(R Z4136 u90 90),Z7649,(R Z4136 u90 90),(R Z4136 u90 90)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R Z4534 u96 96),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R Z1180 u88 88),Z5292,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2062,Z6056,Z2062,Z2062⟩,⟨Z3325,(R Z6921 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z452 65),(R Z4769 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,Z5404,Z1393,Z1393⟩,⟨Z2303,(R Z6190 u94 94),Z2303,Z2303⟩,⟨Z3616,Z7178,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z727 15),(R Z4862 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1724,(R Z5577 u90 90),Z1724,Z1724⟩,⟨(R u49 Z2610 49),Z6404,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3829,Z7380,Z3829,Z3829⟩⟩,⟨⟨Z964,(R Z5162 u102 102),Z964,Z964⟩,⟨Z1897,Z5770,Z1897,Z1897⟩,⟨Z2912,Z6558,Z2912,Z2912⟩,⟨(R Z4212 u96 96),(R Z7682 u110 110),(R Z4212 u96 96),(R Z4212 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4298,Z7748,(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),Z5205,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1978,(R Z5799 u102 102),Z1978,Z1978⟩,⟨(R u127 Z3056 127),Z6604,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z262,(R Z4600 u102 102),Z262,Z262⟩,⟨(R u24 Z1201 24),Z5323,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2122,(R Z6087 u110 110),Z2122,Z2122⟩,⟨Z3465,Z6994,Z3465,Z3465⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4793 u72 72),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1447,(R Z5456 u96 96),Z1447,Z1447⟩,⟨(R Z2372 u62 62),Z6242,(R Z2372 u62 62),(R Z2372 u62 62)⟩,⟨Z3666,(R Z7233 u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z757 79),Z5057,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1787,(R Z5660 u96 96),Z1787,Z1787⟩,⟨Z2682,(R Z6452 u94 94),Z2682,Z2682⟩,⟨(R Z3986 u72 72),(R Z7567 u94 94),(R Z3986 u72 72),(R Z3986 u72 72)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4360,(R Z7799 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1072,(R Z5236 u96 96),Z1072,Z1072⟩,⟨Z2025,Z5838,Z2025,Z2025⟩,⟨(R u122 Z3112 122),(R Z6640 u110 110),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨Z300,Z4660,Z300,Z300⟩,⟨(R Z1286 u90 90),Z5359,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2151,(R Z6127 u94 94),Z2151,Z2151⟩,⟨Z3524,(R Z7063 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4813 u72 72) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1511,(R Z5511 u90 90),Z1511,Z1511⟩,⟨Z2478,Z6271,Z2478,Z2478⟩,⟨Z3724,(R Z7260 u108 108),Z3724,Z3724⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5093 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1820,(R (R Z5720 u96 96) u102 102),Z1820,Z1820⟩,⟨(R u113 Z2745 113),(R Z6498 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨(R Z4024 u72 72),(R Z7618 u108 108),(R Z4024 u72 72),(R Z4024 u72 72)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4470 u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u118 Z1112 118),Z5273,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2042,Z6030,Z2042,Z2042⟩,⟨(R (R u127 (R Z3263 u125 125) 127) u128 128),Z6889,(R (R u127 (R Z3263 u125 125) 127) u128 128),(R (R u127 (R Z3263 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z415 1),Z4722,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,Z5380,Z1355,Z1355⟩,⟨Z2244,(R Z6155 u110 110),Z2244,Z2244⟩,⟨Z3582,(R Z7132 u108 108),Z3582,Z3582⟩⟩,⟨⟨Z690,(R (R Z4849 u72 72) u96 96),Z690,Z690⟩,⟨Z1629,(R (R Z5551 u90 90) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2534 113),Z6311,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3764,Z7340,Z3764,Z3764⟩⟩,⟨⟨Z934,(R Z5145 u96 96),Z934,Z934⟩,⟨(R u68 Z1857 68),(R Z5755 u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u127 Z2849 127),Z6538,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z4152,Z7657,Z4152,Z4152⟩⟩⟩,⟨⟨⟨Z194,(R Z4542 u96 96),Z194,Z194⟩,⟨(R u24 Z1185 24),Z5298,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R (R Z2078 u72 72) u102 102),Z6063,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z3345,Z6964,Z3345,Z3345⟩⟩,⟨⟨(R Z481 u12 12),(R Z4774 u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1398,Z5412,Z1398,Z1398⟩,⟨(R (R Z2342 u110 110) u125 125),Z6196,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3632,(R Z7183 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4868 u72 72) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1733,(R Z5598 u96 96),Z1733,Z1733⟩,⟨(R u113 Z2624 113),Z6410,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3858,(R Z7423 u94 94),Z3858,Z3858⟩⟩,⟨⟨Z969,Z5172,Z969,Z969⟩,⟨(R Z1918 u102 102),Z5775,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6571,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,⟨Z4232,(R Z7694 u94 94),Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4316 u90 90),(R Z7754 u108 108),(R u65 Z27 65)⟩,⟨Z1025,Z5212,Z1025,Z1025⟩,⟨Z2001,(R Z5807 u102 102),Z2001,Z2001⟩,⟨(R u127 Z3063 127),(R Z6614 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z270,(R Z4610 u102 102),Z270,Z270⟩,⟨Z1235,(R (R Z5329 u90 90) u96 96),Z1235,Z1235⟩,⟨Z2133,Z6092,Z2133,Z2133⟩,⟨Z3493,(R Z7011 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4799 u72 72) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1468,(R Z5461 u96 96),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6250 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3682,(R Z7239 u94 94),Z3682,Z3682⟩⟩,⟨⟨(R u15 Z762 15),(R Z5074 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1796,(R Z5677 u102 102),Z1796,Z1796⟩,⟨Z2693,Z6458,Z2693,Z2693⟩,⟨(R (R Z3996 u72 72) u90 90),(R Z7573 u108 108),(R (R Z3996 u72 72) u90 90),(R (R Z3996 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4392 u90 90),(R Z7812 u110 110),(R u65 Z66 65)⟩,⟨(R u24 Z1077 24),(R Z5258 u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2030,Z5848,Z2030,Z2030⟩,⟨(R u63 Z3232 63),(R Z6654 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4678,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1293,(R Z5366 u96 96),Z1293,Z1293⟩,⟨(R u122 Z2172 122),Z6132,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3553,(R Z7102 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4819 u72 72) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1525 u62 62),(R Z5522 u90 90),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6276 u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3732,(R Z7268 u110 110),Z3732,Z3732⟩⟩,⟨⟨Z875,(R (R Z5104 u90 90) u96 96),Z875,Z875⟩,⟨Z1826,(R Z5726 u96 96),Z1826,Z1826⟩,⟨(R u126 (R u118 Z2794 118) 126),(R Z6504 u94 94),(R u126 (R u118 Z2794 118) 126),(R u126 (R u118 Z2794 118) 126)⟩,⟨(R Z4034 u72 72),(R (R Z7639 u94 94) u110 110),(R Z4034 u72 72),(R Z4034 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4502,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1130 24),(R Z5278 u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2046,Z6035,Z2046,Z2046⟩,⟨(R u63 Z3272 63),Z6902,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4757 u72 72) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,(R Z5385 u102 102),Z1366,Z1366⟩,⟨Z2250,Z6160,Z2250,Z2250⟩,⟨Z3591,(R Z7147 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z702,(R (R Z4853 u72 72) u96 96),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5555 u90 90) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2539 113),Z6320,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3774,Z7353,Z3774,Z3774⟩⟩,⟨⟨Z940,Z5152,Z940,Z940⟩,⟨Z1871,(R Z5759 u102 102),Z1871,Z1871⟩,⟨Z2859,Z6544,Z2859,Z2859⟩,⟨Z4174,(R Z7668 u108 108),Z4174,Z4174⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4560,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1189 24),Z5307,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R (R Z2082 u72 72) u102 102),Z6068,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z3395,Z6974,Z3395,Z3395⟩⟩,⟨⟨(R Z485 u12 12),(R Z4778 u72 72),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1405,(R Z5419 u90 90),Z1405,Z1405⟩,⟨Z2349,Z6203,Z2349,Z2349⟩,⟨Z3641,(R Z7191 u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4873 u72 72) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1737,Z5614,Z1737,Z1737⟩,⟨(R u113 Z2635 113),Z6420,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3864,(R Z7435 u94 94),Z3864,Z3864⟩⟩,⟨⟨Z974,Z5179,Z974,Z974⟩,⟨Z1923,Z5781,Z1923,Z1923⟩,⟨(R u113 Z2958 113),Z6576,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z4248,(R (R Z7707 u94 94) u108 108),Z4248,Z4248⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26292 ok26292)
