import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s13872 : Store4 := (node (node (node (node (node (lf 155659) (lf 16711622809) (lf 16712130793) (lf 116559910174766)) (node (lf 5570453523) (lf 614413) (lf 3195139) (lf 105015977410608)) (node (lf 88521223348365) (lf 8191345281055680184474) (lf 3416479) (lf 882808890184925192)) (node (lf 1053944579064422538) (lf 16846250187) (lf 9150539907251877609496) (lf 828760191729549360))) (node (node (lf 13355786375) (lf 1548475) (lf 16846119099) (lf 9150449853951027707962)) (node (lf 14295474325) (lf 133605361361107) (lf 3162411) (lf 990896933730746424)) (node (lf 1826971) (lf 1135028616763703452) (lf 13825605672) (lf 891820487754694668)) (node (lf 1466419) (lf 16040911055) (lf 1080966175619760156) (lf 134153572876336))) (node (node (lf 5033517067) (lf 96718788228421268288241696) (lf 9445872513900345131196) (lf 16107913306)) (node (lf 84122774184073) (lf 14295916693) (lf 3260743) (lf 129755526979692)) (node (lf 12953329817) (lf 1892455) (lf 1687696) (lf 1044942875622440980)) (node (lf 2007225) (lf 16577880275) (lf 864786790262095912) (lf 945863686236028984))) (node (node (lf 11745239183) (lf 14228693186) (lf 2023615) (lf 107764958527508)) (node (lf 12550643867) (lf 9076798001593970114710) (lf 3211625) (lf 747672308155727880)) (node (lf 1035927981531652230) (lf 13282196222757368004648) (lf 1080959578281459736) (lf 945863685028069414)) (node (lf 1515577) (lf 16980549845) (lf 954868679756480552) (lf 990902981850005578)))) (node (node (node (lf 1204363) (lf 138001260109979) (lf 17249018041) (lf 9297996782744185028662)) (node (lf 14161207443) (lf 893021) (lf 3350935) (lf 120959097602096)) (node (lf 6936696433977169445004) (lf 761947) (lf 1966275) (lf 990899679288590344)) (node (lf 1548429) (lf 1639378441399517284) (lf 864776894657396764) (lf 891813885987192880))) (node (node (lf 13356032135) (lf 139101174472861) (lf 68727329366077) (lf 9298276008120105762874)) (node (lf 5838921751) (lf 8929206034056162730178) (lf 3162419) (lf 1004413780195098684)) (node (lf 1564815) (lf 1827031) (lf 138548129792040) (lf 1044942875085570060)) (node (lf 12282388627) (lf 141303419347177) (lf 1080969474154692636) (lf 909834888814346290))) (node (node (lf 11476787339) (lf 1153027620231151800) (lf 9445872510601273245884) (lf 9298276025712291807322)) (node (lf 88520954912905) (lf 16443482325) (lf 3318163) (lf 1004423676739420234)) (node (lf 352291) (lf 16040927463) (lf 16644178040) (lf 828753594659766310)) (node (lf 1098981675520901268) (lf 16309182643) (lf 12214255656) (lf 1098986073566904376))) (node (node (lf 11745222791) (lf 127008023044231) (lf 1056893) (lf 1062972117538930708)) (node (lf 12550627467) (lf 16644751572) (lf 3260781) (lf 8117315064743311228936)) (node (lf 31338833174537) (lf 16108036326) (lf 927841588997439512) (lf 107763548422186)) (node (lf 31339772715033) (lf 16712130803) (lf 1687592) (lf 1044950575425060946)))) (node (node (node (lf 1409392645) (lf 9224227824150619963546) (lf 16980599027) (lf 9298023804341949300790)) (node (lf 7748434236364146507923) (lf 113813078204559) (lf 3293449) (lf 860288695843356722)) (node (lf 1319067) (lf 8389369885) (lf 837755302262030364) (lf 882786900220477452)) (node (lf 26941189349415) (lf 16980517101) (lf 1116978477548240924) (lf 107764756480048))) (node (node (lf 84122371432583) (lf 532543) (lf 114852675792889672121417788) (lf 136352327729216)) (node (lf 14429659287) (lf 1744981) (lf 3359031) (lf 1099000917242314812)) (node (lf 4362346525) (lf 1925351) (lf 864793392700719162) (lf 882798995385434132)) (node (lf 133602945163411) (lf 140753663541480) (lf 138548935098396) (lf 1062957276145221682))) (node (node (lf 1155085) (lf 581699) (lf 2105567) (lf 122604942131212)) (node (lf 10805780617) (lf 134705007206597) (lf 3514795) (lf 1099008066416705644)) (node (lf 88859811084653856798556166) (lf 16040911047) (lf 819738698689347608) (lf 882803394639970342)) (node (lf 93696104730989123407757334) (lf 13724936101522781798484) (lf 1135007169977434152) (lf 990899682778251324))) (node (node (lf 88520417976457) (lf 1035945575395639430) (lf 17249050873) (lf 860288695306485802)) (node (lf 1286173) (lf 16644735128) (lf 3277173) (lf 846751500763267080)) (node (lf 57728186064937) (lf 7315742795) (lf 7084387477402337886232) (lf 7453331375972059414570)) (node (lf 66524816023593) (lf 16577880279) (lf 16912449576) (lf 1062970471492714588)))) (node (node (node (lf 4765048839) (lf 68723570860061) (lf 16846315739) (lf 954876382914707510)) (node (lf 10268876947) (lf 8781650092016033906830) (lf 3424537) (lf 860290895269298232)) (node (lf 1826977) (lf 139103053766813) (lf 100065222246440) (lf 882803392895139852)) (node (lf 1071961176664227982) (lf 16175194319) (lf 1080959578549895196) (lf 115461874925616))) (node (node (lf 10201727113) (lf 1564855) (lf 141304224653533) (lf 1135039060378615872)) (node (lf 14429642887) (lf 64327672045589) (lf 3408193) (lf 122609640964178)) (node (lf 10805813401) (lf 133056612319426) (lf 113262583742528) (lf 882808890990231572)) (node (lf 1466517) (lf 16577896691) (lf 9298140883638609985564) (lf 8707908135768241799218))) (node (node (lf 10537279629) (lf 1630403) (lf 2056415) (lf 122608700981260)) (node (lf 3959660571) (lf 1761367) (lf 3260771) (lf 8117197971152999383048)) (node (lf 100067236438150) (lf 15503777959) (lf 954846689523728408) (lf 882808892198191142)) (node (lf 9076653869361651925158) (lf 16980549875) (lf 131953878057000) (lf 8117459208518689669180))) (node (node (lf 87970662170760) (lf 1053955576127045770) (lf 17249018049) (lf 1004423674591936554)) (node (lf 51131384569869) (lf 138003542139083) (lf 3449251) (lf 8707664918298619166728)) (node (lf 12550791339) (lf 16846266603) (lf 9150449835259330035736) (lf 945863685296504874)) (node (lf 16711622839) (lf 16577650871) (lf 6863008546213539004462) (lf 1099008064604766316))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116998273120780440) (lf 16712130745) (lf 16107552814)) (node (lf 10134659219) (lf 7315628107) (lf 3219847) (lf 13154902064)) (node (lf 121506840682645) (lf 9224371956933029609626) (lf 3383707) (lf 8117414143935113560072)) (node (lf 1400973) (lf 15772246187) (lf 1117024659184746520) (lf 107764085309488))) (node (node (lf 11208351879) (lf 1581245) (lf 9298289549712696230074) (lf 16107651130)) (node (lf 954848893111279762) (lf 120410819158163) (lf 3244331) (lf 1098983324787834936)) (node (lf 1237135) (lf 138553297944732) (lf 116557896908840) (lf 909834886264209420)) (node (lf 11289920813158002606098) (lf 16040911023) (lf 9150422815860589019164) (lf 882808893003497522))) (node (node (lf 9597722763) (lf 96718788228421268288176160) (lf 9445872513900345000124) (lf 1135023668155351124)) (node (lf 10268893333) (lf 121510330785941) (lf 3293511) (lf 129757338959980)) (node (lf 12953329809) (lf 7047274567) (lf 14228258900) (lf 1062957274131955732)) (node (lf 1548437) (lf 16577880243) (lf 11677319208) (lf 990899682509815864))) (node (node (lf 13892722831) (lf 1468229558381068294) (lf 1958111) (lf 122608701046804)) (node (lf 14698127515) (lf 16711868629) (lf 3309929) (lf 6789149491433807593480)) (node (lf 31339370061863) (lf 136905372803303) (lf 6863008534118911098904) (lf 1044942876830400550)) (node (lf 35737953558569) (lf 1135043461982863572) (lf 131954280759336) (lf 1044946177378549834)))) (node (node (node (lf 1597579) (lf 7010609527555859234970) (lf 16712016057) (lf 105565330604086)) (node (lf 12013756563) (lf 761869) (lf 3178761) (lf 122610311200816)) (node (lf 8117414157133615939724) (lf 761941) (lf 83572547715096) (lf 1062957273326649352)) (node (lf 1941693) (lf 139104396091627) (lf 10469310492) (lf 1044936275599491120))) (node (node (lf 7305658333200028598407) (lf 1548445) (lf 68727329235005) (lf 13825998912)) (node (lf 10268893331) (lf 8043744303020015894674) (lf 3227955) (lf 990896933999181884)) (node (lf 1826959) (lf 1827023) (lf 11678122030) (lf 1062957273595084812)) (node (lf 16308953267) (lf 1153054011731837160) (lf 9150449837458353291292) (lf 945863685833375794))) (node (node (lf 11476885643) (lf 9445602264933595545760) (lf 2105595) (lf 107764958429192)) (node (lf 10805780629) (lf 14832803989) (lf 3408225) (lf 1099000918181838922)) (node (lf 417827) (lf 16577798375) (lf 16912613500) (lf 846767993437683750)) (node (lf 1499191) (lf 9224480056519836713138) (lf 954863182198259752) (lf 891820490975920188))) (node (node (lf 13892706439) (lf 1035945575865442498) (lf 8658067521) (lf 107764958674982)) (node (lf 14698111115) (lf 14363033752) (lf 3285391) (lf 8560036922513145774088)) (node (lf 57728185999399) (lf 16644907238) (lf 7822239225953552613400) (lf 882803394908405802)) (node (lf 66524279136297) (lf 16712130791) (lf 14227767336) (lf 1062964973934575698)))) (node (node (node (lf 1105927) (lf 1548349) (lf 16980599019) (lf 13825916982)) (node (lf 46731190542357) (lf 999912930287337614) (lf 3178773) (lf 1004403883919212594)) (node (lf 1319063) (lf 8389369941) (lf 864776900026302492) (lf 882796795825274892)) (node (lf 855780147877691534) (lf 138554573168874) (lf 1134992876326158364) (lf 990895278289027120))) (node (node (lf 83572548509830) (lf 516151) (lf 139105067245789) (lf 138551351017536)) (node (lf 12282159251) (lf 64327672045651) (lf 3424567) (lf 108864806051910)) (node (lf 270365) (lf 1990887) (lf 12483428410) (lf 107762072027156)) (node (lf 1089973376620322962) (lf 140753663525096) (lf 1135020366265024540) (lf 1098986073164251186))) (node (node (lf 86321394720907) (lf 614467) (lf 2105535) (lf 1004403881369075724)) (node (lf 12416458905) (lf 121510330671253) (lf 3162467) (lf 5460866824533992112136)) (node (lf 100617059360903) (lf 16040911015) (lf 864774695634141208) (lf 6936804525309719674918)) (node (lf 101717107957927) (lf 139104933028083) (lf 864793387331960872) (lf 1044942878306795580))) (node (node (lf 720655664502898824) (lf 129207314800843) (lf 17249050865) (lf 860290894329774122)) (node (lf 33537050976269) (lf 1794139) (lf 3309941) (lf 107761266720776)) (node (lf 57727649128457) (lf 7315742763) (lf 105563317338136) (lf 8117414162626811232298)) (node (lf 66524816023577) (lf 16577880247) (lf 117661569302568) (lf 1098999268511744092)))) (node (node (node (lf 9597689991) (lf 68723839311901) (lf 16846315707) (lf 105565599039546)) (node (lf 10537312403) (lf 1728595) (lf 3391773) (lf 107764958822456)) (node (lf 1269911) (lf 139103053717661) (lf 102264245534760) (lf 882806691430072332)) (node (lf 35737416622121) (lf 16175194287) (lf 9297942725255005323292) (lf 120959433146416))) (node (node (lf 1138699) (lf 1564847) (lf 139104664527069) (lf 9298276011418640646208)) (node (lf 14429905047) (lf 14832804051) (lf 3506497) (lf 122610312052828)) (node (lf 10805813393) (lf 7315726437) (lf 954868683783176256) (lf 8117414150532183326740)) (node (lf 2007219) (lf 16846332147) (lf 1135039057962696732) (lf 882808893406150712))) (node (node (lf 85771571798154) (lf 1663171) (lf 2056383) (lf 1004418175020449804)) (node (lf 6107144219) (lf 1540295949585891350) (lf 3309923) (lf 6936642379230459625480)) (node (lf 126456052433063) (lf 9076870068535266164902) (lf 131951596208152) (lf 7305757421183091310630)) (node (lf 9076653869361651925142) (lf 16443662549) (lf 1116994970222805032) (lf 8560280145480326545468))) (node (node (lf 87970662154376) (lf 1053962173196812426) (lf 17248952513) (lf 1098983323848310826)) (node (lf 85837127663781805736280076) (lf 121510733373595) (lf 3187075) (lf 6936804508817045258248)) (node (lf 11745452171) (lf 15906726091) (lf 9298023787849274884120) (lf 990899681570291754)) (node (lf 136901614297241) (lf 2039929) (lf 9297978763947629002798) (lf 136901614297241))))) (node (node (node (node (lf 1138823) (lf 1531963) (lf 16712114409) (lf 963883581632593966)) (node (lf 14161191059) (lf 6241738765) (lf 3285391) (lf 14966882352)) (node (lf 121506572181645) (lf 9224371956382669815962) (lf 1597584) (lf 909834885995773960)) (node (lf 1941675) (lf 9224444023324234301610) (lf 819740897712603164) (lf 846777889042399280))) (node (node (lf 13355835527) (lf 12953559197) (lf 2072701) (lf 138550948364346)) (node (lf 3691192343) (lf 133604958691475) (lf 3260715) (lf 107764958855228)) (node (lf 1564823) (lf 138553297895580) (lf 16107307048) (lf 945863683283238924)) (node (lf 11289920815357025861650) (lf 16040714415) (lf 105563585773596) (lf 8707709977384637136946))) (node (node (lf 10403029131) (lf 96718788228421268019740704) (lf 9445872513899808129212) (lf 9150566961834990714964)) (node (lf 10268893321) (lf 117112149942421) (lf 3162451) (lf 134153573490804)) (node (lf 864779649611399312) (lf 7047274535) (lf 14630912090) (lf 1098986071150985236)) (node (lf 2007229) (lf 16846315731) (lf 837769590141796392) (lf 1044942878038360120))) (node (node (lf 11745222795) (lf 12027736550504384708614) (lf 1958079) (lf 1004413777510744084)) (node (lf 12550627475) (lf 16711868569) (lf 3178861) (lf 6936723444023752441864)) (node (lf 26940786663433) (lf 136355549880550) (lf 7084369463003828371480) (lf 1062957275339915302)) (node (lf 35737953558553) (lf 8121147447) (lf 1116998268757737512) (lf 1062960575888064586)))) (node (node (node (lf 106662426919046) (lf 9224227824150620029098) (lf 9445854497302812360888) (lf 7822284278442500816950)) (node (lf 14161240211) (lf 892941) (lf 3211529) (lf 129757338239024)) (node (lf 8117414155484147122316) (lf 1024093) (lf 10201727000) (lf 1098986070345678856)) (node (lf 1941645) (lf 16175177963) (lf 954848888546983964) (lf 1062950674377408560))) (node (node (lf 1122313) (lf 2072765) (lf 68726792364093) (lf 116561118134336)) (node (lf 10268893319) (lf 8929188018558074372242) (lf 3277107) (lf 1004423675799896124)) (node (lf 8191210140627507527822) (lf 193522637176864) (lf 954858788178526254) (lf 1098986070614114316)) (node (lf 16308986035) (lf 132507124990184) (lf 13825703964) (lf 990899682107162674))) (node (node (lf 13624369291) (lf 1153027620231151776) (lf 2105591) (lf 122608700948488)) (node (lf 10268876937) (lf 16443416773) (lf 3440993) (lf 1062972122370768988)) (node (lf 1368103) (lf 15638257863) (lf 131955623592020) (lf 107763279986726)) (node (lf 31339772796967) (lf 2007157) (lf 131953609588776) (lf 909834889485434940))) (node (node (lf 13892968591) (lf 963883583311200390) (lf 1056889) (lf 105014769352746)) (node (lf 14698373275) (lf 136353804877976) (lf 3178869) (lf 882798994580127752)) (node (lf 57727112241161) (lf 16644964585) (lf 9150404799263056248856) (lf 882806693443338282)) (node (lf 66524279136281) (lf 16712130775) (lf 1966120) (lf 1098993770953605202)))) (node (node (node (lf 2617319431) (lf 35738222026781) (lf 16980599003) (lf 116560447045686)) (node (lf 10182981046450943836164) (lf 1071978770998050958) (lf 3195157) (lf 860290894866645042)) (node (lf 1319055) (lf 8389369885) (lf 10470162460) (lf 882798994848563212)) (node (lf 1071961176664260774) (lf 16175194347) (lf 6862972507520915324956) (lf 1044938474622779440))) (node (node (lf 9664798854) (lf 1581247) (lf 139105067180253) (lf 1135020368680943680)) (node (lf 14429642899) (lf 51132995624981) (lf 3178813) (lf 111063829307466)) (node (lf 270361) (lf 1990891) (lf 1135009370343440442) (lf 882803393432010772)) (node (lf 1515699) (lf 7852679251) (lf 8043735265026314502172) (lf 8707809056576439468082))) (node (node (lf 9731940491) (lf 680003) (lf 2056439) (lf 1004406080392364044)) (node (lf 12416393353) (lf 134705007206549) (lf 3195235) (lf 6936606350433440595976)) (node (lf 127005875364007) (lf 16577781959) (lf 10200875032) (lf 882806693174902822)) (node (lf 101717107957911) (lf 16712114419) (lf 12482723880) (lf 1062957276816310332))) (node (node (lf 79724123619464) (lf 1053962173398212802) (lf 17249050817) (lf 107764958707754)) (node (lf 51129237020685) (lf 51133398278219) (lf 3252619) (lf 1044909887320358920)) (node (lf 57728185999369) (lf 7181262891) (lf 7822284261949826400280) (lf 891820489767960618)) (node (lf 66524279021593) (lf 16577781975) (lf 136355548954664) (lf 1062977068562481256)))) (node (node (node (lf 10134560903) (lf 1423205656064114716) (lf 16846250203) (lf 927847088837361722)) (node (lf 10537345173) (lf 102158438020455122562727954) (lf 3227943) (lf 122608701341752)) (node (lf 1269903) (lf 138553297944788) (lf 105562780467240) (lf 882808890453360652)) (node (lf 167129056133160) (lf 16040943823) (lf 7084369465202851627036) (lf 127556503011376))) (node (node (lf 2885787659) (lf 1581121) (lf 139104127525053) (lf 1966286)) (node (lf 31337759285257) (lf 14295916741) (lf 3162439) (lf 127556503724136)) (node (lf 12953329821) (lf 7852597349) (lf 131954281414720) (lf 945863683820109844)) (node (lf 1548473) (lf 16443662547) (lf 9298275991627431346204) (lf 8560136028093227171896))) (node (node (lf 9731956875) (lf 1728707) (lf 2023663) (lf 1004423672578670604)) (node (lf 10537361555) (lf 14430134471) (lf 3342691) (lf 882786899952041992)) (node (lf 126455515504774) (lf 1908841) (lf 1116976278524985368) (lf 8117414160427787976742)) (node (lf 9076653869361651826838) (lf 16980582645) (lf 1135009369000722472) (lf 909835989533933638))) (node (node (lf 3422724115) (lf 761931) (lf 3162371) (lf 105015306240048)) (node (lf 86322065875085) (lf 120410684874907) (lf 3219847) (lf 882806691161636872)) (node (lf 15772016811) (lf 16040943819) (lf 13825671192) (lf 1044942877098836010)) (node (lf 12953526425) (lf 66528306077753) (lf 1080966176827719726) (lf 12953526425))))) (node (node (node (node (lf 1204359) (lf 33539064487979) (lf 17249018089) (lf 7084387493895012302902)) (node (lf 12013723795) (lf 7315480589) (lf 3293443) (lf 122609103093808)) (node (lf 121508719730829) (lf 1810525) (lf 1687747) (lf 945863683014803464)) (node (lf 15906201741) (lf 1941613) (lf 837755296490520604) (lf 107764488011824))) (node (node (lf 11208417415) (lf 16980123837) (lf 68727329366109) (lf 1135039059975962682)) (node (lf 5838675991) (lf 133605092909203) (lf 3244337) (lf 122608701374524)) (node (lf 1826967) (lf 1827035) (lf 136349106503720) (lf 990899679557025804)) (node (lf 12550856883) (lf 132507192107241) (lf 927847086824095772) (lf 891820490304831538))) (node (node (lf 13624254603) (lf 869299194305118368) (lf 9335178535360133824700) (lf 1135039062123446362)) (node (lf 12416393367) (lf 14832804037) (lf 3424599) (lf 134155385471092)) (node (lf 319523) (lf 6912794663) (lf 1966224) (lf 882798996593393702)) (node (lf 2007189) (lf 16846315699) (lf 864791188308672552) (lf 1062957276547874872))) (node (node (lf 13892706443) (lf 118211393151111) (lf 9445859000902036996286) (lf 1004423673115541524)) (node (lf 14698111123) (lf 16711852185) (lf 3244397) (lf 882796795556839432)) (node (lf 57727649128487) (lf 136355549880550) (lf 100065759117336) (lf 1098986072358944806)) (node (lf 66524816023607) (lf 7986667575) (lf 1135012667535654952) (lf 990907379896516690)))) (node (node (node (lf 1409359877) (lf 9224227824150620029082) (lf 8389615675) (lf 9150449851752004452406)) (node (lf 14161436819) (lf 7315628045) (lf 3227913) (lf 134153237332016)) (node (lf 8117414157133615890572) (lf 761885) (lf 85771570970652) (lf 8560280116893024223240)) (node (lf 129754989936780) (lf 16980484331) (lf 131951864643612) (lf 1098979471933243440))) (node (node (lf 1188972292462395396) (lf 16980091037) (lf 114852675792889672658288700) (lf 16107700288)) (node (lf 12282175639) (lf 8929206032956583854226) (lf 3309875) (lf 1062972120223285308)) (node (lf 1318945) (lf 106994141370981130044981282) (lf 131953073455150) (lf 882796796362145812)) (node (lf 16308920467) (lf 140753663541484) (lf 16107405340) (lf 1044942877635706930))) (node (node (lf 13624500363) (lf 1153027620231119008) (lf 2105583) (lf 1004384090159480844)) (node (lf 12416393365) (lf 14295802005) (lf 3490145) (lf 1099000919389798492)) (node (lf 30239724216359) (lf 15638257831) (lf 6862891440528599253016) (lf 1044926379994775590)) (node (lf 93696104730989123407855638) (lf 68727597867093) (lf 1116992771199516712) (lf 945863686504464444))) (node (node (lf 79724190736521) (lf 1035941177349128326) (lf 1056833) (lf 860285396771553322)) (node (lf 8043618171440365453450) (lf 16644751512) (lf 3228021) (lf 828737101985349640)) (node (lf 31339370061833) (lf 1925227) (lf 9297978751853001097240) (lf 882808892466626602)) (node (lf 35737953443865) (lf 16712130743) (lf 16643981352) (lf 1044956072983199836)))) (node (node (node (lf 4764803079) (lf 68723839311931) (lf 16980598971) (lf 136351656640566)) (node (lf 86321931657363) (lf 1071978770998018190) (lf 3293461) (lf 107764958773298)) (node (lf 1564833) (lf 121510733455517) (lf 95667175669800) (lf 107761535156236)) (node (lf 1071961176664260750) (lf 16175194343) (lf 7084333436405832597532) (lf 111063828348976))) (node (node (lf 10201669766) (lf 1564859) (lf 141304224719069) (lf 1117024661869101120)) (node (lf 12282159239) (lf 64327135158293) (lf 3277117) (lf 122609104093258)) (node (lf 532513) (lf 1990851) (lf 12886081600) (lf 882806691966943252)) (node (lf 1548467) (lf 7852679219) (lf 9298113862040845713436) (lf 8707854092572713254962))) (node (node (lf 10537246859) (lf 1614019) (lf 2056431) (lf 107764958461964)) (node (lf 6789122479188201341064) (lf 9003002017000365523092) (lf 3228003) (lf 882782501905465352)) (node (lf 127005875298439) (lf 16577781927) (lf 113259898535960) (lf 8560118003799113007142)) (node (lf 7010591510958326464662) (lf 139104664576213) (lf 981886979388424232) (lf 1098986073835339836))) (node (node (lf 87970662170764) (lf 981897982089117834) (lf 17249018097) (lf 990896932791222314)) (node (lf 51131384569877) (lf 121510733439179) (lf 3375481) (lf 882803392626704392)) (node (lf 10994736881380117200906) (lf 16040960235) (lf 1080969473886257176) (lf 909834888277475370)) (node (lf 12416639129) (lf 16577781943) (lf 1135043453861691432) (lf 1099005865581510760)))) (node (node (node (lf 11208302727) (lf 12953559227) (lf 16846250171) (lf 1080969476167958586)) (node (lf 14295441557) (lf 120410953392339) (lf 3326247) (lf 1004413779926663224)) (node (lf 1564827) (lf 121510666338460) (lf 1179688) (lf 8117414146134136815628)) (node (lf 167130062790696) (lf 16040943791) (lf 102265050841116) (lf 129755526299696))) (node (node (lf 5033271307) (lf 35738222010417) (lf 9445872513900345131228) (lf 16913121404)) (node (lf 10330428900450345598984) (lf 16443416787) (lf 3211591) (lf 127558315704424)) (node (lf 10805780625) (lf 7852630117) (lf 1135012668878323776) (lf 990899680093896724)) (node (lf 1515669) (lf 16443662515) (lf 837765192095219752) (lf 909834889216999480))) (node (node (lf 9731956871) (lf 1614018) (lf 2023647) (lf 1099000914021089292)) (node (lf 10537361547) (lf 14430036119) (lf 3178857) (lf 8117233999950018412552)) (node (lf 126456052375686) (lf 1621353597059760168) (lf 1134990677302902808) (lf 8560136018197622521894)) (node (lf 9076653868811560468630) (lf 16712114389) (lf 12885426216) (lf 1062958376864809030))) (node (node (lf 5570207763) (lf 893003) (lf 3187075) (lf 105015708942384)) (node (lf 121506572230805) (lf 9224371956933029675210) (lf 3391869) (lf 8560117987306438590472)) (node (lf 12550758539) (lf 16040943787) (lf 136349643374616) (lf 1062957275608350762)) (node (lf 16711688377) (lf 13872528070710259417144) (lf 9297996778346138517550) (lf 16711688377))))))
set_option maxRecDepth 524288 in
private def p13872 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x234044812c910f0a7c17745b9861a0c3c18485b88b6f0c34187830b0b6d22160a1888384460932440c005006d2076113881c81c30384108487d874a01b414b41cf8152073a265c3a510f910be19684cb085d21fe420819890fb01b40cc41cf87ce073a43dc0e7025921e6181811d093d21de00a834509f121d60bd84488abb01b42ae4873823a01e2438c05d00ed214e22b885290df11ec40d486d81ba037c006481d82862072435c3f108cd0f0e1e1846690d304f4433c47b0499201e0bc844b089e084408e885289b70ca440344b988f60ec2218c43109b612e2432c0970019218e09180d690c302b40ee485f88420c1242ec0550019216e09f807290b302bc0ed485780be01e242ac06110a705e42244851815e0772427c01f02b921361a7815c814f029c05f483f8732018c1d884ff052d20f61ac8270907301842244835893603ea412c0610da91fee27d80348dab0e6c224455d874a1122280c34f107913fe1a6836a899f0cb421884cb89b6132a25dc4bb099e1f9a27dc01b003a04b227cc003090113d60a0824e89e30e6414b44eb873606520d8c23903610e8e11c883483db08ec1d141d183da0742270c3270da91376143882484cb08ec41c42458aa21572118c25109c105de1188244829305240bb415184a209920a3c14702a106960a581a4899308c43fd424184620902131c25104c5000e2648002898f13e426344db8a0213fa26cc4eb09e112de27584b6894f13d425344d389f6134a169c4fb05a5131627d84c4865f136419744d789ae0cba26ac4d5065d134e269832e890f1374197448189b60cba001c487000511f6240800285a711f4001429d85a6095a12ac25505391f9e09b87e6849708d4125482384ba20fa1bac3751045205e12d88169027096c409481584b620521f2c23b07c9202611b8808832b08ec0ca429986560a6217fc32705fd09de12d827684eb096c13a429386560a4a14bc32b052d076611c81d883bb08e40ee41df8472077a154c25d0551083611b820c841708dc10542ab84ba0aaa138c25904e10b8619482e083af08e40eb41db8472076a137c25904dd09ae12c826a84db0964136427984b609e213dc25b04f50abe12e82ae849308d41244247846a091a182c32706090c06193830086070c9c18140e384b6038a3f4c1fb0fd1207e09e881e84bf08e412f44a987360ec20d1c07d034612a404a484b80f2008c0ae449989f212620cbc15902be0d4c0cb4033832601a40308032896713e4259484987360eaa423c13f00f11d863b08766908b125c279484386ae0d3c206438b87160ce2420c06900ca00323f4c23907de02bc0ed47e788de0cb2271c7e709c615540f285c889c707bc27147e78ae6182c0f485de855b097415647618ec20adc39746df847601841f246db856e1f9a36cc2b70fd11b56075805d0259090e09b82428da704fc06b45c786520ba22b2c34f06d5154e1cb8395067115462b285c70aa6079c2a845c783e607b42e3456583ea07ac0f8856481eb03d436a80f701f21b4a36ac6df01e61b622bcc34f06cd03d636d86d501ea1c0a156c3c9055915762bc855c8c1f037c02b81088bcb11cc1c88440855b023c156424388de0cb42688242841f08dc10745cf8222046c06b45798af207bc0f285ce8af317940f4860e8adb046409380d68abb15b42ae81e30af120fe04282ae907b007c0af483b86ae0d4c233483982f208320d1c14b034511d609c80d6849711d4125456784ba0ab2271c56703c615ca248c4e30992124241bc0cd006d20d60ee80af016e00da419c259069a09ba418c34f02b5084611b8210905f04ec02c8076833308ec0cc482d846a04f412343a3832a0e7e1d1839f067120ae0a4803d02ed20a6393872b05061c8a413c28b05021f82412c2850fe1208e0a4804102ed125e264849688470cc4199842290070d64401482180c201da40fc229103b11d4126481b82860932041c05900ae020c011800c90331c5c0c48790895301ec2494233882211c4233407b89f612a203ac07b022a01d20e7c233039d06c600680ad0362076a40bc04704ed126e2658501093510462098411067120560238278849f08d41274295865601b414a4813808e09ea408c319101f08bc22344d18976133e26884ce89fb08dc20f839508cd043e030814300e504360868111021d123627e848c901b0e6c1d744e789ea139a281c42907a1121624284f107a1097e1fc80bb03b5002e005825e89ef0ea41d3846689630adc03f809487ff0e641d743e5873606620e8c233014a0f940e883ff0962140c27b44078802101c233480b84b6202a1d9c02702bd0eb61d6844f0765202e1c1804f04f11ff63fe87169013107c10647fd831a1e7a14ac3a50529112611d819682030cac1d28298810703f40808057025a020c3fe4447888e112c22447fd80b6003407e81010ff9130e05781f701ad127e19582948913122424f44bd8992130a23fc47f0979128627d84a0900f02c4096480586e60dc43bb44e18686098a241c48309c112b624284ac897f120c25f41938476064a130c2cf04af095c13044a384ae097a05cc4ab09ea128a059c0b501720032056c0b701660032055c0ad01560032126c2350499200e014815e848708c412140e381be038c13d48018f7e0a1c3e347ff822a047408547fd804e04b23fdc1370481) (q (ReplayFast.packedGroup 6 0x115c22e833707960a9400646c986fa09e235ec045008604b2012c02504dd131e05584c70019126e088887287cf044c1f340fb8622126c07d46b186920da2263c09901ad073e0fb81ce896b12d410e44b383b6076405b815c87cf048c03b42ff81620ba216dc34906c90b3e1d082ce854306b4107429b8382110212ec2a105fd068612e83c9067102a61f380a908ae117426384b30341073e0d5885883430b6c0e7829b03420f2a357c2bb06090a7e17782f1053e04d2356c84f10951aa605d81de8d3f0894434469383fa13d224dc49b06591a36188821b09911a2e045812c8d0f200438d4679910e0bc2334c0ed01ca0aba333c0bb03b919963298029074a0ff232fc2f105de0aec170465d83ea15da32dc65b0dfe059c371465b82e605943ab45cd8ab6178c0f285cc8cab0074170465380520572328c01f003a077a268c12300e513263f384d109911246248802e8c9f050c1274649804220ca323c06103251916088811d00e5171e09d810889630edc03e81a4891304ec039446d856e12c20d8c33703610a0e15a828287e30cfc24440fb826603ea0e8c46d03a10a9e1f882a6899311bc26444e180c613c2222c111023a01da21ec2f704f510ee1a4834b08cd10b622e84570796154a1fec35104dd0bd609d805f02590b46195806302590b3e1ce8338858b013417d827a858304fc270888d053b0c9c43d428381ee10ac25840cf853a0a0c06782d10cc5033e14e80cf0582063433442c1853a0e1c33180cf0b8e0a0a14ec283019e0414193831f05960a0a142c4410645033e14180cf0c9e0a7432c428388b2114414282c5088a0b141428283038e0b0436886cf085a1a4a160c2c1084e10ac0e186ae85831b3421481c30d590a0e1628285019e118c22c8451023204841d58283059e0c2432e8189030609343568679042218e4313823f040e0b02167c3270c8d0a0e193832b0ca21a343458283102e1a1a162c667050a19a4067864f064e0cac40b82830cc90a160678285031a193a142c285031a1972142c1c7038611642288443050a1afc22f8327037e10340c686590caa197c32982c508560ff432d82f50c910a1641e81c30d7e1164228845f064e1b2435481c7037e110c365840d0d3e10ac1fe83090c91033e067883d051a19a413086c2833b06440ce40cf819e0a1416783cd059610ea16ac43d0645020604081a4859f033c14282cf05aa1912349c1c30d610b5614e82d50d8d19160e386d0859f0b3c14382570d6d12ee078831e859f033c165828482ef04dc23784bb02ed0a16067866500a2046409082850212198c16386bd050e19a2142c663064e0b1c18f40cf850a22bc06782cf0875033e45288af019d0b060dc81bf0d25033e35f83290d6e1b1c16083fb07fa033c34e42c18d8e0b0435c82b305ea114422f8645037e1032322c329064e191404f82ee9163007c01b48a5914a0b3c35d40cf819e0bba452c2570d7510ee228845f08762292457c1c7050b199c142866491570c9c1958816803300641a3826289630ed442284b08b8f0b1c2e348a586520baa160c2c11149171e22c8451064e0c7418f8107088110ee067840d0b8d0af615e825685ab10ec19382d50639229e08c8121064e0c7c35e8108858b0b14452444583861112422c84507a11afe25186be828f06440a348a586520c9c04282aa907b0c9c195827586f609d235ec327087a0c72359c02104d919ae21080ed0421192e014883c8b83102c1b544f386f609e21c1c38304f5034e06980c7025912761a1801704c5122626080f309e6125c25844878912121a09ac3f9026905fe0bf80e9041506760a3819d094e1272000c0010349154626c84e8896b01ec25a454f836a1a6c0db86570d4a060c33a8683090b08fc0b08163047608d424245038012016a26fc2190c0d130615b83b50a0512160c885c0838b0d0c1af41618cd608e411d8831094619ac11b823b0472056c1988159000a06041a08013114a07140b086b30d361a5c33a81bf038206f433086c50d4a01f41db8207034a22ac2574481897a12021b0c4850981071635e88950c9605d40b086b3002e0d0c0e2854f06c2229c26f454f83c2049408b8239046a0ff42a886c5038e035a0e2c6bd112a049411b8117023e08e411d833b067a1b04362864b02b2056c0e388a5031a001419881c1038a198406b86970cae04240c0869b0d4a02f40798675040e153a456c331072522ae25e8262914b08dc11c823b02b2056c00388a491530e0c0278180914f11fc11848a5866606ca451c4bf08f9058611c823b06b200a40b048a1800a016a44fc02104e1134e128834309a50f8e1638256877b0ef41f142d185a2095a44ec08f079206ca44dc37b072522662738388912f066c2ca466b894619aa415c20706e620aa0a8c343002e0542166c2cd04ad225611c823b1127007c0ac42a7854e0b821e1c3c7078521d6006884110e92246226845d075505060a08246885f11a4217488f80ba017c00640df81be0374446c0310019220e1fb81de821f050c030810f1106112207dc31101f522160a188849117088c4374889815a00340d481da9107113c441410f8306043a41ac835065922161118246826b02ec17040bf826a02fa053c135014d043e087888500c2113c0cc801f0286088c12381fd006d1f8606e8108811b20a426e87e08113) (ReplayFast.packedGroup 6 0x13fa1a8c35507da227a14ec5a100c6008412c887305ca04fc062827100ee0cc41a885750946217424f827b04260a722d0c021109e1aca1bcc3990f310dde1bb837908cd15d6004857485ff187c17f85a10436189a17fc21505fd21a626586c9101606522bac02104b20034434857490d7132c40547bf837a063a369c1fd0da514ee23b885e8a5b14b40cd853a8a7b0c0c191452f8a5e066c29e46d384460502112c22510591b16031805d04f115d6021849e87f70fec2ba4149889a11741d84001840e00040a443b3815e0eca354c3f90d511b061c082f904f51ad6027855d04ed07ee1f781fa84cf0e6413382968d4b0cd41574581865221aa180c33306d50a8e1e181b281cf039c151830087f7088c1fd858108f207fa1fdc3fb05e11a5e23d82488543106c150468388f6193a33ac15b10620ec2330c6d30e6d04d604781348cbb0a2c144872a829f066c0a746578e360a043df463783e219722c1c58303de18da1b2c33106c917e61f781da8b7f21b408445978aa60eaa109c2130bf2153c34b86570d06165c45c8675046e08ec0c486a5040e16fa109c5f90a9e1a5c32b86830b2e22e433a82130d82058422d823708a608ec0b1869b03121a940e082070d8a110421485fe8bf3084c14686c08b2f08ec11b88a90d6a084c3608183050e195a109c8bb04261a0c08b811f047608d40c2818d0cea22e432b85f90d2e06e4330810901e6165c11f81b50d3517e632b821302c208dc08b811f047208ec10385f9039a1a6c0df8661021203cc2ca435f868a0d7a45dc18b0d4922e60b081910ce922de202836a8e9307dc428414f83c6053c3a448b5875e151a35dc2d705d50ed625186ba80ff01fc15b8255876a0952459c2a700da0d62217c311026610ba42fc553076120d609988348b7716ec41744318286091a210c85f052d0c160768421041d0a4608e829106090906218824090bf048c17040eb81d6039c006441d81da217a20cc419083a0ce2457c399093d22960318296910f013413d487b85ba0aec17b843d066a0aa2439c021006d21a6023800c909f0b9401b484b88520cfc1c44837803e00d23f3c23907de119a1c1c38d0671013e027838286b300a41ac475f86c60ce21acc35904dd1d5e198836a87830f141e0846680cb13cc405806508910eee20584fe87730eec1dc846687d311dc40643d387d60fa419c438b88ee0e2c1f483d308191b3e100836c83f707ec428466788f2193a0ffc1ff0491199621d83648cab192c0cc83a504d5194e0068841003e066231ac45d03b9009619980248c3b1f9c3cd401b806a006c01082968bdf008401a45bb822a047402c86cf111d169e1ee822d088d161e22b844b075d14fe1b184108a2311dc1d843e1869a0da21ecc2170b0d0f262d3861d043218d21a4c5890bce08642e942ff842e16ea17ac16302e21d7a113c0ab058102fe17f822d06920bd41d6844f08ae11041f0825707b202fc288853f044e03141e485c9089e115c11685ef08810f263c383c90c0516b6301878685eb14fc17f8391017e08b41a48511006204fc113845708ba03140c2818d088a1d5c17a821103ba04fc03b806300c217242d644c1867e13021f8c01107e1073e1f981ce8bb30fe433342a786b2194a05ac0b5054d16b630185ad0f0914fe116853f0693115c227834910521764220453f845a02fc17f851108ae113c22e853f05e20bbc22182bb006e185e01086548b931724305c61703d607c4305435386a6199230bc61703c618c2414c3a70d611f063e0828d04fe1c8a411c7c7051a1c6a14dc27f0f7d02fe05f829a903b001c01b40bf872202fa17ac46508c6171c17a8836817f02fc14d47c18e560a043f245ad8c5e16b410a86228f3300841fe408590460c6404240bf85fe03540f081b5017e06f401b818505fe007c02f8457041a191c41787988c0717b4301819b0c5d1e66183881d0f8217b43cc862e90030adc392475790421d5a314c6290e651f9e39982b90f411f060bb862e8bcb08b42f245d7836a077a06dc0db01b2175a3ccc19b0992166410a85fc82b70d4c0ad45ef88ba06ec0ed45c98bbe17bc0f385c88aab177c2f781f30aa9168e2d185e28ddf1bbc3c5816d0e910a6e22b844f037a0a6a17fc2ff00e9089e0a1822704951d5e1a9815c8da71f2415b87c08d971b7438682b70e0d0bb617082ec8c531e8415b87988bb30f741b5453f87c214fa17fc457089e0634116844107ba0f840e081c705fd16f60fb80af0da5168e2ec82150b1d14fe1ee82f08a630b84175450988ae113c22083d90aa50e761ce881305250f26284839e85ff0bc409f82fe811f0f24047451384fe1e5a17fc2ff01ad02fe22b844f037a070422140a5814a02fa288c44f08ba13761ee840c8607039c181437f86fe085c10d85a286ff16f410a86288303144429f404988ca118c1bf81810d960124096408d9052023426e828f0fc90286050810c8a23144428982190a61144610b821b0a211bfe1bb83928dc70884108468b8d16003219bc457066e154a047c08f055d1b4604e847481030edc04046cf8456026c08446cd811e04d2345c46508c6021c34546cb809618e2042c0850145167e10b859e86070c0c182429380c60a4a181c30305460c9231cc37f030109ae1a8826a89a3044c268461f8c7216a410c861e866f08b41ec85e4854b))) (q (ReplayFast.packedGroup 6 0x102620184090231196620884d485470a8c0e44129822e04a403c464d8bb20bba2e3c13902111696422809484d309a4177456d87a610322abc0c30196035a295c6450b8d144e06c80fa89fb202c3e044fb89aa115426e44f786460c9420c86ae89ab0f74238844088db001c329446788aa112c20641438bf21f2a095c3d3025501de0a1807688c704fc03b445f818a034406b4459911221b2228c43503b910ee08b812900ed10d6226845d075d10be1b784d4884b10b41d7441f88f61a4a20ec52b0a6e066c28f440790a207ec1a5836a8797001c002836310e908fe11f8610856708dc20f811881d303a4072c0e5001903261cc86b08183030406483270566016c07e81d885031c5c14087968787144c3cf43c1822a218a1dcc239015e035a1dac09905850dde09f806101ad0d4e452801a85670c9c41a805a804f009c01180d684df0d4c13782a6841f1cfc39e82b30e8906862078219085d03b60768211041e202c0d0841c8017002c1bb4385801610d2195c00b080d034e00580d28547002c151432980161992193c00b0d790b5600583c0858f002c1dc428580161fea127c00b0fcd0936005843a8467002c1e14089801602220ecc00b09f504b6005883a8107002c041412b801608ca093c00b09ed048600584fc8233002c23340d7801604b2067c8b103b901ce00f884c801701cc00583e3076901ce039832b0c7901ce09086b700e60a0432c407381ae01cc00583b508c6114408c832b0d0a0ec42d2869d049e18ac11f80cf0d4d035e09080d70d6d0486455883d08c604ac228811900ee22d2083c33306d1035e13f86c2819f041c16a407380e6035c067800b076a0b1c34e40d7819e002c1da8121058e035c0b7868481af049c06b832b0aad049e067800b076a0b2c1638121017a198a090c00b076a033c163864c81af033c039800b076a0b2c2b640cf80160ed4194832701ae033c17540d780e6049c194811901ae0baa067c09d063d02460f8837e80e7024403980cf0d7e06fc00583b508b211441f181bd0382223436186a708821b1c19d842900160ed41938323063a03c415d846d0d71024603980cf037e002c1da81bd031a0f8c08c812102121afc44686590d4e03cc00583b5064e229c19182c90576109436381d90d7101ce44781b5037a07040df8073031a060c22884590882002c1da84630256049c08c812108be0c9c195881706460c741c2860f05760f2c04888b880e706f408c81bf024204240e0812b08a209340398685050a002c1da846308b204ac19381850892141c2f28322850b002c1da832702320484084845108b20a1245cc87f067107160b981c4911f002c1da82c70652102c17442d580160ed419382d4911b198c007864c8b4b0354194840b05dd167e2cf85b084ef001401a400b801609f413b400b907a002a13bc4a30d6d002e193832b102e09dc00586c3051e19622cfc59f0b49132610b84c891130f5419c433788e60e4419b83ae89230edc19f842906e60f4427684a100f60002240c1390b9e0422035c06b00190a56153829506b1071600b84910389098e240826290ff0d3c1a6802b001921d620f841901dd21c620a844090db1174227840c8a770d3c1b4425984b214ea113c259044d0d5612c835490d7096443f441984b21062075c25901d516fe12c85be90bf096442f465384b2194a29fc2590a7d0e2e12c838a87a709641e9486184b221823afc2590ebd0e0e12c83828d170964345450984b2142219bc259066d131e12c84c6859f096416742c184b20b02216c2590859219612c888c81bf096406f485d84b221d2427c259111d210612c8888906b0964432439f84b20e7a416c25910b9154e12c855283db09640f6408384b2020a119c2590465104612c8410815b096405640ab84b202aa059c2590165003612c800c8673096419c413388ae0ec207dc13301f50ff60fc83fc84cf01ac13342c384b22102042c2c301090e761ce88a483630fcc0d84799851a1c6224fc063093d10e635482ee8223082c08884390419192e12c813f0c9600c4446885d10e1192e12c8075108e017c42e461f90d6191a2ddc2590b7517e616e864a8b6b018c03c419d802e0d1c0b2819c8b430fac1ad4597873214be23b840b0761107e12c841b083e1d7a283c52f0a4902ee05d83f90cbd137623884dc8a0b115c22144ff87de077226dc82d0862016a1b0c0bf075d0a4e1c883aa84b7085441a42598a0a096412d829284630cf41b0823085270a4c283437583e21a320ecc33d08d906961f781d88173081c0d280b906e911e61118696849711e440d40fb88d203ea124c479049108a609e8229049507fe23c822303fd10e6225824c820301b408043fd834e17e21aac33306c6165a137c8b3089107de13780210bde01840fb84cb07fa06620fbc23b004200dc2f780610caa04fc26d825906b2200c2ae835503ee012c4444435887210d423344b983f217e2137c02104de00d21f6c4ff076109be010826f006d0de6346858a86ab0d541fc889e84df09bc369860284df04fc1f683ad04de018c0c6807684df0fb41378379097218aa137c5a106f209bc1f683b084df09bc2d0c23d0c050e8e184830f061616d214ec06300ed09be06a82a707da15d422683a3004204fc03b806304de128c19886c5053a195c11e85c88aeb06341d643ed853a) (q (ReplayFast.packedGroup 6 0x33c0da808b054a04b20abc2890f8d022e02a80ad0472022c228412d819e0eb2046c027036a02342b2864c811b06d40678027112204b426881dd06b2128c0db818f10160232002c00502b904b64588027019e06d4448888110c103ee1608846819f055c07d802704720e340fa80cf030e209402a80ad0d0a04b40ee41f588ee0e9c3324157804e07d4067802700aa02b41c68685072208e40d481ab034e20b41c1855302ae09041d4834d06910906134835a844f0e9c1d4834f0d79022e038806f003e022c06b40cf804e033c0fac1a90c95033e01380fb071a1a141f380cf00e906be381879302e61f6a07dc02703a607541c686850bad022e045882c81b71f0c145871a815314fc025c22d09a9009e12e802703ea0e5c054836a804f0a740d78241004e1a0c025805901521614122805500a20ebc229864b000e1adc037822701d2036c09b80fa854b21fc1b54241804e1a0c054860a835f012c0fa829d01520164013858709461d5c1b5834d035e13843258815060614f422c41af83ea02a41b5834d0096128c21a805500b2009c17780b305c2197c33c8458816b022c06b40a9809611dc05488250736061c1d740a988ee0a741ff85e90096015423b829d07fe0ebc1ca80a9048207d41b180270d06154c44480b5027e0be205ac07909ba017c42784c7016a06bc15240a9848211dc14e804b03ea0154013868300e201bc1d78405015200c427142f98c5607bc2be42a18f0a1bec0b28752848311dc14e83ff03ea012c251836300b2009c3418587075e0e540c48183067204c43dd8241026d0a760c6804b80ea07d417c84a300961d5c1b5834d09c21262025c1f505f2140436f829d009507960f28558809711dc0c7843b088a0ebc2a982a1009618e217cc0270d060be42e481f5053a0e341d383a905f210ec01386830ebe101411981c9019a138a17cc1f509460ea41c6802705f220fc1a8865685f307d4251802705f2195a14ec3ab03ea062c25180270d0611ac122813f053a1d5c24cc3510f8111ae0c584a30f82062c23b83ff075e0e541a8446583de078c2b543ab8316009c251882286a31b141d5827885f30d8c21d838d0d8a0be423184e10ad20d4409342f989e61b141d5427585f209d20fac57503e911662dc87c28847162c2f8821b0bbd07d60fa84230759103623b840c8847061409984450dc50f662d581eb0b390f263de878502e61bea0fac57503ea0eb21dcc881103a00dc17781d90c2e19e407741f583ea01d21b0c1370f750d2617780df08aa108a133c65b0ddd07d60c28825031607d401386830b76172413342f585ea1d2c0b5879484cf128c1c6889303ea009c341843b088a099c22f86c50cad099e01b82ef04ce17a40bb824187921e1c0cec241033905de3a9878502ce1ef2090c13f0242216a09bc177026d079e2e985c503ce176a196c4cf0af50bae34e855e83eb11dc013805d83ea0ec2025c05d009509761c883608483066c10d82150bfd06760cd8595042e166a0bbc349043608542ee41378b260f642c44131835a0832073c13101cd04a60c2884881cf11ac12040a988ca1642053c2150c49009e19b8026814b159436f4027826e02a4052825d014e04fc2da8757102a01640de886f03c2211c24d81290c961374030802701ce06340c181b50b0e082c29e819d0bd218fc31582170d1a225c0bb40e7860e16e407385b684bb029c03a419d8f261f64381875d033a1dca09bc137075908063f986db041d04de05383b88153080405240a781aa0296052888b040502962cb80a5111618aa052c0a508161162052c59703c2102c016847709520eb41d8838d072e222405382e308de04dc054832d099a12642be80a50c25029e44086c90aa604cc2dd802d05d6029c183825d0b7115a6440841904f5029e2378137065a029c0bb40a9861a0c2c32140a7899a029c2f9819b0c09029e24c80a9014e15a226ec8330c92215a1fac1ab0aa504b60a6816108ee19d4099814904b204b420683bf0965037e1fa81188177037c0d9408d8176023222cc3ad0773063403a438b871613ea157c28d0e39022604482ae809b0ee4026886481d308dc07440a3903a028a1c5c38b07d613720fac395072e11620f8c1f50ae607c42bf45e1904e1c9a2e5c70102da1d62188c5f10622162a074c03701d2117a104c209011606ca075c0eb110d133e2f381e90c2111a623484ce83cb17840f285ca84fb0a2c13e87228b1b0c3c185858c8b231a2c006808908590ace1e982b281f7174407d85858b2216140f385888baf175c0ee40bb81760bba025c04b08be22020fac1f503de18c2361c017002a1d6a35fc2790f811af611c83390d0a08cc25943ab88c622021aac47706aa22441d5840d072a222235cc871064917de04f82568ba317442f381e70bed1ade09f84c68d5f11cc220436188e60d82353c47310bd1996119875e8b031a1442c4423884619e417041df8d0a077a261c5651105048602f805d098d037e11b811902421602029c06f00e2037c0298664854b0a9417542d7913a0b5a16ac4730755056616a85668267112c0994027804e05621dac115076a130a011c02302bd11b6002846c86f3177c1bc85f08d3b07942e843cf8a520f3c293458188360ce21fac58107ea0ce2349c7370f860ae43e4468587ee0fcc19c46658156035a331c2b90fe1) (ReplayFast.packedGroup 6 0x846278854083d71c44400872c83d30b144574033801600cc0f5814f0b9207a20f5c24110a107a6019821083cf0c84045419d86e60dc43b84181829e002a048c243012103e62398509075d00ce005814f006607ac2e44033806606040c284eb03160e44005814f004e067404f81c70f0e03e406783cf0f91067634d83a9074e0f0410f8383069a093415281e8812308ac0484181904600ce005814f00a206340c48183066e07ac2c384eb033a090c0c08033026e16142e8851303cd00ce0198225844a05bc0b186e484870274055419d8dc608340dc85ce8303002c0a780270f0e0d84150819d030107ae42883f306960e0c21a41e981b609d432b41d98bbe108c188841d0485024604e8480806700cc04881eb07b2137c30840ab80ae02ac23a4145855a1982073c81501cd002e0a2800b00bb11dc02e41a5834a07bc0f48606834b15c40f18562817b1cec05e8702801705140ec8477034a06ac3af855300160eba112c74b02d21bc20ecc225028a11dc0ec83a7066e0e3415984e3004e03e4294851d0a360c34264423385ba09aa0ecc145004e0fa411281d88463022c0f241d989c60762112c1ff028b11e40a2864d048905160a2821184ce0746013851e828b0514013835d0f0e0bbc2ec818509d61db407c85190a4e142c28b819103a1055e13380270266036c32b830706f60b140c58391030a1a5c29482110a3a132428d4145875a208c21a858708f2009c17882ef0eae055c07382bb058a204c40a831707320ffc0a2842108a60b7c14880d684471474287821b0a51087e11982c70391083e16583248403009c0ecc41d0f0d069e1eb833883330c9c02d41798822179208dc11b02c605bc373411b8de605a43a641138136020a07ec39b10d503e63c386fd02ca1d52073c29b0f8d00ce1bf803281470cb41c982ea80ef0b2419240338066188410c863a80e3086c07340378cba1fc41468726805300a439380f70e2100ce1bf85aa805303e4079873e8043046c0894013802600762518212802701dc01c8071004e22c401481c3037e091c00981830065004e03b8037003a00e401481bf116206e40eb80710386091c0e3818d03b203f405182b10042004c0138199094605e20ccc36d048a1e243c7878b0f1a1e143c08429076e08c2014c4a3033200e403b8029004e22c40c48183049600ce0198602833301dc458803900e200dc0ec80290312092c0c6801d110205e40e084030786066413d82c505fa185c35d417989fe138c3c34029805200e403b8071044a00e4014807700b201c41778179077201dc10f8183036a04420bcc44d07f2088a014c029007201dc02c802700e222c4301830502f211741dc4029894601dc01c81f100b21e1c1778077006e008401c807111622204101829f0d52069c014417982f200ca05ac55b0ac2066c2bb4087810e02d2045c201041e0ae40454197832e191a112c2350862193c112821f089a0ee212ec3510f2d07de138874082bb057430e419986fa0e04204415d85ee18a2096c2f7055504ae359889f0742127a005c23907de002a03bc4a304ba01dc01c812b025a220440e88b1109e0574333860282bb194c3588198825704ac12e803900ee04b44428602825722c403b88810072043c14e861f0c8e09140c2868680ef220403b81bd036a22c43df835b0f8102fe18785b080ef04b40fb881d0072097403b88b1109e02fc0ae840b071e1684109812a82bb07dc44d8299088a20bc0ae4077903a00e44278077116206d421c82028447080c111881a825b00e44408281025a13cc12e8873017e22921c9c1ef03c615ba1bbc87d09f90d6e434830286a30d443cf415d8726226c0ae833109ee17821a8c2870e2d0c6618c810c85d70bac196415582fa055215fc3ef1081066632982bf033107ce1a8855b03e6178a1a8c6370b0506862f885d50342162a1a4c33106d10c16440881d0ca6180a181c04f060a22a213ec27d0b510be6456836883cb0794232860d03d20fea039c0730bd50b3e10d861a857f0f5443642b58f0e1d340b5879c817f02fc37f42a7822e0422152c2cf052d06661cf8198853b207405688b10c6a194a0f9c1f30be907c60f8855484fb163c0cd859884e31fdc15c87ee832f225400f889300c2065a0aac155067109a6342886084bb009c01c424187e60fdc1c188908447088c101411382260422098c41b0261082611d837683bb0f1c10441d5857e0ef20d4c3830aa60d6a0abc1570f85053e23d84f4819f14b429140738c0218b40a78614805300dc40e80ef03b1009e013807307de00a4067805503f2074a067c073004e033c01484d10971033e013807307de00a43f480ce80e701cc0c681a90759074e05681da835301cc02a8029004e02b405240cf8ca200da039c075019e01cc1c68027005203542c04073819e009c03980291122035442c40cf80e6033a0c3c28b0e390576187830d0b65033e0148027110200dc45880ad0ca2220c44883f3070502de13e85e080e700a4013807309a20296261836a80e70f9c0148027014a01cc441836a805300a423b80cf004e0fd41d7408d8aa20e22045c2b50fd900a6014864b0352009a014c08b09c2009c06783ad086a023405b82a70aba05ec0148840825b1c5c146879e816f0d340ee85d9016e09c2046c1d303aa175a045c08d004e06a44278055015a)))) (q (q (ReplayFast.packedGroup 6 0x14a072c0e503060144130854f038e058422d823708a608ec0df81c3088603a433f86a30d3219c4348842b0322081c2ff40e98306058411b823901d21a3c33e866d0d020734103842b0c1103a60c18161047208d407581cd01d2064433d8673085608fa075c695090a19ba074c23904760c342fd40e5830619dc34481bf03861a8424286aa809b14ac32284d10099035e3f587f9056e1d0a065c1ab0239031e21480388187214c13240ab8752049c12683d306d5029e14b85408143003406580c30331027e1b685650015007e00f80348137128c005409982f606c40aa408f85ee013a042c1650322170a033c4a30f65017e01380b6807320ac10384a5096e0872018c03105a900ae015818d018e027c015822f00620164063803900be207c283853b0329017e01588110946031c1a48813078500e60c1802b805608bc18d80a08057031c1178067021a023c015807700be0214018836d08e214ec26a8455082e00e403786cf0e920a8a015c22f00ce008405480c7005604e423a860f0fc2102c43f83668057031c1f0802a811f047c153402b845e019c0108319018e0264047802b06ce0d2c176402b845e0c6404c808f004202a408680c70a7600ac2df811700be135422a85308133031c11780990af20d3c1ee865900c6072204cc22f021a008405480c7005603fc2df8117010a072404d809906cd026e20581c8810b10dc21983dd0651019e25180c7045e071c0df809b013a029c042803106d20d3403381fa810b02740638369020e0db41f0805f07d602140928530814f08a4117880f0ffe029c0c284490026122428380aa818f0e4411780f8818b1c2c0b2876481630334009408980ee17ba043c3b700fa169203cc01300e901de0068012806b004c006803480df001c01a4063872202da030c0730206082a026c13b0216026c02640538d720c7a006c00d013a014c08f800d040a01642e3405f86da0d2441482f907a60e12029c00d00c6014c100404d909e01da018c44f08ae1102006c00d0242084a006c00d05ca009c0268031018a03b4037845f01d618f407d839c809b022409f807500f2015402f400d811204fc0068061104201e432580c5010e060c030807901ca065a006c0b1018e01bc06280310112009c1b68135001a095c174804d031203a41608141028a0c7c1d1862f01ae1e6a02fc05f098d04d601385ec818f02c402a8089027e031c03c40ed81da031409f8027026902c6013800d027e0ba40588135888a04d2090c00d04ad03b60448120818f017c35b40898382009c05b81fd03da062400680c701120824013813f01da04d6168863c81db114c22d844103420c940ec819a8113035424d404d827e0134030884f1166224c36681d6809b225401882c1009a057c401833306ae0224170404d912a003409f825f01da021c02682948113003409f82c1011103b609a825e815f009c1b6409f880a0db2024c04905c101b603680ec801b04fc1008215047202bc193809f006201bc006808703060354072c1db01ca075a04fc09f0b7a0856100818300c6081410a82e70862128c01381970b9216b210ac0d500c504ae09587f7067e1fd2095c33b067a1fe2031c027027e018c03c40eb913e04ac19880ea840b0624100c02700c6118a0fdc4fd031d07e616b81c883af075c0ed83570d59018e031863c83db035403a41d9861e09f20d0c23705fe1a020cdc23705fe1aaa0c9c2af0fa900f63bf803d0e5506063858705050e1b5a0bfc6d5004606520bcc2510fb9039622e8448812f082c0bf80e48107025c041417787a610320abc1f9057d053e3698012829b0944131404d827e01320a2c2f502ed047619983f30965046e1cf8448810705340b080828093113402440b7822602da033c067052d04660bd810082270354009406d8caa01a4036826c8207047414c41018586064a07fc13d0b7d03b62ae804f020102de0c680b681bf05340b0811281af09f410a85a3033617f205bc0750a8d00962ae835903da00940c940ab8f360a2c38b40a9823a045408440738cd605fc13d406b8b3e01cc16782050432167a033c06700d5029e22785048133220c1014077820603fc06b4073814e18ca032c66b011e083410583c50cd1012622a845d08c2037a019c0ab0901002e005818b00e5002e03b800b01220194024803308ee0e2c039838d0ada0f340d04077804e002c0488065029e0124019847704420e2c039838d0ada0b9c03b858d04461f42039c03306aa019604c818d006602641d3802700160e44048804905ce0c940a780b700e6132c0324099813200cc202800b05ce0d8c0488179064a00da04cc033015201240c180270016053c27580728093046c024407381220762024c0730092055c024803308ee002c1b183a707220e341e980730d3604641738419063a036a039c18d0093060410082410066002c1b188b705ca0b9c03980cb0186026407e81450386063c0dc8457072a0e64024842d01da0aaa0a2c03308ee0eba039c00b0122002c1e0814507ca053c01982e706c622dc0fd822d00e60c9434941458066060400583c105ce0b941b188b703f605141f28072848306041208201806611dc1004241801600cc0fd8363030622dc0a7818909d60b941738073028a032c061824104260c9a120c0270016024402d4145828a0722100c8490401) (q (ReplayFast.packedGroup 6 0xa4027871500c21244103872305620ae40f5808b01021c9a030c0b90e29013e214800f00fa03cc1f8801100720ac415c87790ef6013c1438776809f0edc0a582f7009a018402782d9025a0aa4004833504f5013e1a182510142054401d84bf085e09ea026c2dd014d00a603880730852006c0e084a302560194033811300be06f40df802901e600441098085009e01340ae40858946006c014807100be03cc1098065022606f412e804d82e60eb4042804d0b1d00a6038807300360704251812b00ce0edc02f8065029606fc01482b903d61c9c047872304a60dc406384d709ce212a063c343068a1c842fc8712805310a41db800f00fa021c1e8802909da13bc27380cf0e4a023c06340cf898a0954179804f018f1c8c1b8884a815f009c1b282db114a09e2039c4a300e607043d0407380e6102c057851f00ca0594039840b094607042b2876680e7128c032801b038201cc3fb80b782e602161d6852480e70704032802700e61fda038c1bd038201c425187d680e306f403884a3003601440c94071894606f400d87d5037a017c03383b7010a128c0328071077603c438e840b067e003c03e814b016e15941b683410d86009c0c1805b0076011c0ce80e909f102de2e08085894606f402f806700ca01c40788085067e0edc38e87d3016e031c023805b1032009c03940c7837a0dcc02f8065001e019c03e814b0f9a033c14a8758810b0cfc00787d30f96071440c4071867e019c1db805f00ca003c03e814b037a031c1b9808509461c743e98071012a037424984d30f9501c62518373067e0edc007807d02960ae415b87d10f9e037c3e680cf0eb201c40a140df808e21ec3e580170686053206ec05f00ca003c033807d022606f40d180950396125440184830eb2172c1af4085818e0dcc19f8084819f094c0208876810b128c03383b700ca052c0de879108160dac2b28341069a1d643e58251090e0212063c33f00be01940078067018e021c21380cf037a03740c183e30e3d03761f18772819f06f405b40c7837a0ac412b80b78e3a060c3b74065822606f42518701019e128c02f8067022607040df80650e1a128c21486ed0922081c05c82b105721b2c045870501021c22032c0cf0946017c08981bd036a07040df80c70e1a0cfc06e80b700ca1c2206ec18301e9031e251811303821c3406784a30226006c02f81830dae0fc40638706819f128c089801b0e15031e0478180817f081c04540b780ce044c02f8709057212440c186ec80230044079808680cf044c0da806709461bda042c017068e05940a34067816e019c0da84a308160db42b287510f32060c3b584eb010a1e0a05bc1b50036128c3d84067838206d40de805f022602dc00d8067017e128c14487ac817f1ee43d286f90f6e0cf400782830f6a0af43d840b7836a006c05b83e30f6102de0da83e30f5e09fc3d48799036a06f41f187a302261bdc0e0806700be060c3b5837310961394274847f09b213043d5804710f612743d340a7857604b4004887a811712d4258407382e617b2038c1c50f21019615c8065084e021c147871880d30edc0d140658022003c36b4063827a0422030c7df0eea031c390402d8a9a03f4067402581ba0bf435280e28037128c0c68185005a06f40da81bf016e01e403280df0a5e006c23d886707da0454053401b816e14bc1c68063004a150400d887d00c201a2012c5ef004a0fb4225820d00d301ac07286f080cb02dc03c80a90d3e1b54089841d0de500b60de81b5038206fc0168065031a061405b838d01520434010852b0d3e01a413781df00e214bc10185c703d21502038c42d073208ca034c02d0a5602a41084065816e009c0de8185031a128c1c381b503c2018c03480650a2a152c2998187081e01c429b8867025e11a2034c11100e601a4072828080cb145429982190a95017e25181bf00ca1d0c02f808b037e06f40da84a3016e0614099820d0e621ce429982070e69022e0df84a30816044c36e836d0aca009c397873302ca147a040c2f70975019614681bf00ca128c388406589460192000c3730001019603281c1037e02fc07681b50e6a060c398880500030004272884a8003128403d83b7000101960e081bf017e03b42148387037a03e412b818301fe0204223810301160194082802701f5041631382070e61020607c808105ee0c7c0de81c1037e0e1c02382f70d6a1b0412b80590e660c74357881f0a0d02060c180ff01f2095c0e081bf017e03b4214810506e6081c39e80bf067e020444c84aa820b095c398410389221cc207fc0f904ae06fc0da873481f71cc4103853481f303b40e081bf017e060c07c81bf036a128c39a40f9856212442518730811b0cfc04683d081db06fc0de84a30e7102e603e83b7017103ae11e80e481d3094c0bc4073901201ca072c41d004e180a026c0590099037e1cc80c3804e150203cc00d00f1030623680348167004c006841d0026003441b806f016502fe2518744816703f42a340a1802e228c0a84097861a02fa041c12303b6008a024c0b30091014e029854680d3025c03480c280a706fc06f8053018217dc00580830141037e07281bf0026128c06f800a81cb004c0df8183031a016c450804301ca1b5442683ac81cb0984005405381ca0414029822d041d014e07282cb01ca04140e38453031a) (ReplayFast.packedGroup 6 0x7c00785ec808f0e4400980d5008e01741c6802704ee011c00f81d50bde01240a482e907b606a2017c02f004e013c2dd802e809f0c3c2d7402f809e0084183854700b600bc1858542805f10541cc887900be09cc1eb81a7005e1a9a02fc473072210fa02dc30d0a95013e1848545004e1902002c39b072e0e6400286c8806300c4072404b880a011c1b6404182a60262018c013001a06140378100805b0094018402b8a92152c29b83750a290026202800100b6004c2038009004e01bc23b836301621004020802d019200aa020c47700960e0c02784248057016c00982e701620b94004802704ee128c23b8001066a00b4414802b055a07240c486be805b00041d7818b008100ae004802700b601bc058801305ce0004203814f094620a4015805f005a1d8433081630a41017e31487870bd6078c30c405b8012000404d400986d20d3435883490946016c0ff805f0a0e132c0048195030a060c35f405f800201e44528029031a039a02dc4a30002151c03c80290f0d013e17382e50acd013629f80248097154c05d4047916e0d341cb802706a61502022c39b023a056c005403180620daa021c22b0005007600e80aa8083007410f403f803a056201ec01d03e900ee00e8556807300741424031803a0932017c01d08e61054126402b804e11dc1ff8538805300044428189031a060c02a8059006200ec015803d005200bc19283df10da20e4072402f8002009c08383490a7600e4134802e805300c40c68189001a009c00084fb0a7600a201ec66b0646105c025402b807600c403b805900aa060c0c681890002221400680270b4e00fc051802b026200e413e8315007a17340b781630dd100f6013827d062a003403b88310b9a05bc0b8870e805701dc0068027000200f40e38041005620e429d886c8057028c13e883100560c540d785cc8083191c017403d801a028c013804100060f7c1ea81e500720c4c01e80b4808300040dd889d0082128c0fc404184ae08c201fc00107de02b40ab83fd10c2074c0a981b9016a076401ec2ff017900ee018805900aa06240008885007600f405683fd007e0f8c0358790807f01ac04b8792807b0004442800d09c500ee0188055031a012c2d384a30d820f0a018c001001a22140184039873e20e2018c02703e500be013827d001a004c01582250b9900ae0518219034a04da014c013031209240c1818d08e2012c1ee88710136115422b84130946204c0ca802900aa218427140298a0e0f0a012c01d06550086061863c8013002408c401b89460066000809e802f0e6c060401588e60a4a007c4a3001d004603781b2801f004415a800f002603542518015002e058c3e240178ec600560b381710002128c3aa40118226003e008801502e2003a00ac01500221bac0b1800e802b00440b7800e80230044007817502d21d3a008c6e10dea05ac007c00104cd000e0e480018002000c00d800f09460042007c065002e0004001805f001e044c00d80150946102c0108765018a00bc245847f003100862b28002802b128c3cf401187761f7a000c07300e2019c00084a30022000c0c1801b037a06d41dd87c106ee0c0a008c21300be019c032800f00e201cc01c8429067e1dec00a871507e20a1c00887790eee0ac417b831f0006102c0de81b5037e0084054802501a6018c0528202802b017c033806500e201cc214800300fa052c1dd840b002a00ac02c854a802b1dd400b82510ed2003c00a802f02ca15943a340158916123c16984e70076212c02d80af1009000e0338073076e01c402f8065001e00a4001833f0852128c01c8001002a0f442768183098a1dec046836f100a204c023843d05e601fc3bc401580be00fc04980f1007a128c032807300e2000c2148015042600a400d81bd03821da40b9804100b6011402180d30ab600c42af4041804e00342ad403f807a017c03984a300ca019c03880030852005400d81bd038200fc020876902e6163c0188592808300f42518065002a00a400d8059016e1da201fc429017d00f60c18028807310a419f82b901ee021a00ac4a300e201cc001802900ce017c00a84b10956139c214833f03061df41b98388802b128c014807100ce081c0c1877c8007128c00d81c1025600a40338073076e052c02f81bf0fea00f425884af095a013c33180d70072000c023804d087a1f7c1b7834304a20cba001c05f00ca003c033807d0296006c3f282530006005400b87650bf21f7a01cc1bf0382006c06b807300be198c033803d096212bc25e8065007e006c02687e5008200e2027c05f00e6019c014803d096201ec27684ab094e12bc24b801b0fea07040958051076e01c4032800f00fa02541e8821b0ffa05cc0cf403d80e2019c00d82070073060c3bf402980ce01c402f8065001e01f400d84a300521cac07987f500720254249847f007a00fe24e87de807b017c03880f300ca003c033807d012a1254246807300d2072c00d88030eca00540b6802e8073006c014805f00ce019403984a3038206fc33180d700721f7c02687c080731cac33180d700721fd4007807d0296094400b847d097e127201cc03d007e023c3f2402980e201cc214801b0382128c095806700be06fc014872901e6004401c82870db207dc3be808f0fc500a603880730852006c0e084a30256019c032805f037e))) (q (ReplayFast.packedGroup 4 0x9c08780210b5e18bc023862308de00bc06c825a800f00042a384790002151c00384a30166002a003c0070aca00142a340078a8e001400380150a6e147c0f7850c802b151c072839b004a0d8c20c804d002a0b8c0368540802b11dc12b831d0096036a003c54701ca0e6c00a80330a8e005423b800707aa006442f40078a8e0054173854308ee03941cd8843076600ac003824f039e119c3af801f02fa0ed408d400788ee210c17382e50736057c00e8023000e04a412b803f004a0f2c20c803b03cd00ae05986d0802b151c07280150b9202cc1da80310da90056059854701ca0054048802b06f100561cd85650029012e0c6880c8093062402a800109b5011e1d28854808b01bc01c827701dd006620282cd00960062019c04d0029003e2b2883108ee032c2a9824e800b00041d6800d075a001420f805d0722009c28f818b006600aa002c1490026000400282590a2210341df82cd008900160e8800100260eb41c88027001e128c0c6818b0d2e07c41e4854b0a6e085c32b878701d614cc0028807076100ce04e80328083089c41840318002010200ec39b02fd003600986d300260034068803904ee062c06680d5008e072400f803100920e3413481dd003a05dc2e44049802600342a340318026035400f84a300621e1a023c04b008e) (q (ReplayFast.packedGroup 3 0x400a800d0b0e004c002801b0006060c0704003802a001400980170036015c00684350b0e009c00e8003001e0024430800b0602004200ec005001a0e6c1f480c1013d006e01388a10a0600d4005884d0736217200bc015004e014a009c0050312004a00ac0050027003400980150002128c0058587001d0056009800d07d2006a009c0170112128c00687c10162004c0db818f115206b42a983531015004e009800d09461f0401b80270032000c021822101a200e417d8044801b00041c684a3000a0e9c1d4802d001a1154005809f00820d3c01e8083030a1b52003c00700f2005402480e4802b001c03c805900a2) (ReplayFast.packedGroup 0 0x6151c00084a300ee01d401480070f0d000e00280190946)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13872 : (runProg 6 (evenMask 217) (s13872,get4 s13872 0) p13872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h40 h48 h82 h86 h88 h90 h100 h102 h108 h112
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u104 := (R u40 Z2030 40)
  have u39 := (R u48 (R u40 (R u38 Z2032 38) 40) 48)
  have u36 := (R u48 (R u40 (R u38 Z2041 38) 40) 48)
  have u56 := (R u48 (R u40 (R u38 Z2044 38) 40) 48)
  have u8 := (R u48 (R u40 (R u38 Z2045 38) 40) 48)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s13872 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u90 Z1436 90),(R u108 Z3105 108),(R (R Z5466 u36 36) u100 100)⟩,⟨(R u1 Z426 1),(R u40 (R u38 Z1928 38) 40),Z3319,(R Z6358 u88 88)⟩,⟨Z708,Z2343,Z3875,(R Z6829 u34 34)⟩,⟨(R Z1075 u81 81),(R u113 Z2743 113),Z5040,(R Z7489 u88 88)⟩⟩,⟨⟨(R u65 Z118 65),(R u90 (R u86 Z1531 86) 90),(R u127 Z3166 127),Z5661⟩,⟨(R u90 Z504 90),Z2115,Z3517,Z6478⟩,⟨(R u79 Z750 79),(R Z2397 u112 112),(R (R (R Z4776 u8 8) u39 39) u84 84),(R Z6992 u34 34)⟩,⟨Z1235,(R u127 Z2849 127),(R Z5135 u56 56),(R (R Z7530 u34 34) u88 88)⟩⟩,⟨⟨(R u1 Z213 1),Z1629,Z3225,(R (R (R Z5780 u36 36) u56 56) u100 100)⟩,⟨Z593,(R u108 Z2166 108),Z3647,(R Z6562 u34 34)⟩,⟨(R u79 Z790 79),Z2594,(R (R (R (R Z4860 u8 8) u36 36) u39 39) u100 100),(R Z7134 u34 34)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u113 Z2952 113),(R Z5211 u84 84),(R Z7646 u34 34)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z1762 u66 66) u100 100) u114 114),(R u127 Z3259 127),(R Z6130 u34 34)⟩,⟨(R u79 Z647 79),Z2241,Z3794,(R Z6765 u88 88)⟩,⟨(R Z969 u81 81),(R Z2671 u36 36),(R Z4963 u56 56),(R Z7356 u34 34)⟩,⟨Z1394,(R u90 Z3010 90),(R Z5261 u84 84),(R Z7744 u34 34)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1492,(R u108 Z3116 108),Z5597⟩,⟨(R u65 Z447 65),(R u40 (R u38 Z1938 38) 40),Z3328,(R Z6386 u88 88)⟩,⟨Z718,(R u48 (R u38 Z2350 38) 48),(R (R (R Z4580 u36 36) u56 56) u100 100),(R Z6844 u34 34)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z2775 u22 22) u56 56),(R Z5062 u84 84),(R Z7503 u88 88)⟩⟩,⟨⟨(R u65 Z130 65),Z1542,Z3195,Z5707⟩,⟨(R u15 Z531 15),Z2130,Z3553,Z6504⟩,⟨(R u79 Z754 79),(R u127 (R u79 Z2446 79) 127),(R (R Z4783 u8 8) u84 84),(R Z6998 u34 34)⟩,⟨(R u90 Z1264 90),Z2896,(R Z5145 u56 56),(R Z7589 u34 34)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1654 u88 88),Z3229,Z5868⟩,⟨Z602,(R u108 Z2174 108),Z3756,Z6616⟩,⟨(R u49 (R u1 Z830 1) 49),(R u113 Z2621 113),(R (R (R Z4866 u8 8) u36 36) u100 100),(R Z7308 u88 88)⟩,⟨(R u90 Z1337 90),(R u113 Z2958 113),(R (R (R Z5237 u36 36) u84 84) u100 100),(R Z7651 u34 34)⟩⟩,⟨⟨(R u79 Z343 79),Z1811,(R u63 (R u48 Z3267 48) 63),Z6164⟩,⟨(R u79 Z658 79),(R (R u108 (R Z2289 u100 100) 108) u112 112),Z3814,Z6775⟩,⟨Z978,(R (R (R Z2696 u84 84) u100 100) u114 114),(R Z4983 u39 39),(R (R Z7401 u34 34) u88 88)⟩,⟨Z1402,(R u127 Z3045 127),(R (R (R (R Z5269 u36 36) u39 39) u84 84) u100 100),(R Z7756 u34 34)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1497,(R u127 Z3151 127),Z5607⟩,⟨Z455,Z2016,Z3357,Z6402⟩,⟨(R u79 Z742 79),(R u48 Z2364 48),(R Z4756 u8 8),(R Z6891 u34 34)⟩,⟨Z1130,(R u86 Z2794 86),(R Z5071 u84 84),(R (R Z7512 u34 34) u88 88)⟩⟩,⟨⟨Z172,(R u63 (R u15 Z1563 15) 63),Z3201,(R (R Z5715 u36 36) u100 100)⟩,⟨(R u79 Z545 79),Z2136,Z3572,Z6532⟩,⟨(R u15 Z761 15),(R u113 Z2530 113),(R Z4838 u8 8),(R Z7072 u34 34)⟩,⟨Z1277,(R (R Z2910 u88 88) u104 104),(R (R Z5156 u36 36) u100 100),(R Z7595 u34 34)⟩⟩,⟨⟨Z247,(R u49 (R u1 Z1675 1) 49),(R u127 Z3251 127),(R Z6048 u88 88)⟩,⟨(R u108 Z609 108),Z2179,Z3763,Z6712⟩,⟨Z940,(R u113 Z2632 113),(R Z4924 u84 84),(R Z7322 u34 34)⟩,⟨Z1366,(R Z2990 u26 26),(R Z5246 u84 84),(R Z7693 u34 34)⟩⟩,⟨⟨Z390,(R Z1815 u100 100),(R u127 Z3291 127),Z6302⟩,⟨Z671,(R (R u108 (R Z2294 u100 100) 108) u112 112),Z3847,(R Z6795 u88 88)⟩,⟨Z988,(R u49 Z2706 49),Z4991,Z7436⟩,⟨Z1412,(R u127 Z3056 127),(R (R (R Z5276 u36 36) u84 84) u100 100),(R Z7764 u34 34)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1510,(R u127 Z3162 127),(R Z5625 u39 39)⟩,⟨(R u90 Z488 90),Z2029,Z3434,Z6450⟩,⟨(R u79 Z746 79),Z2384,(R (R Z4771 u8 8) u84 84),(R Z6961 u34 34)⟩,⟨(R Z1180 u88 88),(R u127 Z2840 127),(R Z5099 u56 56),(R (R Z7525 u34 34) u88 88)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),(R u127 (R u79 Z1598 79) 127),Z3217,(R Z5751 u56 56)⟩,⟨(R u79 Z556 79),Z2155,Z3615,(R Z6548 u34 34)⟩,⟨(R u79 Z785 79),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R Z4851 u8 8) u39 39),(R Z7118 u34 34)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R u113 Z2940 113),Z5186,Z7630⟩⟩,⟨⟨(R u86 Z287 86),(R u113 (R u65 Z1701 65) 113),(R u127 Z3255 127),(R Z6064 u34 34)⟩,⟨(R u15 Z621 15),Z2189,Z3771,Z6727⟩,⟨(R (R Z964 u81 81) u84 84),(R u113 Z2636 113),(R Z4930 u84 84),(R Z7343 u34 34)⟩,⟨Z1389,(R u90 Z2998 90),(R (R Z5255 u56 56) u84 84),Z7701⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z1920 u102 102),(R u127 Z3297 127),Z6336⟩,⟨Z691,Z2329,Z3861,Z6816⟩,⟨(R u86 Z1051 86),(R u113 Z2731 113),Z5010,(R Z7447 u34 34)⟩,⟨(R u90 Z1424 90),(R u127 Z3063 127),Z5431,(R Z7768 u34 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z1445 u84 84),(R u108 Z3107 108),(R (R (R Z5470 u36 36) u56 56) u100 100)⟩,⟨(R u65 Z434 65),(R u38 Z1932 38),Z3320,(R (R Z6362 u34 34) u88 88)⟩,⟨Z710,Z2345,Z3881,Z6835⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u113 Z2745 113),(R Z5054 u56 56),(R (R Z7491 u34 34) u88 88)⟩⟩,⟨⟨(R u65 Z126 65),(R u90 (R u86 Z1537 86) 90),Z3175,(R (R (R Z5669 u36 36) u56 56) u100 100)⟩,⟨(R Z507 u66 66),Z2116,Z3521,Z6490⟩,⟨(R u79 Z751 79),(R (R Z2398 u102 102) u112 112),(R (R Z4777 u8 8) u84 84),(R Z6993 u34 34)⟩,⟨(R Z1259 u26 26),(R u127 Z2850 127),Z5136,(R Z7578 u34 34)⟩⟩,⟨⟨(R u65 Z221 65),Z1630,Z3226,(R Z5822 u39 39)⟩,⟨(R u108 Z595 108),Z2169,Z3649,(R Z6564 u34 34)⟩,⟨(R u79 Z792 79),(R u49 Z2597 49),(R (R (R Z4861 u8 8) u36 36) u100 100),(R Z7135 u34 34)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R u113 Z2953 113),(R (R (R Z5212 u36 36) u84 84) u100 100),(R Z7648 u34 34)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1788 u36 36) u39 39),(R u127 Z3260 127),(R Z6132 u34 34)⟩,⟨(R u79 Z648 79),(R u108 Z2271 108),Z3799,Z6767⟩,⟨Z975,Z2678,Z4979,(R Z7359 u34 34)⟩,⟨Z1399,(R Z3012 u114 114),(R (R Z5265 u56 56) u84 84),(R Z7745 u34 34)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1494,(R u108 Z3117 108),(R (R Z5598 u36 36) u100 100)⟩,⟨(R u65 Z449 65),(R u40 (R u38 Z1939 38) 40),Z3351,(R Z6388 u88 88)⟩,⟨Z721,(R u48 (R u38 Z2359 38) 48),(R (R Z4734 u8 8) u84 84),(R Z6846 u34 34)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2781,(R (R (R Z5063 u36 36) u84 84) u100 100),(R Z7509 u88 88)⟩⟩,⟨⟨Z139,(R u90 (R u86 Z1543 86) 90),Z3196,(R (R (R Z5709 u36 36) u39 39) u100 100)⟩,⟨(R u79 Z539 79),Z2131,Z3557,Z6518⟩,⟨(R u79 Z755 79),(R u127 (R u79 Z2447 79) 127),(R (R (R Z4803 u8 8) u36 36) u100 100),(R Z6999 u34 34)⟩,⟨(R u90 Z1265 90),(R Z2907 u88 88),Z5146,(R Z7591 u34 34)⟩⟩,⟨⟨(R u65 Z237 65),Z1655,(R u127 Z3248 127),(R Z5990 u34 34)⟩,⟨(R u108 Z604 108),(R u108 Z2175 108),Z3759,Z6628⟩,⟨(R u49 (R u1 Z831 1) 49),(R u113 Z2622 113),(R (R (R Z4867 u8 8) u36 36) u100 100),(R Z7309 u88 88)⟩,⟨Z1341,Z2961,(R Z5240 u84 84),(R Z7688 u34 34)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1812 u100 100),(R u63 Z3268 63),(R Z6254 u34 34)⟩,⟨(R u79 Z659 79),(R (R u108 (R Z2290 u100 100) 108) u112 112),Z3823,Z6776⟩,⟨Z979,(R (R (R Z2697 u84 84) u100 100) u114 114),Z4984,(R Z7413 u34 34)⟩,⟨Z1403,(R u127 Z3049 127),(R (R (R Z5270 u36 36) u84 84) u100 100),(R Z7757 u34 34)⟩⟩⟩,⟨⟨⟨Z88,Z1500,(R u127 Z3152 127),(R (R (R Z5609 u36 36) u39 39) u100 100)⟩,⟨Z472,(R Z2025 u104 104),Z3412,Z6404⟩,⟨(R u79 Z743 79),(R u38 Z2365 38),(R Z4757 u8 8),(R Z6922 u34 34)⟩,⟨(R Z1176 u88 88),(R (R Z2800 u102 102) u114 114),(R Z5072 u84 84),(R Z7518 u88 88)⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R u63 (R u15 Z1572 15) 63),Z3209,(R (R Z5716 u36 36) u100 100)⟩,⟨(R u79 Z550 79),Z2142,Z3575,(R Z6534 u34 34)⟩,⟨(R u48 (R u15 Z762 15) 48),(R u113 Z2531 113),(R (R (R Z4839 u8 8) u36 36) u100 100),(R (R Z7085 u34 34) u88 88)⟩,⟨(R Z1287 u81 81),(R (R Z2911 u88 88) u104 104),(R Z5171 u39 39),(R Z7596 u34 34)⟩⟩,⟨⟨Z275,(R u49 (R u1 Z1678 1) 49),(R u127 Z3252 127),Z6056⟩,⟨(R u108 Z610 108),Z2180,Z3765,Z6713⟩,⟨Z960,(R u113 Z2633 113),(R Z4926 u84 84),Z7332⟩,⟨Z1369,Z2992,(R Z5247 u84 84),(R Z7694 u34 34)⟩⟩,⟨⟨(R Z400 u88 88),Z1911,(R u127 Z3292 127),Z6306⟩,⟨Z688,Z2295,Z3848,(R (R Z6796 u34 34) u88 88)⟩,⟨Z989,(R u49 Z2707 49),(R (R Z5002 u36 36) u100 100),Z7440⟩,⟨Z1413,(R u127 Z3057 127),(R (R Z5286 u39 39) u84 84),(R Z7765 u34 34)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1516,(R u127 Z3163 127),(R (R Z5653 u36 36) u100 100)⟩,⟨(R u90 Z491 90),Z2083,Z3452,(R Z6454 u34 34)⟩,⟨(R u79 Z747 79),Z2393,(R (R Z4772 u8 8) u84 84),(R Z6972 u34 34)⟩,⟨Z1187,(R u127 Z2841 127),Z5101,(R (R Z7527 u34 34) u88 88)⟩⟩,⟨⟨Z194,(R u127 (R u79 Z1599 79) 127),Z3220,Z5752⟩,⟨(R u79 Z557 79),(R u108 Z2163 108),Z3618,(R Z6556 u34 34)⟩,⟨(R u79 Z786 79),(R u49 Z2542 49),(R Z4852 u8 8),Z7124⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u113 Z2943 113),(R Z5191 u56 56),(R Z7633 u34 34)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R u113 (R u65 Z1704 65) 113),(R u127 Z3256 127),Z6080⟩,⟨(R u15 Z622 15),(R (R Z2212 u44 44) u47 47),Z3773,Z6737⟩,⟨(R (R Z965 u81 81) u84 84),Z2645,(R (R Z4934 u56 56) u84 84),Z7344⟩,⟨Z1390,(R u90 Z3001 90),(R Z5256 u84 84),Z7727⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z1922 u102 102),(R u127 Z3299 127),Z6346⟩,⟨Z695,Z2330,Z3866,Z6818⟩,⟨(R u86 Z1052 86),(R u113 Z2732 113),Z5011,(R Z7449 u34 34)⟩,⟨Z1430,Z3071,Z5442,Z1430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1447,(R u108 Z3111 108),(R Z5482 u39 39)⟩,⟨(R u65 Z441 65),(R u38 Z1933 38),Z3324,(R (R Z6364 u34 34) u88 88)⟩,⟨Z715,Z2347,(R (R (R Z4012 u8 8) u36 36) u100 100),(R Z6840 u34 34)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2750,(R Z5060 u84 84),(R Z7501 u88 88)⟩⟩,⟨⟨(R u65 Z127 65),(R u90 Z1538 90),Z3177,(R (R Z5671 u36 36) u100 100)⟩,⟨(R u15 Z518 15),Z2119,Z3522,(R Z6494 u34 34)⟩,⟨(R u79 Z752 79),(R (R Z2400 u102 102) u112 112),(R (R (R Z4781 u8 8) u56 56) u84 84),(R Z6995 u34 34)⟩,⟨(R Z1260 u26 26),(R u127 Z2852 127),(R (R Z5138 u36 36) u100 100),Z7586⟩⟩,⟨⟨(R u65 Z225 65),Z1631,Z3227,Z5845⟩,⟨(R u108 Z600 108),Z2171,Z3697,(R Z6566 u34 34)⟩,⟨(R Z810 u112 112),(R u49 Z2598 49),(R (R (R Z4863 u8 8) u36 36) u100 100),(R Z7136 u34 34)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R u113 Z2955 113),(R Z5235 u84 84),(R Z7649 u34 34)⟩⟩,⟨⟨(R u79 Z340 79),(R Z1789 u36 36),(R u127 Z3261 127),Z6140⟩,⟨(R u79 Z656 79),(R u108 Z2278 108),Z3810,Z6768⟩,⟨Z976,(R (R Z2694 u100 100) u114 114),Z4980,(R Z7360 u34 34)⟩,⟨Z1400,(R u63 Z3025 63),(R Z5266 u84 84),(R Z7746 u34 34)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1495,Z3119,Z5601⟩,⟨(R u65 Z450 65),(R u40 (R u38 Z1940 38) 40),Z3352,(R Z6396 u88 88)⟩,⟨Z722,(R u48 (R u38 Z2362 38) 48),(R (R (R Z4741 u8 8) u36 36) u100 100),(R Z6847 u34 34)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u86 Z2783 86),(R Z5066 u84 84),(R Z7510 u88 88)⟩⟩,⟨⟨Z141,(R u90 (R u86 Z1544 86) 90),Z3197,(R (R Z5710 u36 36) u100 100)⟩,⟨(R u79 Z543 79),Z2133,Z3559,Z6520⟩,⟨(R u79 Z757 79),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z4806 u8 8),(R Z7000 u34 34)⟩,⟨(R u90 Z1268 90),(R (R Z2908 u88 88) u104 104),(R (R (R Z5149 u36 36) u39 39) u100 100),(R Z7593 u34 34)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1656 u88 88),(R u127 Z3249 127),(R Z5992 u34 34)⟩,⟨(R u108 Z606 108),(R u108 Z2176 108),Z3760,Z6696⟩,⟨Z917,(R u113 Z2623 113),(R (R Z4886 u8 8) u56 56),(R (R Z7310 u34 34) u88 88)⟩,⟨Z1343,Z2965,(R (R Z5244 u56 56) u84 84),(R Z7689 u34 34)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1813 u100 100),(R u63 (R u48 Z3270 48) 63),(R Z6294 u88 88)⟩,⟨(R u79 Z660 79),(R (R u108 Z2291 108) u112 112),Z3842,(R Z6783 u34 34)⟩,⟨Z980,(R (R (R Z2699 u84 84) u100 100) u114 114),Z4989,(R Z7424 u34 34)⟩,⟨Z1404,(R u127 Z3050 127),(R (R (R (R Z5274 u36 36) u56 56) u84 84) u100 100),(R Z7758 u34 34)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1503,(R u127 Z3153 127),(R (R Z5610 u36 36) u100 100)⟩,⟨(R Z484 u26 26),(R Z2027 u104 104),Z3413,Z6406⟩,⟨(R u79 Z744 79),(R u38 Z2368 38),(R (R (R Z4758 u8 8) u36 36) u100 100),(R Z6936 u34 34)⟩,⟨(R Z1177 u88 88),(R u127 Z2834 127),Z5090,(R Z7519 u88 88)⟩⟩,⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R u127 (R u79 Z1589 79) 127),Z3211,(R Z5731 u39 39)⟩,⟨(R u79 Z551 79),Z2143,Z3598,(R Z6538 u34 34)⟩,⟨(R u48 (R u15 Z765 15) 48),(R u113 Z2534 113),(R Z4848 u8 8),(R Z7097 u34 34)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u49 Z2920 49),Z5173,Z7621⟩⟩,⟨⟨(R u86 Z276 86),(R u49 (R u1 Z1679 1) 49),(R u127 Z3253 127),Z6060⟩,⟨(R u108 Z611 108),Z2181,Z3767,Z6720⟩,⟨Z961,(R u113 Z2634 113),(R (R (R Z4927 u36 36) u84 84) u100 100),(R Z7333 u34 34)⟩,⟨Z1370,(R u90 Z2995 90),(R (R (R Z5248 u36 36) u84 84) u100 100),(R Z7695 u34 34)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z1918 u102 102),(R u127 Z3294 127),(R Z6310 u34 34)⟩,⟨Z689,Z2300,Z3854,(R Z6803 u88 88)⟩,⟨Z990,(R u49 Z2719 49),Z5005,(R Z7444 u34 34)⟩,⟨Z1414,(R u127 Z3061 127),(R (R Z5310 u56 56) u84 84),(R Z7766 u34 34)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1525 u22 22) u26 26),(R u127 Z3164 127),(R Z5655 u39 39)⟩,⟨(R u90 Z497 90),Z2108,Z3501,(R Z6456 u34 34)⟩,⟨(R u79 Z748 79),(R (R Z2395 u102 102) u112 112),(R (R Z4773 u8 8) u84 84),(R Z6982 u34 34)⟩,⟨(R (R (R Z1205 u8 8) u22 22) u56 56),(R u127 Z2846 127),Z5116,(R (R Z7528 u34 34) u88 88)⟩⟩,⟨⟨(R u1 Z200 1),Z1606,Z3223,(R (R (R (R Z5765 u36 36) u39 39) u56 56) u100 100)⟩,⟨Z579,(R u108 Z2164 108),Z3642,(R Z6558 u34 34)⟩,⟨(R u79 Z787 79),(R u49 Z2543 49),(R (R Z4856 u8 8) u56 56),(R Z7131 u34 34)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R u113 Z2946 113),Z5192,Z7640⟩⟩,⟨⟨(R u79 Z328 79),(R u113 (R u65 Z1705 65) 113),(R u127 Z3257 127),Z6088⟩,⟨(R u79 Z645 79),(R u108 Z2217 108),Z3774,(R Z6738 u34 34)⟩,⟨(R (R Z966 u81 81) u84 84),Z2647,(R Z4935 u84 84),Z7349⟩,⟨Z1392,(R u90 Z3004 90),(R Z5257 u84 84),(R Z7733 u34 34)⟩⟩,⟨⟨(R u1 Z414 1),(R u40 (R u38 Z1926 38) 40),Z3317,(R Z6350 u88 88)⟩,⟨Z702,Z2339,Z3868,(R Z6819 u34 34)⟩,⟨(R u86 Z1053 86),(R u113 Z2738 113),(R (R (R Z5013 u36 36) u39 39) u100 100),(R Z7450 u34 34)⟩,⟨(R u90 Z1432 90),Z3086,(R Z5451 u56 56),(R u90 Z1432 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1452,(R u108 Z3114 108),Z5587⟩,⟨(R u65 Z446 65),(R u38 Z1934 38),Z3325,(R Z6372 u88 88)⟩,⟨Z717,Z2348,(R (R (R Z4560 u36 36) u39 39) u100 100),(R Z6842 u34 34)⟩,⟨(R u86 Z1112 86),Z2753,(R Z5061 u84 84),(R (R Z7502 u34 34) u88 88)⟩⟩,⟨⟨(R u65 Z128 65),(R u90 Z1539 90),Z3194,(R Z5706 u56 56)⟩,⟨(R u15 Z519 15),Z2125,Z3547,(R Z6496 u34 34)⟩,⟨(R u79 Z753 79),(R u127 (R u79 Z2443 79) 127),(R (R Z4782 u8 8) u84 84),(R Z6997 u34 34)⟩,⟨(R u90 Z1262 90),Z2886,(R Z5140 u39 39),(R Z7588 u34 34)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1653 u88 88),Z3228,(R Z5867 u56 56)⟩,⟨(R u108 Z601 108),(R u108 Z2173 108),Z3719,(R Z6568 u34 34)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u49 Z2610 49),(R (R (R (R Z4865 u8 8) u36 36) u56 56) u100 100),(R Z7297 u34 34)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R u113 Z2956 113),(R Z5236 u84 84),(R Z7650 u34 34)⟩⟩,⟨⟨(R u79 Z341 79),Z1809,(R u127 Z3263 127),Z6156⟩,⟨(R u79 Z657 79),(R u108 Z2284 108),Z3813,(R Z6769 u34 34)⟩,⟨Z977,(R (R Z2695 u84 84) u114 114),(R (R Z4981 u36 36) u100 100),(R Z7361 u34 34)⟩,⟨Z1401,(R u63 Z3037 63),(R Z5267 u84 84),(R Z7755 u34 34)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1496,(R u63 Z3128 63),Z5606⟩,⟨(R u65 Z452 65),(R u38 Z1944 38),Z3353,(R Z6398 u88 88)⟩,⟨Z723,(R u48 (R u38 Z2363 38) 48),(R (R Z4751 u8 8) u84 84),Z6878⟩,⟨(R (R u86 Z1126 86) u88 88),(R u86 Z2788 86),(R (R Z5070 u56 56) u84 84),(R Z7511 u88 88)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R u86 Z1546 86),Z3200,(R (R (R Z5714 u36 36) u56 56) u100 100)⟩,⟨(R u79 Z544 79),Z2134,Z3560,Z6528⟩,⟨Z758,(R u49 Z2524 49),(R (R Z4810 u8 8) u56 56),(R Z7058 u34 34)⟩,⟨(R u90 Z1271 90),(R (R Z2909 u88 88) u104 104),(R (R (R Z5154 u36 36) u56 56) u100 100),(R Z7594 u34 34)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1657 u88 88),(R u127 Z3250 127),Z6032⟩,⟨(R u108 Z607 108),(R u108 Z2177 108),Z3762,Z6700⟩,⟨Z922,(R u113 Z2624 113),Z4909,(R Z7317 u88 88)⟩,⟨Z1364,Z2977,(R Z5245 u84 84),(R Z7691 u34 34)⟩⟩,⟨⟨Z380,(R Z1814 u100 100),(R u63 (R u48 Z3274 48) 63),Z6298⟩,⟨Z669,(R (R u108 (R Z2293 u100 100) 108) u112 112),Z3845,(R Z6794 u88 88)⟩,⟨Z987,Z2700,Z4990,(R Z7434 u34 34)⟩,⟨Z1411,(R u127 Z3051 127),(R (R (R Z5275 u36 36) u84 84) u100 100),(R Z7763 u34 34)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1504,(R u127 Z3154 127),(R (R Z5615 u36 36) u100 100)⟩,⟨Z486,(R Z2028 u104 104),Z3418,(R Z6410 u34 34)⟩,⟨(R u79 Z745 79),Z2381,(R (R Z4769 u8 8) u84 84),(R (R Z6949 u34 34) u88 88)⟩,⟨(R Z1179 u88 88),(R u127 Z2837 127),Z5091,(R (R Z7523 u34 34) u88 88)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R u127 (R u79 Z1595 79) 127),Z3215,(R Z5750 u56 56)⟩,⟨(R u79 Z555 79),Z2146,Z3602,(R Z6540 u34 34)⟩,⟨(R u48 (R u15 Z768 15) 48),(R u113 Z2537 113),(R (R (R Z4849 u8 8) u36 36) u100 100),(R Z7108 u34 34)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R u49 Z2921 49),Z5177,Z7628⟩⟩,⟨⟨(R u86 Z281 86),(R u113 (R u65 Z1695 65) 113),(R u127 Z3254 127),(R Z6062 u34 34)⟩,⟨Z612,Z2187,Z3769,(R Z6721 u34 34)⟩,⟨Z963,(R u113 Z2635 113),(R (R Z4929 u39 39) u84 84),Z7340⟩,⟨Z1388,Z2997,(R Z5253 u84 84),(R Z7696 u34 34)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z1919 u102 102),(R u127 Z3295 127),Z6334⟩,⟨Z690,Z2326,Z3858,(R Z6808 u34 34)⟩,⟨(R Z1048 u22 22),(R u113 Z2727 113),(R Z5009 u56 56),(R Z7445 u34 34)⟩,⟨(R u90 Z1423 90),(R u127 Z3062 127),(R Z5312 u84 84),(R Z7767 u34 34)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u86 Z1528 86),(R u127 Z3165 127),(R Z5660 u56 56)⟩,⟨(R u90 Z501 90),Z2110,Z3506,Z6464⟩,⟨(R u79 Z749 79),(R (R Z2396 u102 102) u112 112),(R (R (R (R Z4774 u8 8) u36 36) u84 84) u100 100),Z6988⟩,⟨(R (R (R Z1208 u8 8) u22 22) u56 56),(R u127 Z2847 127),(R (R Z5128 u36 36) u100 100),(R (R Z7529 u34 34) u88 88)⟩⟩,⟨⟨(R u1 Z201 1),Z1617,Z3224,(R (R (R Z5767 u36 36) u39 39) u100 100)⟩,⟨(R Z590 u44 44),(R u108 Z2165 108),Z3644,(R Z6560 u34 34)⟩,⟨(R u79 Z789 79),(R u49 Z2546 49),(R Z4858 u8 8),(R Z7133 u34 34)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R u113 Z2947 113),(R Z5210 u84 84),(R Z7644 u34 34)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R u127 Z3258 127),Z6100⟩,⟨(R u79 Z646 79),(R u108 Z2224 108),Z3793,Z6744⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2670 u36 36) u56 56),(R Z4936 u84 84),Z7350⟩,⟨Z1393,(R u90 Z3007 90),(R (R (R Z5258 u36 36) u84 84) u100 100),(R Z7739 u34 34)⟩⟩,⟨⟨(R u1 Z415 1),(R u40 (R u38 Z1927 38) 40),Z3318,(R Z6354 u88 88)⟩,⟨Z704,Z2342,Z3874,Z6826⟩,⟨(R u86 Z1057 86),(R u113 Z2739 113),(R (R Z5019 u36 36) u100 100),(R Z7451 u34 34)⟩,⟨(R u90 Z1433 90),(R Z3096 u44 44),Z5453,(R u90 Z1433 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13872 ok13872)
