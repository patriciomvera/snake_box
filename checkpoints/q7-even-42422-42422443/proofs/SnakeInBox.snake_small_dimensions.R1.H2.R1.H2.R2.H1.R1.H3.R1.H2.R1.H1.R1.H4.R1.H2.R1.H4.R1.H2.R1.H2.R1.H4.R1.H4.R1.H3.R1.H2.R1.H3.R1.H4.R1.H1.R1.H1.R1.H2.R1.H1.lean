import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s28549 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 188431) (lf 819738702581776408) (lf 188431) (lf 188431)) (node (lf 120410416439435) (lf 990882084351082532) (lf 120410416439435) (lf 120410416439435)) (node (lf 16913375460) (lf 9002857874867945439268) (lf 16913375460) (lf 16913375460))) (node (node (lf 40133852209157) (lf 3309923) (lf 40133852209157) (lf 40133852209157)) (node (lf 1400875) (lf 688174) (lf 1400875) (lf 1400875)) (node (lf 12544308438262509879316) (lf 91268592222216) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880279) (lf 8560118010396182773810) (lf 16577880279) (lf 16577880279))) (node (node (lf 1812111379) (lf 1597486) (lf 1812111379) (lf 1812111379)) (node (lf 135801968418983) (lf 14630649946) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553499295900) (lf 7453313345080875483148) (lf 138553499295900) (lf 138553499295900)) (node (lf 141304224719069) (lf 8560235113882099269700) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6789122479188201341064) (lf 622608) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 565315) (lf 1008916274136907848) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 101165002326036) (lf 1892455) (lf 1892455)) (lf 3178765))) (node (node (node (lf 1335435) (lf 3162443) (lf 1335435) (lf 1335435)) (node (lf 2214797329) (lf 981868289167409176) (lf 2214797329) (lf 2214797329)) (node (lf 12249124504285601153036) (lf 13154115652) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657395039200706664) (lf 8707773020082839044132) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5033271307) (lf 3482023) (lf 5033271307) (lf 5033271307)) (node (lf 63225610018867) (lf 917556) (lf 63225610018867) (lf 63225610018867)) (node (lf 51133398212635) (lf 8560172030501967134728) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775554745) (lf 134152364916786) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 29139004465171) (lf 1335380) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416639129) (lf 138546787516462) (lf 12416639129) (lf 12416639129)) (node (lf 15101304993) (lf 8707745985290935238668) (lf 15101304993) (lf 15101304993)) (node (lf 1056887) (lf 129755660517446) (lf 1056887) (lf 1056887))) (node (node (lf 14698127515) (lf 1116992771199516688) (lf 14698127515) (lf 14698127515)) (node (lf 125357748953282) (lf 138546787287116) (lf 125357748953282) (lf 125357748953282)) (node (lf 1908841) (lf 8117477200926966628372) (lf 1908841) (lf 1908841)) (lf 3473689))) (node (node (node (lf 9463472261) (lf 3277139) (lf 9463472261) (lf 9463472261)) (node (lf 1400995) (lf 136349911810076) (lf 1400995) (lf 1400995)) (node (lf 1687752) (lf 14764728412) (lf 1687752) (lf 1687752)) (node (lf 2007157) (lf 7231925408891845099558) (lf 2007157) (lf 2007157))) (node (node (lf 15944059559941) (lf 3441021) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538661834789) (lf 123157785346106) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029609626) (lf 6272559594774731063308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 115461069619256) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910035) (lf 16913031292) (lf 1677910035) (lf 1677910035)) (node (lf 103916399648939) (lf 7516815412) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 8707908114877520871436) (lf 1925351) (lf 1925351)) (node (lf 1153058960071049438) (lf 8707908153360427843666) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 85837127663781805736280084) (lf 8264843990133075312664) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113812943986823) (lf 981902372551442516) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449976939) (lf 6272640672762163413028) (lf 7449976939) (lf 7449976939)) (lf 3260709))) (node (node (node (lf 9597689991) (lf 3244381) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981061849222) (lf 1116978477548535836) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1089990970954113218) (lf 6272559592575707807752) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863588) (lf 7231925411090868355114) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140973575) (lf 10200834072) (lf 1140973575) (lf 1140973575)) (node (lf 93091568025198314593337364) (lf 15033172044) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332555702301) (lf 6936714439023520940044) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727329366109) (lf 8707773033276978577468) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7896026202252887867526) (lf 1008889885857349648) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1423205656064065564) (lf 1008906378532257846) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 7315693637) (lf 7231871355800711905300) (lf 7315693637) (lf 7315693637)) (lf 3195139)) (node (node (lf 121506572181645) (lf 83566373748760) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490512009) (lf 882782499154460684) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 97867541135396) (lf 1941613) (lf 1941613)) (lf 3506479)))) (node (node (node (node (lf 548869) (lf 3227973) (lf 548869) (lf 548869)) (node (lf 1319067) (lf 837753101091291160) (lf 1319067) (lf 1319067)) (node (lf 1053962173196812426) (lf 846774592856358962) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 107763145932836) (lf 7584210991) (lf 7584210991))) (node (node (lf 9740205143286557491204) (lf 3309929) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10994736881380117200906) (lf 917550) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12618104422856248573974) (lf 97865662087176) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577650871) (lf 103366038880306) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 12215148598) (lf 5570453523) (lf 5570453523)) (node (lf 1107986675685277862) (lf 16643981424) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 778319) (lf 8707691942095406694412) (lf 778319) (lf 778319)) (node (lf 141304224522429) (lf 129755526299716) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 828750302635278472) (lf 14630469648) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1614019) (lf 8265105225299742343240) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 103364025614356) (lf 7986798631) (lf 7986798631)) (lf 3375377))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1319069) (lf 10469359644) (lf 1319069) (lf 1319069)) (node (lf 43435743043599) (lf 909835982755938374) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896947) (lf 120957285662756) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403029131) (lf 3309941) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 12214435894) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357895706) (lf 8707754990291166740488) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238713) (lf 7305793459875714990136) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 46732801187861) (lf 14631329882) (lf 46732801187861) (lf 46732801187861)) (node (lf 136901614297241) (lf 1135007169977434164) (lf 136901614297241) (lf 136901614297241)) (node (lf 876647) (lf 8117477196528920117260) (lf 876647) (lf 876647)) (node (lf 1007727) (lf 120959835799626) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 981897974504865808) (lf 14698111115) (lf 14698111115)) (node (lf 125357547602052) (lf 1008926169741606988) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528037642313) (lf 115458653700116) (lf 66528037642313) (lf 66528037642313)) (lf 3391773))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 1315106070263537698) (lf 85767007666204) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1728595) (lf 1062970465587028060) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 103365233573926) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64324987412517) (lf 13422395464) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555817037) (lf 7305577262904345001996) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599019) (lf 134152767569976) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175955) (lf 5637767203) (lf 3691175955) (lf 3691175955)) (node (lf 102816351084699) (lf 117653516222516) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 6567779561946705330196) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 134155183489116) (lf 8658067553) (lf 8658067553))) (node (node (lf 86322065875085) (lf 10200973336) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486430125394151096454) (lf 1135030259721961556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255266891) (lf 8707610890496253411364) (lf 8255266891) (lf 8255266891)) (lf 3211559))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 1368201) (lf 1008892084881096732) (lf 1368201) (lf 1368201)) (node (lf 8929206034056095482002) (lf 7231790284410349322248) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138555110105316) (lf 9002839863767970807850) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5301985295) (lf 837753097467224088) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 13825114190) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 90169349013516) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419772) (lf 129754989428796) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31337759285257) (lf 85764994203664) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091037) (lf 900822185156345914) (lf 16980091037) (lf 16980091037)) (node (lf 6778560549) (lf 7231889370199221420052) (lf 6778560549) (lf 6778560549)) (lf 3285391)) (node (node (lf 8117288054694580748428) (lf 83570400280600) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128106595131529) (lf 801722103908155412) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722662989) (lf 6936804524210208047140) (lf 62129722662989) (lf 62129722662989)) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 1269903) (lf 1008889885857775640) (lf 1269903) (lf 1269903)) (node (lf 42336231399437) (lf 12348809272) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344877774) (lf 9002893903664964468772) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10268778629) (lf 3260781) (lf 10268778629) (lf 10268778629)) (node (lf 1053944578863022218) (lf 12482723892) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1108007568553951430) (lf 7305739390291907379208) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 8560172053591711318066) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161191059) (lf 13422362659) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 5100699694) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 103363488743436) (lf 1827023) (lf 1827023)) (node (lf 139104127525053) (lf 9003002007648207601732) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1946378251) (lf 16912449552) (lf 1946378251) (lf 1946378251)) (node (lf 1613893) (lf 963883575726948428) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 107762072190996) (lf 15638257863) (lf 15638257863)) (lf 3490065))) (node (node (node (lf 2483101701) (lf 3408207) (lf 2483101701) (lf 2483101701)) (node (lf 1843361) (lf 109961632350236) (lf 1843361) (lf 1843361)) (node (lf 16040714443) (lf 1062958370959122502) (lf 16040714443) (lf 16040714443)) (node (lf 16846332147) (lf 8560280132286187012132) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 1089973376620322978) (lf 123157516910646) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139083) (lf 120955406614536) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315284664) (lf 8560172056890246201400) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86321931657349) (lf 15033983072) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711622809) (lf 109956800512052) (lf 16711622809) (lf 16711622809)) (node (lf 942147) (lf 9002956940865608237068) (lf 942147) (lf 942147)) (node (lf 115457138689183988937637950) (lf 8707854105766852788298) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537051025421) (lf 1008926169741606928) (lf 33537051025421) (lf 33537051025421)) (node (lf 56630687883271) (lf 1135030259721961548) (lf 56630687883271) (lf 56630687883271)) (node (lf 16712016103) (lf 120956211920916) (lf 16712016103) (lf 16712016103)) (lf 3359007))) (node (node (node (lf 13221666949) (lf 3473751) (lf 13221666949) (lf 13221666949)) (node (lf 125355399856260) (lf 85769423585308) (lf 125355399856260) (lf 125355399856260)) (node (lf 50033483997203) (lf 7231754255613330292744) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727329169461) (lf 8117450189224807006246) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85771370446980) (lf 3506559) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325524332597) (lf 123158724870216) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398294557) (lf 8117234002149041668108) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 9003056044246666379320) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893319) (lf 83565970915344) (lf 10268893319) (lf 10268893319)) (node (lf 1126003273486450842) (lf 1008926169741606964) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1990819) (lf 7305649324896429572116) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 8707908158857985982556) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572230797) (lf 10201169944) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259987013) (lf 9150593986731289870426) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 7453250307880231714852) (lf 15906726091) (lf 15906726091)) (lf 3162411))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (node (lf 1351817) (lf 8265123215508996046876) (lf 1351817) (lf 1351817)) (node (lf 64327135158341) (lf 8117233999950018412552) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 8560172049193664806954) (lf 8121147447) (lf 8121147447))) (node (node (lf 9346855575561) (lf 10469269532) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 14630469716) (lf 65424633258023) (lf 65424633258023)) (node (lf 105181121531399715726983196) (lf 9002749775282748817420) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 114852675792886373586534460) (lf 8707755023276515573828) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10330428900450345598984) (lf 963856087935844368) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516143) (lf 8265123232001670463546) (lf 516143) (lf 516143)) (node (lf 15638241445) (lf 7231925398996240449556) (lf 15638241445) (lf 15638241445)) (lf 3350935)) (node (node (lf 8117414157133615890572) (lf 927825091356950552) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 50033081294923) (lf 9932890132) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314408012) (lf 8560118002699601379364) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3473719)))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 963853890657894424) (lf 1318945) (lf 1318945)) (node (lf 59929625468997) (lf 990895278490615868) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577380161132323242088) (lf 8707755005684329529380) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 900803497552822404) (lf 3375473) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11142328850567594819598) (lf 688180) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 9002857859474782650376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 111062620389426) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161240211) (lf 622659) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119897) (lf 1135007169977434158) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450695200) (lf 7748515293456293724172) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513899808129212) (lf 111063962566726) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6107389979) (lf 113254932578320) (lf 6107389979) (lf 6107389979)) (node (lf 97926681079912863791333380) (lf 117653516222540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 9002893894868871446548) (lf 16577781959) (lf 16577781959)) (lf 3293461))) (node (node (node (lf 4630618117) (lf 3539279) (lf 4630618117) (lf 4630618117)) (node (lf 352291) (lf 117658213859356) (lf 352291) (lf 352291)) (node (lf 16040714383) (lf 1062960569982378058) (lf 16040714383) (lf 16040714383)) (node (lf 16577880243) (lf 9003074047650059616292) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286643) (lf 109963645616186) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003407790235) (lf 8707854069482969071624) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056315) (lf 111063023042616) (lf 2056315) (lf 2056315))) (node (node (lf 83572884127876) (lf 16644595832) (lf 83572884127876) (lf 83572884127876)) (node (lf 67623924949035) (lf 5637767220) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 134149814779916) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 127557442535506) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 6715317487938654404632) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821732469624815622) (lf 1008919572671791182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 8707854076080038838292) (lf 15638241481) (lf 15638241481)) (lf 3522847))) (node (node (node (lf 1543577607) (lf 3391835) (lf 1543577607) (lf 1543577607)) (node (lf 10847144907794593103878) (lf 85767544733724) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102157552558725185994768402) (lf 8117197971152999383048) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187076642734132) (lf 9002920926362240368678) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 85771370446980) (lf 548880) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538661720085) (lf 13825065036) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555767885) (lf 6125057699778824273932) (lf 53332555767885) (lf 53332555767885)) (node (lf 9298289549712696230074) (lf 8707746011679214305340) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 927825091356721168) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 900819986133090358) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852597349) (lf 8560027921910960783380) (lf 7852597349) (lf 7852597349)) (lf 2105593)) (node (node (lf 121506840682645) (lf 123155503644696) (lf 121506840682645) (lf 121506840682645)) (node (lf 1477220814650114056) (lf 9127583752) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16846250187) (lf 6936777502612443775012) (lf 16846250187) (lf 16846250187)) (lf 3326251))) (node (node (node (lf 40133315338247) (lf 3162467) (lf 40133315338247) (lf 40133315338247)) (node (lf 1908921) (lf 12214255662) (lf 1908921) (lf 1908921)) (node (lf 51132995510293) (lf 7305649318299359805448) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130803) (lf 9003056036550084984874) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971784712) (lf 1116982328255512604) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 101717107957911) (lf 16912449620) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218653) (lf 6936777489418304241676) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 8707773037675025088580) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 101715094462601) (lf 426000) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515681) (lf 1008916274136842312) (lf 1515681) (lf 1515681)) (node (lf 16443547845) (lf 8560090972305744085012) (lf 16443547845) (lf 16443547845)) (lf 3211529)) (node (node (lf 778273) (lf 1134990677303001112) (lf 778273) (lf 778273)) (node (lf 99740291179273090748661770) (lf 882795693293994020) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 138554371817700) (lf 7305757420083579682852) (lf 138554371817700) (lf 138554371817700)) (lf 3391803))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 778263) (lf 9150404799263056248856) (lf 778263) (lf 778263)) (node (lf 1053962173398212802) (lf 11140849702) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 7305793448880598712356) (lf 1957999) (lf 1957999))) (node (node (lf 40133852274697) (lf 3342691) (lf 40133852274697) (lf 40133852274697)) (node (lf 32438747488267) (lf 14362001454) (lf 32438747488267) (lf 32438747488267)) (node (lf 12544308438262509764628) (lf 9002776794681489833992) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577880247) (lf 8707691962986127622194) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 426019) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418967) (lf 15033303136) (lf 135801968418967) (lf 135801968418967)) (node (lf 794719) (lf 101164465455116) (lf 794719) (lf 794719)) (node (lf 141304224719037) (lf 9002956971651933814852) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 720660063086346376) (lf 13825064976) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 581699) (lf 1117002666804412488) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 8560117993903508357140) (lf 7449944167) (lf 7449944167)) (lf 3244301))) (node (node (node (lf 1597579) (lf 3195211) (lf 1597579) (lf 1597579)) (node (lf 6509830169) (lf 1008889886931681304) (lf 6509830169) (lf 6509830169)) (node (lf 12249124504285601103884) (lf 990899676537126980) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1990771) (lf 115459727441956) (lf 1990771) (lf 1990771))) (node (node (lf 2885902347) (lf 3506545) (lf 2885902347) (lf 2885902347)) (node (lf 32439284424723) (lf 16643981364) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357961290) (lf 8707745983091911983112) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775456441) (lf 9003056040948131495986) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 29139004497941) (lf 688195) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622839) (lf 1135043453861691438) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564941984) (lf 9002893890470824935436) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056879) (lf 134153707094086) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 109956263641104) (lf 12550627475) (lf 12550627475)) (node (lf 109964384813188) (lf 981902372551442508) (lf 109964384813188) (lf 109964384813188)) (node (lf 66528037642343) (lf 8560199058696801173524) (lf 66528037642343) (lf 66528037642343)) (lf 3490073))) (node (node (node (lf 10000343173) (lf 3293523) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 138548935098396) (lf 1466531) (lf 1466531)) (node (lf 1835214) (lf 15570108511) (lf 1835214) (lf 1835214)) (node (lf 68727597867123) (lf 97867675353126) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 42332338626565) (lf 3473789) (lf 42332338626565) (lf 42332338626565)) (node (lf 33538661834773) (lf 12483166266) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956382669815962) (lf 6567707499954620760076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332411) (lf 120958627840056) (lf 8255332411) (lf 8255332411))) (node (node (lf 1677910023) (lf 5637570595) (lf 1677910023) (lf 1677910023)) (node (lf 103916399648923) (lf 138546787221556) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 9003056020057410568204) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 9003056058540317540434) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736280076) (lf 702645112269930520) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023060679) (lf 1008923970718318676) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255283307) (lf 6936723459416915230756) (lf 8255283307) (lf 8255283307)) (lf 3309861))) (node (node (node (lf 10134560903) (lf 3277149) (lf 10134560903) (lf 10134560903)) (node (lf 1368229) (lf 7896134290838605381660) (lf 1368229) (lf 1368229)) (node (lf 981902380672499858) (lf 6567707497755597504520) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138555110105330) (lf 97867943788586) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3154255887) (lf 10939990040) (lf 3154255887) (lf 3154255887)) (node (lf 93091568007182266614972436) (lf 917580) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725987057693) (lf 7231862344203410636812) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366077) (lf 115461338054716) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1253401) (lf 83570400100368) (lf 1253401) (lf 1253401)) (node (lf 12685107357) (lf 8265105215404137693238) (lf 12685107357) (lf 12685107357)) (node (lf 7315693605) (lf 7748380189865518874644) (lf 7315693605) (lf 7315693605)) (lf 3219847)) (node (node (lf 121508719730837) (lf 819738698689396760) (lf 121508719730837) (lf 121508719730837)) (node (lf 128106595147913) (lf 9396019212) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930667) (lf 8117369123332002562084) (lf 68727060930667) (lf 68727060930667)) (lf 3162419)))) (node (node (node (node (lf 90119) (lf 3260741) (lf 90119) (lf 90119)) (node (lf 1319063) (lf 900803493995544600) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 11946156082) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 8117450188125295378468) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268778631) (lf 3342697) (lf 10268778631) (lf 10268778631)) (node (lf 102266058326154) (lf 16643981358) (lf 102266058326154) (lf 102266058326154)) (node (lf 135804116164807) (lf 8560090965708674318344) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 9002857882564526833714) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10134659219) (lf 12482723875) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675685277846) (lf 16912449648) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1843423) (lf 9002839847275296391180) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 134153572876356) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 828750302635262088) (lf 15033171984) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1630403) (lf 8265123239698251857992) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 9002857866071852417044) (lf 6912794663) (lf 6912794663)) (lf 3408145))) (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (node (lf 15100813469) (lf 10469408796) (lf 15100813469) (lf 15100813469)) (node (lf 12322920488879339945998) (lf 945864779774967878) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255332435) (lf 127554355527716) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 92487031319406406267060242) (lf 113261912113206) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 121510733439179) (lf 111059801817096) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185273) (lf 7453367412465659838520) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 83418980840614172431630340) (lf 15033172003) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515673) (lf 102260219002932) (lf 1515673) (lf 1515673)) (node (lf 942183) (lf 8707773006888699510796) (lf 942183) (lf 942183)) (node (lf 1007711) (lf 127556905664586) (lf 1007711) (lf 1007711))) (node (node (lf 14698373275) (lf 123151745450000) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 1117012562409111628) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 8117513229723985657876) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3473693))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 1315106069256880132) (lf 85767544537116) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 50033618231379) (lf 1062977062656868447) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 7453367402570055188518) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887797112474236461066) (lf 3408255) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 64324987412501) (lf 13422461000) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555816989) (lf 7453151215494289850380) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599003) (lf 8707854095871248138296) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838659603) (lf 123156241842252) (lf 5838659603) (lf 5838659603)) (node (lf 138001260109995) (lf 123151745450036) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 6789140490831622602772) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 129757942218856) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386186389) (lf 100065759117336) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486466154191170060422) (lf 8265123247394833252438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 6789167521225479897124) (lf 7181262891) (lf 7181262891)) (lf 3227943))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 1908903) (lf 85769423847452) (lf 1908903) (lf 1908903)) (node (lf 51132995625029) (lf 7453151213295266594824) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 7231970447087142141994) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 927825091356811288) (lf 13892706443) (lf 13892706443)) (node (lf 31339772698647) (lf 13825343566) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718491165) (lf 8117306059743079727116) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672658288700) (lf 134153036005436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330320810210796666888) (lf 85765396856848) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138551150198940) (lf 900822185693216826) (lf 138551150198940) (lf 138551150198940)) (node (lf 15906709733) (lf 93468420816916) (lf 15906709733) (lf 15906709733)) (lf 3293443)) (node (node (lf 8117414157133615939732) (lf 1116976278525034520) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15638012041) (lf 882786897200971796) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930637) (lf 7305739405685070168100) (lf 68727060930637) (lf 68727060930637)) (lf 3359031)))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 1826971) (lf 8265069170114444247064) (lf 1826971) (lf 1826971)) (node (lf 59929625469003) (lf 14966784056) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856946281) (lf 7453376408669798318116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 110511187370117) (lf 3309933) (lf 110511187370117) (lf 110511187370117)) (node (lf 25841409253391) (lf 13422362676) (lf 25841409253391) (lf 25841409253391)) (node (lf 999917328870719638) (lf 101164197019656) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13872528070710259515496) (lf 8707746006181656166450) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013723795) (lf 13422362691) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813337) (lf 113254932578350) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843297) (lf 8707709956493916209164) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 8707908145663846449220) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959660571) (lf 138546786975760) (lf 3959660571) (lf 3959660571)) (node (lf 46734412161093) (lf 981897974504865868) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 8117450179329202356244) (lf 15638257831) (lf 15638257831)) (lf 3522833))) (node (node (node (lf 4630585349) (lf 3440975) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 10469605404) (lf 1335331) (lf 1335331)) (node (lf 13893197967) (lf 945866978798223434) (lf 13893197967) (lf 13893197967)) (node (lf 16443662547) (lf 9003001990056021557284) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 3449251) (lf 11476885643) (lf 11476885643)) (node (lf 1089971177395601554) (lf 12214730806) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733373595) (lf 127552476479496) (lf 121510733373595) (lf 121510733373595)) (node (lf 1121531563521933496) (lf 8707746009480191049784) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 702645114753925252) (lf 1335408) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1531963) (lf 109958679560244) (lf 1531963) (lf 1531963)) (node (lf 942115) (lf 120955675049996) (lf 942115) (lf 942115)) (node (lf 2105595) (lf 8707908148962381332554) (lf 2105595) (lf 2105595))) (node (node (lf 51129505521677) (lf 85772107743256) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217821735768226848834) (lf 1135043453861691468) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257865) (lf 127553281785876) (lf 15638257865) (lf 15638257865)) (lf 3440927))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 819740899725983772) (lf 1368103) (lf 1368103)) (node (lf 63227757748243) (lf 7305541231908302716936) (lf 63227757748243) (lf 63227757748243)) (node (lf 112434676557187077582258228) (lf 8707745999584586399782) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 85771370446980) (lf 1335363) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339638464533) (lf 13422690376) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718605901) (lf 8559955859918876213260) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250203) (lf 7453367414664683094076) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282175639) (lf 83566373568528) (lf 12282175639) (lf 12282175639)) (node (lf 1126003273486385306) (lf 119854284357684) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8929278100447367282850) (lf 7748371182666264117268) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050849) (lf 9003074085033454960744) (lf 17249050849) (lf 17249050849))) (node (node (lf 121508719730843) (lf 113259898847256) (lf 121508719730843) (lf 121508719730843)) (node (lf 40136939708425) (lf 666607518017028104) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 93469494558756) (lf 15906726059) (lf 15906726059)) (lf 3195179))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1908901) (lf 9150566931048665137180) (lf 1908901) (lf 1908901)) (node (lf 46734814781461) (lf 8707529810309797806088) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896983) (lf 9002893906963499352106) (lf 7986896983) (lf 7986896983))) (node (node (lf 18143082815497) (lf 10940022812) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 15033172052) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218715) (lf 6936723446222775697420) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245805) (lf 111063828348996) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330428900450345582600) (lf 1008892084880637968) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1548473) (lf 109956800544840) (lf 1548473) (lf 1548473)) (node (lf 16443613413) (lf 7305712375291212873748) (lf 16443613413) (lf 16443613413)) (lf 3482023)) (node (node (lf 270363) (lf 981868287690702872) (lf 270363) (lf 270363)) (node (lf 50032947060747) (lf 990873288258060308) (lf 50032947060747) (lf 50032947060747)) (node (lf 13429788191944845590604) (lf 8707691955289546227748) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3211577)))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1138823) (lf 1138823)) (node (lf 2214830105) (lf 9150548914451132366872) (lf 2214830105) (lf 2214830105)) (node (lf 51132458639373) (lf 1062952873400983612) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657386792662171752) (lf 9002902910864219226148) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 14362001460) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 7748515291257270468616) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 115460666966066) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161436819) (lf 1597516) (lf 14161436819) (lf 14161436819)) (node (lf 1405154423445291032) (lf 102262098051118) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12987084341976450695200) (lf 107761535320076) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9335178535360133824700) (lf 115462009143366) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10537361555) (lf 5637570576) (lf 10537361555) (lf 10537361555)) (node (lf 97926681115941660810297348) (lf 119852807913548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 108861583835156) (lf 16577781927) (lf 16577781927)) (lf 3326229))) (node (node (node (lf 2483200005) (lf 3162451) (lf 2483200005) (lf 2483200005)) (node (lf 417827) (lf 119857237147676) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 14093639762) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 7231889380094826070054) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 12482871354) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956933029675210) (lf 8707908112678497615880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615731) (lf 8117477220718175928376) (lf 8389615731) (lf 8389615731))) (node (node (lf 85771907383428) (lf 16912449571) (lf 85771907383428) (lf 85771907383428)) (node (lf 67623924883483) (lf 117653516156980) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990885) (lf 8560280119092047478796) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 129756465823826) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 7379400274593406222360) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821735768159698950) (lf 1135020364117213262) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016073) (lf 9003001981259928535060) (lf 16712016073) (lf 16712016073)) (lf 3178789))) (node (node (node (lf 2617319431) (lf 3490139) (lf 2617319431) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 963856087936237596) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102158438002440724053245970) (lf 8707493781512778776584) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028083) (lf 9002956955159259398182) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10470137988) (lf 1597456) (lf 10470137988) (lf 10470137988)) (node (lf 64325524299813) (lf 688204) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057749) (lf 6272631652368769122316) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 9002893916859104002108) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 83568521052176) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860085) (lf 900819986669961270) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258181) (lf 8707601874500905631764) (lf 7047258181) (lf 7047258181)) (lf 2105569)) (node (node (lf 103914654638221) (lf 10201464856) (lf 103914654638221) (lf 103914654638221)) (node (lf 1477237857281671176) (lf 990866691188293640) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16846250155) (lf 7231925407792333471780) (lf 16846250155) (lf 16846250155)) (lf 3359023))) (node (node (node (lf 40133852209159) (lf 3195235) (lf 40133852209159) (lf 40133852209159)) (node (lf 1908873) (lf 12482723886) (lf 1908873) (lf 1908873)) (node (lf 64327672045589) (lf 90169080578056) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 6936804531906789441586) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971768328) (lf 376867) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135802102669491) (lf 123159664394326) (lf 135802102669491) (lf 135802102669491)) (node (lf 138553499295962) (lf 7231925394598193938444) (lf 138553499295962) (lf 138553499295962)) (node (lf 139105067180221) (lf 9002920942854914785348) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88520954912905) (lf 12214255632) (lf 88520954912905) (lf 88520954912905)) (node (lf 2105529) (lf 1117002666804346952) (lf 2105529) (lf 2105529)) (node (lf 16443547813) (lf 8707664924895688933396) (lf 16443547813) (lf 16443547813)) (lf 3227913)) (node (node (lf 221207) (lf 7379517368183718068248) (lf 221207) (lf 221207)) (node (lf 99740291233316286277107722) (lf 909817291058266148) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906717924) (lf 103365099356196) (lf 15906717924) (lf 15906717924)) (lf 3440955))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 155653) (lf 155653)) (node (lf 778255) (lf 9297978751853001097240) (lf 778255) (lf 778255)) (node (lf 981897982089117834) (lf 11409285162) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211051) (lf 7453367401470543560740) (lf 7584211051) (lf 7584211051))) (node (node (lf 9739988966106397196292) (lf 3178857) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 14630469678) (lf 58827831894059) (lf 58827831894059)) (node (lf 1761367) (lf 7231925392399170682888) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 9002839868166017318962) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 1335348) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 136354475212896) (lf 135801968320663) (lf 135801968320663)) (node (lf 778331) (lf 8117396131735627300876) (lf 778331) (lf 778331)) (node (lf 141304224653533) (lf 120959433146436) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 828750302635278484) (lf 688144) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 614467) (lf 1135017065582329928) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 8707691946493453205524) (lf 7047274567) (lf 7047274567)) (lf 3293453))) (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 6509830161) (lf 1116976278525575192) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 1044942872669577284) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 8117513238520078680100) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 3539313) (lf 5033517067) (lf 5033517067)) (node (lf 63225878437907) (lf 16912449588) (lf 63225878437907) (lf 63225878437907)) (node (lf 104575551798932480008470554) (lf 9002893888271801679880) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956283625) (lf 103366441533496) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 46731190542357) (lf 14362632278) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 1008906378532012084) (lf 12416639129) (lf 12416639129)) (node (lf 876645) (lf 108861046964236) (lf 876645) (lf 876645)) (node (lf 1056863) (lf 8707908146763358076998) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 119852807847952) (lf 14698111123) (lf 14698111123)) (node (lf 1026930679425286276) (lf 1008923970718318668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243913) (lf 8707773011286746021908) (lf 62129454243913) (lf 62129454243913)) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3342675) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 85765397004316) (lf 1351717) (lf 1351717)) (node (lf 15034073288) (lf 15838576735) (lf 15034073288) (lf 15034073288)) (node (lf 68727329415253) (lf 101166210285606) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 42333143965709) (lf 3539325) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325524299827) (lf 136351925076026) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810525) (lf 6936642381429482881036) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 127555697705016) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 13086916660) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393267) (lf 981897974504865844) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892547) (lf 9003074034455920082956) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 127558113624156) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663780156267462668) (lf 9150287705672744402968) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466157489772093634) (lf 1008926169741606996) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742795) (lf 7231871364596804927524) (lf 7315742795) (lf 7315742795)) (lf 3326245))) (node (node (node (lf 11208302727) (lf 3293533) (lf 11208302727) (lf 11208302727)) (node (lf 12416508069) (lf 8043708243428550230044) (lf 12416508069) (lf 12416508069)) (node (lf 1089988771729391762) (lf 6789068426640514777096) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136355885498596) (lf 7231952432688632627242) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5301739535) (lf 10201096216) (lf 5301739535) (lf 5301739535)) (node (lf 93091568025196665124454420) (lf 16643981388) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 68725718556749) (lf 7305649320498383061004) (lf 68725718556749) (lf 68725718556749)) (node (lf 68726792364093) (lf 120958896275516) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13745439023113) (lf 1116976278524854288) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091067) (lf 963870383332311094) (lf 16980091067) (lf 16980091067)) (node (lf 7852564549) (lf 91269397528596) (lf 7852564549) (lf 7852564549)) (lf 3252619)) (node (node (lf 121508719730829) (lf 927825091356901400) (lf 121508719730829) (lf 121508719730829)) (node (lf 15638012101) (lf 738671709124853780) (lf 15638012101) (lf 15638012101)) (node (lf 62129722712141) (lf 8707664933691781955620) (lf 62129722712141) (lf 62129722712141)) (lf 3227955)))) (node (node (node (node (lf 155655) (lf 3293509) (lf 155655) (lf 155655)) (node (lf 1319055) (lf 83568521478168) (lf 1319055) (lf 1319055)) (node (lf 51132458688581) (lf 882806688410271800) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943823) (lf 8560172045895129923620) (lf 16040943823) (lf 16040943823))) (node (node (lf 110511187370119) (lf 3178861) (lf 110511187370119) (lf 110511187370119)) (node (lf 128655344099490) (lf 16912449582) (lf 128655344099490) (lf 128655344099490)) (node (lf 118211661586583) (lf 9002812823478508863496) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 7305793456577180106802) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 12483584058) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675685179542) (lf 138555109113976) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1827035) (lf 7231970430594467725324) (lf 1827035) (lf 1827035)) (node (lf 139104664527037) (lf 8560280149878373056580) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269787) (lf 917520) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 9298276015816687157320) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 7453367392674450538516) (lf 16040927463) (lf 16040927463)) (lf 3440913))) (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 1319065) (lf 100066027552796) (lf 1319065) (lf 1319065)) (node (lf 12322920488879339913230) (lf 13288333382) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7718199347) (lf 129753378816036) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 102816619585683) (lf 12214501430) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139091) (lf 115457848393736) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284712) (lf 107764488110136) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 83418980840616371454885892) (lf 15033720928) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 2039993) (lf 981886979388424244) (lf 2039993) (lf 2039993)) (node (lf 942187) (lf 9002920912068589207564) (lf 942187) (lf 942187)) (node (lf 974959) (lf 129755928952906) (lf 974959) (lf 974959))) (node (node (lf 1286173) (lf 138546787287056) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 123152819290188) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196222757368004680) (lf 8560235087493820203028) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3490077))) (node (node (node (lf 13221601413) (lf 3408215) (lf 13221601413) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 981870486713958428) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 63227757764691) (lf 5460866824533992112136) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528305913909) (lf 7748515307749944885286) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9887797112474035109892) (lf 3441023) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 33538930286629) (lf 117661166649416) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398294605) (lf 7748299120674179547148) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980598971) (lf 9003002001051137835064) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 702645106632753168) (lf 5838921751) (lf 5838921751)) (node (lf 846779546229620890) (lf 7516880948) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1925283) (lf 6936714443421567451156) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 134155988795496) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572230805) (lf 102264782405656) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489704943750) (lf 1117010363386036310) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 7231889378995314442276) (lf 16040960235) (lf 16040960235)) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 15637733513) (lf 1116978477548601372) (lf 15637733513) (lf 15637733513)) (node (lf 64327672045651) (lf 7748299118475156291592) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147507) (lf 7453367404769078444074) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892706439) (lf 927825091357073432) (lf 13892706439) (lf 13892706439)) (node (lf 65424767508519) (lf 136353267253326) (lf 65424767508519) (lf 65424767508519)) (node (lf 105181121531399715726983244) (lf 8560027917512914272268) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 114852675792889672121417788) (lf 9003056046445689634876) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330428900450345598996) (lf 819740897712504848) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516155) (lf 927843783054819386) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 6789203541226405904404) (lf 16443580645) (lf 16443580645)) (lf 3318163)) (node (node (lf 8117414157133615939724) (lf 900803493190074392) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1044945627757707400) (lf 909808494965243924) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110016824881924623630630988) (lf 101166076067876) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (node (lf 1237135) (lf 927825093638864920) (lf 1237135) (lf 1237135)) (node (lf 51132458688525) (lf 882808887433527356) (lf 51132458688525) (lf 51132458688525)) (node (lf 70926084186217) (lf 108862657576996) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13490004101) (lf 3342701) (lf 13490004101) (lf 13490004101)) (node (lf 61026049810471) (lf 622644) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553951382) (lf 8560117987306438590472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 108863597101106) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161207443) (lf 13423370312) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 119852807651374) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585337444088922204) (lf 9002857861673805905932) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9445872513900345131196) (lf 9003056050843736145988) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6107144219) (lf 100059182432272) (lf 6107144219) (lf 6107144219)) (node (lf 97926681115943860034904130) (lf 1008919572671742028) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911047) (lf 8560172037099036901396) (lf 16040911047) (lf 16040911047)) (lf 3178773))) (node (node (node (lf 1409392645) (lf 3457359) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 113260167282716) (lf 303139) (lf 303139)) (node (lf 16040714439) (lf 13556768842) (lf 16040714439) (lf 16040714439)) (node (lf 16443662515) (lf 8707908128071660404772) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 3473785) (lf 13624369291) (lf 13624369291)) (node (lf 1089973376418857106) (lf 136351656640566) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407855819) (lf 129751499767816) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315186360) (lf 108863999754296) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 702645114753925252) (lf 1597552) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 33539064487979) (lf 1135017065582231604) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 127552744914956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 9003074068540780544074) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 702645107840745496) (lf 33537050976269) (lf 33537050976269)) (node (lf 98530627489893313900199942) (lf 963883575726997582) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899593) (lf 129752305074196) (lf 136904835899593) (lf 136904835899593)) (lf 3473695))) (node (node (node (lf 7231862348606289805445) (lf 3539287) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 30239724199943) (lf 900805693018800156) (lf 30239724199943) (lf 30239724199943)) (node (lf 63228026183699) (lf 7453115184498247565320) (lf 63228026183699) (lf 63228026183699)) (node (lf 112434528969722038816768052) (lf 9002893904764476096550) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9463480452) (lf 286736) (lf 9463480452) (lf 9463480452)) (node (lf 64325255864357) (lf 136352864600136) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398229021) (lf 8707529812508821061644) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846250171) (lf 107764756545596) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429659287) (lf 819738698689216528) (lf 14429659287) (lf 14429659287)) (node (lf 1126002723126591642) (lf 837769591886659638) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876069) (lf 90169885884436) (lf 1876069) (lf 1876069)) (lf 2105597)) (node (node (lf 88521223348365) (lf 10201235480) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259986953) (lf 891787499385962504) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 9002776810074652622884) (lf 16040943819) (lf 16040943819)) (lf 3244331))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 15637880997) (lf 9150593952646429409308) (lf 15637880997) (lf 15637880997)) (node (lf 64327135158293) (lf 9002677715489687502856) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896951) (lf 127554758180906) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224988445433233416) (lf 10469531676) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407757334) (lf 917588) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890977949) (lf 7231871351402665394188) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245789) (lf 8117477227315245695044) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 84122774184073) (lf 85769423388688) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548449) (lf 963880277192048712) (lf 1548449) (lf 1548449)) (node (lf 15906676933) (lf 7453286327881157722132) (lf 15906676933) (lf 15906676933)) (lf 3383707)) (node (node (lf 270359) (lf 1008889885857579032) (lf 270359) (lf 270359)) (node (lf 99740291233317385855918146) (lf 1062930883168428052) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429788193594314358860) (lf 9002839860469435924516) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3277113)))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 1204359) (lf 1204359)) (node (lf 2214830097) (lf 9298122867041077215256) (lf 2214830097) (lf 2214830097)) (node (lf 59928551661581) (lf 891820484734795844) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200723052) (lf 111061680865316) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1812045835) (lf 3441009) (lf 1812045835) (lf 1812045835)) (node (lf 32439284441139) (lf 14630469684) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133398278219) (lf 107761266884616) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710125199416) (lf 120958225186866) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 7748434236364146507923) (lf 13826023502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405189058262892568) (lf 1117015860944044078) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1585337444088922144) (lf 8117450174931155845132) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9445872510601273245884) (lf 120959567364166) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10537361547) (lf 119852807651344) (lf 10537361547) (lf 10537361547)) (node (lf 97926681115943859833552900) (lf 123151745450060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 9002902902068126203924) (lf 15503777959) (lf 15503777959)) (lf 3375385))) (node (node (node (lf 4630683653) (lf 3195219) (lf 4630683653) (lf 4630683653)) (node (lf 1351843) (lf 123155772080156) (lf 1351843) (lf 1351843)) (node (lf 15101190345) (lf 1044950569250971730) (lf 15101190345) (lf 15101190345)) (node (lf 16846315699) (lf 6789203551122010554406) (lf 16846315699) (lf 16846315699))) (node (node (lf 42332338626571) (lf 3391869) (lf 42332338626571) (lf 42332338626571)) (node (lf 31339638579221) (lf 12482936890) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191345281055680184474) (lf 9003056017858387312648) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615723) (lf 8707773031077955321912) (lf 8389615723) (lf 8389615723))) (node (node (lf 85772108734596) (lf 16912769148) (lf 85772108734596) (lf 85772108734596)) (node (lf 94905178124558541550665754) (lf 119852807847988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 8707854071681992327180) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 134154512400466) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 702645109854011416) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393167559) (lf 8043744299713359953998) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117020816129425608) (lf 8707908119275567382548) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195173))) (node (node (node (lf 4764803079) (lf 3539291) (lf 4764803079) (lf 4764803079)) (node (lf 12282290311) (lf 981870486714155036) (lf 12282290311) (lf 12282290311)) (node (lf 102158438020455122562727954) (lf 6051198663690790535176) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 9003056034351061729318) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171471) (lf 702645107102547992) (lf 1171471) (lf 1171471)) (node (lf 64325524299797) (lf 14362001484) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555767837) (lf 6567779557548658819084) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732084845) (lf 108864268189756) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429642887) (lf 963853888912556048) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 1008906378532192310) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 9002749779680795328532) (lf 7047258149) (lf 7047258149)) (lf 3162371)) (node (node (lf 121506840682637) (lf 136349643374616) (lf 121506840682637) (lf 121506840682637)) (node (lf 13490512069) (lf 1044909887320743944) (lf 13490512069) (lf 13490512069)) (node (lf 15772246187) (lf 7305712384087305895972) (lf 15772246187) (lf 15772246187)) (lf 3440943))) (node (node (node (lf 13745036271621) (lf 3228003) (lf 13745036271621) (lf 13745036271621)) (node (lf 15637880969) (lf 13422362670) (lf 15637880969) (lf 15637880969)) (node (lf 64327135043605) (lf 8560027915313891016712) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 101167015591986) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 1335342) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 14362214486) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160135155868) (lf 97865930522636) (lf 123160135155868) (lf 123160135155868)) (node (lf 139105067049149) (lf 115461874925636) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 101715631349909) (lf 12482723856) (lf 101715631349909) (lf 101715631349909)) (node (lf 140750106329248) (lf 1135017065582264392) (lf 140750106329248) (lf 140750106329248)) (node (lf 15369543845) (lf 9002812830075578630164) (lf 15369543845) (lf 15369543845)) (lf 3293449)) (node (node (lf 221199) (lf 7896026202248525037592) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 945846088077295652) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16913375466) (lf 8117414159328276348964) (lf 16913375466) (lf 16913375466)) (lf 3506491))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 286725) (lf 286725)) (node (lf 86441664369572614215221262) (lf 7600896311467144855576) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053955576127045770) (lf 1062942977796333610) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 7748515306650433257508) (lf 7584211023) (lf 7584211023))) (node (node (lf 9740205138888510980100) (lf 3211625) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994736874783047434250) (lf 15033172014) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104422856248672278) (lf 7305712368694143107080) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781943) (lf 7231970451485188653106) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 548916) (lf 5570256915) (lf 5570256915)) (node (lf 828762948696850582) (lf 138553498501216) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 778327) (lf 8560117989505461846028) (lf 778327) (lf 778327)) (node (lf 141304224653501) (lf 127556503011396) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 828746454143238280) (lf 14362001424) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 680003) (lf 8043744296414825070664) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 9002839851673342902292) (lf 7047274535) (lf 7047274535)) (lf 3326221))) (node (node (node (lf 1597587) (lf 3260747) (lf 1597587) (lf 1597587)) (node (lf 10805813401) (lf 1134990677303492632) (lf 10805813401) (lf 10805813401)) (node (lf 61028197556295) (lf 1062957271447494724) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 9002956954059747770404) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 3277173) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 109963377180726) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608357357961242) (lf 108860778528776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283577) (lf 9002857885863061717048) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 46732801155093) (lf 14631067738) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622839) (lf 100063074762804) (lf 16711622839) (lf 16711622839)) (node (lf 942181) (lf 111060070252556) (lf 942181) (lf 942181)) (node (lf 1007735) (lf 115462277578826) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 963883575726948368) (lf 12550627467) (lf 12550627467)) (node (lf 1026930679425286276) (lf 1135024762163740748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 9002920916466635718676) (lf 66528037642341) (lf 66528037642341)) (lf 3375389))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 1315079680977813508) (lf 900805692213329948) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1835208) (lf 16375513183) (lf 1835208) (lf 1835208)) (node (lf 68727329415221) (lf 7231970444888118886438) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 29140480991253) (lf 138550948364346) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332555817045) (lf 7231790286609372577804) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599027) (lf 129754720993336) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 109956800512035) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393259) (lf 113257214492724) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 6272631656766815633428) (lf 1892515) (lf 1892515)) (node (lf 8658067569) (lf 129757136912476) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736230924) (lf 10200924184) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7896134315035445444742) (lf 123152819290196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742763) (lf 7305658340891777351716) (lf 7315742763) (lf 7315742763)) (lf 3162407))) (node (node (node (lf 13355786375) (lf 3342685) (lf 13355786375) (lf 13355786375)) (node (lf 1515687) (lf 981870486714220572) (lf 1515687) (lf 1515687)) (node (lf 1089990970752647314) (lf 6936642379230459625480) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138554908754148) (lf 101166478721066) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3154239495) (lf 13087473688) (lf 3154239495) (lf 3154239495)) (node (lf 1499191) (lf 16912449612) (lf 1499191) (lf 1499191)) (node (lf 51132995575837) (lf 7453223273088327909388) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852675792889672658419804) (lf 127555966140476) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31337759301641) (lf 10469212176) (lf 31337759301641) (lf 31337759301641)) (node (lf 139100906021021) (lf 1116992771199991862) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564517) (lf 9002758786880050085908) (lf 7852564517) (lf 7852564517)) (lf 3260675)) (node (node (lf 6936696433977169445004) (lf 1008889885857529880) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13490495625) (lf 765693306889125908) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930661) (lf 9002812838871671652388) (lf 68727060930661) (lf 68727060930661)) (lf 3309875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 981868287690899480) (lf 1269911) (lf 1269911)) (node (lf 59928551710789) (lf 12348547128) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911055) (lf 8707745998485074772004) (lf 16040911055) (lf 16040911055))) (node (node (lf 13490004103) (lf 3244397) (lf 13490004103) (lf 13490004103)) (node (lf 128654337392778) (lf 12214255668) (lf 128654337392778) (lf 128654337392778)) (node (lf 135804116066455) (lf 7231952413996934955016) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393833) (lf 107764085456946) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013707411) (lf 12482797626) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 100059182432302) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827031) (lf 7453331359479384997900) (lf 1827031) (lf 1827031)) (node (lf 139104664395965) (lf 8707854102468317904964) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1946378259) (lf 16643981328) (lf 1946378259) (lf 1946378259)) (node (lf 1728707) (lf 113255335444556) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 7748515297854340235284) (lf 16577798375) (lf 16577798375)) (lf 3457297))) (node (node (node (lf 1409359877) (lf 3359055) (lf 1409359877) (lf 1409359877)) (node (lf 15100813465) (lf 102265050841116) (lf 15100813465) (lf 15100813465)) (node (lf 13893198023) (lf 1044943972181205062) (lf 13893198023) (lf 13893198023)) (node (lf 16577896691) (lf 134151425392676) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 3408249) (lf 11476787339) (lf 11476787339)) (node (lf 837769598262853778) (lf 119858981978166) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733439131) (lf 9002956938666584981512) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360888) (lf 8117450199120411656248) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86321931657363) (lf 15033172035) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711622809) (lf 109956263641140) (lf 16711622809) (lf 16711622809)) (node (lf 876579) (lf 115458116829196) (lf 876579) (lf 876579)) (node (lf 909407) (lf 134153975529546) (lf 909407) (lf 909407))) (node (node (lf 15944730714125) (lf 981902372551442448) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630151028807) (lf 1117015860944044108) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835915977) (lf 9002956945263654748180) (lf 136904835915977) (lf 136904835915977)) (lf 3522845))) (node (node (node (lf 11074183301) (lf 3424599) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927598900822020) (lf 1008892084880834588) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834460741651) (lf 6051162634893771505672) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727329300533) (lf 107763280150566) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9887797112474236461060) (lf 3473791) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 33538930286613) (lf 119860189937736) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605909) (lf 81373255860236) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 8707908139066776682552) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268893331) (lf 10200743952) (lf 10268893331) (lf 10268893331)) (node (lf 1126003273486450858) (lf 138546787287092) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1990851) (lf 7231862348601457147924) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 134156257230956) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914386186381) (lf 109961363914776) (lf 103914386186381) (lf 103914386186381)) (node (lf 1646665) (lf 1008926170815397978) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 7305676355290286866468) (lf 16846266603) (lf 16846266603)) (lf 3326247))) (node (node (node (lf 13355901063) (lf 3440993) (lf 13355901063) (lf 13355901063)) (node (lf 1515685) (lf 8043744272225569259548) (lf 1515685) (lf 1515685)) (node (lf 51132995624981) (lf 81372987424776) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 107763548586026) (lf 8121147479) (lf 8121147479))) (node (node (lf 113259295359110) (lf 1116982327987077144) (lf 113259295359110) (lf 113259295359110)) (node (lf 30239992635415) (lf 14362001492) (lf 30239992635415) (lf 30239992635415)) (node (lf 105180088500219139439820828) (lf 8707601870102859120652) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 114852565098911132447113276) (lf 108864805060676) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10330428896601853558792) (lf 85767544340496) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516151) (lf 963872580610654266) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 6936777493816350752788) (lf 15638241477) (lf 15638241477)) (lf 3326211)) (node (node (lf 8117414155484147122316) (lf 83567984410648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663051) (lf 945837291984273428) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144652) (lf 8117396144929766834212) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 1335429) (lf 1335429)) (node (lf 999887088542466190) (lf 1116976278525345816) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 59928551710733) (lf 12617244732) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242088) (lf 8560181053094384680996) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13490135177) (lf 3285391) (lf 13490135177) (lf 13490135177)) (node (lf 11142328850567594852366) (lf 13825065012) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553853078) (lf 103363220307976) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259515448) (lf 8560181060790966075442) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013756563) (lf 622627) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 1116992771199516718) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585320401457348640) (lf 7453367388276404027404) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 9445872513900345000124) (lf 9003074065242245660740) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3959644179) (lf 5100699664) (lf 3959644179) (lf 3959644179)) (node (lf 97926090784102505085681668) (lf 1135020364117164108) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 8707745989688981749780) (lf 16040911015) (lf 16040911015)) (lf 3277077))) (node (node (node (lf 2483134469) (lf 3490127) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 10469670940) (lf 319523) (lf 319523)) (node (lf 13893165199) (lf 990902975072010314) (lf 13893165199) (lf 13893165199)) (node (lf 16577880275) (lf 9003056033251550101540) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 3506553) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 138550679928886) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410684874907) (lf 134149546344456) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410180968632) (lf 8560181064089500958776) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85772108734610) (lf 16644333688) (lf 85772108734610) (lf 85772108734610)) (node (lf 33539064422427) (lf 113254932774964) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892581) (lf 129751768203276) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 120960372670546) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 702645108243398680) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217785703672605851654) (lf 981897974504915022) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016101) (lf 134150351650836) (lf 16712016101) (lf 16712016101)) (lf 3490079))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 927827290380402716) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438020456222141603906) (lf 76974940848136) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676543674628493180980) (lf 108862791794726) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10470137994) (lf 1335312) (lf 10470137994) (lf 10470137994)) (node (lf 64325255864341) (lf 138551887888456) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605853) (lf 9002677717688710758412) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 8560172059089269456956) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 837753097467133968) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 8264979114614571089974) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 8117306064141126238228) (lf 7315726437) (lf 7315726437)) (lf 17249018081)) (node (node (lf 103914654638229) (lf 119856968712216) (lf 103914654638229) (lf 103914654638229)) (node (lf 57729259970569) (lf 945830694914506760) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 6789203550022498926628) (lf 16040943787) (lf 16040943787)) (lf 3309867))) (node (node (node (lf 13745036271623) (lf 3539297) (lf 13745036271623) (lf 13745036271623)) (node (lf 1515657) (lf 426030) (lf 1515657) (lf 1515657)) (node (lf 64327672045637) (lf 7231862342004387381256) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 134151828045866) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784716) (lf 13087506460) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101717107957927) (lf 16643981396) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 6789203536828359393292) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245757) (lf 8560199085085080240196) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 101715094462613) (lf 376848) (lf 101715094462613) (lf 101715094462613)) (node (lf 2105533) (lf 981894675969966152) (lf 2105533) (lf 2105533)) (node (lf 15906676901) (lf 97866467393556) (lf 15906676901) (lf 15906676901)) (lf 3178761)) (node (node (lf 270351) (lf 83570400329752) (lf 270351) (lf 270351)) (node (lf 99739700883462732043010058) (lf 765702102982148132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 138554371817700) (lf 7231970443788607258660) (lf 138554371817700) (lf 138554371817700)) (lf 3359035)))) (node (node (node (node (lf 1204363) (lf 3539273) (lf 1204363) (lf 1204363)) (node (lf 6509830173) (lf 8265123213309972791320) (lf 6509830173) (lf 6509830173)) (node (lf 59929625468941) (lf 909834883244310596) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200723048) (lf 8560199067492894195748) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 2885787659) (lf 3457393) (lf 2885787659) (lf 2885787659)) (node (lf 30240126951443) (lf 15033172020) (lf 30240126951443) (lf 30240126951443)) (node (lf 67626206978123) (lf 8117450172732132589576) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554793) (lf 127555295051826) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1220629) (lf 688163) (lf 1220629) (lf 1220629)) (node (lf 1515703) (lf 1135030259721961518) (lf 1515703) (lf 1515703)) (node (lf 17248821469) (lf 8560172032700990390284) (lf 17248821469) (lf 17248821469)) (node (lf 1056891) (lf 127556637229126) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 963870381587218448) (lf 12550643867) (lf 12550643867)) (node (lf 125907571875973) (lf 136347495596108) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266164902) (lf 111060607123476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424537))) (node (node (node (lf 4630814725) (lf 3227987) (lf 4630814725) (lf 4630814725)) (node (lf 1368227) (lf 10469900316) (lf 1368227) (lf 1368227)) (node (lf 15034073288) (lf 1062964968028889170) (lf 15034073288) (lf 15034073288)) (node (lf 16309182643) (lf 6936777503711955402790) (lf 16309182643) (lf 16309182643))) (node (node (lf 42333143932939) (lf 3416479) (lf 42333143932939) (lf 42333143932939)) (node (lf 64325255864371) (lf 117660227125306) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029675162) (lf 6051198665889813790732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 9002920936257845018680) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 123151745384500) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 9003001976861882023948) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 9003002015344788996178) (lf 1958111) (lf 1958111))) (node (node (lf 85837127537679366701088780) (lf 7600761203478323494936) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127007486189767) (lf 8265105228598277226574) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925227) (lf 9003056024455457079316) (lf 1925227) (lf 1925227)) (lf 3227941))) (node (node (node (lf 4765048839) (lf 3178845) (lf 4765048839) (lf 4765048839)) (node (lf 15503646887) (lf 1008892084881031196) (lf 15503646887) (lf 15503646887)) (node (lf 102158438020456222074355730) (lf 6124985639985762959368) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863588) (lf 6789203553321033809962) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140973579) (lf 702645109250031640) (lf 1140973579) (lf 1140973579)) (node (lf 64324987297813) (lf 14630469708) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057741) (lf 6789140486433576091660) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727732019293) (lf 111063291478076) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14429905047) (lf 981868287690473488) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810909) (lf 963870381587464246) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852630117) (lf 6567788569145960087572) (lf 7852630117) (lf 7852630117)) (lf 3187075)) (node (node (lf 103914386137229) (lf 138548666662936) (lf 103914386137229) (lf 103914386137229)) (node (lf 15638012103) (lf 1062924286098661384) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023324234301610) (lf 7453286336677250744356) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457327))) (node (node (node (lf 40133315338245) (lf 3260771) (lf 40133315338245) (lf 40133315338245)) (node (lf 1044936279761125512) (lf 622638) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12544308438262509879364) (lf 9002749773083725561864) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130743) (lf 8117396152626348228658) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 548910) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 138552827412566) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553297944732) (lf 7231952416195958210572) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224719085) (lf 8117513256112264724548) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101715094446217) (lf 13422362640) (lf 101715094446217) (lf 101715094446217)) (node (lf 1597507) (lf 7896134315027861192776) (lf 1597507) (lf 1597507)) (node (lf 9003074085041038983332) (lf 6936804515414115024916) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326217)) (node (node (lf 778267) (lf 8043600154838469885976) (lf 778267) (lf 778267)) (node (lf 129207314800843) (lf 11006631972) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554371817700) (lf 8560136017098110894116) (lf 138554371817700) (lf 138554371817700)) (lf 3244349))))))
set_option maxRecDepth 524288 in
private def p28549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c00d8f909f3b08e429b809b0afa15c42bd85771d5a3b147648ec70702171c7d28d03015a3ae47d98399100a1d7c41083fb07f2126c2128f9c9f6702b475c80a90702026c011801b18260f441eb8eb519260f2472984251b020fe47238fab904222e44024fa58ae23b142be8ead0a6e008c00d8ac907a23ad41e4842f0036004c2b88ec50afa3ab4564853700460f4475a83c9086e02ec1c0857b1d920a0411c801f1d723e9472380b91b02067409d4fa5901a1db43e188050ebe208404d85cb07f60fe424d84251f3a39946f64f9d8a6e006c01183c91d6a14ec402875f10f2007c2b8857b1d8a3b242c285350c4a3b6a7cdc0ad1a0600e405b8e67047214dc011801b049637b42b88ec507a23ad47c8c42f07913dc615a8e7c9db7119c76043a38046004c1d14e738352126c00d80130132026c609817b02ea085c05880af1d72399c1c282390b9639cc7568edb0aaa15d42be8ec71bda105c01b83fb04963bde41088b90f753b6e0118013074d39ce2e5838508220fec410875f0f763994736c2711bd9399601c82390ad2092a729c01b0026029c72580989ca30e047238d81003e004c6098395073211dc01c80331d86340c64981e1014e04d4725c17b02ea085a723c565007a11f41ce43a98a9e14ec1d44e3b8c7a1b5c15a4e1f88ea04140964dff8ace0b7c1274dfd8d12057c24a4dd5893612ac76083870c4a041422e4dcd8f82356644b87969aa3208445c87809a8f1a7c352874099eb01341d248238f4621d445b413d8d9612fa09bc13d002a04da2fac0ab01a117c61c688228a4b17d429285f09053171420985f29047177405b8406902702ac14747cf826601fe00f80d0801304340858216800f01fc07180090f9e001c1c4802b075200c42ba8e2c8f9f001c01980311c11001e7d98f91006608f4015825104de15542bd85771e2e3acc3488e530b0e001c3e4c5ad0e3b3e743e3400981c601fc0728cf50f921c743e78009006200bc01580d50156351c7d58d511f6e38ec40940098f921c743e780310056036c06a81e103be02ac056802b1f520f744118e1d10520022411c8230ec6204c7db8e14905300ac7c685e10e36375470e84131bfa1b8c546471d8f9200c4017802b10521c747c78d588e3b20a43e4803100560e247c680db01aa07840ef80ad0e3a15bc1d4471d8bc21c6c71b8e311bfe387c371841315cd1c6e38d87330e3935a61218f7090531f243e7c033006200bc6a7802b01b603540f080ab015a382c6e68e0508263efc7cd80088f931f3c7d987c8801300240018fa48f9320a4019802f005603540558d691f76001c3e48e3b8ec61f4c7df482980563e0c2bd8557006638ec01580db01aa07840ef80ab015a3c4476d8e6d1ce620a477d4e3b806600ac137855701b603540f081df015602b47328e3b04c6392a71dce6d0af638ec1318e469c9739442098e4a9ccb155c2c380070f8e1f243af8763110a1f4c2d686911f7e39923e7c7cf1f6600cc0158f830ae215ec78a47cf9f663bda3b8c7710f9d206643488189def00bc0198ef704e6365277bc0330056036c06a81e103be02ac0568ef704e639b42af86411e1a3b5c7388829882620a267acfc101c63ecc67a4f979f2e1f427e6c8c911313dfe45c882099eb01fc019802d19ea3dfa7e5c75f1021001e00380010b0e09627d7c007000a0b147d74fa390223e7645c888499eb3e8c67a4dd5871200ac7c68dd51f7e1f4c3b188131f6e3e7470d4dd18b8e17146e84fc991721f427e3c01f02753f162ba83a89f873eb44114fc1805a00c46744fbf800e000c2e382869f7b055410b4fbb84c63582729c2631ca538ee41482631c7520a6004800700060a1c3e887d70ebe1db444688290be60fe43718efa9cdb171c2e28e6c9f731da44204fb7801200047dac585076d3ece0158fa69f631d8c4434cf584c633d27d7c3350c4e0aa27d6c76310253eae1ee8fa987120e8a7d3c57d1f053e962e283f89f470004003858704b21f1c3af8885006600b4015826f19fe3e0c2aa857b0b5a1a446914fa187120e9a7bfc02d006600ac7bf4f9f87120ea27cec3dd07453e6e7c487d69f3317cc4108f97917222327cac7470c3d3e4e45d87c89f1f15bc7c74f9180663e440158f829f2315c42be85771e253e3e1c483e507493e361c4857907513e2e087813a9f131db44144f8791721f1a77bc2731ded1f963f28f8591561f527c1c23d04a13dfe11e8f7e9f03044409d4f7f84a215c42be8d1e9efb21c47bdc8a10f1d18060ac815d005117f630085390bf93de60ad815700513dde0a8814f00513dd636581a1097d1dd607180f88ee718243a7850501c6089428d886b10e21dd43b988570f1e227c25480f7082e1872334c10f0565198e334853b0cc53dce756846b1d813dc6087863505653dbe1138f6d82a606227b5cf6b1d7a10747554f6b882e10447594f69883a3b4a7b1c3d107ae329a7b0c23504953d7e7b08f631ebd345667c8ce1059234527b1cf631c020aec7454f619ec20b4415c82cd1bcd3d9e3998f65833e0d427b1c2bf05aa37627afcf5f1ec33d8416282db1bad3d866fa82c11d093d7e6f48e7b05923a9a7aec06900da085a7adc04d07513d66024813a9eaf3d5c7ac802d006232fa7accf5718ba00dc6264f57805e00d401d8c4e9eab3d5469b841b1e8d3d5620e84191a65) (ReplayFast.packedGroup 6 0x14d2420c8411d71400e31286271d82046c73e4fff8dc211ec32b484190821022124cc130a7e14f42468ec904e237b46ea87971d5a011c01480fd046a155429c810f1cfa189c12487bb0ebe1f8c15483331ffe0a447334fff84e237b411a848d1d92304c29f853d1baa1e5c75680470052043c73e86270aaa15d476382490f761d7c0888ec110f20e1c2e385350b0e09a47224249846a09227fcc235006e093a7fac5c50bdd375629f853d05be0b246c08e7d0086043c01447979ff21234764853d0a723ffc3dd875f10761e5c02080431a063604208841b08fa3ae47618dd508111e5e7ff87c30eda20343e087690f2e09c46f6803f0702304c2468ec90aaa14fc29e802901fa3fd46c0847d073604ac1e781630131400668184111d713fd607e87c30eda20343dd875f10760e042468ec90aaa043c0888e7d1d82189c238845b073612147fa4fff84e237b401f82350aaa09327fec04101a93fe61388ded007e0e0411a848d1d9215547fc80431b020b7c723880d0eda1f0c1264ff984e237b401f82351826123476485550a7e14f40148ff7101a1db43e1824d05be0b247fc8d809ff708d416d824e9ff3043c73e4ff78702391c1ce8d8108e204447604ff58a7a14dc1e783d107963ad27f4c22d030939b61138184982700447368faf1d8e304c7528fe90afa3ab401c803d1a0636047f8c1df01a13fa67368ded006e340c7d78ec718263fc47524faf8aee15d46f6803f1d59304e7f48e671cda019c75a858500ca3914031806100ae00740088c131f5e3fd46f64faf8b8e000c11b848d1d92155429f853b05b609243dd875f0f8e1f443f1825b05123ebc1738333056e39f27fac57d1d5a00e401e8d031b0203440e481d5042d3fce2aa8399100a1d7c43c85771d8e14d47f786270dc639f42978ea49fdf0e642f988091fd722ac4474e6d9fd60194722824b1d5a3fbc7364ff180c601840088c1301a2076c0e782169fdf0194722823700c6018400e8011091a3b242aa853f0a76304c12682df05b60b246c08ea51cfa0ad41a083431cce085c732817b03ae1f3c681424b846e15542be824b1bd93fb62be8dec9fd7007402b80671d6a3fac75685751d8e1eec3af88790fa21f1c0328e45046e16141c18011091a3b242aa853f0a76096c1738fe91cce171c29a86271cfa0adc1998289013e03546814feb8f861db440687bb0ebe20442c28383091a3b242aa853d0a760f441dc839b090a11c42328ec09fd314e429f828e9fc70b6c7f0c6e30cad12362aa85730af615e47638ded1d5a0e0401f8fe11fc63fa43de87c3091a1d8c3b68529110e20341cc85e50b553fa62bd8ded0af23ab47f3c03f1fcb15547b04fe39fc215ec6f685791d5a00fc11a85731d8e155429e8537079e0f441eb8eb51926019c1e4842f1d721714246824a9fc315ec6f685791d5a00fc1c085731d8e15547ed8fe107320ebe1e783ae9fc315ec6f685791d5a00fc2aa8fdf901a1db47eec7c31ec13f6e207841d1fa33ae40568d02891b1f0c3b6880d0af637b42bc8ead007e0e042aa848d1b023f441cc8419083a3b0c6818fd983c23f5e02480d29fab101c7e9c425085e3ad42c2805d076d3f462bc8ead0ada3b1429f853d0a6e304c1e783d107ae3ad464980670792010c21b8029001205ec04c448d8f861db440687bb0ebe20842bd8ded0af23ab401f83810ada3b142aa853d0a7614dc6098fd11d72103c1ce839908e60f3c1e883d71d823ad4649806707920f2c2468425086e0fe41fa80a10936340c2338041023202640698227042d3f462bc8ead0a7a14e47e98fd108113f4e2bd8ded0af23ab401f83810ada3b142aa853d0a6e0e6c1e783d107ae3ad4649842f00ce0f227e8c47308f23f3a420c84108f611d47e7cec309563b02420c841114e375432b86e11d853f066f685e1006e3b2411a85550a7e14ec1c08391083a15fc7e78fc11bfe093c73e8d8105b6043c15a8ea506660d04733809f0b8e0a243e8875f100a22341ce86510be53f3e20e83810aaa14f429d87bb0f861d7c3b68821101a0e74723847708e236047618ec10222119c24d84ab1d7202842e283fa9f8308ec2aa85710ada37b476482c9049d3efe2d085e10476155432086270afe14d47d2c5871f37098c7224e738d12057c185452f8a7e14ec1a082b4875f0ebc75c8fa5101a1db43e185551f350ebe7df83810aaa14dc04d8023003639cc4028809101a1d7c3b2876d104221e444787c30a5e3b142b8856b0ada37b47638ec9046a17142f9824f07f2191c212853507920ebc75a452f9f7e39cc406876d0f8620143af88210702155429b809b0046006c0098c1307a20f5c75a8c9307920f2c21280eb07f214bc2e585c51cce3b1c05985770ae637b4764809902aa093410b82df02f636027dfcc13007200f40198d031b02324c729c0a91ca539ce1c085550a6e026c011801b1ce63b242b9856d0af63b1c7628ded0b8a0f4475a83c9084a0fe47ddc8210ebe1eec7b04e73870215541ce853b0046007c6098e4708ee11c46c08ec31d82119c0d48fbb1d6a0f4c7398c931ca6340a7ddc0230a76007c23381a908ca14dc00d801318260f2424680eb042e076409d4e7387a639cc6494fa58702155429d8023003e02b46818039073a3e9475a83d11d8a15b4764847708e23b0c7dbcec11f6712ac2334fa58a6e)) (q (ReplayFast.packedGroup 6 0x1574126475f8b16017c1dc452f9ec20ebe04383a38f7a092645d8778813709243e1876d101a026c1d18ea481371f0c3b6880d0f821da445387bf0eca223c04d8ec50ade3ab41c085711bda00fc2b68ec90ad63b1c2aa86e30a5e0e742f983af0b8a3ae2297c09b1d8a15b4764856f1d5a15ac76385711bda155429e8539081e3f6c20c8eb91d860ebc2048fe30956189476043a381363b142b78ead0ae215b42b58ec71f82340c297840f08323ae476181e51fb6026c762856f1d5a15c42b6856b1d8e3f0468183a3192617b602080d28a5f026c762856f1d5a15c42b6856b1d8e3f0468183811bda00fc76485551c8e360402481df1fee04ea1d1c09b1d8a15bc75683810ae237b401f856d1d9214f429c83a307a61f42246c10f06c301240ef813a8493026c762856f1d5a15c47f38dec8137092464985ed1bda14bc2aa87c70aea3b1c7b087bf0eca223c3ff87830f761d7c410809b1d7217141c2848d1d92221c73380a506c21b6c37086e31d863a944148d03082e0fec066849b1bab06b427f4829809a3f421b0c5c50be620a420b8ec31a06013406d81ad03c207946c08ea505be0d82443c249192617b46f6852f0aaa1f1c2ba8ec71ec21efc3b2888f0f061eec3af882101363ae42e28385091a3b2429f85391026340c0508417072a03341fd85f31d8606b424d86db09fd1f1e1248c930bda37b411a852f091a3b242aa853f0a763ab43e3824d05be0b6c1648d811d4a39f408782b50682399c7328d03102301240ef80da8f8f09246498ead07ae1234297809b1d720e1476485550f861db4406839907361044206847d1a063b0c6c087638092078406d46b7884a11022f6c249192615f475683d70a5e026c75c83850aaa15dc763840f073220243b2888f0b8a1adc3e385ec8d6f15542468ec90492324c297809b1d7215dc763857d1d5a0f5c1c2840f073220143af8879100e1d8c4438f9b046e161c80286430b591ace35b87350d651f1e6ea85771d8e0924649857d1d5a0f5c297809b1d720e142aa840f073220143af88790f8e1234764853f0a76098c4088e450b46016c12d900505ce189c80182b31cf9375611b8f9a902315541248c930a5e026c75c83850afa3ab41eb85771d8e103c1cc88070ec6221c7d285ac8a5f00cc0188fed1d59026e04d853d0a7214bc1c187d19d6a10bc203452f8136092464985550a7a14e42978ead0afa37b42038f610f761d7c4088fd3085e0f5475a47979fd61efa297c48d1d92026c1248c9307ae0e8c402875f102214f429c8fd4875f11f423b84711b023b0c76081111db50e8e2aa853d0a720e6c23b84711f9e102204dc249192612347648555003e02b4681802d07463ab41c083d7013614bc1cd8f711db63b0a04dc249192602b4681802d0aaa20343b687c301363b1c2bb8f611bd9026e402875f10f21f441d18ead070202dc73382390136007c2468ec90b8e3e747df8e7c8747092464980ad1a0600b405b8e670472007c00d848d1d92155429e85370afa15d46f68ec70b8e3d843dd87bf0ebe1d9443c888f072a3b0c1d18ec1070e189429a85851d6a0f747c843a38a7a14ec7d943958dc2107c2f9424984920e541d18eac872b0e5476182491ee20e443cb8fb6872b123476483950c4a3b04124801f0a7a14ec1d78eb9015a3b6c2558d0308d200e4242848d1d92189476084ab0a6214ac2aa853d0a72100c212842f1d6a0f441cd83b310833f2c40243af891a3b241ca86271cfa14cc29682490136007c00985550a7e14ec4208d030156399c1d7840f1d8e15dc7d78ded1fa23a947fd87bb0ebe1f446ea4fd183ca036a1d7c249091a3b241ca86251d8214c4296809b003e155429e853b075e14bc402875f10420fec24d84669f6f12342d082710afd3e7629f853b1ba921061c8848d1d920e543138e7d0a6614c4296852b0492026c00f85a10aaa14fc29d8411075e1e5c297857f100a1d7c3e888411cce375614483330569210601c8ff2872b09241ca8ec70aea3ab44208dd51cce02ac05b90009ee3106c2068fd09bab21041ca8ec70aee37b411a85751d5a3ebc124809b003e123476485550a7e14ec6ea8ea51ff61eec3e1875f0eda1f444068f9d1a0602b475c85cb05120ccc19a8f709f3b21041ca8ec70aea3ab41c08faf0492007c2468ec90aaa104420d8eb91d863b6c1cd83cf07a211042178eb49db714f429d84711f6d37566ea8d0308363b0c728c7110bf9375600980ad1d72036c20681e51d8521061ca8ec70f2f15542468ec9049215d475683af0a5e20343b687c30aee37b47d78f60872b09242468ec90aaa1e5c6f6857d1d5a0e047ed83af0a5e20143af8879072a3ae405b80ad1cce340c11c85c7007214d42c28f9d07c23ad2297c381073200e468180a91ca10e562e282490f2e37b42be8ead1fb60e0404d801f003612347648555104221e41fc842510823ad42c283d10a6a0e542978ea518271b8c2f948418a7a14dc1f083c88a5f08e411d8e670a5e39f21cac3810136007c2aa853d0a762234447875f0eca208440483fb072a126c2388eda8f2f1784124848d0b4209142bf83a387ce0e8a125c88d117221e2124c48d1d92155429f853d0a72304c1388ded046a37543cb8ead0aea011c76380290492360401d900304d239142c3824b0f761f043af876910f22104802c3850b8a) (ReplayFast.packedGroup 6 0x1e4643a87908f4721d43d1400f9002003a3e2c8010f891e1e40087868eff20043bf476b90d21daa432c86910c91e164348784908721a4421489f9142227a41ac8a110691f7e45087de909322cc42447e991661fa2427c8b3109d2076459881c914f22fc45e4859917e2162423c8bf108d20b645f882c8ff322fc3fc487d919221f23b7c8c90edd215e464885690972324425482f919220ba3fbc8c90fed1fae46487ea912f225c4534863912e218a3fac8970fe921864558860904b22ac412478391561e0a3f9c8bb0fe51ee645c87b88ebb22e43ae483b917220ea398c8cf0e61220e465873091032344398487f919a1cc243ec8c70e6114d643f853490f721f429a487990f614d23dcc8790a691ede44185348f6b220429a42078f6e081a3d9c7b5040d1ec63dc82068f531ecc103476f8f62081a007c76f001d1dae3b5800e8ecf1d9c00747618ec2003a3aec75d001d146e10f85030a3621b445f87a90326070445e86c10dd621ac46487f705960cf2832c0511f3d0cf61b6833c867f0db419f44a78a0a129a243c507090d12262838488885b142421643f7870a0fda1fdc38507f50fd61c283f488bb0e1c22e50638a06146228ac5030a29145e2818516a0a309048284fc587123f121d3c389074d04f6286813ca05b142c8164f5b87123d6a809c50f202540ae1c7902aa0c308947e9500d8b9640327d9c38d1f651ffe1c687fe9ff3158c7fc4e3b848638ea3b6c36d0ed9223e1c6888e8ebf0e0c3af43a9809a0ea21d2c389074933d61c48cf49eeb13dc7ba443b8a2210ea145c24105150a3e120828e851b090414644bb8a1a12ea1d0c389074110161c6840488070e342014669848619a2230c38f08c1098611f8260855f090c15742b384860aca234c38f08d1118e1c7846287970e2c1e544998a1e126224bc50f092d12562878494856f090c15b42b184860ac215ac24305690a461208290879b0e2c1e643c987160f221e2c38b07890f1e1c583c6880f0e342034409871a1022233c38f08cd124628784908927143c24945238a16148a261c50d098512fe28684be897b143425e44c18a1a1302825c38b2095412619490489bfb143c6fe476584861d927c7c04d1f1d417e0288f8ca0bb15b4330505b83c604da82cc16d20af21bc3cfc8b30f3d415601e839aa0a7150c330485390ea214a3f7c8b30fdd359e03482169ac7358c6b35051815e0a3a827c79911514136117818880cb019403883eca09701c42ce83cc87370e041cd50498cfe411e0a9830aa08b411423a84711b2141166d4847d1df9393636584f70e2d11961c784649ac741146b1847d1c99411623a84711ac13bfe23a8efea08711f423a8f00a0831d3481fc4dd1e2240f610f887703821ebe40187aea0770664362844b094d382e366834e9aaf355c7038d4f08de382a28ec5030a390e9e02383a6a0733c1c6d984791e8940de0a983069e7f21bc458c8b311613c46281821f09ba1462696c40f083a34b272dcdbb1e2211cc79f44658c7e11926b3cd671cb611cc72a44658236119281ac3ed085e0f32252c19508961292819c0490be940c6285822f0ea6148a817c209041e0602816c22f0a451f6640087d8a057044423350298b36165c3a042a784760a9a813c227030140961c7811108c9408e36683509c4b32c42378cac9aaf38946a9846b1aad389623c84731c4940863aa837c9f9b0e3c23248898b0a01742d6808911121df6434877c8fb73f343ed462981c60a622c4c5890c520bc480fc53504b61dc4441501d8d9a0d4a80dc19f03d9406627c844684a308f42bd8250a02f156c2d6439787020e5a69ec239013e0a22694c3ed086a0f32690cd211e0e0f547774d2187ae0f4c78f4d1d9a0605a46674d179a2e348468e840f1a79348668b8d29081a3482695c3d70ab60e6a694c4131a2d102e218840a9a2f34ac69484191a2d405639c87330d69404e0aa84949e1f10542088f0ea02300e4805500f8412083c0c1500d847202941445007847a401a805c56107392036434880ca013082410781888f3321a43cc500780960942802c5730e1a1982801c70f0cc51e6e400879aa003106420d8c5a8db315042a186d89fef14e429d86d89fe704a40e047d58eb608c41be478f8eaa1c6233ac2250e9e140c304837101c60ccc4358871119222843d887db118e1e3c44f8fed053203dc07c861d0c3e0a042c3805b013e00b42e3855705121f5c3ea886911561dac43e87cb001e14d412d81490cea081c398818d0d720d4a7f6c60906e2038c14b4fe78e8e1afc2f584d30dda3f6e30e8fd5917a22fc44d4fd38a061d3c28d4fd18abe00c47fd4c138abe304a7e7cfc90f751aae72387510e811a8e35186ab0e813f0605282868fc722e43f1418b95c217ac5834187830e082c0c542f386de0bca7dfc249100d3ede01983989f6702b42024faf91921f6a7d2c5030a3606fc7cec86d1f2322fc3d44f71845a3b6e0aa81889ccb3f344174e478d921b1c2a940db89962b7a06bc0d70026036a447c0ad080d221e2ec840708060084367855290e71b2c27b87189053065425448218c12187a3ffc0ad08111f462e885fa8f8f21d4439477982a608b419081888edb1b140cc833c8ed3143436b8740874b01441d247658c7e046c15941f18c5e154c33d866483df07bc10481f0849714d412585f2849b))) (q (q (ReplayFast.packedGroup 6 0x1ef47e5877d1f6221a404480870b5608840728613215d46a68d4845aa36b00c4164824ca21344242d651b38b8e1ee28d8c5cb07f146be2a08406a35b09840088f9e87470e8c7b0412d8f761f0c3ae8799017e04b28d5cfcb10d146a642187c2a34f1dac3e151a58b3a01c41304dcd80760b4c0b48dcca34717443ff51a18132467e00d80d2a33b1f14127519b8ade41928ccc0a10f861e1406643b38b0a0eca8cbc4ab0ffd465603383caa32702942e583faa3230284066518f8af246361f383a6a31715e47ad51898fc21e4407c518787ca0e828c2c56f0741460e08d863f056d46062e885f6a2ff3fac2f9517d8c6a0ac28bdc577200d45e60278250a2ef027c066517583c23d628b9c6330e16199a6e6c12b1b9a09321dcc3d50b0a01741dc51718af20e9a8b7c097031145b601d812b1b9a093a8b5c591079545a613d86b4a2cf044409c43e987d215bc1d351658c6640aa8b1c6090c3945861b686c110f918e631e8638a2bf19bc34950c381d2430a8aec41d1b21456e0aa8182a243089407291210a39456604483a3049d455e111816d0f3e21bc28e515583561b5c25f51158e9244528a9c7570d6145463ab914aa29f064c8a6c6c10679452e1158522a293089487246ed828e19bc24344eb89d61bb2441c7f91105451e3e287b68ddb0d7437651458c0e18720c5c18b160506e60dc81bb199d3cc60af84989deb19bc34b419b8336079a08ccd1711723bd420e8f30822b046408a82169e5b3cb469b84111e113d567aa8f04a2870f9c87c50a18e9a088c8505141833e085a89fc19f06a5437604190dca2270534889513d80a204e289dc0ab2271440e8818398a273174c14750d186ce434289bc19f204544d631a8664a26706542688ff2a26308448288352a1c308743a380c521c1435643e90d491a30314468512f81ca234610e88d1225b3df407b47b38f6603da7e0c503028e3f0428e512b80b6096a894c5db0521449e091821b0381449610f88d08f5b1eb40e05123808602620abc157060d4486215911f906a21c23b6c29d0ed9447626d82232229446e08782aea233057c24b511782aa125a88ad0632023404437550358e9240d2889c67705e5444600e8132a21f1ec441c47ad8f5a1ff2376c1930d821bb40e1510d80b6161c7da451b89c6146a885c1551bfd44267d88878a17310b4215858521720fea883c197067944163c3880ea1270a2402d876b0fad04860909092a20716b4880cfb1100d3f160268fc4a1ff010c7db8028a1fb3bac6c4847d1da943ee8089062a1f3011c7d450f78b320f2a87ac153030943ce0d084f503d943c629c85490cc943be02285771f0543b6427886ea15f42bc21550eb8ada1992874c85910d9439e19087d4a1cb039407b50e3a1360e6a870c5eb2161212e425886b0a39437e0cd819d005143760a28170a1b706840f6481f8f26207a86cc63320491ece7bd87b2a1af216441850d591321872869c32b0fa943460cf901ca19f089428e50cd8af219923b9c1990d8a1dca865c7350e721c62864c7871129431e3408740a18b0fc4861c60b085518e631c8740a183182c14b50bf8452406a85ec04f1f0542ee7d887bca1733e243da50b78072033285ac6d506a542ce36584f30e3142c607186091e1d42be83680f6a15b038c07b50ab8e92418a854c5d30519429e2bc8fa09f7b143c7de50a5826204bc01450a3810603e283cd0790c39428628e905702e1427e0268fa8a13b1e7c3c6509b8f8a203a84cc08301f63df428e5097842a0602254c6c507e212a284ac6d70985424e0c781c0a12319dc0a68488a103181c84048c590ae1e9a376c6ed0f5f1ebc4625069a0d203da847c153061942362ba83a0a117068426050898c0e10aa843c59d0795421635f84a88f2f3fe4391c7970be518860d586d70981186e31087230c35420e3e387e0a1030394215507f9ef603e283ec1c31f3a418a83dc6cb098141e6838851ca0ef065435f90758896129a839d06320e31f1c451485d8f262172837c8a501f141b64178788a0d7182c14c50699ef61eaa833cfb9101540ee10a8188a06b418c3769011914e21b2805d0611fff3df407c4fef901a1ed27f1c7d90f6d3f063b7886a9f6f018403182169f6b1dac3da4fa5840e2202787c0f70c3a22963c988a49bff0ef424b4d2b81ca03e2468c74909c6418a467c11b0c7e0ad2466c011003a04ea465c38d2069102e1c6840a91930e047f7477389921dca2c4c2370b1122261ea8888918f087c7d2452f806214ba252c505094914663a68518917f157c7ff48bd8ace3f8a1cac55f072922ee282903a9173105c78748b3883a4042455c0331a5518a61b8862891430e04805488787023eda43ac5cb1f8120a6282882890d30e0c7da485b807637fa126c2350499204e1c68886900709044094247846a091a14bc371052d0a2611c8288850f08e414343fd870a0ff21d9c38307650ee61c183b885eb0dbc17a425b846e096a12cc23704b10a661b8829887f30e141fc424f846a093a155c23b05550aa611d82a887330e041cc439d87020e7222dc38708b50ed61c183b4876f0e0c1db43bb87060eea22bc38708ad117e1c3845e88b30e1c22c44a98a0a12a2215c5090855128e28284a28f63200c3d847a590061e923c9c8030f25081e43a82068f5b21d43d6483790ea20da400c87510b5) (ReplayFast.packedGroup 6 0x8d43128fe50f761f047e48fcb1076225c45e8cc5035e332c2e287b90b0a33241e584850256330c1438cc1201a37f419982b6850f14ec00a83411bfa0ada0d7c409080e126c212845702ca12141e58cc8825b161c02d8258801b00346da412b8c4a04248d491b480f30d0415a400d8a72155429b8d551ec21eec7e5800d00f2369c203842f084a05946ce40799ec21efc7f587c30f0a1eec7bf8235070e02842e2841700f204ac22a83fa801b3d843df8feb0f7608d41c38625001a367c095c5c5082e1ee42f785a516e500363128f610f7620ec7e58409080e126c212845d08ae003424283cb2382366a073c0a10b8a486205fc53b0a7215541c38c7318ba31d46268625017e3fe43dd87c30f823f2441d8785112e195c45e86db0dc2319c63880e718c6480424d840909fe31ac0d680a1082e0332073c2b506660d044a18c60817f08d429d855505920b6c16a8c6318ce319415982b505ee0ccc1a08c5f18c2161c2e38fe31285003e29c85550a6e00ac00a80130022320c0078c7b0c4a04141c3823505be02fc62d80e708b61174242849b079610246298c550b0a171424e853518b2225c6ac86571c3e1b6c6ea40e785be479c42240bf996a0b7c31281051ff21eec3e187c110761e6444b845d1c3e195c45f849b035a1b6c27f8cb0801f1894082853b0a72155429b838719b2003c05f823505be093c3dd87c30f8220ec3cc8785112e117470f8657093606b40db86db081213fc7a380791e5102fe31281050a72155429b83871c5a04ac11d82cb01ce1e644218e1f0f360f5402e8b73017e1daa095c5390a6e04ac41e883f1f5a209409684171bbe101c21784251bba05962c283d500ba0eda096c53716e60f546ee83c9242210946ef80a10b8a0fe2095c45b08ba121424d83cb0812377466d8dde81cf039c3ca883b19f9039e45486250caa1a3c3488e2d0cae1b740968105070e387c09581af02ca33947dc8de10fce08ec15382a90666039c2c385350b8e0a446e940e78fae0bd43f687f10ff21f7c19f85c7013e14d414387670b06039c14c412d85ba3f840da88a90f32387a007c5370aaa04b431281050a7614e41c3800f05ba0b5c15982b50ee2206c422888b08b61174242849b079610243ec858507aa01741db85ab128e2dcc1f887b70bca38823ecc3331bd637e470c8e1305ee0d0420b8dc71b9e25242c391d48ee30ccc17387d90ee233846e082f71be637a44a183411b9537061998dc91286370c1a08dc09287171c69e479b88b612141e58e14801f14dc2aa812d020a14e41c38cfd108a1e6c70f812b159601ec59c8943017e003a67ec625020a339622d845d090a126c1e584091c5a387470a8cdb882e0f545b9412d820a0e1c11a82df025a093a66cc625020a0e1c67e8cdb19b2093c3dd87c30f8220ec3cc889708ba387c32b849b035a1b6c26b8dcc99b30e1c3128cdb19b21894082884508b612141e58ce507aa2cc266cc3870c4a336c082879b0ee204ac0b48cdf19b20aca75fc6cd0e29336617382f719b233862c3912a99b70b7c16e82d705660ad46778ce119be0b9c17b834119b2336c11b858700b6171c80f4cfd99fa0b2c16f8cdc99fb189469b8ce919fa467412792010f861f0424d8799112e387c32b88bf035a1b6c6e6c4ff1a65320e6418d38993316141ea85ac9907320c7a74c8d9f261d82641c53b0aaa00ac00a8dcd18fe2a6416382d9191a326415a833306823f3c6414dcd820a155401583871c5e08d47b087bb0f861e146e680798142105c3ae80c900f22dca6e6c02b0aaa3d843e1877d0f7614dc6e683d51e5e39669088f229b9b04146e68235005600441c3921500b6017479183c9085e3afc1338e58a42b48543ae5219882e0fe290bc2f7056548565b980bd010d47061ea8868825b1f0c3cc812b025a01ec565412d825a2b6a776cdb3242e3d32751c2350056005416382d905a648547518eed1da20bdc15a8e5d0682016c73c91c11ec1485e0828555005618947a58e2b046a0b7c8ce885b08ba1f0c3e0849b0f32225c70f8657117e06b436d84ff1e89467616f919d10893f3e2e38f611f9e34f290ac2c705663a8a909c41d07313cc63448f30a42314e429b842f0792483e00d84069f3302842e284171f320fe2906c03700623142905c633241312ac815427d830609f40c252078ad200fc127520182124802902c569007e3d82901cfdf07394806316845ca3ff1c2c2b98666a3fb103c2e285f2a2e715cc8b951fb809247ea8e1c539238547ee0ef8f80a3f304448ba51f7885e11028fac3df0b7947ce0d680d6a34301048d051f1803e005406a51ef8ad616f27f0c4750c4a3f828f6c05b011147ae110874b216147a600a801d013101fe00a807ea3cf1f1412643958b8e0e528f2c3d5239122568db8894a3c700c47b051e18b0a16aa7e1cfc307f1477e3eb878522ed47763198fcca3b7152414851d983c2034a8ebc8190f6947562e58fe32019474e3f787a890a30f5c80b4835906a21428e2c5732389474629b85410bf5473e0a38ef51047208c0b651cd8ba2223a8e5c1ad0a01472602e8088a38f1a4455151c58bee470e2a48660a383027c8d351bf8022007409c51bd8e1a199a8ddc041015a079406951b985620abc2a1801d04c146de3e28f60a15f00cc1ea87c3101a221c20e840f0b0a0f5402e87bb0f86)) (q (ReplayFast.packedGroup 6 0x12ee26084bb034a3f32920c66f091122be45388aea47f1d3c28e4f6b828a05b23f7c74f0a290bd63f782f49ec708042164d219a423d8a701c3d707aa380a684c671062e1a6a680caf909be2b6a67fcf6b1a1233fc2078d008dbb1b7443e523d8b160eea919c40f11413cce01891a907aa01741d74f2582be0c3265dccbb1e260f4c79241f3807e07ca2d2c58b0b493bde7998d4108223c4a3d1c117246519161c98f08893b045423341f58c8a1ee20f9cfdf22d9032e01b849d0195071e65a8f0907a63c820e2cef707f505ce0e281f3038d05be34e88b70f4605cc0fa816ea083064c0949040964f07ec0e049a18fde0bca4cac4e3224a3e740e3451b8e92146a000c001073125964b2899512a60c544aa4995862e0c644ca496593422a8c1898964944b28945518b27062e27da512ca2506320c545004a2596ce0c4c51241cf8152073a710ce0f19de10447104c618e9a318291dc05b0b051c762c3812d0e3a16aa91cc64b0d6e147291bc64b1de948d633887669ec732cc7b18c9ca4670d0c15a5231844619c40a2874d0a3a21bc917c79f0fde22c4179816d05961a5a916c7450c961a5a915c671028a3e92914c74d244f088c28e519f8022467a0e7c1cf01a13cd620788868ebf1f3440c875e9c37004c79a4c7f98fe0f4c70d522598f638241e98e14a44700bc63b5221954a17ac54a521f824e05b290ec1e501ad486e00481329de30f541eb8ef0a4331a447a7521595322be43258af69097212c54d520d822a11a2630cc610a39480e0938a36819f1e0c3e540cb819e000c06545838066480a1f1c3e300ce160a901c0871f7f3efc44352019e7e14728fec8b11139185e44f86169a1f343c2078d0c99cf339c702841719c5339e20e840f19cd344e2088d12a3cf02ac06a4f358036026278bc6510c9a2c326a2cf171e6a10446a251d586b62aea8e0c113056546f6218888ea36f019c1e445e58bca0e628dac8ad0d2d02160188084910711d44414fc184463f0284cc2212131102e2ea840a9193158446447678e8a1d9a857c561215d44763a4911ca1bb088486e451b86b6146a803c58d200d29b610f8a6c9cf3089473c4dc980763722629c03918a537562ad8dd4a36715848fe50c581d24312254c199095141de2689076894b134425245198a0614628b6c56922d93f860ad8fe0a35300c418d468f82a61a3a8cec03f2419453e1ae914ea1e708ac8794f75845e3b6a459c381116522ae1c088aa90eb08e443a485b846a216a286c50d1ee945b601f8398997b156c65e51598956102288fc04f2233078c09d510f801204ea882c689223144062c6858f0e810bce33882f2a183418c88f842ca10f007c00a81dd01a541e60d084bea09f01bc1e3501f841e082c0f450078b9a15ac2a950058b2a0f227f2c73d0a1e057424b8fe380d6085a7f0c25d06193f767ee8d77058235527eec2d9058637827e7c58704b102161d180849f4f18e415a4a6d8996418a4e2c9c5024e29b27a3cc890582325a791c44b09a236aa776c29d05c13a8e30685529cf3038c89690609cbb0394303842c9cb308c43ad85229c3f02d425984089c3302ac1484e138e6e1cec3894df98ea21ab26f5c22906f9377e10f81c09bbb1d3477a484b8e9a088c42586ec9bab0f4482a4dcf864206126e6c10522d93726169824e9b8f15cc802870d0a9217e26e0c16510321f0a6d3c0531f4d36760ef8fd69ab3077c09b4d43809204e267ec57323793396018805b22b1336e11c8557236533668809016911300b44444cc5803e04ca288c05b0a5d142e28585110885330e087813299833dfc0734cbd87ae221a641c5870b5531ce2ae91b698e318d48ff4a61a20a0e62250ca6109962eba0d9d10f0855031e20d8039036603cc063449f8942127c7d24c678e9e41e2632c0371ec1318e08782b490ff1a4c458887e910718944418e1e98c33cfc34d4c5fa0b2418a62dcb3f1492132c59e4c558aea4192629c41107392dce08789498c6a0ad24a3c57b200d22f601f92029117043c09c4883a09e195a41fc6350ccd1fe607490c08feb087c3f8c7e720c51fb63a790610fcf41c430f47d98d8a220c3b647c18222118a3dbc57721791e6e3a486f08f331d4c27c914a8f2b1b5c0d583528ee301c484347678a06136c32485190d6f3cfc34b468f864a0c322f2d1010b55169602f82588b0716441e44535a3b60ad224ec7851fb9115636584ba873f174c2fd431b8aba3d8217bc5d1080d0a9e2ee8408850f42ec7b040bf809a011c02980510056004c2bc8575073e15bc00680bf08ea32dc009802b017e0a1c23a8d38850f004c01580bf08ea38bc009802b017e0a1c23a8f4e850f004c01580bf08ea0a1c2aa82a700563d843dd8f7f001e3cba153c02b0aaa3d843dd8fcb0a72004c203842502ca11d472c4287820a14ec29c85550a6e0e1c7a98e371a8632f475182868193028420b80c8850f3fe43dd8235020a00ac1c382871cba016c3ae809f1cf2004c147428780223fe43e087f504c20b9c1338ed102d20c6a05fc0bf1b6504ae1c38107013a1d7205fcc6f0aaa333c05f85390aaa35540958d9e835f13ec28081a1098504ae2038f610f763f2c2128165085e366a05fcdb51aaa3d843dd8f7f001f1adc073400d8a7614e42aa8537005600540098011070e1124776800f017e003466a8cbf19ae) (ReplayFast.packedGroup 6 0x4c2e33e8496a61301342b78fa0a60f16643a053058afa3e82981c7570a454bae13392eaa52716a49499200a6033a8415d8e2ea5ff182490052fd864a3dba8fec5a90c1247f48af47db8c120a643ed9200a5f7182430e87db053148063a59200875b181c3a585a90c3e2274451884f07594b962d492e4a5f3054c0c052f78ada16f42a190ea875b20dc1d652f58c661182979c5430b791a6e2d4869a9b7f36fc78a52e5a5ca187a8fed1fd0c3d4bc60288fa8a5df176420152ed9ce6233c6fe52398e9648e2975c2690301469e3fc90c3106e1f826e6c56908e63732123d1a7048d1fd63a787f4a5d307f421552e788fa38da972d1fd0d254b762eb92dc993715a464d52b583c24ad23b0c3170ec10936018824ca4af158c63251bd8d96495a792c6891e4944de2ea91bca0fb0d9c89b4fbb8ac63eea24fc505093d06ce28481b29a5341f4694528ba51648fa794c43520093b867828d3308223ca25d5c2231dc112862508baaa5c7175420152e19daa32bc6fd52df80ce40122c6c58d0c213d0e1de910490c315d41d3480990c22022713c4d509c22f1268cc4751a3136fe7a184731b7d354e6a98e271ab9354e238847d1aa541ce3a790730c394b762cb8610875f15741ea805d075d46c62ca84350c2145b623b839ca1c702948d8509b8aea3a8a7dac05f1f6938de9038569007e438a71ac5651c6d32be903909b22d9326e2b0855b1c6931d62ae85630ad23c4a636cc9b18d231b42388c749937326c23e8473195d326e65284751935389e2398e268caf189c32b52b580924ad296dce071a9e11d4708408580b6021296cc05b075d4b5e6aa81691bd90ebe01883af049d4b567bb8188a5a73c247a784711e754b0631f92c0a5a300ec63452cf8ac6093a945c74f0fcd1fc63a787f0a4df0c5c9454463822a118a91cd23f0b521f9a900c5a90c3d1cfe39e859524e249ba24ec73f093936ae6d584711b252d8e3378b6283e715a40f95071a0e2186a593ce0b164e408a83ec38b07120fb24cfc73d133d3bb63f48eec9df31d3491c4ddd8e9a48046ee4d178e6e148c27982f38baa10c420141fb85e607ec19e48b9844a41f208ccd17023222e420f841b1df141f606284e120f94b364678f30a597017c12d52c989ea422a963c44b1b514b16946924d0cc94b0e6bf8e7b058e37a2956c8a70dcd359e39f92ad1ace0982960c11b08cd4afe2798712a47b017c91e52bd808202624cfc435222d0e8e1d18088878319bc4cf4073878201ca3d6c29d0f594aee6aa8037199d4ae675a8ec507a23ab295bc29d1d094ad608881349dbf344476f84111da94ace2088d96a06b17ac81a4a178c6a0aca4e2ca1713894ac6016802f199d4abe02e852ea55b01b494d52ab80ba016c72b4b658cde19c45b252a99e0a32c41e98f1c992f3b9c76a83d7192d4a9e2eb8290a54b15b493f526f8b2a0f12926c5372549285e9268129142d4576937915c9a5334a42ca83ec932b087c4ca52a58a7218425b1c67116c5160e2b08582a5371cec39f873725354a8e2ea8406815302a40538216a543004400980ee9ec7045c1a182ae875b19bc1d68f6309114a7e2eb828ea53b02cc10b515b8e6e1cf488b85230b2a456a94dd02904c14a661eb8c568f9f01243e752978d223d2294ac4df20c52c3e18b8b0ea52747f434c52918bae0a3293ac31924e94a3e324928aa487198c7a745f5809617d2917c1450ce248ba62fc74918bd456e921915aa51b150c2a48610a51705143388822964f069c14749a18e92048c2718b268f5326843d441c189d20702944c12507263642322c5eb0c893fce0c983591fe5317e111812709b6317a943c2230ecd4a162e685f8a50708fc1218308a503175c401514f9e7e1a62593c21b20c621bc436879f1f222c9c0b647ada29e0d740c987aca4ff16342de4ea38b9a17ea307c60f1d4549f626e81250a2e3b8682b816a9a273b846898ed881b3006401180d8a4f704a40628cd6a4f3445c8db8f74a4ef3b1c756841d1a0549d6093864d104549ce19887370e7a49b2938c495092205741e4526f871e0e2c248526d8b761ad2473c8e311ce154a49cc9371272154a498c92d1262154a935c2dd1c5d49a61658de0a0b3088c09290591e21499e3628199094d385e70b83d31c1905be093864d02dd499690189c913aa04a44d9515d8c02125a34ecdb522ba333a34cc69d0e421a62931c5eb1e9d456e8db83c50792456c00e8fe5039a04ea35bc74d0c9a136435b52618ca204a4240525f89b2136c573525d883e346a922d2030c82120a5c6c497248a12425c2cb8d170a193459a4bb3976619345a150d78952435c8624a45824e049452247af8d7e06540e0c6eb0f5e070292dc6511545496627286510de11ade35b8514a4af13dc84548af915e1a5a411c8230d2d1f6628287d8a4ab1d3428e5253818a28c287dc86f109212026efc01f003a03ba187c15f061d2d36091835f224a138c437886d0f3e3e440b581fb1bbd1e6e87d879a94d705342434a51969a29ac5284b4d824604945a64a6b824e29aa901d253240628aa929c123024a2a62928cb05062e2ac23ecc36f0fb140f681e9062a49f0d9415a45a58ebe1692926c16302462712925c74909b6418a924c44b090d491e1c983daa48b05642334d9b9b22366c1e88db28ec30514179424984921d82921c0110791)))) (q (q (q (ReplayFast.packedGroup 6 0x11cc6aa53a982b24e329d3c63308cd326e39e87370d6931d663a8c9b1c1e155c70653a58cb619742a94fdf807e3f7c1cd53a39c561a447175219a4323d2a9bfc75926fd2c5e1898b16a743056424a4ebf8eaa3afa9cfc70f26394e766da847d1e9d4e6e69784711a714e5e2ed8350a72b45e43594399807a0e622f2c55b0b0e17929b0c70b26c102fe7d480bf07414e4e0aa938d8cfa125292ac195271920d611292548dcf19bc0a3860701ca10ac41a84868c331b9c7ea8618861f1a241874cd987ae336465e51dfa3be250a991c22d25f1003620e800d1d1d494e02e83871f961d7422983b8a42316741338e7304c14826929897ea09f10bc82750ed8bb212c420445dd885e31f205bc0b70bba0a3a74dc63b08cd3a6605884330809398e2a1853b0b7935d625892ee801b00346ba92f11aed35d620b8e99001a35dc20f8e9d20be0f9483285390a7615f49048e9f07ce0f946ba8383082e161474d8ea11bc232248768625016e4c8c66d8e629aeb003420b8d7507ba3a526bacd751f424bc46b94d75a5e235d27d0d211085e3e840088013235e0f229c8c42f0791003600680151f3e15bc29c8fa9003e4e446d3841721db43b474f400da7264e5400693911b4e0f941ee93971d3d4e662bc8666a72f00d46f08e9b27363a52006d39100ea369c08f85e1017646141d093571f52003474d5395a72a105c20f9396a7274e5420b841f272e4e446d380351bc23a6c11a8387020a11d4750935727260f748d493991d294e6e11a91a9070e04149ccc05d1e661eec05e875ca72f3a647458e9ca72b4e446d385490a763e7c1d08013082e4e4c876c3dd1d2a378474c840721da10940b2539387ca3a7a9c8d143191149063198e8b8956119a6b7c2c905b60b7c6b74d7d9afa0b1c16c8e8a9afb362c1608d7ca2df08bc0a9832522dd474e33f92408d3719bc34d4761828a474c3b050b1843a0314858538f86be192c3784f978be63e5c80641c383260d740e153598eb24d62966d2cd1ce54e3610f84cb1fa643a4253538b8a7215243334895912a4dc29c4c56f230d4e1e2c39108a3b309ec0c450c7809202b48ec450f8a1e431a9c2c639056d17de29d85f6a65b123c1e64ffb86860ada0fbc5671ff503ee021932c81eb03d40fb80faa7070dbc0a287b0908f418c241884710d94e06366878ea0e341c483041fb86b607ea9afc75926bd4cf60d091bd09ee07ac99e81eca53b0a2c057929ca313038c30491890c514dfe1918bb38cfe1ad23f3c6090e9e1f9c9894b9f973e496c5d9537d8b6216dc2a94f538ac2156c2b28f529c6b156c71a537b9d5a3b042398d80a6f3152c29e85f6a6ef150429c85bc85c3192c1705375a1be079a646c097030d09666468258a6e70024021910f027207347254f3b9b6a3c242398f3aa6e3171c2f950c9a19245da982c05326093ed611b8fb4a6df02ac7fe522d8ad617e23cdc7490f3542ee4aa8957053a254a22ec10508ea189422e4fe98aba46a485d8c9883f70c5414e86710d8207ec456922c9ddb0cac7f441fb8fd61fdc0fd47fb9dda1fea9b6c4e3043e4452899c6e90e521862267c4cf117523162689133118a22ea9b5c0e30f654da633e84908e431c8438f844b090e129c426c859109906a62c883c4834b06a40d2533980824ce29b3c67d0eb21ad29b2c0b1080d4d8e0aa822703054d269a7934909814d862b985f6a6bf0c8c6f5535da69e154c1ff84c094b7141c52d535b83561b5c1a85359865e08b41be4c3f987e11cc6134dff8cfa37fa9abc57907414d261c68573269106960d28028a6ab4d2c6205353984211c423b8c3b095631029a8c211098542560d59094a69f1b3c3698552a0cf15948334cc580263312001c5090a0a000a9a6c47718812f561d98bd4a69711ec5f853498ba2154a9a3c039266a4d167d583988b97142428280a50b960ff2997c3f5265e13b29a1d2c118154d063e29256982b3f4460a533f8b8e1c8a99ec0ad009203521fbc0ad01a9093616f824c800720547e58825100a0fdc0018398a66b1424282933489db141428184eca0cf11c41cd906726771414283862508ad4ce605680289143141428384710c4a4ce445044ed8dc213b299cd06708ad4cde7e583b487eb142428285c507e90ece284850707654cd605083f6872f00f423983972667419c99844ef836e13ba998c5050a0e041422c532f9efe217a996c11100514cae7e583b8a65301741da40a39f92028c14481970eb94c9e2e283faa64b00b404353238f7646a2876c81b0f531f148d444898d1a19243318f4c820348fc876848881ff040407f81030f514c8632d865d0c1d3d7633f8740854f02dc1534c7d80e231f270bcf5d04c1380e68d8d2507a234d263ccc791c06385a63ec59d079131e663e8c7707a231e2894c347225136e631c82b0970b2e1492d8b310c962e0a6cbcdb91b2e10346d2525b8c92496a31dc63b0c6e1d025cfcba11672192c5cf531f883632f2318c6310c5e1d0298ec57b0ccd40463a484db0ca21b048088514a0d703a4835531b8cf619e42a953199d823b242388eaca62f054c117867f20920ca40c28b7322a54906194908e8b6b051c92045af8b5e16d298ac6cb0d8e1ce46fc865d171a0f0c72353138e9e433a988c40108754c3e13d86b28b6b16d4723530d8e96433c43788711162227c349872d0c3d) (ReplayFast.packedGroup 6 0x24341b885510a7e15342a382f1040e051417588e7065639ea103c74f0a061dbc103886b11321ff4830861d067a13142f086b90e310bbe47e80e306e2090c11f8cf319f20bbc3d94a6d848609043308e0b27851e3e33088fd11ae23cc49689331fda18243a787e11f5e1f1c44c906114da187426289270bc21b2c3c7458989ae449a19fc33d0b120cfa49bc243047e4f7a47cc8f91209198633088efa7ca2422330c90511de15441218025047a14fc12080171ebe19843ac93591bd60df40998209069a4c2c961831311c523be482832b065a14fc2a886610486009411e8241002e23bc6f381331cae4c2a477c93d06560cb429f85510cc2090c12088ef1cae23e649b81fb121923be1218025047a005c0998d7d0c9635bc47c88ef024635329f2c243047e0c7c9f1c309060e1cd4105837ca7c3064c84450db8452436a9efc32300bd16261428588a7bb08b481053c3920a24341ac88f2a617241449e835b121937960aa930a9ab7356c15e8de4867308f411f93c285e30ce417782f11f494f6e399914aa7a31b140cc82210e9648aa9e1c331273716ec13f5379848608f46b682c91a9535f6121823d1afa3802943c1ab250d1bc604d8f9f26f51bbe378871f0ddd2926092812714914ba61a8834d0bb6200a967c19f1cae0d4c31e873305660c7c6f552ad815a3f5a955c5870aba16b27dac58b1f694aa601988c8a50f090c12086d706a912f626184bd0d96140207dc019042a03ac076818901f60612936c565073547f61978e329d530f547544c95a106145a648cc9107a2325275bc3d307ae3ada790c6771e41421630490848fe71fcc3de51758eae49b2842c2530531403633f830c9f7f0d8c6f54f2d845a0c847964fa3845a3cb63aa836506f923de01988f69df719c47964d458e721c5a696cd451a5a3bec20b8d229e6b08849374f2d862e4a1a124c24901113c862258a6a9e3321ac28a4ee19f46326276ec74b23f9395e1b1838c9a4f182491c4d25906e20041f892e9210932ae0b285b4994f4ab44364c81a49e40821c7c62d071d251611381e71283083c0c2491b86623232480c36526b122f619687d48997065426547e5818a39e22a5c67f0d61084e10987408a7b4e6c68d405f8cfe0c2200cc05f04e200621c7c10905530cd415487e520190e360cf834c87133b741e88ee681b3141c282845e804f08d42b185c5228e093a011c5691179006602f80231ffa246c4a08389071a246c49a80d9071e14f42a585ff06ae0e241c6893506fe017c01380190e161c1448082db128a4f6c09c817f1bd524061c4838d12023c2a06cc0d912360e3c0138023003204ec9ed89450a9e034c4a0c389071a0dfc49a89410e224de22a7c2db05b236da06cc91b0a9e0e241c680d906fe47fc49a494187120e3476f49359e5a0ba61748ef3082e346a1bfcee106fe3bcc20a8d1a922b39f41648ec8871f0e3c48d4545884a11121c7c38d1c3a0e244a08e0885d3103c174438b9c3a1044674437f881a106c69342e9883a349a02fc54f004e0e241c585451a4209e4135805f05ce0dfc75a8e5705d20acc74a437f80be0b9c1c4838b0a8a348413582790a9e009c1bf83d31d5a393c17482b31d1d0dfe1c4838b0a8a348402f82e704d609e42a780271926320417482b31911017e1c4838b0a8a3484139922504d609e4653805f27ba071c69289151939017e1c583890a8a017c9ee81c680bf329c1c4838b0a8a3484139922504d609e4013838d071e158c6928c9d195a32ac6498c81126a017c965837f0f9a3e1c62b880d0f760e746e4846b18de45d49544d258ac6008c1c4803107a63ab472792cb1f0e1eec96792571b920b3468d8d911b3a3b52653c389071615146908273244a09ac1c6838f194e3c647778f1b00664aac79a93dd1e420dfc9e18d249f771094871437f8ad208d41bf80a124ae3eec99387bb0f861d74406845107393cd61c4838b1dde0e3478c85450a7a152c20785fb038d250620893c319d124561c68cab081e4f7465a45458a8a245249ac033007e31ea498c70f0ccd24762b08f34920334e42088f2e91ef3efc04448db8e721ccc358454587160e241f685a11202246c29e854b0bf624d42a780230712151400c838d01aa236c08c8f2d0fce4f444988941087a13e448e88f6a597162c96553dd8a7a152c2fd53db87120e3c822d0451e1636dc2398f3ca7b31abc9ebc7390e294f5611280f6a25b08948969062a0ef138c10f874920ee43a483153d39ade35f29e8c5eb12354f3e7bd887120c524a61129072923b13cc1c6891d1252246c1f880c51a4d4f363a685149c6708a41b490209bc738cc6f182bf1bdd422609486510381121e0728411083a42247329144889f1d740a5844f090d4c0e1179302a797089407c93c99ef621c498953c7841e082c0f54f379e6e3c142388f48a78b055424953c38046006406a53c185b6378287ac32921e94efe2f590729c43089c8a04ce799ce38829dec5730bf5379e6f382db1af9379e6f38d5d058a35226f3c2c305ba379a9ddc741096a3a6a17bc42f05ed4ee69db830ca54310dc95053b78b321a248ca44cb843e132c81e4a678992138426c8a668b9b17342e787409fbf15a47ef53b18ca24ec29dacdb71aaa0b246bb53b385aa0b3477553b189b61e6a9d7ca51138604a44fb53ad8ea21ad29d5ce091c46)) (q (ReplayFast.packedGroup 6 0x11ac2368d989b5736ac6dd51198d9a0d9438b51118166085a887c6c106ba4db2880c229033e0d8c0f3503795a62b242f58ad6a0530b7c9734ff18662061a74dc217207a3a6a7f1c573271617e27dbc67d0d693e9e96b8c7a9ebb4bcc32f450b8a163f8a770c50b242136e62858db89d37142c90d45cd8a161732734c50b2775397e2858e9a9c43142c7104e578a164a72729c50b2709392e285937288c7142c2314e3d8a163e9a054c50b015118ee285863a8c63142c3184e178a16385a6eec50b1eb9372e285910e9adb142c7254d478a16440231cc50b0c7133de2859140822b142c08a4cdf8a16395a535c50b1f6d297628590288d47142c35146ab8a161aaa52cc50b1a8d24f62858e528013142c00447418a161d0210bc50b042d24e61958e32926f142c31d920c92673fec35849278a16072490d49258a163f8c1e440798c6a01e22c5c58b0f7124863de8fb123c124362a186649213276c3308ab2920b10740f948fd821e446247cc01f0521238e00a825091af004488848d3856600547c14821808604ea32bc5670592195a3d7c3111c65193e11183191bb9036e06d8a5d098e2962323c5490a7617ea29fc65109d21baa178c67714d50bbe77083b885db0414239845a84674b0c0ac8492835706ac36b879506a202dc3b29094802f005c482402199be342c1648cf6802f008417682f1040e0ddc1b982ef1f7e0da441082ed048608f4119801726f20b2c16f8dd6846714fc2a685f905e20bb46e5802111fa090c11e8233047e242448688d3127a0a7414286470c9e375c67b8e3d1d06095c8a3925685df081c1b9802105da0bc43d7836505de2432410c2431d0a242414e890c8f5f081c1b583330f5d0bbe121823d12120a741778e851bae154616f8d6c8a8f1d1c2f59162867b1e048bb40218042154429f854d0a8e24dc49c42ed80421544121853f0a9a08fc2a3831105da017c49c42ed85da0c4c48442ed80420cf447182ed12650cf62a8853f0a9a151c49c42ed86220bc417685a10d650bb63d7831111ae0bc4176893d261e081c1b482ef030d0bb647e86090e8e0cf444c8909053a0bb219ec747104223f2176c6c1040e0d5c47e8faf0fee18a419e82ed03fe45823d7c8d7040e0d5c499890d124e0d8c1b288f3127a08740ca8747250d009633e86b08043008418883150632090c11f8909206e238a010c20706e6009200bc2070042005c7f84025804a1934490400d801a4cfc92b402585e2235c121823d1d0a37d41638d870486009411f801711f204cc81b820706ae24cc48488f30e960a7410e890d124e1ebc99048f98d1a081c121823f06d223e449e830f206e0c1c471892526361d1409f82211045372e121823d0482397c6e582c91cd116260ca858891f3081c1b4836311f10bc629f855105e219928b4cf710cfa45a2378c74f0c3d0bc61789347088d0bc62a8853f0cce4ce417885bb040e15441218025047a14fc00b870302723e7c19686b50cfa3f344908d570de20aec1698d76a693038c80553479cb24ce610385510a7e24c23f2c4e10fc94cb63e39312a64713cc72c475f828a051c3af532186ca24f2943c6bf21122482493c90d250e249a98dc5510a7e15342a3866f0cee24e449b890891f324f447c8908a62b15b43334fe380de3f8a985c1ab0dae45542328350a60f468c20485d90e311fee3fd876c9bb338041658dd8a5f703b401452d58d824f82805c22520154b0e24891050d020aca8ebc20d00c23b6a692d1d7076d210e421889289a7134c3038d24a4fb1cf439b86ae848f08d4123523189be4efa917c221010641be8379200a45701448b3475f8ebe4b2a908c595260d006600c93a4a2bf00649be515b80324d2287fc0192671437e00c935ca16700649a741a580320692852c01926e940f600c90de8b5f00642d7500780324c527fdc01926353e8600c93209ef3006496a460f8032183a7bbc019200d39ee00c90a49caf006487f46ab80321aaa0f8c01903e1391e00c8e469c6b00647bc4e2780323dda300c0190c0100a600c80288aa700642a94de78b52457a6e1c4f51cb135f632884db0dd535be1ab8de680e301c4908469b8e961a6a6b3c411268d1ff611787fc9abf16649964cf9822e3fea0fbc03703ed33ce2b48e3498130c849914b4d87ba3e82536c36f2455268610f903c925b086c93e47af89ae1eba477c315245d239e10f8b4c82df0c640b747fd933e456a3d9c35f13411e5e2738e268f1f165c6b346b9862e4372039c0ed00e5198618c923086733a4c0068cfa840f090c12086611c16243433082071c6608a499e88fd06e2154429f854d0a8e0cb4195831f11ae24cc493893911ce242407186090a0a4f42178c0970671081e10388f285df009400b813a840f235c10388fd06e21544121853f0a9a151c071821d14da1f54177819327ca0cb41958909120a24e4473829d18121d82177c24304821984705890c852b1d4c85942938582357a103ca6d125a140c479821f048609043308e0b121a064c3c788fd06e208f411f82071b86376414a829312661d3c17888ee85d7087c7e9420791e61e3c010801701a223f446b80e3125a140c10f824304821984705890d03260a1436d823f12661d3c9f288b912120bbc10392fb1c7e158c14e8796840f4f9448486610eaa1d3c47e860901c6140c12182411c16) (ReplayFast.packedGroup 6 0x191c332541b85760b5475046ab8d4a1a7c3558631262950663048c66a767045c1a94de9a76637ec1688e2e9aff35fc6f454179bda3a9416d8ec8a82b500415a54138eb237aa96dc2c71d0d3bce6c88da908d636c236cc6d90795354e6a992da9bb305145af47978f2e29a24dec129024e26f26b7cd6f1bb139be7478efd1de60e3c7374edf9dbe4b82930c74f0e8e2f2236cc6d91dc13b4610792609b1f0ad49468e3c99d333a42fe4b29801204e223dced105923a02237cb291b1e11ec2374d838eae1d4c3314bb38eae2eca66acd831be20b1c7404ccb9996335420b841d1b1917e62b985cd0de617e28acc5d508053a2e8ac85491d15504650b9401822e044c10b52ab8baa102252ad3610e16470a357c7510d5d282e5058b3102462952951c7552801176694686308bab17542ec4813a546204a143d2ab0aba0a1a96ac5fd0ea233a435651b7807e4b528d7c42f235e46da409c8130e81502669981b51b61476e27b81ee86930d248ed82b6a5ab00dc01d8cc682b3125c248815924813cf62358f3c9e3b3d1478283d11e3933a62b986ff0b9a17ea2fbc5490bed0e2e71b838a806b4aec01a8ce8a4c3082c0f3525389d249821adc35b25a914fe1af853e9afb1d246be521f8446487a07dc20d01f542963a29252a00f081c8524de78e96379a2d7c5af200d485e31e9408a233183490b4f118eaa44626afc74d1e2121861f3886080df01bc6af53d3895614e4204801f0a76119a947c7470c31096611b8258a4a70c5c947508986be42223b0c36f0ec114ce2999252814708e405140ff86de03fa967c363259d4e3e3a2938e918b0d64462501186b640426c3c2d905b6361a941cf051e1611ec6c851278326449a71ac30b250638d2587cb0f047e0c1a237c46f27a63c0a77fcded1fbe3ab275dc40f1d75396e7ee8d891bf60b1c7444b299cb62ca477f8d8ea81f045472f4ca78e92329c83143e39bca05541f18188a81b19f49d6450f8a1e1d02a05c9cf15aa2a9c5688661152550261a282b0a80f02d4202484b953e2a8c42589c8a80b12b427d54038c6243aaa00c6cb0e814ffe39d8718a4bf1d145734027870a009a680d25f1a01299e00f80b514cd4db62b993fe94cf29ac9b64a5f81b62ea45ce84d114bd036e53380daa7ff18c432f42ab82120aaa1e1c6850785006610380190e294ff60248dcaa7f701bc0aa83cca7f315041e650538a6e414a9fbce27005200240c24fb58bb60a327b4c3831f69343e7b48d0ea7eb0a2c9df8e569ed3105c7b453f382aa1a2a9f8cb7b0c962df237dc6fb0b9e17fa58bc22112e52c3e341830a93d7064c4d049e3961e278c18c8b1693c7278c4f553ef89161d02522c56b0bf51b5652289b502522782368c3550da21b529e6d04513a915c62b890bc8f8f1f1c9e64dcd82d237329f6c73d0e6e1ac24f1c31513c50d1e2ed834683b7044c96b416183b605829dfc01b277d0d1e1a3828ca7d718ec7e64d399a6a1a4469c53e98a160f2a9f3c01f01dd4f9631886650a6e1a2a7a5ca5d1c2d1c2637e87089d071ce41a2830a9baf37d46eb82cb1a9536166f98e831b0932d665a8f0907ae3d2a9f0c7511bb94f7e45386ee84671d9411953d388f2363a594cd8f08fa396a287c50f0d0a154a592c9f5062e2c924fccb29062e27e29dac225258719c418a8ef8a4d34ed496192691c5d4f0e23e8d3887870f0c2cf53b184464ec28f3c04b23cd0bbe34882ee8dab1b542a9537d826e08b46e552b38a824f0a68ed37d1969315e68e8c569b4b348c3488d1e9a6311cc23e8d3099af18ec08a8fcc999b331c66b847119991c26384874099ab4acc6d24ccb998e33542078ccaa7a311f423d8f048d0f3b841e446838d0e1a0c2a949fd8ce227f20b0d1f101aa058405445d98bb21d025d5cbab244d3a0e1638e82a73b4e7478453c38a921a2a353c6a10d4e1d0270ace2b1c120f4470a4c7b98f638ac1eb8e08a77f007c0b053af94a24ebc4ea4ef18df61c1c3a04e7b80de39ea65dc22703cd32a665d8ef119460f4465452999a6a4a6468d53bb8e2e1ce42cf8e46a74b407415a8306a72b02ac974828aa70b4e5448d537d82d236d231cc639060217342a944bd897a13f29bcc211041a07aa9bac7390e661aba0e8c1dd03a2085a9b9c04d23cd4db60b082169d4f089c7de4d7f9d4e0b7c6bf535d8876110a9a8c5750bf54d3e31885529c030b5c70053478152035299fca5d04c14ce681e821692d7043c014495b92b625ac4a98129129925ae092812712d5256e4ad899b024625ba990ce470e2539b67138e6c961f2a8c58789e0834b069425f531b85a60b5c717530f8c02124a938c67d24e107162e281c4a5e702d40588d6ca5cf0b7c77552d78c720aca7cbc5c71f2d4b0e9da82df1cfb0b1c75041a7858e0b4c73e41a3834e068c01450f78d6219e41594e7b891e43da069c04902ea05ec0548e7b01a60724535529d816a10228c0c56b2301425e1069096a50f054c10b521b81d611126ecd3d31bb2353290bc3ff0da64d4421d52118682233a73dc0170152012473d80d2a41b1d4c2798522a28f122c25684af0e82142c794406d845e05540c2406980da01a410b463f823618fc90b514187ae38da234c49b08d1415679284649b77159482a4daf803e04e26d5c1c9042d366624a901302b204e26c7cdab1b3236bc23b8d8e9b33))) (q (q (ReplayFast.packedGroup 6 0x2efe28185070a122efa527ca4d149d16762ce83ec8b3f1d042cf90b29c9b1d5c35a4e219d86340c20d8eac96df0d745b74cc58b761aca09accc5287a04d2123c137119a411c94d40bd817a01dc1234e01a33e3a526c5c5f11d750d262f88eb2816702cc1a44d8787c246ba6bfc363217d358e3ab8fb69abb0d9475f496b848625aa19fc727067d34961c18d24801b158c0064639848618e26a9c56d1eb9249e104892699cb02b49834c6d8ae6456a244c6db091100663a8801886974a7c1a54b27954a2c9c4ef4c558eaa4eea5e6c20f042a406a5b3d03d03d92c9e5868ab70cc22c1a587d29f0e81231e15993b30561042e0858b0e8c7b043c334863d055d174e0628984891f123c10b434b86961d02039c5fd00e6093e19593dc80e7093c03981368acf0cac0c3424f849e2a8c03985e10acd16ae2e990a920a2505c593456795421d2c4bc8a9514ee42c451544f9918e07f489642cb84463aba08bc2b30562045c80e424f8bfa474432384f90aee3e0c6d390ef073e0054127826f002e15dc72387550faa09cc16544f98c8e17f46b78093063e0acc158801f022e44e480e424f863e4084104820b04c64e92039c5fd127201cc12783bf809247c409c424f80e647c48bd80bb0c8e17f42f083bf1ade2a8c719875504f2099c13b8e4d1f8a0f3c2338a990ace354c63688f91ac600c4127858719ca4b643dd87bd1f0e3ec409691eb0b550efe03991f10c8e17f415a913b21a10e2e631866902a63882039c5fd045238cc18f933d04f209dc3cc85fd0c8e01cc334907d21521d5411487b7079e0efc5b381ed0b9a3b2c2fd857520563cdc800838a877f17f432380730eaa315437c82cb979a0fb41df941f0d1501ce03985fd04de38ca039c5fd03de13e48ed904b1a9a08a40f3826704ee3b2c03985751d46485a039ced100aa0b2c03984429a9b38cc2fe40938126352e6c58d4b1c0235326a5c2d1059e3572049cd7f1b0e37d416e8d4a811b024c04680288a1f1cd42874a7594ea13545e8544d87be10ea539c4e1099229ca6c5c2d3059a0b546c5544b84d651260328260a887098413f43cd87da10f41e65435a86a0622a13c3e7284d4fbe81d93e7809e372a9e0c3e504fd4c3e12f830ca5cf5004157526ba5ce153c9358d54949b293462d52e79b124b9c6fd4a4d899213845265217a61e111a7b1d2171ec63d2a9aec3dd22094c3e1ee935c99e70444987438987123b522b3c56719e638442ac8e0ca1ff019c1f08f288b2b16548ca4e95802e01fc87f4c8999123a3c1e98e94990f0f446434eeb8e5241ca162c2c51dd60b0e6db82c31d410b2e1149006858b0b1416e82cb1d110b166bb82c51b114dae3a5861ca5f71d3434b52e1919a372c9f3813a9dbf18ec76f51779aaa3f7c6c84c5d806600f462e47978bb21992266c7711bfa469206dc0db099a1e5a067c0cf22ed4a761938260a097084410681e68ff719443fd4e6f886e0fb25e6cbcd07d9351621e904a8c2318443a0438f81d64bea1c5c38b071d2f362e691b10e812d9e39a8d44871f4b841c78caf1cdd2d965b28b670cee2f3283cce1f2885388e71184711c5d07660ec81cd042d1e5618787951bf936be0098dae8c2329743084f3da10618a276fd02b095a4fbc79e438b87163b7a80dc0b90c013b7e7378ede8c7b18f489f456799e6159c2ae8f149b730abc6dc82b1280210e49464f3d8c76409279bc46d1e6d38ee7a684771e0d297e71d907888db297c23b846c94bf3cf4785479781b61e5c52f4a71844e406a266ca5f099a139c53843bf87da0efc22150438cd20acc0a781828f2b1e54960501b83de406c63147958f2a233a70ec37126d5374e06280f488c311849469440871f388c6e98e1d071e3782800d00120860b149e050439d420b0471750019dd63a241648dfa8a1f1ce439e850e9d97174494e446d88da3bf26dfcee10aa5328e0ea9346956b3b2c1898319156931468008ca3083e31426d6ca9515ca0c644e84d31a2f209fa47ccdbf208636b42388d948697176c1a588f91ca5346685984c2999b33346988d191a45511e4c580c514793df67be8834a223391c38a49258a16085c49280eb005102be0579110a41f01fc7ac4fd781523f5a75bd2091591324600a93ea878b0f141e38541241d323e6478eb719213aa66498ea91d59511600e80ef2801510e219821682c3035c06a801b02c13ffe7ff9226a78717543ff4c9f883a327a765c9cb13ba0c544e44ebda786333a754c3d31d69323e7588ea9191d3aee89f879525dd3ace80e8795280d3aae7598eab08323aea759ceb31d96103475e5183843a2582757c225043e253215bc2b723064e82755ceaf08263aaaa20c63b08c14176318905c9dc73bac76a84711dc550fe75681f31bd950f60778008a8771c2c2fe5439a5e2061a462c98115ba28cc56f8adb152a2aec10e88c48fe750e43ea431d863a1fcc12754399ca23962a1bd21d1cb1505ea0082b29bd337a4a0b53e58dee4f943a05435a7f60fb2a19c0511ef150c673d843aa85f08b47bc542d802604ea120c2410d5550ae1bb83470e8140ee106903aa85316449f450658a6e4192a13d065030d50966a38552a8470c2473d8306a843082c81046838d060c2282ac5d70bb6296232cd0552305194e32c85270ca539968a28e651cb9412e82583eca83f0ef4221541d8ae6) (ReplayFast.packedGroup 6 0x113c9178a3e81ff28fc1748a4101fe28c4301873d2402228c41b896708c226cc1db83ad05463972230c96705d2290430180ff146248bc227c0e314510ba6174844f0c1a035c9c484311466291449a444f81fe1102174c7370e7a0cb435a42a394720eac88b40ff947e28dc15180ff147a035c519822f133e1d2c2278a3512ce1cf424384611a2e445c1d583dd05d23992243c2a31466267c3a5844f146a259c39e8a43090e17ac88b83ab1cc903fe4cf844f146a259c07282251efa03fc07b446194720a8c2278a350e6e40b411784f31a2e28cc51d83f1089611847934487933e0a8c39b8603148619242548487113a4dac2f58a328953131481684e8890f0a8c4cf8a390e9619bc4588693012e168477a83111092121c51e8c8d209a047c0a88483072234a2243c99f0e96113c51a896701ca03fc89642a3947e28dc4cf82a31486192434685fd146617ac92142a392ce28cc4d982a3087a28d451f899f0e961a3439b86030442039484788a326d617847269081106620c441c884910b21e4c07b8487083e442c51d84a9145e1e5c6ae510b946e0a8c27992451c2539361188e4ca11f26cc1518603087a28d411880e5106e10ac726c3f1241a28ea4cfca410b76290439b873d133e0cbc35a499f94821cf44d982a30d370cb4726468f9956458a151ca3d25fe28f451f8967262621c41518f7b01fe4522227c425087a28f422782a312cd113e4b38a41147e44ac93989b285470edc1108a2901c628fc30188f511e2140c9148c670fce21ac43885a31f5e3dec7f6862927aa03e440c809f0b8e00b402d80cd23be1e047c3875d0146096c1518760876f28d451480e31366113c51e83b71efa4f52227ca29147e180c39e843d133e28c451c92010fb6227412988b10d360c448478a2d062a28aa1dbc9b3146a28a40718a3f0c061cf411292391462442c51c88350fce21bc43588710b46213c7d78f7b0c5203e4129805b005a02243478777145a3f2c1db909081ff08947be8d2b005a03943a685030c0623d44788835224221ac0508faf105e10b41d5805d089e26cc40c80cd0f023e1c3ae814125960c5c07f9156a597180c96586291451113e41a886f109e0284016873d11ea23c488b8a39146e19bc06180cd089e1e0297fc967147e44ae111874f0c0623d4478931318ce21ac43888771f5e3dec44f861f145232ae2ab82230a060dc407186291fda4f5407c805b0b0e171c016809f010616b44428f870eba028c89581490f61030e0618a3e903328fc40c89b301874eec52180c309b228da40cccab25fe28a440c8966a5ff0cac18f89b3145a32ae3308a2a903348a44388f7b0446038c07c807727aa28b444f886b105e3ebc437884f0e9a458c30487e7082e10ac14c85a304a6096c79287cd1472206465540c38e9a140c47a8163045a259c112906310d621c47d7889f065628fc8108a2906ca0dc40718e791fda458c30492ff145e402c06182990fda01d42c3805b1db6022451c87770cde336c361887ca77b0d5c377864b14554eee4b384df0e9208948318871113e151c51453b38ba24ef292ece9f05823b9a894c799026d2c3e8948b0ea16f171c144505d94b24172530c03914c242da928d25113b1008e75680231bd93d5692e8f549ee73dcc76153a58e6e4ffa9a3d16b149d1e5e9268796a4bb4d1c92e8f08a72f061c1179432a68f106c20c8d36a60f16441ef9390a483045492052db89ea452a96cc08b20110e8e01883a2a53f01840774f658bfa3afe3cc8446823b084408e41bf843a03140df4c618e9a31822edcebf15290a2e147828b0bb63d928f5c60925250bf63a082fd267d3b9657a85a915ed06e677281b928113b966c48d11036e3b92630c74f16112b5e3968c6094eb28fc2738af494e729cc53a4ab995262b5c55381fb15712cd62c3825a8c6f122c2cc86370d152cce59a8b330bd62cba711c7370e761c52704ce231c11476e3938694a35f41449cb8e56a35b158c3919256a33f1acc9d68666a3074c5437a8a5889733b841e54213840e15fc88840b5816a12e4109515b8b521a6278bd25b1e2e2a92274c4e909ba136c52144e9960e13a451e513b8af20e9289cc54918c53f1e0098fc69ea73d4c2ab855f1e2912e625c8408921b14dc48650ef960616a458250d78a02455285fc579226942a631a8116a08f50048234f97881e3e5a6fbd2db1bed412e20c8022a08f505c94692d69ea30b5c8e3459da86a167413f4f138966501a6a0c01b27f1344e6878d2d05b6339a687cd0f1a2534ee7898d1f1a82106469d4f13a08e3c4c20d8f50a08f107c20e8f0ca07b0844a0845f98e721ccc2fc4c5b8a8614ec2de9442949f1dc413f4a4d949a293c62d4e9d9d3a3d241648e288167085ca0080b296a3505c82888c6949f293c26a8b5094e7144c53984a08dbb184c36e43c18ce20f0208ec215023a0e3a80dc21b23053d763a4851c93fb19bc4fe4da18832103c6d04233a20a08ca75fcae515c227443308aa883bb035c0ee93469b7f09dc00b82791d7e15cc7f186ff0de63d74350865b1b7e0fb27aed41d1d7f0cb475f4a97952e2a5453b8a9d21ae2a42651c0d70092328a6dfc5cd1b7d3b2e0e581329d7f0dcc0394ebb955a2bdc57c8a9903f62af2759c0e301d2260a757c71100e538de6d88f491d8638a478293d1263638da74ad1ad2891)) (q (ReplayFast.packedGroup 6 0x21562ae83d500ba0e8a357c67f0d5d212e097807e906325e44a7831312f5208e46b80610022249c0ea8a6a9033027c7c287831fd6250c066835d26e1202602081cf1b3a029c6b68e1a8fb335640ef87a582fa05dc7eb4797996e3c2c1eb8f4c8f2b4aac00f8e5e8f2710bc1f64775a1063fb23b6c6350716222a390c2070ea216c42db91108e2f453c91447139de645da37ec60925151be632d915e8ddf1cd49eb46dd8e021bd431894248d8f016c1d14697921a15ec9a746938a8214e487893208d1f365c6d08d930826363230dc5070a0a2e8a2e9c7130ba6186a322c8090739186e9ba87128ba71b24363915e8b8700dc8cc8c648b5f0cb4719459d89ee1b2c3aa83690e2d041e550868d139229dc3048371028e19bc24282230e9a144c28192291096040443588711f5e21f47bd889f12f218ac30483710446458c07187e71fda03e49ea82990b863f042ab809f00fa041c7b44577842a50c2243c5d315b50ca62ba84871b7e0ca4274ce59088d0ca6243831f06f20dcc27485751b7e0ca42bb85730a7617f42d586f9026e231c6b78a93026e030c54a8a9925122722274c32b090f1fcc243844689cf2a8c4e48aa1152629dc16289788983465452744a9892e124c39a87390982397a243c7f3090d12866828d3f05aa33aa243c5fd079e15cc2b586b3065215d42bb85371d5e121c09b80c3013638dc6d684e709c22bca243c0970ef2512c13f444f9f9a3cda1d6ca7309410ca62ba8d4d1b7e3d92174c1ef037306e4061416d9b0236dc6d986b3238d03fe385936c819f065483a40c3947e0eb406789b3146e030c51e822f01fe0ba4520935926060d5c262816d148648341b28709145628ec98b8a2f0cd619f451687d9033228e40a6872082db033c4d98a3705d22904197935902da16841ab8a330bd61d1c30d889b114e4964515416d818628f406789b3260613141ab8a330d6605b43208a430bd61d1c7ed86ee85d3030c51e80cf13660ca42d48a31012e45bc174848686531d2c06789b3146e030c51e875b146608bc19489670c3e2274451889b103a1e4441b88a701ea491c518843d205a28d4262908107e2105c51d920d1486113c9de837c865301d406789b3018628f41948a3906563dd2194ca3f00ea28dc1948487146212a452085a9148619246f388b5113e28cc2f5861a8953121c5188a37019e26cc7f892f1148628fc51985fd0c89121e52180cf136628dc0618a3d045e113c6468487148216ec9c28cc5087a417c2ce4487818628f451f868d0c921f543f98e592006498c519444f819e0cac4d9432980ea0ba40618a3d019e26cc11783251ed90ba606789b30656033c4d98187146e030c51e80cf13663dd451c82e90652290498185bb09e64e245188a3314761f041c9844b1df90ca65168a37018628f43a980ff0d1a1f54515940306ca193418a8a2f22364ada174ca37018628f406789b31eea28b43a980ff0faa28ac1b28a2f22360a740b68a41076e193418a8e8482db4c0c38786b2818728fc19486db02da290406789b312ce089491f8871113e3dec4358faf0e9e030c51482e91fda038c3f391630b8e03dc2d385f3005a43220b6c0cf1366259c112923f10d61fdc42b816d145a0dbc7d7874f0a0603fc9ac835706520d945158a2f0eda28ec951866b0cfa28e40a68a290c123fb4071887d06761dba194ca43277628ca0b6c0cf136603fc0a9832902da4d643ac8ddd1d060daa0b6c0cf1366412407f93e10d9a1b2c51b8a2f14764b0426388bb272628e2067c16d147a088c51f8967247e21c444f8f7b10d63ebc43b80cf089e290c3a488f511e228a4304868f0fcd033e0b68a3d147e113c52187490a0648a4437886b10e222c444f80cf145a0dbc18b86711a121a5c36e91631451033e0b68a3d147e259c914881910e23dec4358faf04460b9c51482e90c123fb431480e30fce01f467080cf01ed1186438820120fd113e4b3816d147a1b6c11188f511e228fc3a7931310d621c443b8faf1ef6227c2278a2905d218248b186290fce3fb42ab8ce11956171c3e5881922fd113e0b68a3d12ce28dc989886f0f3e28ac151c1450626487a0b6c96705460c443ea835702da19045148a33147e3964262870f1486151c2f593df11350a8e1518a39089e2904337822102da19040a38a3f0e96480c411444f82da396451f8a33065a1f543f9870f148617ac76343b7a7ca198a0b6c3b7148205b418c8a2a82db0a8c51c8a37076e29044b382210cde051c0b686ed089628ec9918a430e8a49d4515416d854628e44b38221028e21543d2920302d90ede4b3832d198a28a41518a391462020c0718221028e03e43c6879f240605aa162c0e30c1248ba15bc1371b010a8e51f82a314820adc5188a2901fe10f451a89670cfa1d5c4798e590e8228cc2d78a430bd61d1c2a38e6511460eac2698491095a28ea15bc967146603fc1518a410eae19f43a08e59010628fc11081631452182407180f90f121e447d788a30c523fb42a382530502290c37e86cd0dea1b1c51581370f2a0adc16242a3947e0a8c51880ff0eb63964519843d01ae113c3f983b7145a1a246fe935d0e8212b49778934876f28ac338814512ce08843a583b6889f259c110874b063e28b451581450ce20ede93a8a3685470a8c51f83ad8c1228a2151c2a312cd0ba63ba8a288547) (ReplayFast.packedGroup 6 0x3b2e7658e589daf414c6a98ed5a7d23482765c32b030e32de0f187d48bef3f8c2fb8cb70d66460421d4eaf89ea005c11381551db601b409781311c96475c1c783c92056150c34092789d171e6433141718106088443788710f3e3dec0b882011c353a1619694129d07457c80a4e7d865e025c426939a9ceb3a5413f4e719eb60fb2275c74709d539961ac91269baf0fc46cf47238ac61c8c7b045519bae154473e8db68aa30b242a84e4d82463622712d38b10053866779937b02d238922f6c0ab0cc64e2c70c8179206617b40c341c389c6087c8928f9d038534a623c8d288c774a3431d4d7993ba16a44ed4d7385760b4c6bc8d7107a235ca71bc2bb05a635e2718cad50632273a715c2d51b6d363e7728aca959f363c00f9444912b158c44a4acd95962b347918ace9c3708848514e0b86624eb26f3c1171c1537660218f8a9b9b4dfc13591d29b77089c9754dab8eae0f3c045827b0d6640546b1935709724ae26d0d1bf01de2ca26cbc21b1ed52b5e91c85a915ad362e196832b063e362a6c9c3731b11362e5718aa913a22b9454a8981028a19c43a5822124ea2b6a6a1c9bd167304dc6c44a0d844e4ce24f7c18701224fda4dec1ad167228344de89ee9673048c0928b389a6b00541568e34878b10bc1e24a719f1629c44454cc199821eea694c4771b6d347e1e992ae9a2f0bcc21884f3087d342619487d099db17f406b82771c65330e0288cc299d7022c0c042a985521ba266fc319246d32de7bb927c890f121c0614cb39daa3ba44828dfa995b4e8c6f642a58b0e0a92655c2b30eca00746558d2899431a446db4ba38142171488649318ce24bea447c55b2205220e2e89360900f235c98347959a8e1ad238fc69119311956217888e8c4f15847cb46258736201c7d8880b112e195429590168b170f5c2f24581828e37622becf090dc63c2a23ad28327a211e47a4445d89560bcc3ca445b8706162a17ac2f50fb90fce3388ab287974a44a1543b1952a0d7c57343a9816e395c7da92910aee1d021c5c60905310aa638f91da827318d44984027804e2d3478f4103a7a63e7c00980151d15015e0878f8b0272318c0f18d8b071e0e2a013cf2b082e34d4795840f1e0e0aa401387631b65009e017918b1e9a013411a8f2b070a00ec42d87bb004e3ce47cf909f22860ea429c83dd19663c7c02e80570eba02944018e7480af03f40818fcd1d3e44141594027805e3cac22e847507e6189408282df007608d41c2885b004e1eec2c0883b0eba116c02b848507623c7c1ee83ca85533cac2098f44805f3cac2078413005e3c346d38e30805f3cac20b840f0afa383468f802f069a3652017cf2b081e105c68f89471e56103c20b8d1f243a3b5c1378eb1059e479c7388f1517461b8c1548e91005e09c4650402f81ae06b4758811f00ea00bc0b488831e020b740c389de85bb13dc96042a985ba040c31382a88afb15f47954caba75237f4159457d995615f47154cab882e3d6c6d38cec992309c40c344d18a3e1c04280445d88ba21143e2885a838b158c0e240cf89a2033a426c5bb1099293e3a98a4e8f4f136c3d348f58e7a23d22bbc73d0aed31ce1b2938098cb03ac9884ba38bc23d4a5b3c20920792ae610f901a94e707546d546ab8ada1aaa103c20716cd213619893848ddb129c42686ec949f1b2c95f482983fa22e23d3c22321551cc61b787450ce21cc2147c0e5032a0fc40df87a7105e215c2158729105102be057828e948711848504a4186621aca51fc0511f0128f6194839e947750ec75743c9892a124c2cc83c881a300ac0688f56946328c40734a39a32e12ac2a48e9908ce421c08a4a3780960fda51ac5fd088e1e6475b44d79eca035a0e2c4170142495c0e285c5082e170c26b91ac946709dc0364a3198e620aa297c3d50a5d07460568017008238043008e2703a114be02e803107463d842978fe910b208843dd874b239e4caa515c04107ed0c6e2c3805b00620c6c3dd8f8704b61ef47d887c30efa15741eb8851010e320c36389678e963cd24a2c42f23991f262ba91868d873c6c65683d51e711aa620b8d9e8c034af48d0806100c607422fac7d5088d12a6014850b0c023f94254434d84de42f429c834d0bea0754354905100111aa61a685f51a8607540e480ab0092212c51443bf95722b521a6c27104de47c48bc917b241e07840ef871b03aa42f429d85711b4e1acc1df92fd1db60d342278eba837b064c0de42a58f92338213ec6c3054a441a119c23308c9023611380171976066c046900e82f3089c515896704fa28ac7f88a2b0d5205e446d836302f225149b7913e8d53259c51586a9145f09ec0c349679456089c1988185030e43d43599015042a259c9b7910092cf067c4b34a2b8662067c5158d6d1366089c09781311452029c6bf4a2b94563dbc516c363069928ae113819f025e04c451489b3015635fa514c01719be3de24d9c1e326b10d360cf863d0699267e6b490f692cf50441aa458d9b4e09fa120d055048210d42c6448f891e1d02493c10d1d9524862e89350806f00dc143410795462a7c0838a9a91eb1cd417d92d68a971d64191854a91e732447cf48f1841a08540c248c788fa36ea2c1c41d0b0501c6038877091770b4c6e648b580a2222a373cc9923c205941dc86e72391226e1b9827e90b315748d483d51241))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbbe17781d109de311c2ba8c4917b619145f9834d180200fc1ce8c37255a077c38d8c190dc60b6c5a7464589de0744624803d073a28ac61b457589de311c2ba803d08e115d61778575007e2ffc1a68bf08aeb13bc2388c468abf09cc5ff447188e23112276cc1517f111c62b284190c8a13b20e8cc2105de311c0e88bd9006611c45f885750abe419c4638c3b100a12ac7e58fb3136610bc616455f879e0f4c1eb8c2d0abe310a238cbd9006613bc6228c4723f230ec238839d218e30d2300c033007a2f4a2afc42f260e3c4c21f85210a150746177855f079e180406981d10aeb13bc6238c4517e230d401e847d073907463008e0103a205dc219843e8abf0bbc623855f08e211f461d8bf101a64ad22afc4ef188a0bbc623876317e200f4833839d1876156651c8c34873b0fd47d5923285df07dc5f1424d9b8209320fbcc470d4607dc01c841d114230ec38281f7188e1a8c2af841d18a60e741778c34873b00e42af841d073a202c431855918810e562828ade85df14142558b9a83ef15d461087050d460bbc623930519824bc440b8be517e61b842ac886710c621943e28891115207dc1ca86571b122f9c9088be8902f311c35187051a12308417793050aea3304978881718821c1435184ef188e140c370841f0ab2219c43187c51122216c1ca8bf7054e2e845278b9c902f2fec61b8bed0ab2344c42d45759842342438282ef188e15d4619933b108a1f14978930517da216c5fd45759842342438286a305de311c5a685750a0e461487c80bf187a225c5eb4575a60a206c40b87c51f72218c99d85590aea216c9788bee9a131c1462386a3082e1424073882710c613b41778d09184614142818b9b173a13d42434d098a12039c41587c524ae4c145ff470585de311c3828d09269a4d549788c229a131a8c1778c471a1235cc660c50918424c14978810317fe2fc461a8cc110b535ce23e8bf10222107401c83910abe14246b9851f1c223e6461a84ab05e6397a708c5090db61b8c3288c1703c6447c27f8bff26a63fe46608c349ae7157c28485050a062ea49a98c3501ce20ac3c38f9923221b6c8e54d099a12308401c8c3b083a2282684c0bf187530ae283850317492ff628485072479225e1dc8c2a8e0b311c177847726964bc461046a389de31122acc41f09d90bbe2778c450ab20bbc61083e518850bbe2ac82ef188d15d65fd8c0102062ff2177c55f079e141c61083dd07ce30b45ec83b305de206c60887c504de46a45ff4559879e13bc01c85750ab23114616859d90822a5a2acc559079e311c2b28d6709de142428285030b3a4d346228c35095610745c9843d175116762ba8039079e13bc623926d100a3f2c2ce841d189630c41f589b317bd1676281859d087a2e722cec509171d15d62ac83cf188e15946b3857509de311c2848505269a311461a84ab083a10bc5c94575988e15946b3803909de1424282926d1016311461a8863083a13b42178c4109562e4a2acc3cf188e00e48338c3a89df16745f18d09188e1564610856509de0f3c6b38c348ab315d427785590fa230d22acc3e507ba0f3c6168575231a1424283855907660ed402e8bdc8ab3205441285cb147a3012277c559211a167462384ef184215949a68c5317c513be623859d211a15642778c21185a2f8c2b28d6707a60f442b5cbd904f6310a277d08d1842311c2ce84ef0ab215ac5f146538e0a17f22b5c5650652314c2388c3b17e217f475187051dbd15666848c3489df342461a8c470b3a34248468be30ad615646b98c20882b1414281841509dd15ae5f186530ad630d2329c47d184115ae2b5856518a515ae0508c250ad6142428285fd148a3a8c36d85bf0b9e4ddc1fe868d0d46209c606889705ae194a6b9c47d18a7104499a8fab18a518962b28624908321041d94d138f8a219a5e7c757004916762ce80bb0bc226c606b85fd0e5e14140fc82050e4a140c3cc91bd179e3c3c4d8459da34617f42ce80d6996f0f441d94c7f80722a5e2b0921293671424283805d07a60ed21fac40f07e91fee28480e7268220aa36cc82f10ae10b439484a68d17404c88b822f0eae451c981416b8106386c84e816a85eb0bd431443cb851a0f2c72b85410a92054c9f945f7a4422a8221cccf7282900be0178ef6871b31fc70841d988c651040e6c439088105de72c8cb721ce17dc04b86d9026204bc0bb81d9002e0e3c0e684c51ae6328c65b90f3136617dc3cc85fd044e41341888e6d0c7a0e343fd8a971f3e466c29b853b249a3fdc233851f07ba1d049e28a410d152a5e74c8d13152d39b68d780af0a92410a3fdc11f0c7a0e3454a8adb15ce2b7c55d8aa923aa1fea6b9c1770bee025c137904c996f32dc36c41778db205dc65bc1e31cb105de36c81770fa926ce36c87990cc626cc8a846d98bee434c1b98c8c811b32ec0ce808c8bef3b2c13b82270bee08540c28cb71cb117de2208e590a3e39b47658227141a061400b815309ea3abc2318ee50f323aec0bc92e70db217dc77e827104f631d46b98acb206e3cea6b9c27b0d1a058c70a8dab236e35cc18e4f01a6f64eac15d81a71aed3bf60f28dea9d773b947658e591cda283427a8eaf044e118c74590450a3e06140a987991f7e3aea736c0170022006c0a881d91cd9283600b813102ea2832774c0170122022c5064ee5a1f2) (ReplayFast.packedGroup 6 0x15c0ad81590a062b820accbe30a1214140ac8177038207e44d48a65018a2e4a0fcc1c102b205dc11780570e5614240ff81f90e4a056c9068a57171e2e5c8448b368383081421e815900ae0bdc0bb822f009a48340e086630cfa1a2a0e0c11f009a190439581ff03f21c9428390d91732296c5d3909516de070217bc20500ae0bbc5f18411083a080c61c84f30bf908160ac8177045e015c5f1804d22ca13bc9c993c5202610dc39a852314aa0ecc2788bfe84070bbc5f18411083630da0acc0570a1214140ac843d02b62e4c10185090a0a0bdc5c9415b85de056c5f1415980ae0bbc5f1815902b7104420e841b1872074461b415997c614140ac8b7702b613d475b415b82b214145bb805717c6056c75b4159823e056410282f789ea04da102c057040704dc0add3db2591056628281f904060814507816b1349015e0ac8057009a360c0ad86632606452c09b415b8f3240c409b415980ae03fc38287d900ae03fc382842f02b230ac281910516b9056621784330862015c07f87051856047c1778391009a140c0ac9165096a12dc63283ff12960d740ad867d14b2457402182f686bb140c4a58c2b009a445c6b6850f0ada0bde3c98d2116f1056e2818baf009a19040fc872524de28420acc42f00ae03fc382811f18560134320850503f21c94281849126d2124c9e28739041e12fc5e8926f143d04e62838503092e2e2207fd3b30099015e0268057086210bc07f843d0962013428f8631185a14ac2ce8c4281ff015c02682ef17c61414283850301fe2e9417b8bca81ff015c217843102720134905811f05de2f8c32081f90e4a140c0ac9369278a1cd407f8c45083a28445ae926f175d015e08f8057009a482c1ae815b0272190428481f90e4a4da49e28aab15da49bc4e9435d82b635d478984b30a42147c1ae8e9905e6123a259c04d05de2f8c2848503172a1074258c88318890d760268f130be235d41aa82ef17c61904395850903fe07e439284f509e617f4622841d171e295c5b68b9706ba070209cc04d241604e46fe815b85de2f8c28485050a0e2ef45df8bb5172213d41c984ed16fd04e6026920b05de0e442828507085e3cc409c849702b6186c1c98bc0892f141c2818ba507262f0a0adc3cf241610bc79884b107fe12cc21984310a42147c2799079250e37740ad91231dad04e6026920b085e3cc41778be30a0a141c09c8b8716ea0bde1ff841d26c2311209cc04d241610bc79882ef17c6141c281843d174a50ec203405785de2f8c02685070a06090c6b4863516e6191417b920b18e2015c0098497027210bc21e8f31174a101e20e8c4482733c4c20385f10a7204e485a4497809a482c2848507092e37f45bf4497809a482c28285070a0610cc2178f31170e2e24259852109ea4a1c09b42f7809a35a45b986450a0a141c17b849722aa1b8c32b8b86892f125c02642f7809a35a45b9871f002618d435190250d121db4370804d1ad22dcc38f80130d461db411982f70e0a1f66284850317291db60268d690c6a2dcc351902502be1a2408784311bfe39a43aa86628e0b0bbc5f1841d08363122351c5050a0e140c8aa86e3085e10f438246458d46013417783910c8a2dcc31a8d690e3e004400980430eda19fc3ec86670d9a1d449f085d50862101a3ecc04d0ae615b462583d717bd1db61e78635226a43ac4868573272232a238fcb730c6a3e2c538888b06ce05e433146a3879e013417783910c8a2f8c20e86a28e0b3cc45e546e38a1214142838dfd17791a8e0268b731ad21a8c24bc497002602c43b68f8a892f18d46b490250d12057c371842f092d1b8e21f86e1880e360c2ea46a38a1214148aa861b1726195e2178f308c8b0f3c31a8d690486482c02b80430b3a34846fe83c48b3b4c548758d17230515d63198cfc8017002c99b452b97c60bbc01c83d10b3913c661a87fb18890bbe610804d05de0f3c9ab423f8b2608fc8f785d10df248b2277c5050a0e29bc30d80c5135d13b62848507087a298c5c880c5134d11c627a81a1045607a2177c2ef1841104e21e84f508090eee99a8d5123210bbe1dd84131b4e2ffc1ee847110360bbc616447187ca1ea46214413809a15e48c68bd887774d5c02643b3809e14849f3817716510e761d982ef17b90366316810901b109d67518740849b0f440fbc8411ba9077e6ba851f0e810746a1d804d83ee2f8c0ef81d11f1e013462391431f52369c1ee850917e2310c5ec8bff049a30b20efc1d122863e3c0ef8fcb25e20f3c1ee827517aa2f7213ac1d103be3f2c97883dd079e3e3c1778275185d0bbe2848507265109d61d98c2c83bf07440268f9f0aaa4bc41ee88850f760d348a18f8f09de311c5ec8c4518862ffc6168fd10e3e305c3ec8c1083a330840ef81d1269a311a0efc1d103be0bbc01984ef188e11c462041df83a207dc2778c470a0a140c5f08c2718461b840ef885f04e9077e0fb8be1188e13bc61381d118461b84282850303be09d68f984f083bf311c2778c2703a2308c1ce8c1f03ee2f84177886710ca1f144548275069a4ab40ef84ec84eb311c7e584ef184e0744611839d183e1b8417785090a0a140c5f58275183a10bc5dc8bb7149e2eea13ac5090a0e01740b283bb184a14ac45f82df05ae2fe413a8c0c873b104c99742ef98420744623934d05dd0186031806114e5)) (q (ReplayFast.packedGroup 6 0xd86386831705de0b2419a86350f461c3c232813d06ca0ad400f840b06bb046446243358d1206a4882870f0e061c34121869323610c5e31a8365056a00547c642f78b7643aa177c0d705930da41648635056208a43aa831f06f90b2616485390c6a1b347198229063e2d4207ad3c901e90b262d7913484eb1bfc379857304ea18bc2b985af0cc909b6008801b003a28a48df400180021cc2126c0011c3908fe0008fa4840b000486a420380021d820ffc001270507e6000887e83ef000453641e9800245820eec0010edd074600087b08383000444041b5800221f20d4c7030dee1d020c5ced10e1e407a0beca592805056e4b58e3482b31d442e9406380c6448a09cd2f902a601040ee40a99d9a37bc1648e7e80c34a0c23a8d291b61015e3a6894f0446051418b806110de146402b89910152030c82c898481530da4114933d1312131c4c240578ce2015a030c74d044623bc4bc40578ece2612026c3c9078d002e64e8cb108f231ba001c56d269d0006177804d0002000c030800b00ae000400183df0b2249c40d44057809a000c35280a914b2015c62280010b2215b42178c35002e103c85983948017002c620804d00061a940548a590dea015c62280010a121414a028139095a1484207940f086e2e4a054c00b1882000400183df009a3ca421a806b087e06a439f85210c66451c24e405780160744620400b8002000c1ef800b00ae135c6224057800205f40018591009a15b4005805704f609cc1208bd917fe301401985c720961c8c23584790dca30ec5f891fb182d015e000800307be1644026856d0b7900060008c2c8007000461680a902b6070400582ef02b2310c6088bff187622ec5f8805718760f5c235800282b307045ff804d02b60bbc0c58c4318820f5c0ac418b81523044177815b0016310c1eb817d195e0b4c15d82cd17e2302c2468c1682fb002c2068419186a251462240a985de056c0e0800b18862ffc0548c3b036a2fc40be846b00ad05f61eb80028153002c026818b17e2012486c811123f2459c7ac815502fa072400b80a907ee12a20c5c3d7009a062c23c8c4102b304e40ac91731889062e4559141100a0b1c7c38c0b0eca18fc1738ce11805056e0ad827717b1056e6088bd905de310c2ad81c10002002c6168bff07c2056c41587c5240e37241668bf11012305a0adc00b000230b40c5815b186907060268947001506d623993331155062e0568d8682b324747d583f481b30f8403392bc80c315b42c891f4800b018489140038ab600cc1cd87a9101d00060028c3b009a18cc001818b01b20eac69082ef036a056426291ff02720004622415983160bbc300800301b20eac690839d1f9620140e0855b073605645f841c18006310a0dac00b0092459c088804d22ca18cc81283ab0016379488b80170e6a1ce434283611eb247e433181c918da1c620c5c18b001601040028c3b17e2034c8b3418b85de000c002800b1876310c65b824d102a11e4412813902b7172c9b78c0481ff3a8c8e885f914b247ba001c003188a000c00580bb01fe26c2001c27b01b230845ec8003000215844d98fcb100a221c20c8005187604e600585591881000e06c8c2107a62f62000c5090a0e158420783f500063dfc1da88050001036602685791eb6002a002c00b009a462c610800b000a11cc2358bf100af1d8c6204005800a20147e58056800b141428381392662036422c8457000a149c1cd83cf07a6002c5f88bd91816012449e80d3104625aa09cc83d1f5a015e4d98bfd196e2f64601826d1885002e0268be305de015c09c81b5185a002c5f884732662093441e8fb918863eb440589b317fa22cc5ec8c03188a0fac11f400b809a04e40ad800b0a42062c61d41b5809a04e40ad800b0a42062c61d804d001604e4217815b1aea147c2908f130a161a1ca1d83cf00ae0bbc5f18bf1188a10741cb418b89563a64920415b9cb2002a0acc479188104e661a813904062f8c99a882710c6015c1778be318822fc423c84148273015c1778be302722fc461a8411266a209c7dc8159187611cc998415997c60bbc20893351efe201400584f30a3e12b40ac815b1885056625684af0016015c5f884710a3e1484177804d0ab632f41cc8bd9079e0f445358c2d097243fc0ac415b97c601342b6905d250a31143fd855e82732f8c177815b186a104409c415b809a06b40ad870f09fd056e02b8bf117c606d460b4159895a122c26887408017002c5f18503288e2b8209ccbe305de00e41dd8c348017015c2828503001604e43828ba9034208a40f4413980ae002c0f7804d0a0a140c2b9870d0bfe1bec2e8908b04062ea2005c04d2876110c02b82ef0a06002c0ac81a10272056c5ce818b185a10dc7538a1117e2049c59f418b80160bbc281815b16f2311429583d30ad5056e177840717c5056617785050a062ea45c583931789002e02b82ef07222f8c02685050a06002c5d4841d02b62fd41538c0709f643443878bc516e2306c61f83352685002e22183cf098a06b41778be3009a1904397872b0a0e140c27b815902b62e945d68bb1077a002c61c928f0ab6359a005cbe305de00e428485070ac22a5c6b3880514c2002c614415989ee110c1e784c50a0610bc255818b00ae0bbc1c8804d0c821cbc39587250a062fd46188c3f03ee2f1c30c8bc880af) (ReplayFast.packedGroup 6 0x37b411a803102923ad41f68585032e340c8d4841701421eec07e87b8832f01746f68031046a031c76385c5070a02ec9b98e672352029479988550f7608847e48fcb0eba028c43a83b9029609320a4c3cf1d8e0f74096cead081e50fa063c0c7010e3e6a063c0c701da4232063c5a101363ab41eb87d11d7250fc208840d1a06081476140878b4201d4129827f010e052476380c71d5a03b498240c7825a021c0a48ec722f6340c60780c71d86044c51a412d879e0f5c9828eac810f3ae404d80870fa23b1a043ceb904a6168403a80871a0628dc13f40f39d8628e4863937a810f021c07880f3032d021e0168eb904b2016c0fb8087025a1dda0a4c5c50291065e016855700b6303c75c8259049604b43bb8805110a022454b8ead169a3ad43af80b723c2399c3098383005a155c2c3805b046e027c2e3910d10f634947c281b3032e250a096ceb90b0e3f2c7c3812d084e3ab45a68eb50706059466d91a6884f0e0466d8428849700b405d85e1181e14b42138ead24ee1794309824a885302dc73344279d72155c02d8b4d1d6a109c3098c830e3a221430591aa884f3ae45a68eb5181e109c3dd8492884f14c4296802d00b63f2c7c3816507722cd409691a7029a028c0d9425987aa0f5c75a8b4d1d5907de0168eb900b6021c2c187771d5a3f2c7c38b4d025a3ad40b291a72186027c419884f084d052612c83850aae161c02d8237181e10a443d87b510f21e0c4128feb101a3e4c2f78cbd166a184c75684971a0600b405081f701ce46443b580c9264e0394216821d032a05240e88838885309642ab84530c2617bc449880d197a10a212cc41704b2340a229cc0f049610a675682530b4201d42c6424b8b0e0f5c66c824b2551096620784971d5907de2ab823707aa303c01680a1082e096422b80e90c1607dc07e8885111a326412585f281fb188c02e83831f963dfc3ae853307724c9c07e8ec1090a11a2125c66d0d76190c3a281b5236907de20b80a1005a155c11b858500ba0f541c1845b10f6443443c910904961ddc3c088251f261d148f2932523224c9c59a8221031e1afc0fb442780ba3f2c7c3853307720bc459a42598142105c22b8427085200b411b858500ba0e0c2ab871d025a169412c86150f9a1f2c7c38f9302961df43c28f891fd6221443c91e5264a464499385f3193219cc2298221031e1afc24f86ec892f026c7ad4493a352369c6f641df887a077a0ebc1cb03ae085a247cd75280e4b8c74c848e892300fc62e403d807a00ec911448d94a22ce2245c8a51c350d1653b8a9f12f21f9c55042fd92ee262c37e898c85bf0b7c1288ec8809b10dc026420d8e820d1471e40ed9b4e426c4908329022611d41068443242e426c2fe91d126a2173c1ee80ed05fa1534323886107ca226c196866518a90bf694e82fd0dfe1c1c039420d87ca21849e091d10bfa426c4908329022611d422192170422083481d907b1c2e4084719837701b64dfc7a18dc70c723a7408344719a8e3b841f6411388ea17f4a1d84710652194c089867d198a16bc2fd85d11d46194c6df921711e6084425e44758bfa11d43888e5888eb1f5472c832d08e111ce04b900888e328ec2fe446b93fa280c33b8a1a88b3158c2e1441b82ee111a102d21d09ae50ec3598072818f028498f880f0f0e031c4028f7f1f0e156c01c841b0b0e016c2c5923b19c23f3c66c88f70e9603c40a286710c12081424f85c907f5115e7e18164883f0d042a8441594724dea203c6511b6d06a60d4905280071a7c2ea8002879300e4019803f189d0f1e1e383c913750fd60a3924887d70f9c9e043e38dea1c043a043e1812e16ec73e9009202a3d2a037c3310882025c8ba891b0b763314826905f00de0fb2154c74707c222c4154869511861cb430b43e18e8e2274460913287bf08b40aa832f1bfe0f8c9b341cf84122502053c0431ab236740e780a71ad90f462328f250ec90f26092812913d90f1e0928127148d0f1611681531b9d07d62e283851ec21c8c0fa87ba87771cdc39e85cd14890ed69b4863317190ece1f685791ce10e762ea865487371ce433e84b8873345c435943978e8242cc9554361970a2d6c5988b6b053a3a820aec38107063bba00ec3c5260e10bc008801d02ba10fc789852112490cd67638ec3083e340a02bc98f12f6015c4c5400581a600148d0431780624b42181c8430bdd0ad6219929e84a30b4c71542439c622a4a0dbc22f250d04f62b2916c8227173452292d480f318d4387870d062e04f433282ef059201e46ec81b7249e0dd4089818501363d546d641b784ee01e61b98635027a43ac18b807907da06dc332857b04861c3c381870d0d2609fc18091b1035104f603c863505ee18d43818079062e16bc09e82b3002a094437b870d0cba45f41a082b50eca1c3c6b483cf012e499438942b5856600743b291c1271a090c1f68ee10aa632ac46585de827b197403c86350cca19fc19382f7233d01e638683170e1e0bbc7aa813d0e061bdc0db8ddd00f216bc18183650c6a238c15a4079868201e400f92a686071b6c6e69265026e35546da8d6b2576225209ec13d036f0d948be413d8c6a1e8c387833506c206a417d8303060244d42b685790af6119409e827f05920bbc9dc8dd908ca06dc0618acb152604a456641b79c063c746cd81b701850e5678281f31c51))) (q (q (ReplayFast.packedGroup 6 0x81c96782af0cc6003c07993010689081e3318227201209b40978131145205dc055820703c637a41a24207844e35fc1e58206885332cc6884427a432003a20fc1d110ed0f6e0418e1b103e0f6a09ec31f02791066a0d8914821b0434878441782a233aa019c0330b150c5e33d8794816b175405a403f807e0c5a20ac01f1a6904d646b8134848f1cf412342418ada0902209c23d0d2d0a3e26a828e882302c4533440f8ada1b72206c41f01250fee15f82d71a910fde6db8ea1057a15420fac22d27f60622010c3730042506c0fa8cf087932aa418a8ae4878f031c4c743b9818e25e21d7c98f062a25ea1cec4df20690e6e3a4929485a3030c09b82d0872f350c06143838eaa37ac06b4335a28650e217ec70f0fa90b464de8d80856f0e6c356425b885e10fc7898d750a42147c285868684b317ac275424d81c61f9c98985a110d63ebc842827e849718243c487911f5e228c1c5825304fe168430f423fa68e3482102d41b244907de3b88d2083eb0afc66e41c986be2c9a0e2c66114f106ee218839683670f248ce8c77005a338a0cbc8db00764052031c17500c5043609b85af2715026604c8d6d141a043409d41718a6e150c33d919e807716c43554035a57600ec01a40a98026006c6d79006810b021405441658c76119a08acddf022905262018d41080902061c280ca80f71d24111851300f61ecc0a480c302ca0c7c17e898d0b5202020b2c07b0e9205244bd814518be261203dc74902c60c4c03d8831219e21c47bd8e1b01c629e203dc31100f6030c18c81650103263c3ac8fbf12fa40444c2407b8e92489c4368f9110d63ebc18c81650626088c1af81230b12265427188e70a362684090808100f607f40c8898f11aa23644bb898912fa1d6433f876b0ed21f343eb860305320a5c12d85291a7905963a48083219e4264473886b10e202ec06187f71ef6386c0fe820101c62eac08f82bd059e44048a68a7a829305c4867413d96062c244848aa0825b2bdc5798a99155a19844ea41058e8a22bc37540fd8d823f5437440f39e2e4852078d033015607244b5939481b31cf431b843a808b0114027818681ab18d403c8666819700b42ab8ba2819308b41e288f12821031e06280c2817b0f1c50540ada4ca0ada050c75506ca0ea204dc5fd0cfe33a435740878cc6496c6db40858622506c6f140418cea4c4a011c2d1059e36da007c00f192609a4011809b001e46346494023814202146f6800f192609ec0118ec71d5a00fc90287bb0f863dfc40680411a062a5c95c8441084a10bc0434041810a37b404d800f192609ec75692050f7e3fac3e1880d0f763dfc01f838101423914762858700463b1c2b1823700820fdc75c840f0b8a48cc8d981f5287e1ee436d8ec92572188c32f80d90bda36ac7338fbb088902860428ded001e324c0118ec7079e0f9c75689050142340a043c0e71d71008e0078c9319da008c08987f3088d008e681800f19262184042809b1c421f4413d80231d71021600782711925008e7628ead0ab63b0c6f680230b863dcc23b81bb1d9215d4752400f810a003c76280872612003c762808504e637b47568569010e135c763801723c602b43dd87bf07a63dfc7f58eb50b2202f4220921d003a10947528eb90b8a103c8d98c1321c61b6c7648e251ccd02f6043809b001e3b14756808504e6135c05683d31d6a16442de8ded0ad2478c3e1880d0f763dfc76380311d861064825813d1ee611e476486331b020904352869f2056399c1ce849b23263ae2056c00f1d8a021413980870136135c7638ead1bda50fc2078419017a111c75c8ec30b7a49fc28f80ad21da163c3a040bd810a003c762840f08323ae476180ad226e431c8768d8114b240a476440a19d5a3b1c1e78eff287e103c20c80f31d71021e0078ec5271202140508eb9015a003c7628273010e3b1c1e78ead1dfe50fc20c80d51d86012420a40a1801e3b140438ec7079e09cc096800f27123b12043c0851a9a035a042c00f1d8a021c681809b010a1f4475c87c91d5a104404d87d11d7228f47338ded1d5a50fc90283cf0f763dfc87187f30a8902160078ec5010e37b46818ec727123ab493b8905079e340c0078ec504d6391404280f1010e37b476392570f7e3fac3dd8f7f0ac6016c11a802d1d5a008c1c083d31d6a47dc75c85c5014211640e280e71fea46cc1fd875d031e181c7ca84510db22262042c0871bda340c76392570f861e142b1802d001e3b1404280c902c63ae49c48ead24ee008c68f80cb024a3ad40d688071b01021e00782731d89003e07e809b001e33d47568149010e39141318ded018e3b1c8d4943f215e103c75a85dd1d71003e0a48075010e39141318ded006203f40638ec70136340c8d4890512261eec7568f7f074a2b240078d81030e0cd475c89cf02064d5c2ee8ec105be3ad408280bd075d05260438e4504c637b401880fd018e3b1c04d83d507ae096475a8ead1d7231f467a84251462340a07ec0fd1d720f3c0638ec70aae021c7228c0f04c602dc6f68e67046a00c42e391a90f761f0c3de8fcb0efa3ec40a48eb5070601742c28f331fd2215442c816507721b9c05187b90442185430980e50cde051c315823e82930f3c7638b4d085e3ab4a1f92770832035c0568ec30826110a07ec0c71d8e17141c285a100ea155c0438e4504c6) (ReplayFast.packedGroup 6 0x87457a81d9087a2bac07280f70f163e440b98129154107664c68ae3035a035c1fd8af515a60e4c6888d1b06e60cd20c1c1ad131a0fec571821d15ea01b457e81831602076421e8aeb01ca0fc407b885d0949076603681ad131a0fec06b875303062bd457e8b01089608bc0ec8d2e830708bc906413d931a087457a806d1606137428b886f10da22c47c8822d15423fcc5618f2d06ca40844808b6506220b84584412186be2a82036c13d13b60484097806d147e4bc41ee93c4824301b409e89db02aa0484581822f2286060a14ad3cf1ba501b657a813d13b6048458181550eb6396403693931bca0f7c77687fd1dbd01b609e89db02422c0c5508b090656193472c817702ca1f547b8806d200609ec6ec80431d4232b409d82bb02224c62090caf5052a030c1818121027a276c0aa822d061a2c2419791d91c150c36090813d13b62a8426e898d044a357c4368f911fe62b0c1b2824e860719ac344867d15662c246af886f11622a8418a82e18c9a4bea14cd1fd1c662a84584831106420fcc35b4295824204f449c89da82432c2c09084db15e9048657a8b0b052a030c4c6848515421d24112851d10da229c7c8886f10920d7c29f84530252194492981210f36132c35d86bd108e117c2b08302852b04f44ed898d044a0a54188832f06422c24559923515e90a5609e89db025e26341128155204e2bd403a924b10e23dec07c80dd1dd104f614c82e102c604f414c8b0305c22c24914886b1f5e263411182951c662c2c1ed8af51df61d9c559866b0e5a057c186825308d10f6e1708b0907b30c6455043438b5e2c2a170caf505322c0c11182950b5e2c2c22d90571eb90a66170867d0d360b842dd829885c30a5414c8dc316021d6c571843d15d60fc44c68af50f322c2c584864905c22acc34491590cc63cba170c221214a049c550429995a6263422c898d0106088457a8ae307260f6c07c85a10f1a1e7c40e83d90756441455990dd0d720c446b18b08852b0a64061829516162a841af816306e6123214cc0c31542048c14a8b0b06be106c118875b02c61f541b5829915660c4c056429995421a240af8f251ce61054129829b041a0d0c30182171512037413582991ac61f7458487e906320b82234c6291511106e5818af501860a5458587a710de1e7c4248aa10546494c55984491bf90a56550829506262acc1888f2506322c243aa826b1f6d0a560b180ad065a058c05680c3052a2c0c57a812304362c24630864d24de0c7c55942958186048c0b181370836058c2348ab3062602b409b80c302460d5c571847708ea10f414a8aeb131a0a3c580447795a6263406b827701060fec626446988d20d5c18f87d488d3058c09b80c30246106e2468ae315ea030c4c6841b01ae1c3c93d8d93179e1934584441b931a2b8c06b83fb14ea334209ccb0b0e92089428984c515c61404831886f0f3e04e44ed845b16123bec5598aa10c921d241128319024e198c20d8c5f108e36dc20e813f19460c7c685445b954240441518ac315660d8c9af4139844a13143a4906310da229c09c8b0926b205e41ab8aa115861b046be4139844a04e4550445981c62a2209cc12f04524b0c8088ab315860c8409c910088a70d7c14643fb818e2b8a1dcc3b91529047602a811c87ef15441fb82d507f5113e5928aa2847b2be42f58ada82cb05940bb8045047a4df4138903a847b32440b2c2310eb6148c3ea905b0faa1fcca1b82310eb6148c138827308a64c140b2845b047a1acc22c8799089e3adc56a800f1d7a369222dcd2104b624d222cc6b3206e109c9ce8b82847b08f4387845a82cb114c982827304621d6c291823d0faa059422c845ba0064e2c2bd84579ff61ad20b2c453260a08c43ad85230faa1c3c22c4115822a0592229cda7087a09cc13882310eb6148c3ea94370fe609141f684570d6611640178453095613d4822844e88b309cc35984591b5a360222cc9d10fe626f4061879915b64e7409385f688af17649cf4453891e0522227c9d507c3121c62b4259843a031412c42278daa2a020f5c12f044e07aa0d0c2290342436c0ea81ea836f402481d81b686c318a48498296851b1d2441488d0840324b4100900a819f033c39383f4805f34b46658cff1ea200ba103c6631d4107d662881f483ab075409780491652085465141f788863d0c22341f598b2327c65c41cb803e33ca0d7cef51e7e1462098c2c90cc504be19581af040e089c09785f5012e4bf413f842d234a14dca1383ec825f06bc103812f026205dc11381cb145207d40fb92fd04fe09b6832842c83eb04bc0988227039628a40bb81f503ef025c22941f586c6078c0d7893907c2198c103812f044e4bf476d827f223610b48d281f70a860fb42278360835f24e41f08663040e04bc0988227069a42f46d385370a7214ec0d781e303960d8c1368a2918c60a3413892fd20763b6c05c844f11963b541b041afa17a14ec29b8da7069a24e4103812f02ee089c2fa837d04e23b6c239873307da3f340f681f5085e06ba222caa1153e25e41268a7687c337349ac81cb0eb2081c097813102ee089c520817107c228a42228453a43635b2228c579284d11160e58e171a6110b670b92d904c1106e92d84db0ece1c9c65343cb844e06220fbc3cf1db607da103c939083616ec04b8279025e09cc97e85a102ee)) (q (ReplayFast.packedGroup 6 0x1c3c06a86670c66048e78085f6823b16ec01d8137088e09e48a8905b2825000e0018513003b16ec22340038b76048c2239437003a000c2dd8440800716c407f86a50076005c4e89389023a04642188002823b00ec387938913a203fc13c84ff027a29642188934803b16ec07f869f0d4a00ec2b692db028e454411580d520b6074c0f2811d002e007208ed18522b224d200ec2730b76461413d805504f21a7c13583090b6203fc01d811d0482007421b9429179a085a08ed1850d3e1a942b683b525ea047410b93bf037624d2091c12304f21f520bcc279001d048e4ec803b84e609e4517812302f2064401d92a48323048c0bc819126ee1b2452c419182f2048c00b840f2062111a0bcc27b024609ac6a991d31ad216c434f86a504f240ec804812f002e15b411685f500120dac368942d161d048e1f28179024609e42dd827b1ee2436411684730b6603fc09780170ada40cc05b8d19032206f20e5c3c9152906f609783cf037a396406d8394837b04bc80193dd09fd064608c9003097a147c1be41798b76198c09185bb04f61de46b4827908e6005c2b685b30da23dc486c903b01fe08b409790210eaa391c80184bf05ee18bc9be93fd00264aac1ae416b825e212c7ac412384f2323202fc7010cc500f601e8d4e8077005c37c803b0c1a1102012c1bd024200944ea817900da04dc579812314964c4c4358faf065a49946c0831314a6017c5404123804a04840bc89d5059606f40918af3026e4994036832d150236043a789d50d1a0dc430480e3265a1f8445186291fda017c30e86f10b02171c2ab858703963f040b5819103260a242d68fb10fa5072e5af83131691017e2a586090eb218a4129900d00be082c1be80d50b6e4dfa091c179004a04dc0de812113aa0b2c03681cb14d22d2c091832d1b020c4c5b083d31e4a2e041298a81010646220e5c17901862a040e58179004a04dc0de89d500da2a640918d8906b2247c49180411579072e0de802513aa05e40e5836515322be403d83d31595072e09b80c303960c8c97641cb93aa072c036874f06ae064c45c8ada83972cac5aa812306260cb46c041bd950205e4090806d12de26ac1468ada82f326140128179037a01b4742836306d21d3c1e789d504421a341e98a8106e2182407194190fce4c4c2ab8af9157a2bbc43588710d823ebc0da8f7b0c5219dc15280f8837b0484579417982422bcc03681211d7e498401289d504422a0456580e301063ffa090c12115f22614036874702f204840128adb047a06f421e8dc315d22bc426988a3228906f64ea8acb1502038c245854682f3048457c81cb018504861968025130a27543cc823120420d5c1b284870186086c54080e301ee1e2c7c8821b240606f455e4025804a04840bb80c2824301b49ac8357024205e48fe898515f22af457986c1044a0e7456d4121818600960e5801700da37340908a8106e22be4012890115e61d3c10f8aad130a2bbc55e80e3029a433c0c9841e87bf233420b428d8fca2612090ca8126b24c0c90e84c5065e05946e681cb035a0d5c2438121023e05cc3d58f7b051a24043878a9922360082146c9ad043a42b20e5c06d150226148708ada82ab04dc1704025866250342dd802481230554048819d051a072a046c12f01190f6e112922708c22eaa1eccc950ff10f4e2dd832d26cd0f1632c846e877704bc7c543a9a45604bc51f43438bfa09d406b433583aa1e943e7430d8b0e223a181c3031b7e17f4196941d06190c0e181908c861b0cb418f832b088e08c413783730c8e16ac08b8799026e35bc273430381da36fa043c6db010d0b861af8e4c85972ae41658b1685331d4439093d8804b1d441988de5272616bc012940d0c66197401d860f25be40144668186851b23346e5813b022201320f7d19520124fa20f5c319001d07663ac84568387070c6438c8a83870f4c1eb8e9681ff15b407f83bb0b76471437f9402833b04bc4104183804234520a3c17713a104f636786d31d0504860c391430faa08b41e28e590eb61fcc0b2818702ee04841b28c8d0882073c535801711e227bc0c2814f1f7a13fc36b840109864774232893507ee2a52090cc8d0882061c0e78a6b002e23c44f78177030a053c7de83a90172100421889371ca613fc387914307ee411454c4105821e44f4097813a80db01b409089db15ea04940d68137131a035c1fd8cce80db030c0828b090686030c0828b09154208a43ac806d15fa04844ed814715ea1944093813d06220c4c1be8fbf15660d5c561867f0d822a244c6911d01c60884581917502d62b4a09ec10516120cb40074105818604f4581879916162b8c0c1810509ca2bd20c1c12107b2276a082c0c3027a2c0c3cc8b0b00da2bf4337818309ea06841ab836315422b0c32586c10209060e58080c3027a2c0c3cc8b0b0e8a01b457e812113b619bc5508cdf116e214c1fa8af4827b01b457e866f0242276c0a382230e9a2a8493a8af48273088c8318f9d1cc9048657a8121018605dc581813906c60da45508ac320222c2a09cc12101862b8c0368afd26b22c24337898d02ee2c0c112812f15ea0a6458581390ece4f1c0f581ef0622409c0ce8ffc82432bd44c6806d15fa06b457183fb02422c0c09e8b0b027241dc14681c316020d5c9858ac28243060c5858121131a2b8c0d68a7507f6) (ReplayFast.packedGroup 6 0x377c05942118dea1a9c00782110b5e1c3c9ac81370ea21bd432e874107d2377438580250cb61b6c15c80c30d4e1f549ac8a59139204946da8db30aae110c21283ff1b3e035c7cc8cce842316bc3879359026e1d4437a87410cfa377432d865d04220ae616782cd057235dc4698d5484234bd42d7870f26b2009409b8a9d24ca4b1c54d420f8412083c10881851c9640221dac3cf09720e221d6c67520c506be3a681ae861308741844147824e051a1cfc0792151013610a804c873b07547ac437f88264e2a15ac32f0739090633d8240834313d40d040b181620ad21b7c12f19750d9e19483668597058c165434386520da43aa887286531e6401c4237813624d2065c237019506ee087899e832f06ec40940998e76065a035c04301310136035804c860f335c6ef93ea83830dbc0e042d7843e08744c54289a7924f52089c377041900ee0078419007503b613082891c2d026e04d803881b74c6c1288d5481b311d401c409b86061fca042c1771bb2061201cc5fd01360c0c2238cc5010a38cc06b803900e70ee40528aa28073021422383291d46026c18191d1198a01cc77887d10c8e044c2218039014a03641d68d3f0942341416b87b719a10366181845507e21884467820f0422008418380d8814b34e46814039810a111c194809b060647446628647076a16fc3e88443084a044c51e80ed04ea003c18180db079e0d0c348837f1e163cbc73b80390ab602949a283f8868738ec24340db9d864a5c7a24085888e026c18183291d461f443238113088603b4139826b289a08447198f1120f6035c1a1839f01b6021463183c5090d0e7e181809b0226111c1948ea308861f44719944d042241ec06b834304e6036c2504343877229346994275878e2b92076c0ed088d026e2238573073e000c18185fd276650ec32385f9068609d4386941d013650340768de709760dfc462430f861e099c739441f82860fb220dcca11b0107461b880e303a1075e0eb8dea882b08b419580971db50f363ff93c321e21a843ea43bd879a142c1f6403f8f32035a01ec491007e00f2177c3ff088504b6177907d01ad02ee1608d7080af190405d80d723e207543cc85af04ee105426284f7274e110c80c9363077a3cc40368057025a105c20d89d9160a2ac40938966883701b46308225247e39e44378a79151623bc4e34417953e39e453b4415882a0c0c1b993a501ae07549bc8799082e10ec1de8446882f035c1b9837b0342339220ac0d70f32110a209c5af21e100a60f98dd11191005e00b802883b3005c0ec4091802e0242207c017285d065e00b81968377005c0dd4407802e24ca0acc01702b1068e00b81a28807005c9cb41a5802e0692200c0170b3d0e3e00b838e87f7005c36843f5802e3a6a07dc01701f50fce00b915e87e3005c86f43e9802e3fea1f2c0171f410f6e00b8f7887ab005c30741f1802e07c21ddc0171c4d0ed600b8552874b0d8c7b38fbe83cb079456d4107874a2f3a06acd8501aa041a0cec111008606748b343a987023fbc63f41c383863a4474683d519090e9e521922885d304dc17443a58006358a1cec75922d10e66878866320460a421b3d07d06ce0b2438d4395800609fa040c237010103c60948ada80930124078437d80f2198a02fc05f21e2104a082c05102090c2606290e4860f098c18342f99e4a057c0978dba84bf150c12f866885bf0b7c6c0414386620be42dd814285f3050c22886b28287050c359913b0af20e9c0c341438ade0e940c383e9073105060a081430ed5070633881c081cf15140734233a08a08cc93442f79dd6329a174c0bd1b110a26008892684830c9c987423d85f25042115c26f275908661e7825b1a41079652489d08173486c05c41bd976619fc0019152832343c4331920d080505e604183da82db0eec445416980a223f20adc6312639051e26d865121f61e9a023c0472245041e6ad8df281ab0b4c15d8d7a80c3049c203404782f6010c0bf801725e610cc9fb4029a67e00a4023827e8047051c3ea80610046035409b91bf1b5e01441d48da71bd625ac39a8f5f1b32041a06ac0610046369c03080930046056c00780930faa0ba4262834502d203520adc14715463f141c18f8f0bee109a06ac5a102d901863ea822d0bea05e404b812f20764f9c0c840238046051c3ea8137237e36bc7198deb0e861cd403080d502b6010c0c8cde90889035608f80d50eca3d7c5518a9f12f203cc54789c9044a49ba06acdaf26323b8c704846d1e6e28944b289e3059a3f643048aa309ce113c4fc853d12520f3c03989050af9018601181371bd61cd41148daf237e051c027857104e2459c594815b1b424c647378ab509cd008e87e800f00c213148228023028e05e43ea81bd0b4209ac0c880d4837b008c0b6816980da2a7c4e4897914ee05a49a4419187a24f8a0bccc8d0be9044e0898446828f1acc09ec32d0b7617d207fd045004903564f18965089e1f9c512403b9bc20afc71740038076000c331403b81aa1c3c72c82790076000c07f813d1c66035c9c48f550bb503562d082790076000c09e86410faa003c810821900da494437e80d4827b09e42b6800304d6005c89a90f10d0504762f584df20e103564bb8a87261a2a2a00ec2bb1aed000e001827304f616ec07f82790ada04740bc8d1d003a009472c87d526ae)))) (q (q (q (ReplayFast.packedGroup 6 0x34da023c0e51ada034c0bf809b008e4c0c8188441086603ec978866302323cdc56d404781ca35b406992f10882011c2198236808f03946b68271045e05dc048817f04f605d40428441086e208408892f101360374069807501862b6c02384ff0db603a435992d30a7a4c64704941b235a265c5a08b2f1546170410e906e81d313fc00f80170dea1c3c1cc8355118903960bf875b041e40b2023cd6d008e110439980fb0a3e12fa023cd6d039a08bc535827104f64834220804701f6130c39c90150bfa198c2bf82690801033e0f785910b321ad203ec5b10cf61ad203bc60901c60dc4112923f279650643f3828910d621dc03b807d1f5e3fb431485c7013e0394051c0a3019e0cf2072c1ff03ba33840a087cc819f038c06740c180b60302067c193031e0d82060c5c7013e00b404482490eee1dec7e487b9103209f485b40b38026065a058c0dd279502b64a7821b015a263c18f897b12f20514338806d0e9649d2056c94f035a04dc4bc837305c200644c84079a4d20ee2033c0110036235c11783da809f4b4c3918e088097005c0ac403384ee31ba00cc01700320c0c37787211bf1006600b809b0531005e00180330cba012c9bf8017065a05c473a4017865a006400b86cb1cb2196c32e940d03b20bbc25d4017a6fe012c3a8804f214e00440098015065a405400b404f865a013c019804b007a026c63a801918e64dfc8be80250d1a503400792f51aae3c0470c831c80a736d46aa88951ad5013e2d78137009e1ce4705404f809600cc2d7813706620e5400c9303007223343a8871900f2412499f404b8cba3e0c0198019004a0054029804f0096019c386822b0cfa1a848ee81871c323d544e840678096013c00c85af037100ce019827700cd00ce0018277231e196c32e919f0cfe006404d90cb07d2503480a80250b5e1d440198097026e0d941ba93f50bbe02c49328cd71de500ce27480198066019c13c873d00321c3c2d78e0b026e49946c440678006326a019c6f514b21d446ee865d00661d0433d8e950e1600cc37a86a714b21d443a0867d00ce006438785af072a369c4a383ed015a1e4c22184f3029102b6687884d072d019e32e86f50ea21d041f4867d1bba00cc00c85af0e1e450c385809700ce450c1cb844301ae343c279852108221012033c43d09fa0e5c06b83ff1a1d00ce00c86f50e1e16bc3a8844107ca29649ab87410cfa00cc9ac82e880670ed41c48067192d006600c865b0cba08441ea92730881006600c865d0cb608441ea84f325c6033c0128033024e16bc09b870b0e1e1d4434680ad04f20c9c6da8db31b3e155c1c285c508820f3c29080b3022a396c6bb8da904ca08ec31693871ac902b632d865d042200641ea873d22ea110200cc117019e0d641088019006616bc1658025024e180c26286410d1a03a4060851710de212405684828183006410880cf00660d640748025024e196c32e83d50e1e03dc07c8ab101824b740728ac081f30c4c6cb40f781c60dc42d782cb0422180c387879d0f423ebc7bd82970c5203dc14082530362039406081dd028a2d5a074c5af05962a1c01281270cb619741ea86030e7a1bd438784c50c821d4436d851710de1e7c42482a3090629e4060861125ba16fc0728b1b0e9e319c10084f902f2031495440c18646508480640ad81c6145c4388f7b10d63ebc31493d51c360304062830d0fe201b200cc65b0cba08441ea8983006616bc16580cf0422180c262801912fa0db41ac897512d225cc07c851701d21d3c19b887721823f040ff83ab12e225b419192cc8033084437a870b0e1e03942eb80ad003103e6165896907b225ca056c5af065a02b4810883104160902072c6f50e1e196c6f3834f203a0ab41918209190100ce067865b0cba08441ea8603098a00942d786410db600cc4ad894d12a225644b1835901d2255c07289611572145c3a78c6710d6211c7d7882f0ff2189c21540e592b216bc4ad81370e1e13cc4e883491bae257a019c70f117a196c32e821107aa180c26285af0d1a00cc4e089c3136a26fc112874f269239e43f380e302cd00ce067865b0cba08441ea870f06b200cc50988eb11da27945038041142900ce10e80cf06b2009409482110b5e04dc301870b0e1e131432086db01ca04944f48a23027a145c437886b10e221247d7882f1ef6120c3fc906b085603e41848627006636f2092c9c7098a0844301868d13b2039410e818c819f196c32e821107aa180c26285af0d1a033c4db895313ee27844f8821d01c604944fa818d8e9e1fb49a48e7902cf319c8608557111104964a984f313a227cc184906d2189033e2d780cf0185045e2d780c2819f16bc09b865b0cba08441ea8025024a033c221899909e6265c9718dd71339033e10d8025024a196c32e821107aa13140b384f3022e038c0678b45166e06540629069037d033e32e865b04220f54012812509e6045c15980e306e2086c39e86f50e1e13142d78641031a2cf406783b901ed033e0ca821b024a1e343c4884f109220bc42b81dd09023974067813f08920eac24c8b3a831b0a3c18487890f163ebc7c88fed037e0a040c6819306a62cb2159cb4716820a3c5a9416780da009409285af026e13141968d81153e086c09285170e9e080443b84f902ce06c40e88a76822f2c54589828f162102ce08b82b32382) (ReplayFast.packedGroup 6 0x561968e59037a1f547288107004e4e2400191530cf20054812876507ee17dc9ce8024802b3964196875b000616ec22080090b6e101c3ea9389020e03fc0f1802700ce13fc9a3911880133964013832d04621d6c13d86b30d6a18bc9cc807d037a1f54728921d020e0484029843d0982002450b91dd006a078c0918f3a8013005400f91e9077600240c2405382423964013832d0d661d6c35a862f2732326c11881bd0faa3944083830700de416c79d85f71e0250446ef92d6806b31d4359868d1042285c00780351e763c049d58b33063a480c6cd4027804e44a419580271cb214843a980730dea417c029802b08e6025c2388edb00060ef2039c0271cb214843cc807925e2014421e813500e601e60138e5909e614843cc81671f8e04dc21e8097198a3f64202916f1db640ec231823715b6072c98c4073804e1e648a18fc70805014e8948026807f3a6449a403381ae332a013ce5900660bf403f8053006601cc72c802704f64e240b8809b09e61d4c3cc90452582117401f8ccb13a2315c0b2807880ff00cc03980531cb2009c9c48171013613cc29087530f321ce439e817d208a5104a078e5f179e3a6403f8ccb029101ce0198e59004e09ec0b887990faa275490e83e080a71e640b89264806709e4013c1711cb213cc3a9879900e600cc0f280bd00a6450c1d080bf1f524d5c29d8011002a119c36180bd275e026c1d582b702ba16a40138f4080a705c40398799006602f40f280a5007e08dc72c8277043100ce72c809b00e600fc019869d01ca02fc0818da88067396404d8073014a00fc220842509e61b6c6d98db50066333c2ab92b104de014c7cc82a71b3d02960b880a5009e02d45518d811cb21e643ea8165243a09d43878251197d02d60b880a51cb20bf405a40a59cb2013c3cc81e512b605743ea921d018e1c3c052407382ea1f540ba8e590e1e013c21e85210ea61e640b28365243a01cc56783f682eb0dcc6c5817101361e640ba809b01ae4994072417182f2025c0bc8a331cb211040bc827b04e2450c12781710e121c3c27985210ea61e64a20904515b605fc0c2804f02a615dc0ed91bb07ee2a8c525899b018a02920bfc373049d05e60bc824e82e305c4138826f030d05c60b88e590232093c387921d02f243fc11b8adb04662a520bcc373030d05d672c804702321bbc0ef4171a286159a0b3c799005604da0aec9c5154500860108c7882b3085411e4151883609d466641498f3236b41684141825240fa092c3f7081a14d207dc1a306a902d620d8db28167469444d40ad8e060eda034c069008e02b2034c36906861d5411483290dde388c03480b52556079c1b78dae815b0ca41b490cb274a0d0c3aa822919ca02d40f6406986520da43aa83430dde4f0a02fc0c10715011e38080170c8204643188003008e14843cc80690622017c05980c3065609dc6c580ad032204dc3329265018a10bc2aa80fb189902ce02384f30e021c3c1e6406985fa011e02384470886000c380801721e2243405982770f25011e387805f008e1c046f593dd0706111c1f58443085e1c2c0ae8111026e499434e405f8232005c02f40478e02011c2218447002e0464a0186f514ba43c405982690f25011e00b90f102320f8c3808e1f0dea2974290804700d20c1413041198862046417940b38af23e340f880b2823313cc221411581c60884101411180da2b8453f8981122e01dc4e840fb997e334c2978cc8815b02b44c240f9a4be2b9207bc4e1052903a632682c281cb333c3548db481a7035c69b40cf9d6237c476789051a0d0246121800e808f387c83c9365042d00ae195800880430aec0e140098882011c7ba811f045e05dc0b1903b031240240db8151010a030c004802b271245ac0488757260606ec26280cf01a62d645be89a3043a1eb45b4800327da236c21d8351218e09cc75b802081a73aa4644800328360afc139838c819f1a348b5809b16822cbc5a18ea9038e000c2f393ed0876431c13981b3063a4892048d16b0136398c8e0809116822cbc91081c68123354c2d0809100da2d645be8b7b27e20d7c18a9037055102468b58ea904e60812015c00902ee02140618047036e4024117818908823dd49788adb00561d5c0dd80cf0d6a4054690857700da2df44d18b2f0e8e08741ad8b69016e0d52015c663173e1e5c5ac8b7b165e0c547644009810a08bc023818902a240ec00481b71eea05dc906903125e23d646e593e70f8200ac02780d315b614f411f8eb6809f005c359402b8ea61b6c015801725ed00ae015801315b6026c22093191c12013c2df84090aee1ac473191c128362a52042c22f008e40ec00481b71eea05dc0428757028606ec048920d002e3d649f387c1004a14f498c8e0928360ee2048c22f008e3dd40428757019e050c81d8009013605dc7ac80911a42482481b8d36812302143ab80910a9214ec0018406812308bc0238177010a4c0c27f8f750eae033c220902522320fca042d2f1045e011c81d8009036e3dd40bb80850ea648347ac8dcb0026024411b40d3a00617d2048d2ab25661022042ce59045e011c0c4903b001206dc7ba80850a3e026c22081650faa400ca1b8237209e10c47549225038e4b5ca0d85f6810b147c1178047207600240db844102ee05943ea8357200650dc11b843125ae3adc04d81831666)) (q (ReplayFast.packedGroup 6 0x1fa463385e3150629e447f88fb02be0c7c3dc830b0f760a6c8d482e3024e2a0200dc01b1501001e0618a7f00da1d2406088d1000e038406f80c5225e138c27c8453044a0e6c436882d10de213c2f5811d12520bdc211842100821ca430288c708fa201440786251f963dfc41d877f0c8621a41fe80890b6a0bb492a41039bd200d2080c2250446253a06dc0db001d00860108c8e805700ac22340ff95b62b848108fa318c213741ab89eb157503f601a8ab505ce00e403680331b5a0c640fa8d3b131e2a2c58282a52626182479e40f7869618f207ac919022103a6192866881cb0cac1e785f481ab0aec74f40d3960a08944c740d184a20b7a060c22501ed02fe3ba931280bb0d9400c40598492016402e8100816b31ac1eb8da28157106401a40a58012111a051c027088d027e023910081270b4c6c4405780ae425c973407f8d66326c0ad4079804e002433140738a6e15042c985970b3607640d44067808e46e202bc3f70069012619a8035069a05ac6ac87cf282638cc1ce810f0cc63d7a023c04706c6035a023c0d7033e011c18f837b25d247c496b9281259d011e06b819f1f7e1ccc1a991e701ae067c7df873306a6200c39a83a51d0a011c02b80ab1fc20ab401a91c30092352c092405781ae067c7df873306a6200c2a483a50cd2035c0cf8fbf0e660d4c4018e85008e470c0498034808f009c3aa83650d9a00e4096871480830f5c07a403393a2008e0368023006601044ec40338066008c2f589d9004e277a019c74b129e00cc0118047138242c44f34047804e17f44a78033018e034a019c02313b200cc020c00913b900ce01189d9004e277c01987d50342271c18f89d70c12151c4e586bf113e0002019c0350046276401389df0c960d5c01189d9004e277c2f5874706c6271c4e680fd0a8d008e4a788e111ca008c112874f138e182491889df06d20d0c4eb84c90ee60eb44e64023929e031c01185eb13be030c27082eb10da3e4401989dd13aa006c01a4033818600641ab926502e5008e289894f01ae031c01c80c309c20bac436882d084610841c883ef1269006e326868d0046010402b801b00ce119402382bd0f5e081a00dc05700821d34326868d006625744aa89651dea22dc45688530fd63c84889895f0536006c85d40338c9a01cc01989cb10de0c54458893080e70104346846b0146015a033c05700461a3418f811f1c66003c33193cd1b4e4c6a02bd26500450106037864d0082015c4a689c3262621bc45880671bfa26e202bc04100f2027c1878023023e01fc0208079013e01cc051866b092a062c02b8e3281471ebc35b89d080e7008c08f864d1d4203a416390bb0f5e144c01c883510de22c403392fb00e60da46d38dfa813f37f415882af0d024e8203cc07f0a2600e483e82c91ab9010603f804100f20d9c16e907c80f301fc02084490686027c112807914422824263926721d2146204fc74d12ae257c0cc84c70d8a129c42b8f1880f31ebc3a6864d044a4c349898ad70b4e168c437886b10e221244588857113e019c97d80790e4e1cb433684c7094e128c30e847f24ce07f42e288e9075244b2020c07f004601bc326894d1386237446f931310de22c403389b90082233c187404186ca0104113407f8c9a144c4a7803310de22c403381f7139500ce11293132496289a011c94f0c9a01fc112851910de22c4033809f140200cc424848108921a343318db7026e3d240f18dfd013e089403f868d0066198c32680231431027e04f864d0d1a00cc331851300723d3c2f589d0813f193403f82250a3221bc4248481089222c4033868d0066198c6db8137140a3d240f18dfd143a008e0d78311004501fe01984db13bd00ce01984d913a101e67198343063e27fa019c51300721d34326851510de2124458848300ce0e440198db7026e1ebc97d804700e71a642d0868d140211ac8ad875506d238cc4fd826f1c46099c1e1821280671a34326874d0a2a21bc4248483090211241c88032808f0c7c00740338a2600e44e88073026e00cc0238db080e727443d782c90a1a01cc03480390d1e332c38789471cb501ce4e890f1007236bc204893503c20cd4755406f8e9a04a426e868d0c9a06b409b8db70cc6087c42383811abe21b47c88ff300da1d344a7821f139a271c47083650759019e18a893080a71d2c9c78fd522c500d601a8009004e03cc33185fd0bee3d3a01aca9914ee014c54f8035098e019c06183431539019e54f803509b62a9201ac053153e01b43a7806715461fbc43588711f5e227c0618979044a3fb48b18035050217dc868834315221dcc54e406780a625e40368609153e08948308e79269221ac43887ed20e6227c2ab806d0c123ebc314805b1fda171c11c87f7005a045c3ac8a9f0e9e030c4838aa50a8e0cb48ef80251bd607a41ab833e806b240c4838979153e01b47e9886b0fee3ebc01a834514ee105c1e785a30b4e18247f69419269218a403b80c080a706b454f84dd00da25e41dc8416806b01b454985a906890096314805b013e00b4051401fa37e448a00dc36326b5002619681650011005678091dd24d100263ad832d046239643ea868d004e487472881bd00fa002400a86b5202a09fc35980b30c5e4cfc7a5842d0022006c0e98cf920b63e340688d2107da31d475b903718ae003c67780d50639) (ReplayFast.packedGroup 6 0x25c00285bb001a06740538043009e02643468035001e09a482d808f034a1d649bf81bb000e0004189803505760b3400283cf00da00545578ab70c123f9c0f9400d800a025c00285bb04d2025400683d326fe0582006c0050b761a3401a800f05a603641e7800c802b3a4467d80371c810036006869d03e500366638d95006e3582002c00d000a0052006c277006a0054021800d001e44ec02c400d84ee17d402b8015003e09ec134827700c2026c029807902f604bc021803500ea01b409d8dcb02da4b84331815701ba028436d800f075e003415d93cb03e643bc74f4061802a010c13b816d0155015e00a826900c609dc04c900d003e09ec02786b31ad204bc9ac836b0086022c03580fb2716414200ac277006a015c01a805d006a017c03080c9048a23c40e7822d1f7a06140a78015014a09ec6c7803280c3029413d826906ee003c8f4803504860b4c55a8d9b1e4a4edc2ca820d2845017e068803480bb00ec6c082d91d4901660b6941a80af003c8b8825080a70214223400d806a003c15d8cfb1d260034730403b859a024a019c2451c6e3352017c74b0c124b92011c0231b1100b601682d91bed00b605d8d8880470b1c71f401b80021d54019822d12720cac20a80970046093c7d1877900764fbc000803306563e8c04b87790eaa08b449c84150046093c00d8039007609cc122802d000e060484b902f029e014c0178cd7018601b401a805700b20a34579405981ae04a40a888f8805f030c01c8e130232015c06b802e80af00d407880fe80a71c3c1db86f723ba251c96284bf08620d7201dc03b205e015c1db878f072900ee01a911b00760edc1238394805b24e41ef80352712369c13f929b237202b401d400180660004011c0b326b10006036801b0002008a012c12f013d008e5828097065600d43bc8ab1062a003a000c0010666001c1e7802301c608949898289017e4f2ca0c886b0b8e34f40168faf0fae0e2c3be91ec8047025c1958779001e0ebc01a4001800e182420a801b079e0dc4000874f00462b1c57f893b161a24fc4c8866f01c608949898289017e4f2c4358283005a06d402c833b02960772011c007003600043a78609082a0f3c1b8802512162afc487897d158a4c4c0718225051219bc4359231283206d436f8022804b001c0378097082a0cac02980c31a021b043a78609004a0894069897b0f8e0702012c3cb027e1d3c3049231215621ac43b8faf03d201740718289017e4d240e88239050a2464012405d8782263a029c0f3221d000604b8779082a2b04583898b1562038c36087470c120f3c1b88b05125624bc57d8b63038200044298801106e1f7c44f838b1fda151c579825704aa0a1432481f921220bc414184cf0b4e113485c8d248047038c30490610fda4d2443585570b463ebc3fb805f1fd9006e00d802304620cac20a916f012e1f54646816500a6226c1368d4480a7014c19587d5012e40ec239916f087a05dc01385b90b660dac118875b208e0fea029c32b0faa11cc0b2916f02ee035c3ad8231068e02dc7a583eb046d006e3ad8009004e0f3c00389d102ee40b421e80c3098a3acc0368ae713022b9407c8ad9065610548b780970c1208740b28add155201e4125866f029a34ac01a864b00a60f242f38df50d8e0bd2003ca7f00ba006c00380c5006a011c118875b004605dc195916f012e10f43ea816520760d5c03c90470306031c4bb405d800e009c54681630036001c062803504621d6c00480271502198c03081371b5e46fc1b18fbf087a0c7c0778a2d208e0a2a00dc05d000e00d40048027003601b453e8a8d138e16a4325832b1502198c7648489062a09ec3bc8a7880bb001c0048a8a80372a04003800900da29f4545874b01c1001e00380c506ca2a34543801b00ba031400382b51506373453c836301864494437884f05e211241b28a8121ae037a02ec05d138d02ce2dd8dcd109a025c059841e80bb03140038047006a0d8c199801b065a0d5c54382cb020e2a041e781630e9200d426d81270f4e19440a393b1026e36044379115108e0c4c3f486bb199e31fc482880505ca1f8c155400781822a1c02e8007006a3a140618155138d041e03d8a7c81bf2a0c83b8a8481832a1c02e9359000d0176062801b00ba2a3200dca870036030458e40c594f6037c08880c500122a1c0838a8c818b29ec06f89c702220314543806d151a25dc0bb80c304b229fa062c01b018904464e380271272093c061803506ae2a1c03681930e9e050454040df823e037c088811d16462c7c01a812116320c7c04487d482430474591899304422c843a581450ce249d4540411f8222009c543411d80122a1a088c06d01820cb4289803901be29ec3a78a8d0096045c26281390069037e53d80df150e041e01a90111501037e03680091516037c2f58a7e81c325dc2d4808302de00d206fca810db61924004809b248503160038b228183006c545408986e601060f580348037001c546803500360c64007831f0389006e020801b1272030a037c0970ef10106020832b27ba3e8c1ab8a81208229ea020c06f1501001e4bb8a8b000e0104044806c816301d49e54089811204bc04f8a7b14f207ec01a4089825e054c604807501623ba2020c22500da00d4325801b24520c6432786610e2e3be443783a70b4e168c335872d0cda))) (q (q (ReplayFast.packedGroup 6 0x76190832f004a0efa00bc005001a0cac09b80bd1aa9005618f940a802349ac45a9000801b09dc1bc800d0022005c0118021003e007401a800d06e600440ea801480430f741d9401d8c6a056421c4017801a00440ea826f06f60de41b980351ade0c7c04f8db8802309bc1b9800d011a00d41bc80a90022005c133801d065a04c4002837f03660f3c33186db068641f48b2829100d2339c01080291c59008e0048e8a803b44040cd89491cb5005e1b9800d011a00d41bc80a906f6007400b810f11ea0c7c07b4017802e00d2008c00506e6003401a8dfb004615e482f80111fb9008e1b9808d06f202a400e91bf00a225ac800401da202066c6b7831f055d00561378e5a801b035c195831f065a0dec1bc837304de00d4011802d1b7206ac006801d1ab9003600580311cb2005401f800c805b0cac661802d24d5008e01a826f06e60cac01140318392030a011c1371cb500860028c771c1a383c6e28ce31c0e376c70283870c5a0424065401da822007450b401f9cde110a00ece6f1bbd00361d880c2801737ec002c03500160914006801d006e00d4006801d0066026c024800b000a0914011801f00060e5401080d5019d008e1ba8035001a0074019800b000a09149c4827f007600c200ec00d006a008c122800d000a168413f855d006a0dd401e8021003a012400f807900e6010c3bc937f20b603f40074043885a03b201ec375006a002c00e801f007715e489d80730036058c89e80ed021a042a01bcf5f000600da019c00b048a0fdc00180328043002c0028245079e01c401040379dce0b341608e808063002ca0d847a8047002c00782cd05763a2200fc00b0831007600581a7003a003a006c0350016001413c8267003e0dcc7a38035001600dc92e8303048a31d401a803d001a0cd41228c750c8200d401d80311ec21f0c3c287bb1f0e3f24003800b00861b1c143851119c2008c160829f053a0a846868ed90102250c76980b71cd5008e7438cfb022a0ce404e81b101990036320803500160034011804380b60c6c1d181271fbd00f60058005192e0f5c1608e8e806f417c01b403b801639241608e42806f00d400582451cb5008e005802305b20a4a011c00b0045007e01a800b048a005e1b990008017005c01a80490016017400b804706f20dec18f8db88017005c024800b006a4e24002824506ea0dcc1bb889b1ec64dfc85f80da802f005c00f803500164e24002824506ea0dcc1bb889b1ec603443bc825d05fe01440878169026625ac1fa8d7f01d62b3a00bc635002e002a016c5790021005e9cc80172199007e0058105006a09149354015887a147c823401382c600da008d135003220fa005c03500260c0c008802d00160054087839d003e1d946b4853d1dc64b4c16d89051e1500560168013006a004400a8635003e47041bc832d21e2198c057839e802b153c87e400b802609e401a8011000a325c16d87970c6a00ec002801304f200d40088c9705b61e5c12282d91a420c0c65a83cf005a31d401e8f610f763dfc0058765142e3bcc026825b2822421c290929901ce02d46c6400b80260c0c122827918ea00140088c97007a3d843de8fb10f7e3fac3dd8f87006a0b6c3cb82d91a4232d401682670622001c17382fb064e005404390f10cc60e4c292872323620f8c30485292072002c9498850805b004c181824504f231d41338035000e0a6c0028235005a010c02982db003e1d946b48335233a3d847ef87bb1a463c0c78a8ca51caa3e1c1438ce10d8e144402d812b0229014e021802d00260c0c0088245066a10a2021c02d002609e401a800700220a6c002831f06f20cb4195804305b2153c50b8b6722fa504402381e71bbe39bc7ef8ad5154e030c4bf89cf198e06c408a4043806a004c1818011048a49ac8be8047085100b60098303048a09e463a80350022001464b8cb505b60b643cb8635005a00ee6b480e9064e04c409b402d800a3484122803d1ec21f0c4068d91079e001491991f70169007e18f8012802b36546b08ce118d1004e00a8011000a09146f58e85045238cc3998013005a0e545b98d6923860bfc8988cf6802b0054008801f1ad200b201bc01b0be900b61228102803f00540028779026d0056008801380ba00d2008c373002a0014122801f005a09ac408816d0022004c01b8377007619a488d8a2d18b604dc0b1801a807700540b6801307a2026c08780050ef204dc82d836314be396471e840b126a03d201bc34122720a42016c015048a001413f802d00ca0fb412f816d06ee09843bc92a105fe075c09b402d803e0df400a8245000a09fc12f801f005a05b400882610ef22b5404489ce805b00d4002879705aa003a00fc015021e007c00193ed005a0ddc96b402d8006152a00fc0150d664dfc6b4401586e6005400282450006007c13f806726fe0df200fc37706ea00141228055002a000c0c386350f460e547b1937f05fe0c0489a8217005a046c6ef8e6f003d00b6089838f2499007e00284cd1a42024200ac37300bd001613b8004801b09140164005806a003c006803b009200140078035001a0b348a180d9079e0914214400d800a0f9c00f80a7001a00d4002800f04d209ec00d8319006e506c8018035001e0aec06c83cf002a3d540f94037808605b200fc00f006a094400682d305760df46bb400d800a) (ReplayFast.packedGroup 4 0x2e01a8015007204f4006941301860d7c9ac8007001609c46d38c970039002e01a8015007204f4006941301860d7c0054015800e008c36d8001002a0dcc0178031844201b43049231004100be0208b048057001c03680350056003c016c3191609008e00a837506e600b4138803504e6369c0118779005e00146488045201206247b8843f086a413c73d8049081e50ac05c402f95a22b549da8aa6805b001c071801506e601b401a802b160a2b4432587db1dba00bc1298afb0ce23c94558402b81c600aa011c01500da001c00fc023003a1f9c00f8d78805702c4126401586e6005413983770db601fa00ec06d0c12007200ac6db088e00540b18000802b0dcc22385bb06ee1b6c04c937f062e0dcc1ba80070002038c014827f01da0052014c06d006a01d4007831327962ac2012c3730d6609ec0158186803b2b444888913139e040400e402380da2b444ec82c5160900860b180f4803f0884041806d0c12007c4c59239131d007e036860901c64f2c8378b04800b00141388d20803b48c403b40198606005e13c800c800b001470a4015800a3e9a008c0051c5d003613b800d014609bc196801506e600d40728663000a004463d401584de00341b98015004e006418f832b28150056196800d002e007400a8005001a3a2c5c290371c71)) (q (ReplayFast.packedGroup 3 0x44c5803512fe01ec4a7822d056a050c9ac81ef000a000c012400d931e192c003898b00da25fc03d8d2723d63b744a782d7075e261c17c80c2800300d42238039002e001c00d8001001a369c01782630442038c0368609079e003c010928b28324f2c1448319062610742f482a51c9d00360008447003600e400b802a801738cc0614001888e006c01c8017000200d42dd937f009e2adc189800e800300d40058039002e003436d80070002003c018802c801b002c00a8039000e005c009801f00d9002e01c8015027a00343ac800b2826030c9ac86db006a001c00080e305c2235c04c8cc526fe4cfc8bc802904fd) (ReplayFast.packedGroup 2 0x6400081650012009c33180f30021000601c80170002262c0368035000e000c4c781eb003625fc0028d2713220b5c0054005806a0004006800380da001c3048001131600e400280031322013c02581170b4213143fa4005803616ec0b1937f1062003a001c75900fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28549 : (runProg 6 (evenMask 217) (s28549,get4 s28549 0) p28549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h84 h86 h88 h90 h96 h102 h104 h106 h108
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s28549 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z735 15),(R Z4988 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1912,Z6219,Z1912,Z1912⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7247,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z156,Z3773,Z156,Z156⟩,⟨Z1023,(R (R (R (R Z5320 u22 22) u86 86) u87 87) u106 106),Z1023,Z1023⟩,⟨(R Z2159 u44 44),(R (R Z6774 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3056 127),Z7575,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4256 u22 22) u86 86) u87 87),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1382,(R (R (R Z5409 u22 22) u86 86) u120 120),Z1382,Z1382⟩,⟨(R (R Z2400 u102 102) u106 106),Z6974,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3215,Z7756,Z3215,Z3215⟩⟩,⟨⟨Z612,(R (R (R (R Z4790 u22 22) u72 72) u86 86) u102 102),Z612,Z612⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5770 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,(R (R Z7113 u44 44) u108 108),Z2594,Z2594⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),(R Z5048 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1948 u40 40),(R (R Z6551 u44 44) u108 108),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7270,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z3830,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1239,(R (R (R (R Z5337 u22 22) u86 86) u90 90) u120 120),Z1239,Z1239⟩,⟨Z2304,Z6845,Z2304,Z2304⟩,⟨Z3101,(R (R Z7626 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨Z465,(R (R (R Z4286 u22 22) u86 86) u106 106),Z465,Z465⟩,⟨(R u96 Z1426 96),(R (R Z5507 u87 87) u120 120),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u104 Z2495 104),Z6999,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3233 63),(R (R Z7789 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4836 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5801 u102 102) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2647,Z7148,Z2647,Z2647⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3703,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5086 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R Z6675 u44 44) u108 108),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨Z2965,Z7322,Z2965,Z2965⟩⟩,⟨⟨Z258,Z3876,Z258,Z258⟩,⟨Z1293,(R (R Z5359 u22 22) u86 86),Z1293,Z1293⟩,⟨Z2345,Z6886,Z2345,Z2345⟩,⟨(R u63 Z3128 63),(R (R Z7673 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4312 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1478,(R (R (R Z5556 u90 90) u102 102) u120 120),Z1478,Z1478⟩,⟨(R u113 Z2530 113),Z7034,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7840,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z694,Z4917,Z694,Z694⟩,⟨Z1798,(R Z5838 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2701 49),Z7173,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3745,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z969 u87 87),(R Z5163 u102 102),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2130 u106 106),Z6733,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3013 u90 90),Z7413,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4057 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1311,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1311,Z1311⟩,⟨Z2363,Z6906,Z2363,Z2363⟩,⟨Z3194,Z7710,Z3194,Z3194⟩⟩,⟨⟨Z562,(R Z4747 u72 72),Z562,Z562⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z5634 u106 106),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u49 Z2547 49),Z7058,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3319⟩,⟨⟨Z715,(R (R Z4952 u87 87) u90 90),Z715,Z715⟩,⟨(R u104 Z1851 104),Z6063,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2753,(R (R Z7222 u44 44) u108 108),Z2753,Z2753⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3635,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z742 79),(R Z4999 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1922 u102 102),Z6407,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),(R (R Z7252 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z165 u20 20),Z3799,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1048 u22 22),(R (R (R (R Z5324 u22 22) u86 86) u87 87) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2214 u44 44),(R (R Z6813 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3063 127),(R (R Z7583 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4262 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1389 u95 95),(R (R (R Z5415 u22 22) u86 86) u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6980,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3219,(R (R Z7761 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4794 u22 22) u72 72) u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5775,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2609 49),(R (R Z7123 u44 44) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R (R Z5073 u22 22) u86 86) u87 87),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1990,Z6571,Z1990,Z1990⟩,⟨(R u49 Z2927 49),(R (R Z7283 u44 44) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3848,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1260,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1260,Z1260⟩,⟨Z2319,Z6854,Z2319,Z2319⟩,⟨Z3112,Z7643,Z3112,Z3112⟩⟩,⟨⟨Z478,(R (R Z4296 u22 22) u86 86),Z478,Z478⟩,⟨Z1430,(R Z5520 u90 90),Z1430,Z1430⟩,⟨(R u49 Z2514 49),Z7012,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3238 63),(R (R Z7808 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4878 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5807 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2664,(R (R Z7158 u44 44) u108 108),Z2664,Z2664⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z5106 u90 90) u102 102),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2083,Z6695,Z2083,Z2083⟩,⟨Z2977,(R (R Z7348 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R Z270 u22 22),Z3881,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1297,(R (R (R Z5373 u22 22) u86 86) u102 102),Z1297,Z1297⟩,⟨Z2350,Z6892,Z2350,Z2350⟩,⟨(R u127 Z3152 127),(R (R Z7681 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4593 u102 102) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1490,(R (R Z5566 u90 90) u106 106),Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z7040,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),(R (R Z7845 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z702,(R (R (R Z4938 u22 22) u86 86) u90 90),Z702,Z702⟩,⟨Z1814,(R Z5849 u106 106),Z1814,Z1814⟩,⟨(R u49 Z2717 49),Z7186,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5174 u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2135,Z6738,Z2135,Z2135⟩,⟨(R (R Z3017 u90 90) u106 106),Z7433,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4073,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1343,Z1343⟩,⟨Z2367,(R (R Z6912 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3199,(R (R Z7725 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z579,(R (R Z4753 u72 72) u87 87),Z579,Z579⟩,⟨(R u96 Z1542 96),(R Z5663 u102 102),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2551 49),Z7072,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3324⟩,⟨⟨Z719,(R (R Z4963 u87 87) u120 120),Z719,Z719⟩,⟨Z1860,Z6119,Z1860,Z1860⟩,⟨Z2765,Z7227,Z2765,Z2765⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z748 79),(R Z5025 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1931,(R (R Z6475 u44 44) u108 108),Z1931,Z1931⟩,⟨(R (R Z2855 u87 87) u120 120),Z7256,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u84 Z181 84),Z3814,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1075 u87 87),(R (R (R Z5328 u22 22) u86 86) u90 90),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2236 u108 108),Z6820,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,Z7594,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4273 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R (R (R Z5422 u87 87) u90 90) u102 102),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6987 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3223,Z7765,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4798 u22 22) u72 72) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1712,(R Z5790 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2623 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3682,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z5078 u22 22) u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 Z2006 104),Z6595,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2943 113),Z7287,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1283 u90 90),(R (R Z5348 u22 22) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2329,(R (R Z6874 u44 44) u108 108),Z2329,Z2329⟩,⟨(R Z3120 u108 108),Z7649,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z496,(R (R Z4300 u22 22) u86 86),Z496,Z496⟩,⟨(R u84 Z1440 84),(R (R Z5544 u90 90) u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2521 49),Z7026,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3247 63),Z7813,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z679,(R Z4894 u72 72),Z679,Z679⟩,⟨Z1785,(R Z5813 u102 102),Z1785,Z1785⟩,⟨(R u84 Z2682 84),(R (R Z7163 u44 44) u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5112 u90 90) u120 120),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2090,Z6721,Z2090,Z2090⟩,⟨Z2984,Z7358,Z2984,Z2984⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3885,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1301,(R (R Z5378 u22 22) u86 86),Z1301,Z1301⟩,⟨Z2355,Z6897,Z2355,Z2355⟩,⟨(R u127 Z3163 127),Z7686,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4736 u72 72) u87 87),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1496 u95 95),(R Z5577 u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2538 113),Z7044,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3291 127),Z7849,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z706,(R (R (R Z4943 u22 22) u86 86) u102 102),Z706,Z706⟩,⟨Z1821,Z5864,Z1821,Z1821⟩,⟨(R u113 Z2732 113),Z7194,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z5183,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2144,Z6744,Z2144,Z2144⟩,⟨(R u63 Z3025 63),Z7450,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z354,(R (R Z4125 u22 22) u86 86),Z354,Z354⟩,⟨Z1356,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1356,Z1356⟩,⟨Z2371,Z6916,Z2371,Z2371⟩,⟨Z3203,Z7739,Z3203,Z3203⟩⟩,⟨⟨(R Z590 u44 44),(R Z4762 u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5698,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2571 113),Z7097,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3328⟩,⟨⟨Z723,(R Z4971 u90 90),Z723,Z723⟩,⟨Z1873,(R (R Z6151 u44 44) u108 108),Z1873,Z1873⟩,⟨(R Z2777 u22 22),Z7235,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,(R Z5044 u120 120),Z758,Z758⟩,⟨Z1941,Z6519,Z1941,Z1941⟩,⟨(R Z2881 u24 24),Z7263,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z189 u72 72),Z3826,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1154 u24 24),(R (R (R (R Z5333 u22 22) u86 86) u90 90) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,Z6838,Z2241,Z2241⟩,⟨(R Z3095 u44 44),(R (R Z7607 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4279 u22 22) u86 86) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1410,(R Z5442 u87 87),Z1410,Z1410⟩,⟨(R Z2477 u44 44),Z6995,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3227,(R (R Z7771 u44 44) u108 108),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4818 u72 72) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1735,(R (R Z5796 u102 102) u106 106),Z1735,Z1735⟩,⟨(R u113 Z2634 113),Z7136,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5082 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2013 104),Z6623,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2953 113),Z7292,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z244,Z3866,Z244,Z244⟩,⟨Z1289,(R (R Z5353 u22 22) u86 86),Z1289,Z1289⟩,⟨Z2341,Z6879,Z2341,Z2341⟩,⟨Z3124,(R (R Z7662 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4308 u22 22) u86 86),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1465,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1465,Z1465⟩,⟨(R u113 Z2526 113),(R (R Z7030 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),(R (R Z7834 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,Z4908,Z690,Z690⟩,⟨Z1789,(R Z5819 u106 106),Z1789,Z1789⟩,⟨(R u84 Z2689 84),Z7168,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z940 u20 20),(R (R Z5158 u102 102) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2105,Z6727,Z2105,Z2105⟩,⟨Z2991,Z7376,Z2991,Z2991⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z3987 u22 22) u72 72) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1305,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1305,Z1305⟩,⟨Z2359,Z6901,Z2359,Z2359⟩,⟨Z3175,Z7695,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),(R Z4743 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1506,(R Z5608 u102 102),Z1506,Z1506⟩,⟨(R u49 Z2543 49),Z7050,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨Z710,(R (R Z4948 u22 22) u86 86),Z710,Z710⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z6011 u44 44) u108 108),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2743 113),Z7216,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3525⟩⟩,⟨⟨⟨Z148,Z3765,Z148,Z148⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R (R Z5314 u22 22) u86 86) u87 87),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2154,Z6755,Z2154,Z2154⟩,⟨(R u127 Z3045 127),Z7487,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4182,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1370,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1370,Z1370⟩,⟨Z2390,Z6960,Z2390,Z2390⟩,⟨Z3211,Z7746,Z3211,Z3211⟩⟩,⟨⟨Z599,(R (R (R (R Z4785 u22 22) u72 72) u86 86) u90 90),Z599,Z599⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5757 u102 102),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2575 113),Z7104,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3352⟩,⟨⟨(R u15 Z730 15),(R Z4978 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1894,Z6195,Z1894,Z1894⟩,⟨(R (R Z2801 u86 86) u120 120),Z7239,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z737 15),Z4989,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1918 u102 102),(R (R Z6275 u44 44) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,Z7248,Z2806,Z2806⟩⟩,⟨⟨Z159,Z3774,Z159,Z159⟩,⟨Z1037,(R (R (R Z5321 u22 22) u86 86) u87 87),Z1037,Z1037⟩,⟨(R Z2162 u44 44),Z6792,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3057 127),Z7576,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4257 u22 22) u86 86) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1383,(R (R (R Z5412 u22 22) u86 86) u120 120),Z1383,Z1383⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6977 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3216,Z7758,Z3216,Z3216⟩⟩,⟨⟨(R Z613 u108 108),(R (R (R Z4791 u22 22) u72 72) u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5772 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),Z7115,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),(R Z5051 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1950 u40 40),Z6555,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2912,(R (R Z7278 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z211 1),Z3831,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1247,(R (R (R Z5338 u22 22) u86 86) u90 90),Z1247,Z1247⟩,⟨Z2316,Z6846,Z2316,Z2316⟩,⟨Z3106,Z7631,Z3106,Z3106⟩⟩,⟨⟨Z471,(R (R (R Z4287 u22 22) u86 86) u106 106),Z471,Z471⟩,⟨(R u96 Z1427 96),(R Z5508 u87 87),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2503 u108 108),Z7000,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3234 63),(R (R Z7790 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4859 u72 72) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5802 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2652,Z7149,Z2652,Z2652⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3704,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5087 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R Z6679 u44 44) u108 108),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨Z2966,(R (R Z7327 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨Z260,Z3877,Z260,Z260⟩,⟨Z1294,(R (R (R Z5360 u22 22) u86 86) u120 120),Z1294,Z1294⟩,⟨Z2347,Z6888,Z2347,Z2347⟩,⟨(R u63 Z3137 63),(R (R Z7678 u44 44) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4393 u90 90) u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1479,(R (R Z5558 u90 90) u102 102),Z1479,Z1479⟩,⟨(R u113 Z2531 113),Z7035,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,Z7841,Z3264,Z3264⟩⟩,⟨⟨Z695,(R Z4918 u120 120),Z695,Z695⟩,⟨Z1799,(R Z5839 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2705 49),Z7177,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z5166,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z2131 u106 106),Z6735,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z7418 u44 44) u108 108),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4058 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1312,(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),Z1312,Z1312⟩,⟨Z2364,Z6907,Z2364,Z2364⟩,⟨Z3195,(R (R Z7718 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z565,(R (R Z4748 u72 72) u120 120),Z565,Z565⟩,⟨(R u96 Z1529 96),Z5639,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2548 49),Z7062,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3320⟩,⟨⟨Z716,(R Z4953 u87 87),Z716,Z716⟩,⟨Z1854,(R (R Z6083 u44 44) u108 108),Z1854,Z1854⟩,⟨Z2755,Z7223,Z2755,Z2755⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z743 79),(R Z5014 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,(R (R Z6431 u44 44) u108 108),Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z7253,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u84 Z175 84),Z3800,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R (R Z5325 u22 22) u86 86) u87 87),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2229,Z6815,Z2229,Z2229⟩,⟨Z3068,Z7587,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4265 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1390 u95 95),(R (R (R Z5416 u22 22) u86 86) u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6981,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3220,(R (R Z7762 u44 44) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R Z617 u108 108),(R (R (R Z4795 u22 22) u72 72) u86 86),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5779,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z7127,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3393⟩⟩,⟨⟨⟨Z35,Z3670,Z35,Z35⟩,⟨(R u79 Z788 79),(R (R (R Z5074 u22 22) u86 86) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2001 u40 40),Z6579,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2929 49),(R (R Z7284 u44 44) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1261,(R (R Z5344 u22 22) u86 86),Z1261,Z1261⟩,⟨Z2326,(R (R Z6858 u44 44) u108 108),Z2326,Z2326⟩,⟨Z3115,Z7644,Z3115,Z3115⟩⟩,⟨⟨Z483,(R (R Z4297 u22 22) u86 86),Z483,Z483⟩,⟨(R u96 (R u84 Z1437 84) 96),(R (R Z5525 u90 90) u106 106),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u49 Z2515 49),Z7014,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3239 63),(R (R Z7809 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4885 u72 72) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,(R Z5809 u102 102),Z1765,Z1765⟩,⟨(R Z2670 u20 20),Z7159,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5108 u90 90) u106 106),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2084,Z6703,Z2084,Z2084⟩,⟨Z2978,Z7354,Z2978,Z2978⟩⟩,⟨⟨(R Z271 u22 22),Z3882,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1298,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1298,Z1298⟩,⟨Z2352,Z6893,Z2352,Z2352⟩,⟨(R u127 Z3153 127),Z7683,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4606 u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1491,(R (R Z5568 u90 90) u106 106),Z1491,Z1491⟩,⟨(R u113 Z2535 113),Z7041,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),(R (R Z7846 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z703,(R (R Z4939 u22 22) u86 86),Z703,Z703⟩,⟨Z1815,Z5853,Z1815,Z1815⟩,⟨(R u49 Z2719 49),Z7190,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5175 u106 106) u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2141,Z6740,Z2141,Z2141⟩,⟨Z3018,Z7434,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),Z4089,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1349,(R (R (R Z5394 u22 22) u86 86) u120 120),Z1349,Z1349⟩,⟨Z2368,Z6913,Z2368,Z2368⟩,⟨Z3200,(R (R Z7726 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4754 u72 72) u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5665 u106 106),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2568 113),(R (R Z7077 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3325⟩,⟨⟨Z720,(R Z4964 u87 87),Z720,Z720⟩,⟨(R u104 Z1863 104),Z6131,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2767,Z7229,Z2767,Z2767⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z750 79),Z5032,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1932,(R (R Z6476 u44 44) u108 108),Z1932,Z1932⟩,⟨Z2860,Z7257,Z2860,Z2860⟩⟩,⟨⟨Z182,Z3816,Z182,Z182⟩,⟨Z1141,(R (R (R Z5330 u22 22) u86 86) u90 90),Z1141,Z1141⟩,⟨(R Z2237 u108 108),(R (R Z6824 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3092 u44 44),Z7595,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4275 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1397,(R (R Z5423 u87 87) u90 90),Z1397,Z1397⟩,⟨Z2454,Z6990,Z2454,Z2454⟩,⟨Z3224,Z7766,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4812 u72 72) u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1723,(R Z5791 u102 102),Z1723,Z1723⟩,⟨(R u113 Z2624 113),Z7133,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3683,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z811,(R (R (R Z5079 u22 22) u86 86) u102 102),Z811,Z811⟩,⟨(R u104 Z2007 104),Z6607,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2946 113),Z7289,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1285 u90 90),(R (R (R Z5349 u22 22) u86 86) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2330,(R (R Z6875 u44 44) u108 108),Z2330,Z2330⟩,⟨(R Z3121 u108 108),Z7650,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z506 u90 90),(R (R (R Z4302 u22 22) u86 86) u120 120),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1447,(R (R Z5548 u90 90) u120 120),Z1447,Z1447⟩,⟨(R u49 Z2522 49),(R (R Z7027 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3248 127),Z7815,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z686,(R (R Z4905 u22 22) u86 86),Z686,Z686⟩,⟨Z1786,(R Z5816 u102 102),Z1786,Z1786⟩,⟨(R u84 Z2683 84),(R (R Z7164 u44 44) u108 108),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,(R Z5120 u106 106),Z917,Z917⟩,⟨Z2099,Z6722,Z2099,Z2099⟩,⟨Z2988,Z7360,Z2988,Z2988⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z3911 u22 22) u86 86),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1302,(R (R (R Z5379 u22 22) u86 86) u120 120),Z1302,Z1302⟩,⟨Z2356,Z6898,Z2356,Z2356⟩,⟨(R u127 Z3164 127),Z7689,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4737 u72 72) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1497 u95 95),(R (R Z5578 u90 90) u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2540 113),Z7047,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3293 127),Z7852,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z707,(R (R Z4944 u22 22) u86 86),Z707,Z707⟩,⟨Z1822,Z5959,Z1822,Z1822⟩,⟨(R u113 Z2733 113),(R (R Z7197 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3519⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨(R u88 (R u84 Z1009 84) 88),Z5185,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2145,Z6746,Z2145,Z2145⟩,⟨(R u63 Z3030 63),Z7452,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z364,(R (R Z4126 u22 22) u86 86),Z364,Z364⟩,⟨Z1364,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1364,Z1364⟩,⟨Z2377,Z6921,Z2377,Z2377⟩,⟨Z3208,(R (R Z7743 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R Z591 u44 44),(R Z4764 u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z5754 u102 102) u106 106),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u113 Z2572 113),Z7098,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3335⟩,⟨⟨(R u15 Z726 15),(R Z4974 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1880,Z6155,Z1880,Z1880⟩,⟨(R Z2778 u22 22),Z7236,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z5045,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1942,Z6527,Z1942,Z1942⟩,⟨(R (R Z2882 u24 24) u40 40),Z7264,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z194,Z3827,Z194,Z194⟩,⟨Z1235,(R (R (R Z5334 u22 22) u86 86) u90 90),Z1235,Z1235⟩,⟨Z2295,Z6842,Z2295,Z2295⟩,⟨(R Z3096 u44 44),(R (R Z7618 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z5451 u87 87) u120 120),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R Z2478 u40 40),(R (R Z6996 u44 44) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3228,(R (R Z7782 u44 44) u108 108),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4819 u72 72) u90 90) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1736,(R (R Z5797 u102 102) u106 106),Z1736,Z1736⟩,⟨(R u113 Z2635 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5083 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,(R (R Z6655 u44 44) u108 108),Z2029,Z2029⟩,⟨(R u113 Z2955 113),Z7297,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1290,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1290,Z1290⟩,⟨Z2342,Z6881,Z2342,Z2342⟩,⟨(R u63 Z3125 63),Z7663,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4309 u22 22) u86 86),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1467,(R (R Z5553 u90 90) u102 102),Z1467,Z1467⟩,⟨(R u113 Z2527 113),Z7031,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),(R (R Z7835 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z691,Z4911,Z691,Z691⟩,⟨Z1791,(R Z5822 u106 106),Z1791,Z1791⟩,⟨(R u84 Z2693 84),Z7169,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z941 u20 20),(R Z5159 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2107,Z6729,Z2107,Z2107⟩,⟨Z2992,Z7387,Z2992,Z2992⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z3988 u22 22) u72 72) u86 86),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1306,(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),Z1306,Z1306⟩,⟨Z2360,Z6902,Z2360,Z2360⟩,⟨Z3177,Z7696,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4744 u72 72) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1507,(R Z5610 u106 106),Z1507,Z1507⟩,⟨(R u49 Z2544 49),Z7051,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨Z711,(R (R (R Z4949 u22 22) u86 86) u120 120),Z711,Z711⟩,⟨(R (R Z1844 u40 40) u44 44),Z6015,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2744 113),Z7217,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3536⟩⟩,⟨⟨⟨Z150,Z3767,Z150,Z150⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z5315 u22 22) u86 86) u87 87),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2155,(R (R Z6759 u44 44) u108 108),Z2155,Z2155⟩,⟨(R u127 Z3049 127),Z7567,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z4253 u22 22) u86 86) u87 87),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1371,(R (R Z5404 u22 22) u86 86),Z1371,Z1371⟩,⟨(R (R Z2395 u102 102) u106 106),Z6961,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3212,Z7747,Z3212,Z3212⟩⟩,⟨⟨Z602,(R (R (R Z4786 u22 22) u72 72) u86 86),Z602,Z602⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5759 u102 102),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2576 113),Z7105,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3353⟩,⟨⟨(R u15 Z731 15),Z4981,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1896,Z6203,Z1896,Z1896⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z7243 u44 44) u108 108),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z739 15),Z4990,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1919 u102 102),(R (R Z6331 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2808 63),Z7249,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z162 u20 20),Z3793,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1038,(R (R (R Z5322 u22 22) u86 86) u87 87),Z1038,Z1038⟩,⟨Z2189,Z6808,Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z7577,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4258 u22 22) u86 86) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1387,(R (R Z5413 u22 22) u86 86),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6978,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3217,(R (R Z7759 u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R Z614 u108 108),(R (R (R (R Z4792 u22 22) u72 72) u86 86) u106 106),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5773 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z7116,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z767 15),(R Z5054 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,Z6559,Z1977,Z1977⟩,⟨(R u49 Z2920 49),Z7279,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3832,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1254,(R (R (R Z5339 u22 22) u86 86) u90 90),Z1254,Z1254⟩,⟨Z2317,Z6847,Z2317,Z2317⟩,⟨Z3108,(R (R Z7638 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨Z472,(R (R Z4290 u22 22) u86 86),Z472,Z472⟩,⟨(R u84 Z1428 84),(R Z5517 u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2510 49),(R (R Z7004 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3235 63),Z7794,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4871 u72 72) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1761 u102 102),(R Z5803 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2653,Z7150,Z2653,Z2653⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3706,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,(R (R Z5088 u87 87) u90 90),Z864,Z864⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R Z6683 u44 44) u108 108),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨Z2971,(R (R Z7338 u44 44) u108 108),Z2971,Z2971⟩⟩,⟨⟨Z262,Z3879,Z262,Z262⟩,⟨Z1295,(R (R Z5361 u22 22) u86 86),Z1295,Z1295⟩,⟨Z2348,Z6890,Z2348,Z2348⟩,⟨(R u63 Z3140 63),(R (R Z7679 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4396 u90 90) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1480,(R Z5561 u90 90),Z1480,Z1480⟩,⟨(R u113 Z2532 113),Z7036,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),(R (R Z7843 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z696,Z4919,Z696,Z696⟩,⟨Z1812,(R Z5843 u106 106),Z1812,Z1812⟩,⟨(R u49 Z2706 49),Z7178,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3747,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z998 84),Z5167,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z2133 u106 106),Z6736,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7424,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4059 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1313,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1313,Z1313⟩,⟨Z2365,Z6908,Z2365,Z2365⟩,⟨Z3197,(R (R Z7723 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z567,(R Z4749 u72 72),Z567,Z567⟩,⟨(R u96 Z1530 96),(R Z5640 u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2549 49),(R (R Z7063 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3322⟩,⟨⟨Z717,(R Z4958 u87 87),Z717,Z717⟩,⟨(R u104 Z1856 104),Z6103,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2756,Z7225,Z2756,Z2756⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z744 79),(R (R Z5022 u102 102) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1929,Z6455,Z1929,Z1929⟩,⟨(R u127 Z2846 127),Z7254,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z176,Z3810,Z176,Z176⟩,⟨(R (R Z1071 u86 86) u87 87),(R (R (R Z5326 u22 22) u86 86) u87 87),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z2230,Z6817,Z2230,Z2230⟩,⟨Z3071,Z7588,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4266 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1392 u95 95),(R (R Z5417 u22 22) u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6982,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3221,Z7763,Z3221,Z3221⟩⟩,⟨⟨Z618,(R (R (R (R Z4796 u22 22) u72 72) u86 86) u120 120),Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5788,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),Z7129,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z5075 u22 22) u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z2002 u40 40),(R (R Z6583 u44 44) u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2932 49),(R (R Z7285 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1273,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1273,Z1273⟩,⟨Z2327,(R (R Z6869 u44 44) u108 108),Z2327,Z2327⟩,⟨(R Z3118 u108 108),(R (R Z7647 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z484,(R (R Z4298 u22 22) u86 86),Z484,Z484⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5527 u90 90),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u49 Z2518 49),Z7015,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3241 63),(R (R Z7810 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z671,(R (R Z4888 u72 72) u106 106),Z671,Z671⟩,⟨Z1770,(R (R Z5811 u102 102) u120 120),Z1770,Z1770⟩,⟨(R Z2671 u20 20),Z7160,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z888 u20 20),(R Z5110 u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2086,Z6713,Z2086,Z2086⟩,⟨Z2981,Z7356,Z2981,Z2981⟩⟩,⟨⟨(R Z272 u22 22),Z3883,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1299,(R (R Z5376 u22 22) u86 86),Z1299,Z1299⟩,⟨Z2353,Z6895,Z2353,Z2353⟩,⟨(R u127 Z3154 127),Z7684,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4733 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1494 u95 95),(R (R (R Z5569 u90 90) u106 106) u120 120),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2536 113),Z7042,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),(R (R Z7847 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z704,(R (R Z4940 u22 22) u86 86),Z704,Z704⟩,⟨Z1817,(R Z5860 u120 120),Z1817,Z1817⟩,⟨(R u113 Z2727 113),Z7192,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1006 84),(R Z5176 u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2142,Z6742,Z2142,Z2142⟩,⟨(R u63 Z3019 63),Z7445,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4091,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1350,(R (R Z5395 u22 22) u86 86),Z1350,Z1350⟩,⟨Z2369,Z6914,Z2369,Z2369⟩,⟨Z3201,Z7731,Z3201,Z3201⟩⟩,⟨⟨(R Z588 u44 44),(R Z4755 u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5672 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),Z7095,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3326⟩,⟨⟨Z721,(R Z4969 u90 90),Z721,Z721⟩,⟨(R Z1868 u108 108),Z6139,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2774,(R (R Z7233 u44 44) u108 108),Z2774,Z2774⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),(R Z5033 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1933,Z6495,Z1933,Z1933⟩,⟨Z2870,(R (R Z7260 u44 44) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u84 Z183 84),Z3817,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1142,(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),Z1142,Z1142⟩,⟨(R Z2238 u108 108),Z6826,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,(R (R Z7600 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4276 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1398,(R (R Z5426 u87 87) u90 90),Z1398,Z1398⟩,⟨(R (R Z2475 u40 40) u44 44),Z6991,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3225,Z7767,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4813 u72 72) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1733,(R Z5792 u102 102),Z1733,Z1733⟩,⟨(R u113 Z2632 113),Z7134,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5080 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2009 104),(R (R Z6611 u44 44) u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2947 113),Z7290,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3862,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1286 u90 90),(R (R Z5350 u22 22) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2338,(R (R Z6876 u44 44) u108 108),Z2338,Z2338⟩,⟨(R Z3122 u108 108),(R (R Z7655 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z507 u106 106),(R (R (R Z4304 u22 22) u86 86) u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1452,(R Z5550 u90 90),Z1452,Z1452⟩,⟨(R u49 Z2524 49),(R (R Z7028 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),Z7817,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,(R Z4906 u87 87),Z688,Z688⟩,⟨Z1787,(R Z5817 u106 106),Z1787,Z1787⟩,⟨Z2687,(R (R Z7165 u44 44) u108 108),Z2687,Z2687⟩,Z3464⟩⟩,⟨⟨⟨Z87,Z3724,Z87,Z87⟩,⟨Z934,(R Z5150 u106 106),Z934,Z934⟩,⟨Z2102,Z6723,Z2102,Z2102⟩,⟨Z2989,Z7361,Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z3985 u22 22) u72 72) u86 86),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1303,(R (R Z5380 u22 22) u86 86),Z1303,Z1303⟩,⟨Z2357,Z6899,Z2357,Z2357⟩,⟨(R u127 Z3165 127),(R (R Z7692 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4738 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1499 u95 95),(R Z5591 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2541,(R (R Z7048 u44 44) u108 108),Z2541,Z2541⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z708,(R (R (R Z4945 u22 22) u86 86) u106 106),Z708,Z708⟩,⟨Z1828,Z5995,Z1828,Z1828⟩,⟨(R u113 Z2738 113),Z7201,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3521⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R u84 Z1011 84),Z5188,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2146,Z6747,Z2146,Z2146⟩,⟨(R u63 Z3031 63),(R (R Z7480 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4127 u22 22) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1366,(R (R (R (R Z5400 u22 22) u86 86) u106 106) u120 120),Z1366,Z1366⟩,⟨Z2378,Z6922,Z2378,Z2378⟩,⟨Z3209,Z7744,Z3209,Z3209⟩⟩,⟨⟨Z593,(R (R Z4765 u72 72) u120 120),Z593,Z593⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5755 u102 102),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u113 Z2573 113),Z7099,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3341⟩,⟨⟨(R u15 Z727 15),(R Z4975 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1892,Z6163,Z1892,Z1892⟩,⟨(R Z2779 u22 22),Z7237,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z5046,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1943,Z6535,Z1943,Z1943⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7267 u44 44) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z199 1),Z3828,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1236,(R (R (R Z5335 u22 22) u86 86) u90 90),Z1236,Z1236⟩,⟨Z2300,(R (R Z6843 u44 44) u108 108),Z2300,Z2300⟩,⟨(R Z3097 u44 44),(R (R Z7623 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z455,(R (R Z4284 u22 22) u86 86),Z455,Z455⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z5504 u87 87),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6997,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3229,(R (R Z7787 u44 44) u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4821 u72 72) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1737,(R (R Z5798 u102 102) u106 106),Z1737,Z1737⟩,⟨(R u113 Z2636 113),Z7144,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3699,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5084 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2061 104),Z6663,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2956 113),Z7320,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z251,Z3874,Z251,Z251⟩,⟨Z1291,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1291,Z1291⟩,⟨Z2343,Z6882,Z2343,Z2343⟩,⟨(R u63 Z3126 63),Z7665,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4310 u22 22) u86 86),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1470,(R (R Z5554 u90 90) u102 102),Z1470,Z1470⟩,⟨(R u113 Z2528 113),Z7032,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),(R (R Z7836 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,(R Z4912 u102 102),Z692,Z692⟩,⟨Z1796,Z5823,Z1796,Z1796⟩,⟨(R Z2694 u120 120),Z7170,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z951 84),(R Z5160 u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2108,Z6731,Z2108,Z2108⟩,⟨Z3002,Z7396,Z3002,Z3002⟩⟩,⟨⟨Z300,Z4049,Z300,Z300⟩,⟨Z1307,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1307,Z1307⟩,⟨Z2361,Z6904,Z2361,Z2361⟩,⟨Z3182,(R (R Z7700 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z556 79),(R Z4745 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,(R Z5621 u102 102),Z1510,Z1510⟩,⟨(R u49 Z2545 49),Z7052,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3317⟩,⟨⟨Z712,(R (R Z4950 u22 22) u86 86),Z712,Z712⟩,⟨(R u104 Z1845 104),Z6019,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2745 113),Z7218,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3539⟩⟩,⟨⟨⟨Z152,Z3769,Z152,Z152⟩,⟨(R u84 Z1016 84),(R (R (R Z5317 u22 22) u86 86) u87 87),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2156,Z6761,Z2156,Z2156⟩,⟨(R u127 Z3050 127),(R (R Z7573 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,(R (R (R Z4254 u22 22) u86 86) u87 87),Z406,Z406⟩,⟨Z1376,(R (R (R Z5405 u22 22) u86 86) u120 120),Z1376,Z1376⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z6966 u44 44) u108 108),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3213,(R (R Z7754 u44 44) u108 108),Z3213,Z3213⟩⟩,⟨⟨Z603,(R (R (R Z4787 u22 22) u72 72) u86 86),Z603,Z603⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5760 u102 102),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2577 113),Z7106,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3357⟩,⟨⟨(R u15 Z732 15),Z4985,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,Z6211,Z1897,Z1897⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z7244,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z741 15),Z4994,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1920 u102 102),Z6343,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),Z7251,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z164 u20 20),Z3794,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1046 u22 22),(R (R (R Z5323 u22 22) u86 86) u87 87),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2212 u44 44),Z6809,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3062 127),Z7578,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4259 u22 22) u86 86) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1388 u95 95),(R (R Z5414 u22 22) u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6979,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3218,(R (R Z7760 u44 44) u108 108),Z3218,Z3218⟩⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4793 u22 22) u72 72) u86 86),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5774,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),Z7117,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z785 79),(R Z5055 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1989,Z6563,Z1989,Z1989⟩,⟨(R u49 Z2921 49),Z7282,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1259,(R (R Z5342 u22 22) u86 86),Z1259,Z1259⟩,⟨Z2318,(R (R Z6851 u44 44) u108 108),Z2318,Z2318⟩,⟨Z3110,Z7642,Z3110,Z3110⟩⟩,⟨⟨Z475,(R (R Z4294 u22 22) u86 86),Z475,Z475⟩,⟨(R u84 Z1429 84),(R (R Z5518 u90 90) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2511 49),(R (R Z7011 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3237 63),(R (R Z7803 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4877 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1762 u106 106),(R Z5806 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2658,Z7151,Z2658,Z2658⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z5105 u90 90),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R Z6687 u44 44) u108 108),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨Z2972,Z7343,Z2972,Z2972⟩⟩,⟨⟨Z269,Z3880,Z269,Z269⟩,⟨Z1296,(R (R Z5362 u22 22) u86 86),Z1296,Z1296⟩,⟨Z2349,Z6891,Z2349,Z2349⟩,⟨(R u127 Z3151 127),(R (R Z7680 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4561 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1482,(R (R Z5563 u90 90) u120 120),Z1482,Z1482⟩,⟨(R u113 Z2533 113),Z7038,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3266 63),(R (R Z7844 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z697,(R (R (R Z4937 u22 22) u86 86) u87 87),Z697,Z697⟩,⟨Z1813,(R (R Z5847 u106 106) u120 120),Z1813,Z1813⟩,⟨(R u49 Z2707 49),Z7179,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3749,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5173 u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2134 u106 106),Z6737,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7429 u44 44) u108 108),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4060 u22 22) u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1341,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1341,Z1341⟩,⟨Z2366,Z6909,Z2366,Z2366⟩,⟨Z3198,(R (R Z7724 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z573,(R (R (R Z4752 u22 22) u72 72) u86 86),Z573,Z573⟩,⟨Z1536,(R Z5650 u120 120),Z1536,Z1536⟩,⟨(R u49 Z2550 49),Z7067,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3323⟩,⟨⟨Z718,(R Z4962 u87 87),Z718,Z718⟩,⟨(R u104 Z1857 104),Z6111,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2764,Z7226,Z2764,Z2764⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z747 79),(R Z5024 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1930,(R (R Z6473 u44 44) u108 108),Z1930,Z1930⟩,⟨(R u127 Z2849 127),Z7255,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u84 Z177 84),Z3813,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1072 u86 86) u87 87),(R (R (R Z5327 u22 22) u86 86) u90 90),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2235,Z6819,Z2235,Z2235⟩,⟨Z3073,(R (R Z7592 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4267 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1393 u95 95),(R (R Z5418 u87 87) u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6984,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3222,Z7764,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4797 u22 22) u72 72) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5789 u102 102) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),Z7131,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z791 79),(R (R Z5076 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2004 104),Z6591,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2940 113),(R (R Z7286 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1282 u90 90),(R (R Z5347 u22 22) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2328,Z6873,Z2328,Z2328⟩,⟨Z3119,Z7648,Z3119,Z3119⟩⟩,⟨⟨Z486,(R (R Z4299 u22 22) u86 86),Z486,Z486⟩,⟨(R u96 Z1439 96),(R (R Z5542 u90 90) u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u49 Z2520 49),(R (R Z7022 u44 44) u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3244 63),(R (R Z7811 u44 44) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z676,(R Z4889 u72 72),Z676,Z676⟩,⟨Z1771,(R Z5812 u102 102),Z1771,Z1771⟩,⟨Z2681,Z7162,Z2681,Z2681⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z889 u22 22),(R Z5111 u90 90),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2087,Z6714,Z2087,Z2087⟩,⟨Z2983,(R (R Z7357 u44 44) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R Z273 u22 22),Z3884,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1300,(R (R Z5377 u22 22) u86 86),Z1300,Z1300⟩,⟨Z2354,(R (R Z6896 u44 44) u108 108),Z2354,Z2354⟩,⟨(R u127 Z3162 127),Z7685,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4735 u22 22) u72 72) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1495 u95 95),(R (R Z5571 u90 90) u106 106),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2537 113),Z7043,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),(R (R Z7848 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z705,(R (R Z4942 u22 22) u86 86),Z705,Z705⟩,⟨Z1818,(R Z5863 u120 120),Z1818,Z1818⟩,⟨(R u113 Z2731 113),Z7193,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5178,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2143,(R (R Z6743 u44 44) u108 108),Z2143,Z2143⟩,⟨(R u63 Z3024 63),(R (R Z7448 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4114,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1355,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1355,Z1355⟩,⟨Z2370,Z6915,Z2370,Z2370⟩,⟨Z3202,(R (R Z7736 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4761 u72 72) u106 106),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5674 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),Z7096,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3327⟩,⟨⟨Z722,(R (R Z4970 u90 90) u102 102),Z722,Z722⟩,⟨Z1871,Z6147,Z1871,Z1871⟩,⟨(R Z2776 u22 22),Z7234,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z5040 u106 106),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1934,(R (R Z6515 u44 44) u108 108),Z1934,Z1934⟩,⟨(R Z2880 u40 40),Z7262,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u84 Z187 84),Z3823,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1153 u24 24),(R (R (R Z5332 u22 22) u86 86) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2240 u108 108),(R (R Z6834 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3094 u44 44),Z7602,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4277 u22 22) u86 86) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,(R Z5441 u87 87),Z1404,Z1404⟩,⟨(R (R Z2476 u40 40) u44 44),Z6993,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3226,Z7768,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4817 u72 72) u90 90) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1734,(R Z5795 u102 102),Z1734,Z1734⟩,⟨(R u113 Z2633 113),Z7135,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3686,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2010 104),Z6615,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2952 113),Z7291,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,(R (R Z5351 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2339,(R (R Z6877 u44 44) u108 108),Z2339,Z2339⟩,⟨(R Z3123 u108 108),Z7657,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z4306 u22 22) u86 86),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1455,(R (R Z5551 u90 90) u102 102),Z1455,Z1455⟩,⟨(R u113 Z2525 113),(R (R Z7029 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),(R (R Z7833 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,(R Z4907 u90 90),Z689,Z689⟩,⟨Z1788,(R Z5818 u106 106),Z1788,Z1788⟩,⟨(R u84 Z2688 84),(R (R Z7166 u44 44) u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3465⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z935,(R Z5157 u102 102),Z935,Z935⟩,⟨Z2104,(R (R Z6726 u44 44) u108 108),Z2104,Z2104⟩,⟨Z2990,(R (R Z7365 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z3986 u22 22) u72 72) u86 86),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1304,(R (R Z5381 u22 22) u86 86),Z1304,Z1304⟩,⟨Z2358,Z6900,Z2358,Z2358⟩,⟨(R u127 Z3166 127),Z7694,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4739 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,Z5594,Z1500,Z1500⟩,⟨(R u49 Z2542 49),Z7049,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3296 127)⟩,⟨⟨Z709,(R (R Z4947 u22 22) u86 86),Z709,Z709⟩,⟨Z1834,Z6007,Z1834,Z1834⟩,⟨(R u113 Z2739 113),Z7215,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3524⟩⟩,⟨⟨⟨Z146,Z3764,Z146,Z146⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R (R (R Z5313 u22 22) u86 86) u87 87) u90 90),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2153,Z6754,Z2153,Z2153⟩,⟨(R u63 Z3037 63),(R (R Z7482 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4128 u22 22) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1369,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1369,Z1369⟩,⟨Z2384,Z6959,Z2384,Z2384⟩,⟨Z3210,Z7745,Z3210,Z3210⟩⟩,⟨⟨Z594,(R (R (R (R Z4784 u22 22) u72 72) u86 86) u87 87),Z594,Z594⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5756 u102 102),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2574 113),(R (R Z7102 u44 44) u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3351⟩,⟨⟨(R u15 Z728 15),(R (R Z4976 u90 90) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1893,Z6175,Z1893,Z1893⟩,⟨(R (R Z2800 u102 102) u120 120),Z7238,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3660,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z762 15),Z5047,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1944,Z6539,Z1944,Z1944⟩,⟨(R (R Z2884 u24 24) u40 40),Z7269,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z200 1),Z3829,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1238,(R (R (R Z5336 u22 22) u86 86) u90 90),Z1238,Z1238⟩,⟨Z2303,Z6844,Z2303,Z2303⟩,⟨Z3099,(R (R Z7624 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨Z459,(R (R (R Z4285 u22 22) u86 86) u106 106),Z459,Z459⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5505 u87 87),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u104 Z2494 104),Z6998,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3232 63),(R (R Z7788 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4832 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1754,(R (R Z5800 u102 102) u106 106),Z1754,Z1754⟩,⟨Z2645,(R (R Z7147 u44 44) u108 108),Z2645,Z2645⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3701,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),Z6667,(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u113 Z2958 113),Z7321,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z256,Z3875,Z256,Z256⟩,⟨Z1292,(R (R Z5357 u22 22) u86 86),Z1292,Z1292⟩,⟨Z2344,Z6884,Z2344,Z2344⟩,⟨(R u63 Z3127 63),Z7666,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,(R (R Z4311 u22 22) u86 86),Z512,Z512⟩,⟨Z1471,(R (R Z5555 u90 90) u102 102),Z1471,Z1471⟩,⟨(R u113 Z2529 113),Z7033,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),Z7839,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z693,Z4913,Z693,Z693⟩,⟨Z1797,Z5824,Z1797,Z1797⟩,⟨Z2700,Z7171,Z2700,Z2700⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3742,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z952 84),(R Z5161 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2109,Z6732,Z2109,Z2109⟩,⟨(R Z3012 u106 106),Z7411,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z302 15),Z4051,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1308,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1308,Z1308⟩,⟨Z2362,Z6905,Z2362,Z2362⟩,⟨Z3185,(R (R Z7707 u44 44) u108 108),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z557 79),(R Z4746 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1519,(R Z5632 u106 106),Z1519,Z1519⟩,⟨(R u49 Z2546 49),Z7055,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3318⟩,⟨⟨Z714,(R (R Z4951 u22 22) u86 86),Z714,Z714⟩,⟨(R u104 Z1850 104),Z6023,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2750,Z7219,Z2750,Z2750⟩,Z3540⟩⟩,⟨⟨⟨Z154,Z3771,Z154,Z154⟩,⟨(R u84 Z1020 84),(R (R (R (R Z5318 u22 22) u86 86) u87 87) u102 102),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z2157 u44 44),Z6763,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3051 127),Z7574,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4255 u22 22) u86 86) u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1381,(R (R Z5407 u22 22) u86 86),Z1381,Z1381⟩,⟨(R (R Z2399 u102 102) u106 106),Z6972,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3214,Z7755,Z3214,Z3214⟩⟩,⟨⟨Z605,(R (R (R Z4789 u22 22) u72 72) u86 86),Z605,Z605⟩,⟨Z1659,Z5762,Z1659,Z1659⟩,⟨Z2593,Z7107,Z2593,Z2593⟩,Z3359⟩,⟨⟨(R u15 Z734 15),Z4986,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1911,(R (R Z6215 u44 44) u108 108),Z1911,Z1911⟩,⟨(R (R Z2804 u86 86) u102 102),Z7245,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3601⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28549 ok28549)
