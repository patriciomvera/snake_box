import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s29819 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 112161125400616) (lf 155655) (lf 155655)) (node (lf 1387172460663054372) (lf 136347495333916) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 876647) (lf 7600977402648716738632) (lf 876647) (lf 876647)) (node (lf 1153060609606975708) (lf 120958627840056) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1171471) (lf 918841538850160698) (lf 1171471) (lf 1171471)) (node (lf 1614019) (lf 1008906378532012072) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820872) (lf 8117306057544056471560) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490077) (lf 9003074065242245660740) (lf 3490077) (lf 3490077))) (node (node (lf 1279072873855819788) (lf 963883583041880142) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 120410416439435) (lf 7600923345159537033262) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 107761535320076) (lf 16175194347) (lf 16175194347)) (lf 3211609)) (node (node (lf 57727112241161) (lf 900799095143563280) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839052823) (lf 1135030259721961524) (lf 5839052823) (lf 5839052823)) (node (lf 16577880247) (lf 8707908128071660404772) (lf 16577880247) (lf 16577880247)) (lf 89619861667856))) (node (node (node (lf 1543577607) (lf 138546787147816) (lf 1543577607) (lf 1543577607)) (node (lf 828762948696850582) (lf 963880277192015900) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1990819) (lf 9150593976835685220424) (lf 1990819) (lf 1990819)) (node (lf 140754267586798) (lf 127555697705016) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 10035172900632860393480) (lf 927848738507571264) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 56630687948871) (lf 1080969471201902632) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664621465800) (lf 101164197019656) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3375401) (lf 134155183489116) (lf 3375401) (lf 3375401))) (node (node (lf 4362346525) (lf 1080983770423492698) (lf 4362346525) (lf 4362346525)) (node (lf 59929625468941) (lf 9150593962542034059310) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507192107241) (lf 8560280119092047478796) (lf 132507192107241) (lf 132507192107241)) (lf 3228003)) (node (node (lf 15772115115) (lf 8043645186436697161744) (lf 15772115115) (lf 15772115115)) (node (lf 1794139) (lf 9150503894947532996662) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 8560118003799113007142) (lf 141303956283625) (lf 141303956283625)) (lf 1134996725959720976))) (node (node (node (lf 22541129293831) (lf 1116999921649516590) (lf 22541129293831) (lf 22541129293831)) (node (lf 12953526455) (lf 1117012562409111580) (lf 12953526455) (lf 12953526455)) (node (lf 15638241445) (lf 9150593979034708475980) (lf 15638241445) (lf 15638241445)) (node (lf 17249018097) (lf 134153707094086) (lf 17249018097) (lf 17249018097))) (node (node (lf 5838659603) (lf 1135012670153392192) (lf 5838659603) (lf 5838659603)) (node (lf 4899528773) (lf 1117004865827602472) (lf 4899528773) (lf 4899528773)) (node (lf 15772246187) (lf 108860778528776) (lf 15772246187) (lf 15772246187)) (lf 3506487)) (node (node (lf 1368227) (lf 79168327090192) (lf 1368227) (lf 1368227)) (node (lf 1504262753983479822) (lf 963875879145439284) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16577880275) (lf 97867541135396) (lf 16577880275) (lf 16577880275)) (lf 3506545)) (node (node (lf 1360147563759845390) (lf 95660598951964) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1126020317460381850) (lf 8043681241621995257920) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8255266907) (lf 129753513033766) (lf 8255266907) (lf 8255266907)) (lf 109962102112284))) (node (node (node (lf 11476787339) (lf 864791194952532022) (lf 11476787339) (lf 11476787339)) (node (lf 137451504287898) (lf 1135002771930857512) (lf 137451504287898) (lf 137451504287898)) (node (lf 15638257831) (lf 9298240000213807661152) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 7453376426261984362564) (lf 3211529) (lf 3211529))) (node (node (lf 1946378259) (lf 1135017065582231587) (lf 1946378259) (lf 1946378259)) (node (lf 1044945627757707400) (lf 1135030259721961512) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091621) (lf 91268860657676) (lf 139104396091621) (lf 139104396091621)) (lf 3195205)) (node (node (lf 30239724199943) (lf 1080943082922639376) (lf 30239724199943) (lf 30239724199943)) (node (lf 16309248211) (lf 1080976068271767604) (lf 16309248211) (lf 16309248211)) (node (lf 16980549875) (lf 134151425392676) (lf 16980549875) (lf 16980549875)) (lf 3391869)) (node (node (lf 32439284441139) (lf 900815587817930780) (lf 32439284441139) (lf 32439284441139)) (node (lf 16980353243) (lf 9150512907644345892928) (lf 16980353243) (lf 16980353243)) (node (lf 68727732019293) (lf 134151828045866) (lf 68727732019293) (lf 68727732019293)) (lf 136352529055772)))) (node (node (node (node (lf 1597575) (lf 119857706909736) (lf 1597575) (lf 1597575)) (node (lf 65424767508531) (lf 864793387331960860) (lf 65424767508531) (lf 65424767508531)) (node (lf 1925349) (lf 8855355999663247949896) (lf 1925349) (lf 1925349)) (node (lf 1056891) (lf 7453367412465659838520) (lf 1056891) (lf 1056891))) (node (node (lf 5301739535) (lf 1008908582051905594) (lf 5301739535) (lf 5301739535)) (node (lf 1613893) (lf 864793387331960872) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205353373736) (lf 91268592222216) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473695) (lf 127556637229126) (lf 3473695) (lf 3473695))) (node (node (lf 221199) (lf 1135020366734786638) (lf 221199) (lf 221199)) (node (lf 8634058123378647646346) (lf 7527172397661583638574) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943791) (lf 8707745985290935238668) (lf 16040943791) (lf 16040943791)) (lf 3473755)) (node (node (lf 57728185999369) (lf 1008885487811067920) (lf 57728185999369) (lf 57728185999369)) (node (lf 135804116066455) (lf 7379562420672666271798) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 7453250308979743342630) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 878301992559493136))) (node (node (node (lf 4765048839) (lf 837765199141748782) (lf 4765048839) (lf 4765048839)) (node (lf 1107986125593821334) (lf 1117002666804314140) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7852597349) (lf 9298276015816687157320) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 8707854095871248138296) (lf 8658067553) (lf 8658067553))) (node (node (lf 1224996691971784712) (lf 981891934036115520) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 127007486189767) (lf 927851479636181032) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742763) (lf 9002839845076273135624) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 9003074085033454960744) (lf 3309867) (lf 3309867))) (node (node (lf 6510092321) (lf 1080987066810892384) (lf 6510092321) (lf 6510092321)) (node (lf 130306960629963) (lf 864791188308672564) (lf 130306960629963) (lf 130306960629963)) (node (lf 17248952557) (lf 6789149506826970382372) (lf 17248952557) (lf 17248952557)) (lf 3211625)) (node (node (lf 1400973) (lf 9298023783451228373008) (lf 1400973) (lf 1400973)) (node (lf 12765696388745191374874) (lf 7896071256936496496698) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9445854497302812360888) (lf 111061815083046) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 4496621596))) (node (node (node (lf 79791760605864921497911300) (lf 112163272884276) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 136352328261814) (lf 1117024657037197340) (lf 136352328261814) (lf 136352328261814)) (node (lf 16443547845) (lf 9298276018015710412876) (lf 16443547845) (lf 16443547845)) (node (lf 17248952513) (lf 1720402) (lf 17248952513) (lf 17248952513))) (node (node (lf 1499287) (lf 918844288233209928) (lf 1499287) (lf 1499287)) (node (lf 4899528713) (lf 1117005965339246632) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930661) (lf 120955406614536) (lf 68727060930661) (lf 68727060930661)) (lf 3440955)) (node (node (lf 29139809902597) (lf 1008885487810871312) (lf 29139809902597) (lf 29139809902597)) (node (lf 130855776895174) (lf 1116998268757737524) (lf 130855776895174) (lf 130855776895174)) (node (lf 16309182643) (lf 101166076067876) (lf 16309182643) (lf 16309182643)) (lf 3342709)) (node (node (lf 16040452263) (lf 105557411561500) (lf 16040452263) (lf 16040452263)) (node (lf 53332555816989) (lf 9298059838636526469184) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 101166478721066) (lf 16980599027) (lf 16980599027)) (lf 112155286855708))) (node (node (node (lf 13624500363) (lf 963877534855512118) (lf 13624500363) (lf 13624500363)) (node (lf 175926222979104) (lf 109955995041832) (lf 175926222979104) (lf 175926222979104)) (node (lf 16577781927) (lf 6789032397843495747592) (lf 16577781927) (lf 16577781927)) (node (lf 3195149) (lf 7748542345840383574084) (lf 3195149) (lf 3195149))) (node (node (lf 3959644179) (lf 963882481382768716) (lf 3959644179) (lf 3959644179)) (node (lf 1663051) (lf 864786790262145070) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 97865930522636) (lf 16175177933) (lf 16175177933)) (lf 3342661)) (node (node (lf 127005875364007) (lf 7379481334988652527632) (lf 127005875364007) (lf 127005875364007)) (node (lf 16443400389) (lf 1117005965339246644) (lf 16443400389) (lf 16443400389)) (node (lf 16980549861) (lf 8117450188125295378468) (lf 16980549861) (lf 16980549861)) (lf 3359103)) (node (node (lf 92487031301390908245950482) (lf 1008901980485435420) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 139103322218701) (lf 9150548936441364922432) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020102025499227619420) (lf 120958225186866) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 95668450738216)))) (node (node (node (node (lf 872488965) (lf 131952334995496) (lf 872488965) (lf 872488965)) (node (lf 11437512781245968695334) (lf 927847081589604380) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1925351) (lf 9298086864632337252424) (lf 1925351) (lf 1925351)) (node (lf 974959) (lf 8707746009480191049784) (lf 974959) (lf 974959))) (node (node (lf 11745239183) (lf 1135009371618508858) (lf 11745239183) (lf 11745239183)) (node (lf 11953940559313576148996) (lf 1080966172666970152) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803301) (lf 8707610875103090622472) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195173) (lf 120959835799626) (lf 3195173) (lf 3195173))) (node (node (lf 1319063) (lf 1080981569252753494) (lf 1319063) (lf 1319063)) (node (lf 59928551710789) (lf 9298059828740921819182) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855513644349823500462) (lf 7748542315054057996300) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375457)) (node (node (lf 1400875) (lf 7527091316375616405520) (lf 1400875) (lf 1400875)) (node (lf 135254360244374) (lf 9298023804341949300790) (lf 135254360244374) (lf 135254360244374)) (node (lf 8121131113) (lf 97867675353126) (lf 8121131113) (lf 8121131113)) (lf 918841536031588368))) (node (node (node (lf 13355786375) (lf 918841538044854318) (lf 13355786375) (lf 13355786375)) (node (lf 66524279136309) (lf 981896874993221660) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315693637) (lf 8265105227498765598796) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 115461874925636) (lf 8658034753) (lf 8658034753))) (node (node (lf 9731940489) (lf 1008913531800387648) (lf 9731940489) (lf 9731940489)) (node (lf 127007083520135) (lf 1080973869248479272) (lf 127007083520135) (lf 127007083520135)) (node (lf 7181262891) (lf 127552476479496) (lf 7181262891) (lf 7181262891)) (lf 3506479)) (node (node (lf 15100813457) (lf 1135030262339436640) (lf 15100813457) (lf 15100813457)) (node (lf 1062970472097464516) (lf 1080963973643681844) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7852679251) (lf 8117315080136474017828) (lf 7852679251) (lf 7852679251)) (lf 3309933)) (node (node (lf 1941645) (lf 9150485859658302554128) (lf 1941645) (lf 1941645)) (node (lf 121510733373595) (lf 9298023806540972556346) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410180968632) (lf 129753513033766) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 10939170844))) (node (node (node (lf 13490069641) (lf 123156241842228) (lf 13490069641) (lf 13490069641)) (node (lf 67623924883483) (lf 837765192095219752) (lf 67623924883483) (lf 67623924883483)) (node (lf 1892455) (lf 9298167937122211463254) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 1998964) (lf 3187075) (lf 3187075))) (node (node (lf 14429905047) (lf 981894683016511560) (lf 14429905047) (lf 14429905047)) (node (lf 57729259970569) (lf 1117010363385823272) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788193594314408012) (lf 8560280116893024223240) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3375425)) (node (node (lf 10773348927598900822020) (lf 819734300642836496) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1071970524325265550) (lf 981894675969933364) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 68727597867109) (lf 8707691955289546227748) (lf 68727597867109) (lf 68727597867109)) (lf 3449251)) (node (node (lf 1974447) (lf 117653515862044) (lf 1974447) (lf 1974447)) (node (lf 68725987057741) (lf 8265060184905422045248) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846315739) (lf 111062083518506) (lf 16846315739) (lf 16846315739)) (lf 117660831105052))) (node (node (node (lf 15944059559941) (lf 1080963977066709046) (lf 15944059559941) (lf 15944059559941)) (node (lf 1441222253865271328) (lf 119852807651368) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 66528037642343) (lf 76974940848136) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440913) (lf 120959433146436) (lf 3440913) (lf 3440913))) (node (node (lf 14698373275) (lf 1008918479804039244) (lf 14698373275) (lf 14698373275)) (node (lf 99740291179273090748661770) (lf 963865983540690990) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980484301) (lf 108861046964236) (lf 16980484301) (lf 16980484301)) (lf 3359055)) (node (node (lf 1035923583015338118) (lf 8043564121643404345360) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1810629) (lf 1080981565829988404) (lf 1810629) (lf 1810629)) (node (lf 7986896951) (lf 108862657576996) (lf 7986896951) (lf 7986896951)) (lf 3473791)) (node (node (lf 133053390676130) (lf 100059182432284) (lf 133053390676130) (lf 133053390676130)) (node (lf 1585337444088905760) (lf 9150566950839874437184) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 139105067245789) (lf 107764085456946) (lf 139105067245789) (lf 139105067245789)) (lf 4496719912)))) (node (node (node (node (lf 4630618117) (lf 136347495456808) (lf 4630618117) (lf 4630618117)) (node (lf 101717107957911) (lf 1080969471201902620) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990891) (lf 8855419050058031251528) (lf 1990891) (lf 1990891)) (node (lf 2105583) (lf 8117477220718175928376) (lf 2105583) (lf 2105583))) (node (node (lf 11745222791) (lf 918839882200645667) (lf 11745222791) (lf 11745222791)) (node (lf 15369609413) (lf 927847081589604392) (lf 15369609413) (lf 15369609413)) (node (lf 9150666052579048063176) (lf 6789203534629336137736) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326245) (lf 8707809069770579001418) (lf 3326245) (lf 3326245))) (node (node (lf 1237135) (lf 1135024766928781398) (lf 1237135) (lf 1237135)) (node (lf 59928551710733) (lf 8265060175009817395246) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657386792662171752) (lf 127552744914956) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3490145)) (node (node (lf 12550791339) (lf 7379562399781945344016) (lf 12550791339) (lf 12550791339)) (node (lf 8120885321) (lf 9298059833138968330294) (lf 8120885321) (lf 8120885321)) (node (lf 113643749955258445950943288) (lf 7453313359374526644262) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 981891930814890000))) (node (node (node (lf 13355901063) (lf 1008901984982138926) (lf 13355901063) (lf 13355901063)) (node (lf 35737953542185) (lf 1135019264605519900) (lf 35737953542185) (lf 35737953542185)) (node (lf 6778560549) (lf 8855419052257054507084) (lf 6778560549) (lf 6778560549)) (node (lf 17249050873) (lf 111063962566726) (lf 17249050873) (lf 17249050873))) (node (node (lf 5570256915) (lf 1116998271643877440) (lf 5570256915) (lf 5570256915)) (node (lf 8486430125394151096454) (lf 963882476215304232) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 7453367386077380771848) (lf 16040943819) (lf 16040943819)) (lf 3424565)) (node (node (lf 319523) (lf 1135039060579942512) (lf 319523) (lf 319523)) (node (lf 8707854107422429315212) (lf 1080966172666970164) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 93469494558756) (lf 16577896691) (lf 16577896691)) (lf 3408241)) (node (node (lf 61026049810471) (lf 9150503874056812068880) (lf 61026049810471) (lf 61026049810471)) (node (lf 1126020867820241098) (lf 9298059835337991585850) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8389615707) (lf 111061815083046) (lf 8389615707) (lf 8389615707)) (lf 102265520603164))) (node (node (node (lf 5033517067) (lf 138546787024931) (lf 5033517067) (lf 5033517067)) (node (lf 138001260109995) (lf 927837185984806952) (lf 138001260109995) (lf 138001260109995)) (node (lf 6912794663) (lf 9298167939321234718810) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 134155183489116) (lf 3293443) (lf 3293443))) (node (node (lf 1515681) (lf 1080973869248479299) (lf 1515681) (lf 1515681)) (node (lf 128106595147913) (lf 1117012562409111592) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175177963) (lf 90169349013516) (lf 16175177963) (lf 16175177963)) (lf 3506497)) (node (node (lf 25841275035655) (lf 918813493921382416) (lf 25841275035655) (lf 25841275035655)) (node (lf 12470512451469747699730) (lf 1135017065582231604) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250681444) (lf 1343524) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3187075)) (node (node (lf 1974417) (lf 136347495235612) (lf 1974417) (lf 1974417)) (node (lf 15101305051) (lf 7896134310629814681664) (lf 15101305051) (lf 15101305051)) (node (lf 16846119099) (lf 129753781469226) (lf 16846119099) (lf 16846119099)) (lf 123158389325852))) (node (node (node (lf 9731940491) (lf 864793393975787578) (lf 9731940491) (lf 9731940491)) (node (lf 565315) (lf 138546787024936) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 90169080578056) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375389) (lf 8707809066472044118084) (lf 3375389) (lf 3375389))) (node (node (lf 10478164982626875817996) (lf 1135019264605519907) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 113813212455051) (lf 1135002771930906670) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211047) (lf 127552744914956) (lf 7584211047) (lf 7584211047)) (lf 3490127)) (node (node (lf 22542605918217) (lf 9297942718657935556624) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761367) (lf 1117012562409111604) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 127554355527716) (lf 16712130791) (lf 16712130791)) (lf 10939293736)) (node (node (lf 64325255864357) (lf 113254932578332) (lf 64325255864357) (lf 64325255864357)) (node (lf 140752589652128) (lf 9298167925027583557696) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304224653533) (lf 107764488110136) (lf 141304224653533) (lf 141304224653533)) (lf 105564055535656))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112155286855720) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1499191) (lf 138546787024924) (lf 1499191) (lf 1499191)) (node (lf 942187) (lf 7896125307828606435400) (lf 942187) (lf 942187)) (node (lf 1153060609606910172) (lf 127555697705016) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1140973579) (lf 927843788759089210) (lf 1140973579) (lf 1140973579)) (node (lf 1630403) (lf 1080963973643681832) (lf 1630403) (lf 1630403)) (node (lf 108807456308923179341512744) (lf 8560027915313891016712) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522845) (lf 111063962566726) (lf 3522845) (lf 3522845))) (node (node (lf 270363) (lf 1008919579315667022) (lf 270363) (lf 270363)) (node (lf 8634058124478226456770) (lf 8265006131814288850990) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194343) (lf 7748515293456293724172) (lf 16175194343) (lf 16175194343)) (lf 3277145)) (node (node (lf 31338833158153) (lf 918813493921480720) (lf 31338833158153) (lf 31338833158153)) (node (lf 7986667543) (lf 1117024657037197364) (lf 7986667543) (lf 7986667543)) (node (lf 16577781975) (lf 9003074047650059616292) (lf 16577781975) (lf 16577781975)) (lf 783715955024183312))) (node (node (node (lf 2617319431) (lf 138551552344104) (lf 2617319431) (lf 2617319431)) (node (lf 1107986675685277862) (lf 981894675969933340) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8929278100447367282850) (lf 9298167929425630068808) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 129754720993336) (lf 2105473) (lf 2105473))) (node (node (lf 10035172900632860393480) (lf 963875884313002048) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 47834057990151) (lf 1116998268757737512) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117024664621449416) (lf 8117396129536604045320) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3424553) (lf 129757942218856) (lf 3424553) (lf 3424553))) (node (node (lf 6509830173) (lf 1117012567442522202) (lf 6509830173) (lf 6509830173)) (node (lf 121509793849541) (lf 9298167915131978907694) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194349) (lf 8707854071681992327180) (lf 16175194349) (lf 16175194349)) (lf 3309923)) (node (node (lf 15771984011) (lf 8265006115321614434320) (lf 15771984011) (lf 15771984011)) (node (lf 51133398278219) (lf 7379562422871689527354) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 8707691956389057855526) (lf 136905641238713) (lf 136905641238713)) (lf 1135014318145765392))) (node (node (node (lf 22541129293829) (lf 1135002774548742190) (lf 22541129293829) (lf 22541129293829)) (node (lf 136902151184567) (lf 1135026961187029020) (lf 136902151184567) (lf 136902151184567)) (node (lf 16443613413) (lf 9298167931624653324364) (lf 16443613413) (lf 16443613413)) (node (lf 17249018081) (lf 1654858) (lf 17249018081) (lf 17249018081))) (node (node (lf 5838659591) (lf 1135012667535679552) (lf 5838659591) (lf 5838659591)) (node (lf 57729259987013) (lf 1135019264605519912) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 8707754990291166740488) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522871)) (node (node (lf 1400995) (lf 864770297587531792) (lf 1400995) (lf 1400995)) (node (lf 1504262753983447054) (lf 981890277923356724) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16577880243) (lf 101166076067876) (lf 16577880243) (lf 16577880243)) (lf 3539313)) (node (node (lf 11745452199) (lf 3489988636) (lf 11745452199) (lf 11745452199)) (node (lf 1810525) (lf 8265042170506912530496) (lf 1810525) (lf 1810525)) (node (lf 8255266875) (lf 134151559610406) (lf 8255266875) (lf 8255266875)) (lf 109964249595932))) (node (node (node (lf 13624270987) (lf 878307492667850806) (lf 13624270987) (lf 13624270987)) (node (lf 137451504222362) (lf 100059182432296) (lf 137451504222362) (lf 137451504222362)) (node (lf 16040911047) (lf 9298276029010826690656) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 108864805060676) (lf 3293449) (lf 3293449))) (node (node (lf 1946378251) (lf 1135017065582231619) (lf 1946378251) (lf 1946378251)) (node (lf 1044945627757707400) (lf 1117024657037197352) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175177957) (lf 8560036924712169029644) (lf 16175177957) (lf 16175177957)) (lf 3227973)) (node (node (lf 56628540203047) (lf 1116971880478474256) (lf 56628540203047) (lf 56628540203047)) (node (lf 1089990970954113218) (lf 1117004865827602484) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028069) (lf 7305793448880598712356) (lf 139104933028069) (lf 139104933028069)) (lf 3416479)) (node (node (lf 30240126951443) (lf 918829986595848220) (lf 30240126951443) (lf 30240126951443)) (node (lf 139103053766861) (lf 9298086860234290741312) (lf 139103053766861) (lf 139103053766861)) (node (lf 68727329366109) (lf 101167015591986) (lf 68727329366109) (lf 68727329366109)) (lf 138549404860444)))) (node (node (node (node (lf 1335435) (lf 119852807774248) (lf 1335435) (lf 1335435)) (node (lf 65424767508503) (lf 918836583665713180) (lf 65424767508503) (lf 65424767508503)) (node (lf 1990885) (lf 9150503904843137646664) (lf 1990885) (lf 1990885)) (node (lf 1056879) (lf 107764488110136) (lf 1056879) (lf 1056879))) (node (node (lf 5301985295) (lf 1008913531397734458) (lf 5301985295) (lf 5301985295)) (node (lf 11953940561512800755778) (lf 900822184887795752) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 136905372803303) (lf 91268592222216) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490079) (lf 129755660517446) (lf 3490079) (lf 3490079))) (node (node (lf 188431) (lf 981902379597906006) (lf 188431) (lf 188431)) (node (lf 8634058124478159274122) (lf 8265042160611307880494) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 7453376395475658784780) (lf 16040911055) (lf 16040911055)) (lf 3490139)) (node (node (lf 10920940888539839889416) (lf 1080943082922737680) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 135254360342726) (lf 7527136373262611120182) (lf 135254360342726) (lf 135254360342726)) (node (lf 2039929) (lf 93469628776486) (lf 2039929) (lf 2039929)) (lf 837759150552727568))) (node (node (node (lf 9597689991) (lf 864786796906020910) (lf 9597689991) (lf 9597689991)) (node (lf 1515577) (lf 1135017065582231580) (lf 1515577) (lf 1515577)) (node (lf 7047258181) (lf 7896134317226884448332) (lf 7047258181) (lf 7047258181)) (node (lf 8658067521) (lf 8707908139066776682552) (lf 8658067521) (lf 8658067521))) (node (node (lf 1224996691971768328) (lf 1008911876090232867) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 113812943986823) (lf 963880277192015912) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449960523) (lf 107761266884616) (lf 7449960523) (lf 7449960523)) (lf 3359023)) (node (node (lf 1319057) (lf 1080987068958376032) (lf 1319057) (lf 1319057)) (node (lf 121509793849485) (lf 900819985864507444) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248952553) (lf 91270471270436) (lf 17248952553) (lf 17248952553)) (lf 3309929)) (node (node (lf 1941675) (lf 7527172381168909221904) (lf 1941675) (lf 1941675)) (node (lf 12765696388745191309338) (lf 8265006138411358617658) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153058410315284664) (lf 1359910) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 13086556188))) (node (node (node (lf 9740205152082650513412) (lf 117653515960355) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1531963) (lf 1135039055815114780) (lf 1531963) (lf 1531963)) (node (lf 16443547813) (lf 8265123247394833252438) (lf 16443547813) (lf 16443547813)) (node (lf 17248821441) (lf 1802332) (lf 17248821441) (lf 17248821441))) (node (node (lf 1761431) (lf 927851487487967304) (lf 1761431) (lf 1761431)) (node (lf 57729259986953) (lf 1135020364117164072) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930637) (lf 127552476479496) (lf 68727060930637) (lf 68727060930637)) (lf 3506491)) (node (node (lf 10773348927599102173218) (lf 1080943082922541072) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 113813011087502) (lf 1135012667535654964) (lf 113813011087502) (lf 113813011087502)) (node (lf 2007157) (lf 7748461263454904713252) (lf 2007157) (lf 2007157)) (lf 3252619)) (node (node (lf 1071952929991475342) (lf 109955994943516) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 68725718605901) (lf 7600977398250670227520) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599019) (lf 101166478721066) (lf 16980599019) (lf 16980599019)) (lf 112163272884252))) (node (node (node (lf 7453250302387237781643) (lf 981884785264377910) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 175930450911288) (lf 112155286732840) (lf 175930450911288) (lf 175930450911288)) (node (lf 15503777959) (lf 76974940848136) (lf 15503777959) (lf 15503777959)) (node (lf 3326221) (lf 8117477227315245695044) (lf 3326221) (lf 3326221))) (node (node (lf 6107389979) (lf 963882483530252364) (lf 6107389979) (lf 6107389979)) (node (lf 50033081294923) (lf 900815587817979950) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104127590605) (lf 101164465455116) (lf 139104127590605) (lf 139104127590605)) (lf 3260743)) (node (node (lf 127005875298439) (lf 7527055287578597376016) (lf 127005875298439) (lf 127005875298439)) (node (lf 1728709) (lf 1135020364117164084) (lf 1728709) (lf 1728709)) (node (lf 1135043461982863588) (lf 8560172045895129923620) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3383707)) (node (node (lf 102266796662946) (lf 1080959575597105180) (lf 102266796662946) (lf 102266796662946)) (node (lf 16980353229) (lf 9298122889031309770816) (lf 16980353229) (lf 16980353229)) (node (lf 14020102025499227553884) (lf 127555295051826) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 95662008287272)))) (node (node (node (node (lf 2483101701) (lf 131954482479144) (lf 2483101701) (lf 2483101701)) (node (lf 11437512781245968695318) (lf 963875879145439260) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1990887) (lf 8855401035659521736776) (lf 1990887) (lf 1990887)) (node (lf 1720445434587955310) (lf 9002893914660080746552) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 13892722831) (lf 1135014320964337722) (lf 13892722831) (lf 13892722831)) (node (lf 11953940561512599404548) (lf 1116994970222805032) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132506789388489) (lf 6789167505832317108232) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227941) (lf 127556905664586) (lf 3227941) (lf 3227941))) (node (node (lf 1319055) (lf 1080981571400237142) (lf 1319055) (lf 1319055)) (node (lf 42336231399437) (lf 7600977388355065577518) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 8117477196528920117260) (lf 1974385) (lf 1974385)) (lf 3408225)) (node (node (lf 58827831894059) (lf 8043600150440423374864) (lf 58827831894059) (lf 58827831894059)) (node (lf 1108003719927611542) (lf 7527172402059630149686) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66528306077753) (lf 97867675353126) (lf 66528306077753) (lf 66528306077753)) (lf 927848735286345744))) (node (node (node (lf 11208351879) (lf 927837191689322542) (lf 11208351879) (lf 11208351879)) (node (lf 35737953558569) (lf 1008918473160097820) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315693605) (lf 8855401037858544992332) (lf 7315693605) (lf 7315693605)) (node (lf 8657969249) (lf 120959433146436) (lf 8657969249) (lf 8657969249))) (node (node (lf 10805715085) (lf 1080969474624847936) (lf 10805715085) (lf 10805715085)) (node (lf 127008023109831) (lf 1117002666804314152) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 129751499767816) (lf 16040960235) (lf 16040960235)) (lf 3522863)) (node (node (lf 15101075617) (lf 1135030264486920288) (lf 15101075617) (lf 15101075617)) (node (lf 990904631520952460) (lf 1135007169977434164) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679219) (lf 8560036937906308562980) (lf 7852679219) (lf 7852679219)) (lf 3342701)) (node (node (lf 129753781928076) (lf 9298059812248247402512) (lf 129753781928076) (lf 129753781928076)) (node (lf 138003407855819) (lf 7527172404258653405242) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 134151559610406) (lf 2056315) (lf 2056315)) (lf 13086654492))) (node (node (node (lf 109960827576454) (lf 123158389325876) (lf 109960827576454) (lf 109960827576454)) (node (lf 1414197357163462682) (lf 864786790262095912) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 7047274567) (lf 9150666042126304673878) (lf 7047274567) (lf 7047274567)) (node (lf 3195139) (lf 120960372670546) (lf 3195139) (lf 3195139))) (node (node (lf 1237129) (lf 1008916278633300040) (lf 1237129) (lf 1237129)) (node (lf 7047028745) (lf 1135024762163740712) (lf 7047028745) (lf 7047028745)) (node (lf 13429788191944845590604) (lf 90169349013516) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3408193)) (node (node (lf 15302172834) (lf 837748699420753936) (lf 15302172834) (lf 15302172834)) (node (lf 1728595) (lf 1008916274136809524) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 9002839860469435924516) (lf 68727597867061) (lf 68727597867061)) (lf 3473785)) (node (node (lf 16174817455) (lf 119852807553052) (lf 16174817455) (lf 16174817455)) (node (lf 53332555702301) (lf 8855355995265201438784) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315707) (lf 1392682) (lf 16846315707) (lf 16846315707)) (lf 119857706909724))) (node (node (node (lf 42333143965709) (lf 1116999922186387510) (lf 42333143965709) (lf 42333143965709)) (node (lf 12953526433) (lf 123151745187880) (lf 12953526433) (lf 12953526433)) (node (lf 62129454243881) (lf 8559919828922833928200) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457297) (lf 127556503011396) (lf 3457297) (lf 3457297))) (node (node (lf 119859250946186) (lf 1080976073842098252) (lf 119859250946186) (lf 119859250946186)) (node (lf 99740291233316286277107722) (lf 1008901980485484590) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9298240007368016167116) (lf 111060070252556) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408207)) (node (node (lf 1035927981061849222) (lf 8264925050528321617936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 2007261) (lf 1135024762163740724) (lf 2007261) (lf 2007261)) (node (lf 7986798679) (lf 111061680865316) (lf 7986798679) (lf 7986798679)) (lf 3506559)) (node (node (lf 31339638579237) (lf 105557411659804) (lf 31339638579237) (lf 31339638579237)) (node (lf 17181712604) (lf 9298140903429819285568) (lf 17181712604) (lf 17181712604)) (node (lf 139105067180253) (lf 9002902918560800620594) (lf 139105067180253) (lf 139105067180253)) (lf 100059182333987)))) (node (node (node (node (lf 4630814725) (lf 136352529055784) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669491) (lf 1116998268757737500) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925315) (lf 9150566955237920948296) (lf 1925315) (lf 1925315)) (node (lf 2056439) (lf 8707773031077955321912) (lf 2056439) (lf 2056439))) (node (node (lf 13892706439) (lf 918839888039215168) (lf 13892706439) (lf 13892706439)) (node (lf 1026932878649893058) (lf 963875879145439272) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1117024664621465828) (lf 97865662087176) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162407) (lf 8707854105766852788298) (lf 3162407) (lf 3162407))) (node (node (lf 87971266216078) (lf 1008926174237950042) (lf 87971266216078) (lf 87971266216078)) (node (lf 59929625468997) (lf 8855355985369596788782) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200723052) (lf 129751768203276) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3514795)) (node (node (lf 11745452171) (lf 7527136352371890192400) (lf 11745452171) (lf 11745452171)) (node (lf 8120967241) (lf 7600977392753112088630) (lf 8120967241) (lf 8120967241)) (node (lf 136905775554793) (lf 101166210285606) (lf 136905775554793) (lf 136905775554793)) (lf 1008895936393117712))) (node (node (node (lf 13356032135) (lf 1008913530592428078) (lf 13356032135) (lf 13356032135)) (node (lf 66524816023605) (lf 1008923970718318620) (lf 66524816023605) (lf 66524816023605)) (node (lf 15906709733) (lf 9150566957436944203852) (lf 15906709733) (lf 15906709733)) (node (lf 17249050865) (lf 1622086) (lf 17249050865) (lf 17249050865))) (node (node (lf 5570453523) (lf 1116998268757762112) (lf 5570453523) (lf 5570453523)) (node (lf 8486466154191170060422) (lf 981896874993221672) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 107761266884616) (lf 16040943787) (lf 16040943787)) (lf 3359031)) (node (node (lf 352291) (lf 1135043458626453624) (lf 352291) (lf 352291)) (node (lf 1062970472097415308) (lf 900825483422728244) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846332147) (lf 93469494558756) (lf 16846332147) (lf 16846332147)) (lf 3441009)) (node (node (lf 1360112928808026126) (lf 8043744265628499492880) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 990912328639266970) (lf 8265060181606887161914) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8389615675) (lf 115459861659686) (lf 8389615675) (lf 8389615675)) (lf 107214866432028))) (node (node (node (lf 9597722763) (lf 138546787147828) (lf 9597722763) (lf 9597722763)) (node (lf 138001260109979) (lf 981880382318559272) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040927463) (lf 9298239996915272777818) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 129757942218856) (lf 3318163) (lf 3318163))) (node (node (lf 1515657) (lf 1080973874818842696) (lf 1515657) (lf 1515657)) (node (lf 128106595131529) (lf 1135026961187029032) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639757) (lf 8117306059743079727116) (lf 139104127639757) (lf 139104127639757)) (lf 3522881)) (node (node (lf 56628003282983) (lf 963849490866176016) (lf 56628003282983) (lf 56628003282983)) (node (lf 12470512453668770955282) (lf 927853678659469364) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724918087124272316468) (lf 120957285662756) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3219847)) (node (node (lf 16174817425) (lf 138546786926620) (lf 16174817425) (lf 16174817425)) (node (lf 123709890977997) (lf 8043708263219759530048) (lf 123709890977997) (lf 123709890977997)) (node (lf 9298289549712696230074) (lf 134151828045866) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 131952334995484))) (node (node (node (lf 13758472331) (lf 878307492936286266) (lf 13758472331) (lf 13758472331)) (node (lf 581699) (lf 864791188308672552) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 7231862342004387381256) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391773) (lf 8560280149878373056580) (lf 3391773) (lf 3391773))) (node (node (lf 1279072873855819802) (lf 1135019267223158860) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 129207314784459) (lf 8264961095818015064110) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211023) (lf 134149814779916) (lf 7584211023) (lf 7584211023)) (lf 3539279)) (node (node (lf 57727112241189) (lf 819734300642934800) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839151175) (lf 1135026961187029044) (lf 5839151175) (lf 5839151175)) (node (lf 16712130775) (lf 129753378816036) (lf 16712130775) (lf 16712130775)) (lf 102265520676922)) (node (node (lf 1387139475112869924) (lf 119852807651356) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 17181712544) (lf 9150666030031676768320) (lf 17181712544) (lf 17181712544)) (node (lf 139104664527069) (lf 108863999754296) (lf 139104664527069) (lf 139104664527069)) (lf 107215269134376))))) (node (node (node (node (node (lf 1138823) (lf 113260637044776) (lf 1138823) (lf 1138823)) (node (lf 31339772796967) (lf 864791188308672540) (lf 31339772796967) (lf 31339772796967)) (node (lf 106994141370981130044981282) (lf 8043699260418551283784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054703836) (lf 129754720993336) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1140973575) (lf 963877535123947578) (lf 1140973575) (lf 1140973575)) (node (lf 1663171) (lf 1116992771199516712) (lf 1663171) (lf 1663171)) (node (lf 108807751456828358694338600) (lf 8707601867903835865096) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359007) (lf 8707773038774536716358) (lf 3359007) (lf 3359007))) (node (node (lf 270351) (lf 1080977171206242382) (lf 270351) (lf 270351)) (node (lf 8043708269824413548682) (lf 9150449847353957941294) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 8117450174931155845132) (lf 16175194319) (lf 16175194319)) (lf 3359067)) (node (node (lf 57728185999397) (lf 963849490866274320) (lf 57728185999397) (lf 57728185999397)) (node (lf 65426780905495) (lf 1135039055815114804) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 6789167522324991524902) (lf 16577781943) (lf 16577781943)) (lf 89619861766160))) (node (node (node (lf 4764803079) (lf 95668450787374) (lf 4764803079) (lf 4764803079)) (node (lf 1107986675685277846) (lf 1008916274136809500) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1876069) (lf 9150666034429723279432) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 134152767569976) (lf 8658067577) (lf 8658067577))) (node (node (lf 1224988445433233416) (lf 963877535526600768) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 98531217821732469624815622) (lf 1135012667535654952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 8560117987306438590472) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 134156257230956) (lf 3162411) (lf 3162411))) (node (node (lf 4362346513) (lf 1135026963804553306) (lf 4362346513) (lf 4362346513)) (node (lf 130305886871749) (lf 9150666020136072118318) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194345) (lf 8707908114877520871436) (lf 16175194345) (lf 16175194345)) (lf 3342691)) (node (node (lf 8633913991695749628042) (lf 8855301925681393827856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 67626206978123) (lf 7527136375461634375738) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956185273) (lf 9002839861568947552294) (lf 141303956185273) (lf 141303956185273)) (lf 2684641308))) (node (node (node (lf 40134926016521) (lf 100066497314868) (lf 40134926016521) (lf 40134926016521)) (node (lf 16711622839) (lf 1117015860944044060) (lf 16711622839) (lf 16711622839)) (node (lf 15906676933) (lf 9150666036628746534988) (lf 15906676933) (lf 15906676933)) (node (lf 17249018049) (lf 115462277578826) (lf 17249018049) (lf 17249018049))) (node (node (lf 5838921751) (lf 1135014321366990912) (lf 5838921751) (lf 5838921751)) (node (lf 40136939708425) (lf 963883575726948392) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 111059801817096) (lf 1941613) (lf 1941613)) (lf 3359035)) (node (node (lf 1466531) (lf 918813493921284112) (lf 1466531) (lf 1466531)) (node (lf 12322920480632667160590) (lf 1008911876090232884) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16846315731) (lf 7231952429390097743908) (lf 16846315731) (lf 16846315731)) (lf 3277173)) (node (node (lf 16040452267) (lf 100059182333980) (lf 16040452267) (lf 16040452267)) (node (lf 53332555817037) (lf 8855337980866691924032) (lf 53332555817037) (lf 53332555817037)) (node (lf 8255135803) (lf 8560280133385698639910) (lf 8255135803) (lf 8255135803)) (lf 112155286593564))) (node (node (node (lf 11476885643) (lf 918834390481076278) (lf 11476885643) (lf 11476885643)) (node (lf 1126002723126591642) (lf 102258474123304) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16040911015) (lf 9298276037806919712880) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 8707755023276515573828) (lf 3326217) (lf 3326217))) (node (node (lf 3959660571) (lf 1135017070347386952) (lf 3959660571) (lf 3959660571)) (node (lf 127556839325832) (lf 1135039055815114792) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104396091597) (lf 93467883945996) (lf 139104396091597) (lf 139104396091597)) (lf 3260741)) (node (node (lf 88859811120682653817520134) (lf 1134986279256391696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16443482323) (lf 1135019264605519924) (lf 16443482323) (lf 16443482323)) (node (lf 16980582645) (lf 7453367401470543560740) (lf 16980582645) (lf 16980582645)) (lf 3506557)) (node (node (lf 63225610018867) (lf 927837185984806940) (lf 63225610018867) (lf 63225610018867)) (node (lf 15101305037) (lf 8265105220901695832128) (lf 15101305037) (lf 15101305037)) (node (lf 114852675792889672658419804) (lf 107764085456946) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 138551552344092)))) (node (node (node (node (lf 1597579) (lf 123156241842216) (lf 1597579) (lf 1597579)) (node (lf 30239992635415) (lf 900825483422728220) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876163) (lf 9298077857433082495048) (lf 1876163) (lf 1876163)) (node (lf 1007735) (lf 8117450199120411656248) (lf 1007735) (lf 1007735))) (node (node (lf 9731956875) (lf 1080966176089964602) (lf 9731956875) (lf 9731956875)) (node (lf 11953832472922519257092) (lf 918836583665713192) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789404873) (lf 8117315064743311228936) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522847) (lf 134153707094086) (lf 3522847) (lf 3522847))) (node (node (lf 1288047087359016974) (lf 1008923975214694486) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 1679437) (lf 8855337970971087274030) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 8707754992490189996044) (lf 16040911023) (lf 16040911023)) (lf 3539291)) (node (node (lf 10920940896786378440712) (lf 1116971880478572560) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 118211594469526) (lf 8265006136212335362102) (lf 118211594469526) (lf 118211594469526)) (node (lf 66528440393833) (lf 8560054953404329705510) (lf 66528440393833) (lf 66528440393833)) (lf 864780748316999696))) (node (node (node (lf 10134560903) (lf 878307492130979886) (lf 10134560903) (lf 10134560903)) (node (lf 35737953558581) (lf 927853678659469340) (lf 35737953558581) (lf 35737953558581)) (node (lf 7047258149) (lf 8265069198701746569292) (lf 7047258149) (lf 7047258149)) (node (lf 8658034801) (lf 108864805060676) (lf 8658034801) (lf 8658034801))) (node (node (lf 9731956877) (lf 1008911880586788928) (lf 9731956877) (lf 9731956877)) (node (lf 127008023060679) (lf 981894675969933352) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960491) (lf 1114120) (lf 7449960491) (lf 7449960491)) (lf 3440943)) (node (node (lf 1581217) (lf 1117015863829921888) (lf 1581217) (lf 1581217)) (node (lf 130306960629957) (lf 918834384642424884) (lf 130306960629957) (lf 130306960629957)) (node (lf 1153054011731837160) (lf 7231871364596804927524) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3178861)) (node (node (lf 1351821) (lf 8043681215233716191248) (lf 1351821) (lf 1351821)) (node (lf 121510733439179) (lf 8855301948771138011194) (lf 121510733439179) (lf 121510733439179)) (node (lf 1121531563521933496) (lf 120957419880486) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 95668450738204))) (node (node (node (lf 9731907719) (lf 117653516083252) (lf 9731907719) (lf 9731907719)) (node (lf 32439015923739) (lf 1135043453861691420) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369543845) (lf 9150566962934502342742) (lf 15369543845) (lf 15369543845)) (node (lf 9482761497348356702400) (lf 1900648) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 12282159239) (lf 963880282359513160) (lf 12282159239) (lf 12282159239)) (node (lf 7047028805) (lf 1008923970718318632) (lf 7047028805) (lf 7047028805)) (node (lf 13429788193594314408036) (lf 129751499767816) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3522875)) (node (node (lf 10773348921001831055364) (lf 783705503087001616) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130855776895118) (lf 918844280247222324) (lf 130855776895118) (lf 130855776895118)) (node (lf 66528306159669) (lf 8117396144929766834212) (lf 66528306159669) (lf 66528306159669)) (lf 3408249)) (node (node (lf 1581231) (lf 112155286634524) (lf 1581231) (lf 1581231)) (node (lf 51133398229021) (lf 7896125303430559924288) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599003) (lf 8560118005998136262698) (lf 16980599003) (lf 16980599003)) (lf 113260637044764))) (node (node (node (lf 1155085) (lf 1008906383028650038) (lf 1155085) (lf 1155085)) (node (lf 1441222253865271328) (lf 113254932578344) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 9076870068535266164902) (lf 7231754255613330292744) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375377) (lf 8560199085085080240196) (lf 3375377) (lf 3375377))) (node (node (lf 12550627467) (lf 981896882039767116) (lf 12550627467) (lf 12550627467)) (node (lf 58829979639883) (lf 918829986595897390) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484325) (lf 101164465455116) (lf 16980484325) (lf 16980484325)) (lf 3162443)) (node (node (lf 819750800901554310) (lf 7600842263873569800208) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 2007251) (lf 981902372551442484) (lf 2007251) (lf 2007251)) (node (lf 8121147479) (lf 8707745998485074772004) (lf 8121147479) (lf 8121147479)) (lf 3408255)) (node (node (lf 1089973376620322978) (lf 1116988373152940060) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1135030266232520908) (lf 8265123235300205346880) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 14020102025498824900700) (lf 129754318340146) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 3489988643)))) (node (node (node (node (lf 4630585349) (lf 136347495235619) (lf 4630585349) (lf 4630585349)) (node (lf 11437512781245968597014) (lf 981890277923356700) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1892547) (lf 9298122893429356281928) (lf 1892547) (lf 1892547)) (node (lf 2105595) (lf 108863999754296) (lf 2105595) (lf 2105595))) (node (node (lf 11745222795) (lf 900825489529700416) (lf 11745222795) (lf 11745222795)) (node (lf 13758963909) (lf 900825483422728232) (lf 13758963909) (lf 13758963909)) (node (lf 136904835899593) (lf 93467615510536) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260709) (lf 129755928952906) (lf 3260709) (lf 3260709))) (node (node (lf 1269911) (lf 1117010366271782998) (lf 1269911) (lf 1269911)) (node (lf 59929625469003) (lf 7896125293534955274286) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856946281) (lf 8707773006888699510796) (lf 62129856946281) (lf 62129856946281)) (lf 3440993)) (node (node (lf 10994736874783047434250) (lf 7084387473004291375120) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510272585) (lf 8855337975369133785142) (lf 6510272585) (lf 6510272585)) (node (lf 8121131065) (lf 101166210285606) (lf 8121131065) (lf 8121131065)) (lf 963877532305375248))) (node (node (node (lf 13355835527) (lf 963877534318641198) (lf 13355835527) (lf 13355835527)) (node (lf 66524816023607) (lf 1080976068271767580) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564549) (lf 9150548943038434689100) (lf 7852564549) (lf 7852564549)) (node (lf 8657969217) (lf 127556503011396) (lf 8657969217) (lf 8657969217))) (node (node (lf 720655664502898824) (lf 1080971125838446656) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8486466157489772093634) (lf 1135017065582231592) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 134149546344456) (lf 16846266603) (lf 16846266603)) (lf 3162419)) (node (node (lf 1335331) (lf 1117024662070427760) (lf 1335331) (lf 1335331)) (node (lf 1062962225558880396) (lf 864793387331960884) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986896947) (lf 8707610890496253411364) (lf 7986896947) (lf 7986896947)) (lf 3285391)) (node (node (lf 1433647) (lf 7896125277042280857616) (lf 1433647) (lf 1433647)) (node (lf 120410684874907) (lf 8855337977568157040698) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615731) (lf 107763280150566) (lf 8389615731) (lf 8389615731)) (lf 100066497314844))) (node (node (node (lf 2885787659) (lf 131952334995508) (lf 2885787659) (lf 2885787659)) (node (lf 1414197357163397146) (lf 900815587817930792) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 7047274535) (lf 9298276023513268551766) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 134154512400466) (lf 3219847) (lf 3219847))) (node (node (lf 1515671) (lf 1008916280780783688) (lf 1515671) (lf 1515671)) (node (lf 128106595147973) (lf 1008926169741606952) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788193594314358860) (lf 7231862344203410636812) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3440961)) (node (node (lf 1368103) (lf 864770297587630096) (lf 1368103) (lf 1368103)) (node (lf 63228026216531) (lf 1080973869248479284) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306044981) (lf 107763145932836) (lf 66528306044981) (lf 66528306044981)) (lf 3506553)) (node (node (lf 1581201) (lf 123151745089564) (lf 1581201) (lf 1581201)) (node (lf 68725987057693) (lf 9150503900445091135552) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 120957688315946) (lf 16846250203) (lf 16846250203)) (lf 119859854393372))) (node (node (node (lf 9887797105876965343236) (lf 1135007172595253302) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 17248559289) (lf 131948911951912) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642341) (lf 6125057697579801018376) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490065) (lf 129755526299716) (lf 3490065) (lf 3490065))) (node (node (lf 51129237069837) (lf 1117004868713644108) (lf 51129237069837) (lf 51129237069837)) (node (lf 120410416455883) (lf 1080959575597154350) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 1146892) (lf 1957999) (lf 1957999)) (lf 3440975)) (node (node (lf 8486322024707295297670) (lf 8855220860888101011472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 2007237) (lf 1008926169741606964) (lf 2007237) (lf 2007237)) (node (lf 7986667575) (lf 8117477209723059650596) (lf 7986667575) (lf 7986667575)) (lf 3539327)) (node (node (lf 64325255864371) (lf 109955995041820) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101296800) (lf 8855446067257749012544) (lf 15101296800) (lf 15101296800)) (node (lf 141304224719085) (lf 134152364916786) (lf 141304224719085) (lf 141304224719085)) (lf 100066497314856)))) (node (node (node (node (lf 1105927) (lf 138546786926627) (lf 1105927) (lf 1105927)) (node (lf 135802102669479) (lf 1135012667535654940) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925283) (lf 9298140907827865796680) (lf 1925283) (lf 1925283)) (node (lf 2056431) (lf 115461069619256) (lf 2056431) (lf 2056431))) (node (node (lf 13892968591) (lf 918841539252813888) (lf 13892968591) (lf 13892968591)) (node (lf 1630279) (lf 981890277923356712) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 101164197019656) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227943) (lf 127558113624156) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 1008926176385433690) (lf 1318945) (lf 1318945)) (node (lf 51132458639373) (lf 9150503890549486485550) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200723048) (lf 134149814779916) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3539297)) (node (node (lf 15772016811) (lf 7600923328666862616592) (lf 15772016811) (lf 15772016811)) (node (lf 189124053745736) (lf 8265060179407863906358) (lf 189124053745736) (lf 189124053745736)) (node (lf 136905775554745) (lf 7748461264554416341030) (lf 136905775554745) (lf 136905775554745)) (lf 1008913528579162128))) (node (node (node (lf 7305658333200028598407) (lf 1080959579020197934) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524279119913) (lf 1008926169741606940) (lf 66524279119913) (lf 66524279119913)) (node (lf 16443580645) (lf 9298140910026889052236) (lf 16443580645) (lf 16443580645)) (node (lf 17249050849) (lf 115462009143366) (lf 17249050849) (lf 17249050849))) (node (node (lf 1237015) (lf 1116999922857476160) (lf 1237015) (lf 1237015)) (node (lf 8486466157489704943750) (lf 1008918473160097832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 8707745983091911983112) (lf 16846250187) (lf 16846250187)) (lf 3424567)) (node (node (lf 417827) (lf 79167521783824) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 918839882200645684) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 8560054952304818077732) (lf 16443662547) (lf 16443662547)) (lf 3457393)) (node (node (lf 1360147563759878182) (lf 8855419019271705673744) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1126020867820241050) (lf 7527172407557188288576) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8255332443) (lf 120957419880486) (lf 8255332443) (lf 8255332443)) (lf 105564055535644))) (node (node (node (lf 10403029131) (lf 138551552344116) (lf 10403029131) (lf 10403029131)) (node (lf 102816283967642) (lf 1008901980485435432) (lf 102816283967642) (lf 102816283967642)) (node (lf 16577798375) (lf 9298276025712291807322) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 134155988795496) (lf 3350935) (lf 3350935))) (node (node (lf 101165808402568) (lf 1117002669690388552) (lf 101165808402568) (lf 101165808402568)) (node (lf 127556839325892) (lf 1080987063388209192) (lf 127556839325892) (lf 127556839325892)) (node (lf 16980484331) (lf 6789149493632830849036) (lf 16980484331) (lf 16980484331)) (lf 3547567)) (node (node (lf 30239321546759) (lf 981863889644093456) (lf 30239321546759) (lf 30239321546759)) (node (lf 14698602707) (lf 981896874993221684) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028083) (lf 127554355527716) (lf 139104933028083) (lf 139104933028083)) (lf 3309947)) (node (node (lf 131954281660560) (lf 95661001654300) (lf 131954281660560) (lf 131954281660560)) (node (lf 139103322218715) (lf 8265069192104676802624) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072701) (lf 107763548586026) (lf 2072701) (lf 2072701)) (lf 131954482479132))) (node (node (node (lf 13758505101) (lf 900822190994817082) (lf 13758505101) (lf 13758505101)) (node (lf 614467) (lf 900819985864507432) (lf 614467) (lf 614467)) (node (lf 62129453998121) (lf 7305649318299359805448) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440925) (lf 8707854102468317904964) (lf 3440925) (lf 3440925))) (node (node (lf 10478164982626875817996) (lf 1135019264605519939) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 120410282221707) (lf 8264979110216524578862) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584210991) (lf 7305793435686459179020) (lf 7584210991) (lf 7584210991)) (lf 3162451)) (node (node (lf 31338833174537) (lf 837748699420852240) (lf 31338833174537) (lf 31338833174537)) (node (lf 7986667603) (lf 1080987063388209204) (lf 7986667603) (lf 7986667603)) (node (lf 16712130743) (lf 134151425392676) (lf 16712130743) (lf 16712130743)) (lf 89619861569552)) (node (node (lf 11363716797751741530148) (lf 123151745187868) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 843877) (lf 9298239982621621616704) (lf 843877) (lf 843877)) (node (lf 9445872513900345131228) (lf 1507384) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 109955994943523))))) (node (node (node (node (node (lf 1335431) (lf 113254932701224) (lf 1335431) (lf 1335431)) (node (lf 31339772796951) (lf 918834384642424860) (lf 31339772796951) (lf 31339772796951)) (node (lf 1892581) (lf 8265060189303468556360) (lf 1892581) (lf 1892581)) (node (lf 1153060609204256988) (lf 134152767569976) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 3154255887) (lf 981886984287633466) (lf 3154255887) (lf 3154255887)) (node (lf 1728707) (lf 1135007169977434152) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487591464) (lf 6789149491433807593480) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408159) (lf 120959567364166) (lf 3408159) (lf 3408159))) (node (node (lf 221207) (lf 1117005970372755534) (lf 221207) (lf 221207)) (node (lf 8634004080183119200394) (lf 9298023799943902789678) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 8560172032700990390284) (lf 16040943823) (lf 16040943823)) (lf 3391835)) (node (node (lf 57727112224777) (lf 981863889644191760) (lf 57727112224777) (lf 57727112224777)) (node (lf 135804116164807) (lf 1135043453861691444) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 93469628776486) (lf 16577650871) (lf 16577650871)) (lf 819744752043212816))) (node (node (node (lf 4764917767) (lf 819750800632234030) (lf 4764917767) (lf 4764917767)) (node (lf 1107986675685179542) (lf 1080973869248479260) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 7315726437) (lf 9298239987019668127816) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 8560280143281303289912) (lf 8658067569) (lf 8658067569))) (node (node (lf 1224996691971784716) (lf 981890282822516800) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 118211393167559) (lf 918844280247222312) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 8707691939896383438856) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 8707908158857985982556) (lf 3244331) (lf 3244331))) (node (node (lf 6509830161) (lf 1135026965952036954) (lf 6509830161) (lf 6509830161)) (node (lf 112713566560397) (lf 9298276001523035996206) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177961) (lf 6272640672762163413028) (lf 16175177961) (lf 16175177961)) (lf 3178857)) (node (node (lf 1400997) (lf 9150449830861283524624) (lf 1400997) (lf 1400997)) (node (lf 12765561280206010400794) (lf 7600923351756606799930) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1153058410315284712) (lf 107763280150566) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 10939072540))) (node (node (node (lf 9740205138888510980100) (lf 102265520603188) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16711688377) (lf 1135030259721961500) (lf 16711688377) (lf 16711688377)) (node (lf 15906676901) (lf 9298239989218691383372) (lf 15906676901) (lf 15906676901)) (node (lf 17248952545) (lf 134153975529546) (lf 17248952545) (lf 17248952545))) (node (node (lf 1237127) (lf 918844286085726280) (lf 1237127) (lf 1237127)) (node (lf 7047028807) (lf 1008919572671741992) (lf 7047028807) (lf 7047028807)) (node (lf 68727060930667) (lf 8117477194329896861704) (lf 68727060930667) (lf 68727060930667)) (lf 3391803)) (node (node (lf 1351717) (lf 981863889643995152) (lf 1351717) (lf 1351717)) (node (lf 113813078204559) (lf 1080969471201902644) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 7305739405685070168100) (lf 16846315699) (lf 16846315699)) (lf 3309941)) (node (node (lf 11745419407) (lf 102258474024988) (lf 11745419407) (lf 11745419407)) (node (lf 68725987057755) (lf 9150485886046581620800) (lf 68725987057755) (lf 68725987057755)) (node (lf 114248065300118170422165562) (lf 97867943788586) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (lf 112161125400604))) (node (node (node (lf 13624369291) (lf 918841538581725238) (lf 13624369291) (lf 13624369291)) (node (lf 1581121) (lf 105557411659816) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 6124949611188743929864) (lf 16577781959) (lf 16577781959)) (node (lf 3178765) (lf 111063828348996) (lf 3178765) (lf 3178765))) (node (node (lf 6107144219) (lf 927853686511222860) (lf 6107144219) (lf 6107144219)) (node (lf 127556839309448) (lf 1135043453861691432) (lf 127556839309448) (lf 127556839309448)) (node (lf 16980517101) (lf 6789203536828359393292) (lf 16980517101) (lf 16980517101)) (lf 3293509)) (node (node (lf 100617059360903) (lf 783705503489703952) (lf 100617059360903) (lf 100617059360903)) (node (lf 1810643) (lf 1008919572671742004) (lf 1810643) (lf 1810643)) (node (lf 16712114405) (lf 107763145932836) (lf 16712114405) (lf 16712114405)) (lf 3539325)) (node (node (lf 63225878437907) (lf 963865983540641820) (lf 63225878437907) (lf 63225878437907)) (node (lf 16980386013) (lf 8855401031261475225664) (lf 16980386013) (lf 16980386013)) (node (lf 14020102025499227619436) (lf 1458226) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 95660598951971)))) (node (node (node (node (lf 106663500660870) (lf 123158389325864) (lf 106663500660870) (lf 106663500660870)) (node (lf 65424633258023) (lf 918839882200645660) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876131) (lf 8855365006862502707272) (lf 1876131) (lf 1876131)) (node (lf 1007727) (lf 8560172056890246201400) (lf 1007727) (lf 1007727))) (node (node (lf 9731956871) (lf 1116994973108994106) (lf 9731956871) (lf 9731956871)) (node (lf 97926681079912863791333380) (lf 1008908577555300392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 8560036922513145774088) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178789) (lf 8707908146763358076998) (lf 3178789) (lf 3178789))) (node (node (lf 1319067) (lf 1008923977362178134) (lf 1319067) (lf 1319067)) (node (lf 51132458688581) (lf 9150485876150976970798) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040714415) (lf 111060070252556) (lf 16040714415) (lf 16040714415)) (lf 3318163)) (node (node (lf 10920940896786378424328) (lf 1134986279256490000) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 135254360342678) (lf 9150449851752004452406) (lf 135254360342678) (lf 135254360342678)) (node (lf 8121147497) (lf 6789203551122010554406) (lf 8121147497) (lf 8121147497)) (lf 878307490117713936))) (node (node (node (lf 11208302727) (lf 918829992434565166) (lf 11208302727) (lf 11208302727)) (node (lf 31339772813353) (lf 963882476215304220) (lf 31339772813353) (lf 31339772813353)) (node (lf 7852630117) (lf 9150512914241415659596) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 1605700) (lf 8658034785) (lf 8658034785))) (node (node (lf 9731956873) (lf 1008911876090257472) (lf 9731956873) (lf 9731956873)) (node (lf 118210990497927) (lf 1008916274136809512) (lf 118210990497927) (lf 118210990497927)) (node (lf 8255266891) (lf 120955406614536) (lf 8255266891) (lf 8255266891)) (lf 3457327)) (node (node (lf 1843361) (lf 1117015865977405536) (lf 1843361) (lf 1843361)) (node (lf 130305886822541) (lf 1008906378532012084) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 91270471270436) (lf 1990771) (lf 1990771)) (lf 3244397)) (node (node (lf 1941669) (lf 8855337954478412857360) (lf 1941669) (lf 1941669)) (node (lf 138003542139083) (lf 9150449853951027707962) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315186360) (lf 127554489745446) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 107214061027356))) (node (node (node (lf 13490004103) (lf 117660831105076) (lf 13490004103) (lf 13490004103)) (node (lf 67623924949035) (lf 95661001654312) (lf 67623924949035) (lf 67623924949035)) (node (lf 9003074085041038983332) (lf 8855446079352376918102) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162371) (lf 1933420) (lf 3162371) (lf 3162371))) (node (node (lf 14429642887) (lf 963880284506996808) (lf 14429642887) (lf 14429642887)) (node (lf 4899512329) (lf 1080981565829988392) (lf 4899512329) (lf 4899512329)) (node (lf 13429734148749317144652) (lf 134149546344456) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3350935)) (node (node (lf 88255274414891845003001860) (lf 79168327188496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130855776862350) (lf 963880277192015924) (lf 130855776862350) (lf 130855776862350)) (node (lf 68727329415221) (lf 8560118002699601379364) (lf 68727329415221) (lf 68727329415221)) (lf 3424633)) (node (node (lf 1433745) (lf 113254932480028) (lf 1433745) (lf 1433745)) (node (lf 68725718605853) (lf 8043699256020504772672) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 107763548586026) (lf 16980598971) (lf 16980598971)) (lf 117658683621404))) (node (node (node (lf 15944059559947) (lf 1008913531129298998) (lf 15944059559947) (lf 15944059559947)) (node (lf 175930450911264) (lf 117653515960360) (lf 175930450911264) (lf 175930450911264)) (node (lf 1908841) (lf 7453115184498247565320) (lf 1908841) (lf 1908841)) (node (lf 3408145) (lf 8707773037675025088580) (lf 3408145) (lf 3408145))) (node (node (lf 14698111115) (lf 1008918477656555596) (lf 14698111115) (lf 14698111115)) (node (lf 50033081278475) (lf 927837185984856110) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906676941) (lf 8560117989505461846028) (lf 15906676941) (lf 15906676941)) (lf 3293515)) (node (node (lf 1035927981531652258) (lf 7895990169053459496976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16443482309) (lf 1008923970718318644) (lf 16443482309) (lf 16443482309)) (node (lf 8121147447) (lf 9002893903664964468772) (lf 8121147447) (lf 8121147447)) (lf 3441023)) (node (node (lf 133053122240674) (lf 1135002771930857500) (lf 133053122240674) (lf 133053122240674)) (node (lf 1843297) (lf 8855419045659984740416) (lf 1843297) (lf 1843297)) (node (lf 139105067245805) (lf 134152364916786) (lf 139105067245805) (lf 139105067245805)) (lf 10939170856)))) (node (node (node (node (lf 2483134469) (lf 136350381572136) (lf 2483134469) (lf 2483134469)) (node (lf 101717107957927) (lf 1008911876090232860) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892515) (lf 8265123239698251857992) (lf 1892515) (lf 1892515)) (node (lf 2105591) (lf 111063023042616) (lf 2105591) (lf 2105591))) (node (node (lf 13892706443) (lf 900827140743299136) (lf 13892706443) (lf 13892706443)) (node (lf 15369576645) (lf 918839882200645672) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803273) (lf 93467615510536) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309861) (lf 134153975529546) (lf 3309861) (lf 3309861))) (node (node (lf 1269903) (lf 1117010368419266646) (lf 1269903) (lf 1269903)) (node (lf 51132458688525) (lf 8043699246124900122670) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577380161132323242088) (lf 120955675049996) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3473761)) (node (node (lf 10994736881380117200906) (lf 8043618164838932889616) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8120967255) (lf 9150485880549023481910) (lf 8120967255) (lf 8120967255)) (node (lf 8121032761) (lf 7231952430489609371686) (lf 8121032761) (lf 8121032761)) (lf 981874338628845584))) (node (node (node (lf 11208417415) (lf 981880387217866798) (lf 11208417415) (lf 11208417415)) (node (lf 66524279136297) (lf 1117004865827602460) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852564517) (lf 8265123241897275113548) (lf 7852564517) (lf 7852564517)) (node (lf 8657838145) (lf 134153572876356) (lf 8657838145) (lf 8657838145))) (node (node (lf 5570224147) (lf 1116998268757737507) (lf 5570224147) (lf 5570224147)) (node (lf 7896134315035445444742) (lf 927853678659469352) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726091) (lf 7305793433487435923464) (lf 15906726091) (lf 15906726091)) (lf 3375413)) (node (node (lf 303139) (lf 1135039058432458864) (lf 303139) (lf 303139)) (node (lf 1062970472097464460) (lf 1008908577555300404) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7718199347) (lf 6789167521225479897124) (lf 7718199347) (lf 7718199347)) (lf 3375473)) (node (node (lf 25841409253391) (lf 8265060158517142978576) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003407790235) (lf 9150485882748046737466) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615723) (lf 108862791794726) (lf 8389615723) (lf 8389615723)) (lf 107214597963804))) (node (node (node (lf 5033271307) (lf 131954482479156) (lf 5033271307) (lf 5033271307)) (node (lf 102816351084699) (lf 918829986595848232) (lf 102816351084699) (lf 102816351084699)) (node (lf 7986798631) (lf 9150593986731289870426) (lf 7986798631) (lf 7986798631)) (node (lf 3285391) (lf 127558113624156) (lf 3285391) (lf 3285391))) (node (node (lf 1319049) (lf 1080973869248479267) (lf 1319049) (lf 1319049)) (node (lf 110514274869385) (lf 1080983764853276712) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091627) (lf 7453223273088327909388) (lf 139104396091627) (lf 139104396091627)) (lf 3473729)) (node (node (lf 30239724216359) (lf 900799095143464976) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033618214931) (lf 1117002666804314164) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727329300533) (lf 111061680865316) (lf 68727329300533) (lf 68727329300533)) (lf 3539321)) (node (node (lf 1974465) (lf 131948911853596) (lf 1974465) (lf 1974465)) (node (lf 68725718491165) (lf 9298077853035035983936) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846250171) (lf 127554758180906) (lf 16846250171) (lf 16846250171)) (lf 123156241842204))) (node (node (node (lf 9887797112474035109892) (lf 1135014320695902262) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 140750441873568) (lf 136347495333928) (lf 140750441873568) (lf 140750441873568)) (node (lf 62129454227497) (lf 6789140484234552836104) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522833) (lf 134153572876356) (lf 3522833) (lf 3522833))) (node (node (lf 1279039888305635340) (lf 1117004870861127756) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 129206509478091) (lf 1116988373152989230) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211051) (lf 115458116829196) (lf 7584211051) (lf 7584211051)) (lf 3457359)) (node (node (lf 31338833174565) (lf 9150368766067990708240) (lf 31338833174565) (lf 31338833174565)) (node (lf 134155184259268) (lf 1080983764853276724) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712130803) (lf 120957285662756) (lf 16712130803) (lf 16712130803)) (lf 10939293724)) (node (node (lf 64324987412517) (lf 112155286732828) (lf 64324987412517) (lf 64324987412517)) (node (lf 140752589652128) (lf 9150593972437638709312) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304224719069) (lf 9002956961756329164850) (lf 141304224719069) (lf 141304224719069)) (lf 102265520603176)))) (node (node (node (node (lf 1006706695) (lf 138549404860456) (lf 1006706695) (lf 1006706695)) (node (lf 135801968418983) (lf 918844280247222300) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990851) (lf 8855446071655795523656) (lf 1990851) (lf 1990851)) (node (lf 2023663) (lf 120958627840056) (lf 2023663) (lf 2023663))) (node (node (lf 1187857) (lf 927847087293972544) (lf 1187857) (lf 1187857)) (node (lf 47834058006599) (lf 1008911876090232872) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425608) (lf 7231952413996934955016) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326247) (lf 129757136912476) (lf 3326247) (lf 3326247))) (node (node (lf 2214830097) (lf 1080983768276009050) (lf 2214830097) (lf 2214830097)) (node (lf 59928551661581) (lf 8855446057362144362542) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200706664) (lf 8707809035685718540300) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3162467)) (node (node (lf 12550758539) (lf 7896071233846752313360) (lf 12550758539) (lf 12550758539)) (node (lf 1549304248956272712) (lf 8855355989767643299894) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 136905775456441) (lf 8117396146029278461990) (lf 136905775456441) (lf 136905775456441)) (lf 1116999919636250640))) (node (node (node (lf 1122313) (lf 1116988376039227438) (lf 1122313) (lf 1122313)) (node (lf 66524816023593) (lf 1080983764853276700) (lf 66524816023593) (lf 66524816023593)) (node (lf 15638241477) (lf 8855446073854818779212) (lf 15638241477) (lf 15638241477)) (node (lf 17249050817) (lf 120959567364166) (lf 17249050817) (lf 17249050817))) (node (node (lf 3691175955) (lf 1135012667535654947) (lf 3691175955) (lf 3691175955)) (node (lf 1646665) (lf 1080976068271767592) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 9002893888271801679880) (lf 16846250155) (lf 16846250155)) (lf 3473719)) (node (node (lf 1351843) (lf 783705503086903312) (lf 1351843) (lf 1351843)) (node (lf 1504245711217672206) (lf 927847081589604404) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16443662515) (lf 6789203550022498926628) (lf 16443662515) (lf 16443662515)) (lf 3482023)) (node (node (lf 1360147563759878158) (lf 9150566924451595370512) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1126020867820175514) (lf 7600959383852160712768) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8255332411) (lf 127554489745446) (lf 8255332411) (lf 8255332411)) (lf 107215269134364))) (node (node (node (lf 13624254603) (lf 837769597188259894) (lf 13624254603) (lf 13624254603)) (node (lf 137451504287914) (lf 1116988373152940072) (lf 137451504287914) (lf 137451504287914)) (node (lf 15638257863) (lf 9150666047623862812768) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 134156257230956) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 1117002671837872200) (lf 1269787) (lf 1269787)) (node (lf 110514207752328) (lf 1117015860944044072) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906726093) (lf 91268860657676) (lf 15906726093) (lf 15906726093)) (lf 3178821)) (node (node (lf 56628540153895) (lf 1008885487810969616) (lf 56628540153895) (lf 56628540153895)) (node (lf 16309215443) (lf 1008918473160097844) (lf 16309215443) (lf 16309215443)) (node (lf 16712114419) (lf 129753378816036) (lf 16712114419) (lf 16712114419)) (lf 3375485)) (node (node (lf 1466419) (lf 819750793317302300) (lf 1466419) (lf 1466419)) (node (lf 14832853197) (lf 8855365002464456196160) (lf 14832853197) (lf 14832853197)) (node (lf 68727732084845) (lf 127554758180906) (lf 68727732084845) (lf 68727732084845)) (lf 136350381572124))) (node (node (node (lf 112159850864778) (lf 918836589504331834) (lf 112159850864778) (lf 112159850864778)) (node (lf 680003) (lf 918834384642424872) (lf 680003) (lf 680003)) (node (lf 66527500509225) (lf 90169080578056) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473693) (lf 8707908145663846449220) (lf 3473693) (lf 3473693))) (node (node (lf 1279072873654468620) (lf 1135019269370642508) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 129207314800843) (lf 7527136368864564609070) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 7453367388276404027404) (lf 7449731119) (lf 7449731119)) (lf 3277139)) (node (node (lf 57728185999399) (lf 864770297587728400) (lf 57728185999399) (lf 57728185999399)) (node (lf 5839151127) (lf 1117015860944044084) (lf 5839151127) (lf 5839151127)) (node (lf 16577880279) (lf 8560280132286187012132) (lf 16577880279) (lf 16577880279)) (lf 107212047613968)) (node (node (lf 1387172460663054386) (lf 131948911951900) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 876645) (lf 9298276011418640646208) (lf 876645) (lf 876645)) (node (lf 1153060609606975724) (lf 115461069619256) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 109955995164712))))))
set_option maxRecDepth 524288 in
private def p29819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9f4179435b84fe0d6a7c8c1411f213e560a18f949faf049c7b24fd58c6e3aaa7bbc4b11eed0d8e2a483629e4b0a147924efd88663bf2777c1451ddd3cae1428f2a805309ec014429b85020a6a185c28506150c16142830486070a141814173828205ca0b7c14102dd05d60a0817483d705140f541ef828a07ba7e9c28706c505b60a0816c85770a0c15d41ed828a07b20f8c14503e106960a181a4857b0a0c15e42b985060ae215ac28305690ade14182b6860f0a141834309850a0c227e0c2831f813eee1228fba9fa3112c7644459828a11627e7c43d0ad53f3604080b482e311ac0b846878d0e04327e5c43d09363f26209856a8d471d4435146bd8ea21af20a9c16f080e054a3a3c6e70e8d3f1e1f28b7e806700cc7df8f389f8b04bc06e4fc3805e00ec1714fc1807611ac15e4fbf81320254007429184f20a427dec41500123ce27ddc57d1f73032411243f787ce0fda759c0ed1d653ede0658f9a9f6b04847d9c0e501f53ec6077808d02353ebe21d849e9f5b048c38e80fb0d071b743414fab8b9e097a7d4c461093d3e9e281850108453e9606482209f471c543a7c7510e9d3e86230849a9f3f185c30d85fc9f3b18ec27385fe9f37160c15683909f332a147c88f978b060e427cac2850982108a7c9c12f0c7a0fda7c8c02f02e53e3e23484650c4107a609e81e89f1b173c1304f0d8c763c327c5c63f04ed1cae2298025090a012c39586638e1e198a7c4c12b01b93e1e06482269f0b0504230816e9db304b413b46ab810e13f43198f270a3a197676c86aa8a6b021c0e0445788ae14d4107840502ca19743924f838b9e098a691c6250aa617a2689c50d0a12108a684c13b00aa065a682c64707f533fe67f8d091a0a0c446914d0999fe344c1878d089a2b0b4421582909a270c5467fcd151a260c6c67f46679daa199a7c0c61b0c2a16ba7bfc6270bd13df6065838e9da309f42588ed11eed39f618b83131cf93dee00c82929ef314ec29f825e9eef04ec02c8196852710c41494651863e10c425482790276015400c86508dcf1c3c3734f75821e045406e4f73889615aa7b8c52b0a4a18827b7c4110826176a542c46b15091d2e21d84611e751a9e325813304ed1a7631f86028ce7049c31984fd010e092c38887170ed61cfc34286ab0ed219cc39e8f6d0382029c054851b0a3a064422a802300aa00442548427032e1aa4353870f0e961964390869d000610140b280bf0ae2043430980df0b66098a7b6c4fd010e06fa7b5c51b1ed31d843b187389ecf18ac1364f658c660fc27b1ced50d1d3d8679d86390c413a063258e809ebf167c2d286208d6b1d6435a4e8182660fea6b7c12b1a8b024c05a4d2d9a8a060c0be8d2c9a8b365c0bc8d44885f10bc21b84331d0110be6b6842f1add3d767ae8e75086a3a927aec42f086239da7adc4230aba13ca7acc6610dc13d5e00a828e9eab0a0c01a809d057905c60a0803b039205c27a9c6331e2e3c9c7a8c6d11e9f1dac3554f4d87e23d2e07c8f498e263d1e3b1867a9e8b04b47a1c0cb01b93c562b78f149e8318cc27d83431e7f147479eced90de13cee2e585c908453ce60a081709e57017c1834a8582822a1274acd1b1cea3cac7334d1b9d2a0c4c1888d1a9d2b3a5418f8d0e9e6f12f41838303001617442114f3582f235ea799ccbb199a0c446624f31887a168c24d4f2f8212029a796c0e707553cae18c83111a013ca627e851c9e4f13f40ab81c09d6b027475a4f2580be0c22791c5d106c20ef2790cf211cea0c7468d4f2186360c846804f1f9a2e3a7c18f8e709e3b04a478dceab1e330fc436c87198e361c6278bc2331d553c560ab84fd0382042c10a4f13819204b412080dc9e23171407582529e1f175c786c5010c413c2e2ec86209e13123c2d34eff8aca180222cc54903dd0a962028eff09a500a622c802905493c1e0a680491e0b1a44330c75b0cc116c62e786208b5b16c430b85ac9e071cbc3494f01830e0532145c27905153bfe39687590e3d052e09b814a9dfb04dc00b81509df709e41494ef98952133a77bc4d31de71b8c397c74b0e5d1a9677986a48ca3065c35286510dbe0a4a77ac58701a20892779c7590dbd3bc606b80d302353bbe2a385d903e13bb62c380d1071d3bae08687070ec61a1a376c6ed0eb2199a774c59b0b421882770c5cd077913561428ee089a313541ff84d09dcf0364772c0d502353b8e253831509a53b862608069060d3b7e2eb825e9dbb10042414eb58a1e0d32303c50f06a1181630286150c0d1a7e0a28eb48cbb197434f4edb8c2614743b48ed98ed61cda76bc7590dd93b563ac86a48dff032c08d46578cae1bfa394c44d1d91195632a87289da7004400a8d009da30bc4767c65b0d513b362698ecb8dda1d643964ec9827e054a377c6270a39196e32d86ee8d371d6434d4ec78e961a9a762c45509093b0e0558ec18e2e3afe39f86729d7b033c0074ebb819a003a75cc0c7001d2e3e04380a8950b00ec0b94a7b94f608ec1168239150929ee53d8b8f045e2a8a53dc231047a29ea75bc31b19913ad629f81ee9d5f379c6fe81f51ca1053609b814c9bdf37bc7574eb19bfa379c0f98d5899a733a466981f719f537be7588d6103e637ba759c615033e098a758c1f503f23502757cd431bc607dc7034ead806600dc08d428d84f20a32755c12904d9) (ReplayFast.packedGroup 6 0x2e1c852806d03622da45c1863b03a22bdc8508ebf0e2e42445bf909387ce0fca848c63721260fc25b4d0a50362408c5c38a0116d22d8c8518b7f0c7a42441f38e4aa1bf09bc86ec0fd16f31a0436c4b69a02e408c85290df170e2d245008b6921ba2dfa5b4c63500da263408f905d1e3202241e48b7916d1436e04480a6a14b263450090db21a62d8a851c98d140201cc80b8b49023e18dc85283d321462e0a86dd023170e405c5a4898d1402047c27890dd21b62dfa870c3eb0675437e28981dca1bb18f481f50db9e3241661e1860506ea0cea811d01716922634500811f20821b6438c909916fe4164036807320462d8c81e8b82a137191c1f95059931a047c82086d90d0219d485080a71e5e2bdc04483d7079e2da45b18b79a0422de2811c98d023e410436c871921322dfc3158cf500e62d8c1f28e4b079e2de484d905920b6408a84dce4b098a178c19d83751ca1405e50081d7039a2e0c53b8af721b62e1c31f909b202e2dfa84dc98d023e18cc852909516c6426c7eb50db931a073457b8a7703ae2e0c500811f0c4e425484c8e8116fd436683b8290a1af132c85350d585d23ad2869c07319e943460b3800ea1230f0c1e69090a19f06647c1508f81ca423a866c4fd1e4e197428d50cb88fa011428c8f0d0155432675f8688a18f1c1c37950c58e6e146a861c64b07f1430623e80451fd542fe14e8342a17b185c30d8602a17718f42e78602a17318ac82e50b78afe188285ac2eb216713fc1a045438a861882858c4ff037d42be32a8690a15b196c34550ab86ba0ef430d838ea15304cc1fbc63d07ed429e04384fd1e29428e1f8871703a2428a852c3d300e6047c3198fd70e2e3afc05381090ee1428e57b8ebf2143021c053509f87d20fe284ec61f0395426e2789092a1330f5484bc62907e1425638b873d1d7e1c447a7808709fa3ca429a81810151424e1e183c92123180c2e68b78a11f16ec12a508d8c564222845c2950661422613785eb210f1d143695085852a0b9a334c077090a1954334508382523c62840c35d1ef93f763198fdd1fad41fe1748340a0fb18d482c507b8c7a0fa47fe50798212417283bc6990dd141d67a7866ca0e7171417583aaa0e33aec113506f81160d0a827c121209d41b62ec83c0a0d7038407d50698e2e042475f80a6a0cf01e4007506586ba0f02831c2e9200b13ec802506181120d0c165851ca0bf021c82ec26f2016029a82dc4fd20b3406482bc7430a3540ae265862707ae039c2dc82eb0bd640ac1d550558bd61d9e3418766a0a703ac2e282548cff19fc05350518ac217f2827c3d51e31413614a8376a0970a5419a50498552108a823c02f1e7141167ee83f09e5f3cbc07e504388c23ce2820c62b04dd40fe1f483f2a07b191c28f503b89f60d0281cc46b057540de08b80b4a06b0f94819c13107e940c607383cf205f16e41d5502d87860fd2815c6cf0ec940a604484fb0152061c28e502389f6408c57b502785ea0efa812cf0309a53d2e0918f4aa0472da4810c2f51d69407e14e82dea03b0bd480dc0f10bb20efa28fc3e507e5146628f860b0a3140660909014a02f04cc1fb50158c6a09ba809c5eb0c1e146a808c13107f5403e14a833aa01b022413780a9201719d436c50098c6e09ba803c4eb0ad217f27a5cf4b1fad3c6631b8f18a00b02241a050038e7a1472800c4fb053e0d0a3a1c6db0e85193e32786de9fff0f0c1f94ffd82620fe27fdc13107ed3fe67ab80529fef13ec28e4ff587e23fce38c87409fe31bc43364fef89fe07027f6c4611f213fae0548fe99e1a14727f3c0fd015619fe75f867e9fcb195c3724fe38b720ea27f0c3131acd3f7e08c80dc9fbb17ac7edc7450e253e667eb8ec101513dee09783fa9e333c641374f5b88823b227abc02b005a046a79bc0030d153c8622f8f1f8876126a761cec31fad3c5e08687249e2b029c28d8f0d8cee1d0a784c505069d3bfe21d8fa09da30a9c1c84e7d8b723cb268ac08901512e3e39e851a8eeb15240f8477388863d6a22bc13908ad1cae165872a8ee3048c7a6476f846e3c52019c14100651db60a08f988ed73c8478f4763863239f23b0c31f1ef51d6e00a8d148eb3172c786475180b23b423a5c1410e950a4e13c82928e7f09e47ab471b8c6e3c5a387c2851e6d1c2e2bc8f088dbb18e477f41978276065a0cac13b03290bc60928b8e82cb04e40b2414f84fa0bc209bc137029d054609b8150851f09e4147435984fe0d62342c6dd0d091b6e36e86da8d9b1b7436646c38dba1b0a359c6dd0d6519de36e8676821b1c6c08646818e361a0237cc71b0df11b3e38d870a8ceb1c6c33a46998d9e1a62335c6cf0cd51996367866480071c3c001473d8e7e1cf237bc73f0ded1abe39f86ae8d731d4435c47458ec61d82383c7630e0d1b1e3b186c68e431dac39046598ed61962382c76b0e091bc63b586f08d8b1dac36246bb8ed61aea39ac7350e891c0e39a87028e031d6c380471f8eb21c7a327c7590c9d1bf63ac86fc8c271dc430947698eea184a3aec76d0c251c963b986128e471dbc30947218ed2184a2e3c75d0b8d101639084048e3f1c7c202468d8e4a1012345c72308090436345810c8d131a2408646858d1a043232cc6850219000e32c80028ca7194c001464f8c9e000a33dc12307e21c4c3b1867b1f653f6619d830885e7)) (q (ReplayFast.packedGroup 6 0x3c028c1c217049145f605880529d87004c8c14c5b804645f2197c445065d1bae0938ec2827704ec21386ea8dd31ba40f84a4b98b6292a8f6c3c518b947ae7e3828e8dd3102c764466b8dd219ac8c64c5b98b60f2463051e980da06ca8f3cfc705214796168873e9e0310b478050f5885a05321d1d0f5068102ee1d180baa3c7098c0f851e196be27dc1e48b5ca3bf0dcc2ff51598a7e07c2897c01b22b23bea858c08b2161435e0918701a25e0fc2370c7010dc13aae31b8eab011613fc86b51dd8c6a13ec09291dba00609c2811c4f1204547663198fd7225f3fcc28e510b8b8a44bc88551d78c6a09aa801d0030dad475609486370b720f1c7b390870bd1474e1cc839b15990d8e1438362888f111c76451d1896e0c0a86fc031056d17b631485eca0f30f5c039811f0c4e41e486f51cf8bb203c413150898c5616e484451a58862469281cc03b2071473632085ae8b6318ec2d851cb9f8e120a81bc10f206d3ff63218ffca343015c18b91a0a393117c15c51c7842e07aa8e2c6410b4e470e30f852ca38317341dc51bf896e0c1a8dec4c1061146ee857814ca36f015c25391b6829f129c0a751b98b9e17fa229c453059612128dbc319029d46d610b81eea3670c7c1474e9b8b0e3a6a8d8c2b5057a00c41734ecd80ae129c18c8ecd029d31b600b801318d946be0cf80ed04b946b67f28efaa35718dc1f8415f8872006c0a8415d827205740af8f368a6f048486f40bb817614dc1ad47578db61d5a8d4c63104e142e604381252171469e209840b093d469677d8ef3099d468e0ec849c9e2b132c78a51a187460bca8cfc2cb231d467603e81dca337015c0a7519988a6120a7a9c08b1ea53d6609b9077051d012600a82911eb20122352c6a5051d465e76a8196a32b10442795193883215aa8c8c01b21b204da8c7c0250095463602a8074a317006c86c814ca31300948c3c01322f9461626080690349460e34b91818cc6012a375c4a90e3d195e32b86eaa2ff022c086517d80961984348814ca2f7001403f51659df64594374517996f203ea8bbc01308720b3c86c8150a2eb00c415d517380b212c4179407780ae01da8b8c4b709e545be16d829a899b1cbc266432f865e0a6a8b6c53f03d945ae02a8076a2d30b3c148512d803644b28b3c45f05750d6629b80bb06b1156e2ad87350d291d2621b85330ab61d248b2c69902a1458e017816ca2c313f428d515f8b761c828aec63520bb049482e515b80360a2c8acd0770299150e2a38542a2af15bc0f08231042145562dd85eaa2a7191c7fe51038c8e3dea878c46f21e20b8a859c08b216542661e385b90c52048c8819098a2a3018c02d8334a29f004c0c1843703f2012c7828136a29b11bc170514b81e217641de51498c7215942d551478c8616aa047c08d011e003a8a2c04d001d427e31e909ea287402c138514181ca16ec12943e987d24502861c1332185450631e84f10c0544fe2c28228a27b18a41e383f0a2770f141758e90a273190c1fd5137824e436a89ac575018a0852899c3d501f944c61eb9054a25f1b1c3ae512d88720a427fbcfdb0bd931562b78214989b11ec7fb4a21989a28841cb8c1b078e30a2510ca2107aa3052626c39b072a31341e38c549d3703441c94e6b99fe1d8c735831f1d35290e1e883d3078a290a895c50f013a0d3a3a3c7470ab143ee06290faa25307ac6f7512784aa449636386d2a1af3d440df500982524022824c29507d6173417a8b63200e0ee4198811706c2136c824834a971f0f5c2658627024642645c79044a18b047c313807321ad128e39090c48943128420384a29e5f047c33a86811e5d44860399120a2470224890c11f2132447e76080a6a23b0664131511b818a15d408686c10425432686480a6a2330d741c75117888615aa88ac1232131444e2dc85eaa1cb439407d5111a22229141eb8c40a2230f541e88a36a21f186c7778224a21b1bdc38b510b83c23c42884c1e104a544060629100a20f03441c8510581960e42881cfdb0bd144062ba81e121ff084c361c6c30ed141163149044a1f343e41ae861b077943f61438285077543ee2ba8212a1f30d741dd838f05fa3af287bc2fd01de0efa876c2f521d943d634286faa1e707c411250f1807e02a2877cff1015143b630a861921d70efc08b834ca1d31d9c07e50e787be4072872c6810d95415607285bb20aa03f25c7c7170c1e2e3a852c3d50cf541ee0658ed0a0b307e46bb5027822e0efa7fdc3430682114c85682f29f9b0d7477640e981d2094a7e3c6550dc12e1e7ab800e9707119c15d4b7f826234125b1c5cd204d2d5e17a83f507e6043c30a83be96931b3c07385b9021a0dfc1d44a779e6a36c2500cf4f0379263653b8b63170e28044c681d51692048457b8b7f07a63c6257bc63d1ff529de500898d170e41ec5bf812300fa13c40ea81cf03b22d2457b8a771706416427e8637131a0fc478e87110e2e3d3c39e8f29025611f40bf8b57038201447e64b8794022e1c7e390a4a1c70c4c72150a596c62e1c4c681d5039e07645a48af7170618ac265905a9f8f3f1c50090a516fe428e1ea8e4a9f8f280485181231f8d428e50090a321323f1a852d0351319428e38e86db20822d240ea898ca123332c63f817b1915408e1f5869ca02f0db47704b698e0e1c4a4c6c98d1402047c80b8b492046) (ReplayFast.packedGroup 6 0x61c0bc8da09b0310c42158d80a64310b421984391cfd11962328f38a63f35ec1888d72990f05ec643531d87c603ca98dc45b263310ec24e47018c661c028e9cab3155e0e5c5554ad1a3a62b42989cd8d26254c5698a8189262f05f46df53159c4206046cd4d8da62a363463f531582fa060c69753139b3635240bc8ca0a61f38846cd81811941424698790909b1b05dc6454d3d9c1632841688e20988b11fc23e8c449a4f34f40c081871a4d34f669e81791b194c3e98781812623061c697530f9af205e46df4ddd9bba325a986ccad1c9a0b44717530b9d720372984c431085d400e31a900320314c1e88690b2a60b039429b45c58b8a0eaa981c4790a394c0607383c923e94bfe31a8270a5fb10e48ad42118ade084297dc6350a353fce7f98518a5f30bd41a552f78c6a145c97ac74320294bce088811901694bc6141828105bd49862dd80e524c14bbe2dc80e7079e0ea2930d2610bd54bb688c83eca5d7110c8f7527b8626385a90dc1ef04bd3d36937927a9cdf045408c806b1d71041e90d810704a539ae1f085fc99ff049c7a6476399fe39ac3b18321063a39ba7edcfdb1a453d3603983d31e994ba61758d0e8d8f07843ae86c722814b9e1ec90c2a5cb132c8aa52e38d5e1afa94cd29917ad4b8607392aca5bf38842c88e24a5bb12cc27952db878e285278dc4f10d393a36276842298f718dc78d40a381460fc2162cc7b03f239dc74682c5199d490692083faa5b318a490b52d7821e0fe296ac61d0c3217fa969c00b00fd4b46155803ca0a3187430c9050a4e3005c938419f833e01aa965ce2b19de0c7c70751eda3da4b2a967c3d91e494b361e48bcea597444463151eda222312488891eca5933564963cde703ee3942962c46305794b0e049834aa58318bc3188bf4a57f0f245f852bd80263c1a5a8cb5916a60f1c5a852bb93f627f41e38a02a573118c15a52b5943a0f245f952978c664a5a46fc8df119f4ad495c8397119d237e46f892ea5730e6c95a52b78c6218d461248df922e0e5446f52b5921e0e6446a52b397ee0e545f4527d887649f261bc3d7079e30da958c56923fd4abe090928d16f203da956c12121ba4a32955c4b9060d3dce29f8f72a553017402d811a98a7078487d4ad195be0e545684c139826314c1ca8c2498270e6c1cb8c12a54f0a1c1408376a54b034493b8228a5470f7c1dc52a1821e3e3294fc0e702194a262dc9288a53703c494d5289879e039c944529d87a20f1c5ae529b87be3c8a94cc3cf179d4a5e1e98770a52b46c416e529382ae44d2948c6f90db14a3e22d849ca51b0484136528b88261064288528981f61d9e3b38d22819b089411180cd1e714a1e30e861909ca0fac2fe52858d96094a1afc35f071d4a0e1b082f507714a060a08145044549fe22d849aa1cb450407290e4a4fb116c24c45078a16141a93dc42324f30a1c141838aa4ef05141438549084549d61448334a4e703241228f88a4e310cc0a6526f86be3df2936c35f1dd949ae11c8f66a4d3048c4a1526787c60efa78dc1291e3541ce8399265a18e42d2931c5b901ce17a4930c76701f5497e14e82e0a4bb1af4109525b9c4238541618e0a9bbb377c1688ddca4b3034411452578c5e154c7fbc3d51fee445292ac0db05cd494e30c861f0b4d3eb67d683f0a4a318bc57145ed8e8a17b2638cc711a320b44680524f80620d2a926c5750d8644d2925c10f0779198608a82288ca719843294f1b87a63c6a3a6c7450e9949261ee83bea48f1af410a5245858e3992684ced51a11490e2ef87209d83034411344cd899a1a4a051cec1014549060888390a47f382c65082c51c2948f60908f6699871c1c3694cbd81ce43a488941018202330c1608cbc82030b3c1648e6481ff03fc0818100a4770f5488a8f490201429631490a4a47300dc0b95237848e128291ac775045148ce6b382cf18fd30ce6228397186548c607882649ae300ec79c4d6387be0d741bb42939de60a4a63ec2c11ae131ee6b18c7b058231f26b1c2c9059e358a917c3190681472616c80312391484e01882b8a397472c14750d1828a4342907c125241d44ce0919132a0b718d482d505f824a417a906c45b2425482e906920aa40b049c90251f7879247da916c017029942d604590b4a0e703ac839500787d6401a850c12521413c660938f1882a704fc0a9522588724892636c01b18d90fa62e783e8a4570f941fa5041824241025b1c3e316c548a60978f428ec309e43b0475b84f21d6a913c0931e11489600d828ea3cb10ac8f2516588724592911c055095206528b4c43522d10eb61d68308a20f161c883522188b61174310516f887e45ba90fc43f053548761ea8fdca43715bc10952198332473a90bc3f1221a0d0a90ac415081a1262909c4b30876108a908c03502350cfe044833ea41f09a47a88534996f32dc907920d059639ca907d20b197532de907920b196d483e731920d85a20b14744520b99960b0c66052098a8607c2903c1e103fd418627d80890db21b5c33a86f90e7a418405445078a0e108a5abc3db16ad4816043911f1fad3c7631b8f1ca407022427d8342a403019c1d88308a2cb006c8b251ff8c3218742fe51fd8c72169a8fdc12b1f6245128fcc4fb23b147de07391f2a3eb048c07d51f3824603f28f8c37b06b147be29f856a94770f3c51d4f018026))) (q (q (ReplayFast.packedGroup 6 0x13ec044907f01121b6436b86750e7a029c9ba806d098a0cda2f2c1e11bc504163138f148157102c27940a5814a041405545518aa213242f253ef8c56039c1e78536a7db02248ae53eb824a43be04490ef2405449e1f88b6907553f1e80c80e5224d1d6e7e3875aa7d3173c34e52e58c4e4b927f9cff31fad4f9e11f8fd4a7cb055c04384fd0a6a41d405453e384864f862be85aea7b7104420c81f1019934769ed8d1ca7bf227444d800ea7bb11ec0c64fe19fc235ca9edce77063e3a929ecce73063e3a8a9ebc61f08ca089a25bc4b7061149ee676927b1c154f560a1813f03654d66199935906754f4e18f8d7aa7a310ec27993cf8822102424d53cd882a103424d53cb882e103c24d53c9883a103c279441b88361034279535182864d429e3ceed15094f168838d351ae11c9e11d855303fd1ad62be82248d3710fc22f82d5093d1136226829a840b115424141e981921884114825b2411059674685fe80031154102817f090a1c9c34d86b502ca00040f4515b888a45c2857c32700fd1ade21c82cf22b5114e21681871e0242bc2294107846207842dd8553020e1adc90341078d761b1408353c38ace157c21153c18a1a18829dfc4e50a590ad622f82b4a77b0f7477053bb87c643da9dcc0ef001d43a687485e8a76f0f949c650878bd2421c8d453b5888613ca17fc5d108460bfc1df53b385ea0cc2130c0f10bb2098276cc2471db14ec622f91749da315ec76847578eae16629b6c6190c2e4db29d7c24703b94eb630c8348a7570a9c83d861f06914a8e17d92a2a75314149475361a6c2108a9d3c63d21254e96154850b069d409e1a4834b0c3a409a836c0f120d94e8e2628334a5af18f41ee92d7249117462e885d508454e86282834ca73f024c1a7457f88ba15fc211539d896a12dc1dc539b8c8214b29b7c64126dd4e6628289bea72f0f649c64ee385ae265a396c72d1dc54e5602f800ea7270b6c02953918af63df27c4c04d1f114e3e25382f29e0f004c03f809f1e0d46f62be862080d301a48de538980764e229c6c12f07e94e2e248848b084505d67568174a71311ac15c53878822102424f53858a8607b22a2c5450a8218821c9c57f0c4215141c9538388c205ca3a6c74d1a454e0629d85390c414a0e2e89282a6ff173c132537d892e14b27f7c08b1fdd4dee27f81570a694de621d8498a6ef15e42bb84229d1b1374746537589f6146a8a1c12522854dce09280890c6a13ec7f55371848a3e1a9b7c57b0b4d4db61538ed102320d3a9b5c4972399450e8a180a883c7078c1095369891e125479d53678c7217f29b2c2a722554d8e23d862d010e3ca432e8f26a6c3002c184535f8af60e429aec64307e54d6e27e808721814d6625b830aa6af119c3105355a44212629a9c47914e94d460a081caa13b4274114534f806a0ada9a6c12504dd4d2e092863520c209ba981c62d26054d268a180a6a46b13ec754505789f6415a4dfc053005600c41a749bd856a0aec01a834c932f00c40294797897a0c0a361c5cd0d8626fc3cb85651327185430d85aa8f2f17343cb89a10d86091c4df46c38b9a1e5c4d081d70d8525c624684931e751b0e2e6879713421b0c4de40d181a2441c7768d3524691b0e31685cd12e213f42e789970b66261c9a3824112ba264c0ab856f0d86455a9a3c12d1f151e5e3cb826703b926b630d89478aca47f23cbc5cd0f321e5c30e86150a5a26ec4df895d047e26b44a349bb8922122c79d49478b9a173c4cb85b30c6209ac36886c504a603944a349ad8b9a261c3cc87970b9e265c30d81df03c2264c9a38f3b0922124c4df89ad019208a469a8391073226ea9a3c461268b03241145343825e44e282bc63520ae09aa9a0c43b082212d47af849aa1af18cc86b533f82120d0299ec6330c522ff299dca1726732fe41e78beca66f2b841e789d4a61311f428c4d8188723602960c4c526110d7e2bf835ea4fb18b496052498b9a4922937c52124f941be27f906ea2d300548b450f98c864042760c57f24dd35c62c38ec09a6b11ac6b84c91a1fa43e25d0cc91174234d45ea4ba1846608fc5d04d35846e2e2a5c4cd35266e08dc11f8b88a3a72b448e95337972e08cc5e3531b8a424c6a99acc1f18320f2451353339c42366c0bd8d48a663388c676831f1c154cbe779828a8cd719ac1474dbf9b7e05dc6bc4d3182fe0614698532d9b3e389c0bd8d4ca657116c21f849ca653063435186d4a64f36c46af932582f6396a952d2a51dd94c8e7448e63058e39ca744c2c1059a3a22288c45b0a2143667a78f26a0ef0a9c8834ff59b5635640bd8e4c88cb00bc2324f59822a0ef2687c30f1a1d329621c801b1eb132366468ca5030e05e46e24da197c242cc5824d518c663fd428d4d35952a2acc11a8a7c98e7368497f4c6798e605fc6334c9195822a5c11a8a7e990b32446a88d351909324683b8d3502ee324283bcca702f2368a69ac18302fa34d279acdc11e6a3332782ca971e3a2af2754cda1202936960948123139136863a192fa991b3234640817b19a134ce0c181791b4932966bf81811a61323e0af8439003643620a8c15f20ee4892023c013008e3c140a84c878bfe0dbc3014c83885a3aa263acd33190e320c63a817f18ed321e643818502ee323a643cc87194934ce6d0818902fa060c6994da19b4234a40c08d4e9b43) (ReplayFast.packedGroup 6 0x424e7ea923d251a24bc49d862321254b5e09080e701f5465e2dc862b0bd137de02b8313002e10e42588efb232e1b7a6f9c283050e37dc1bd8df2a4cb075c489522787021962892d125228146b61e187cb11da23fc09080e7232345e482040bb803610e418791ad0175088e2be8222a25f10e4897515383ae13928a6cf9326ba15aa839c24709c93cb677783b89d3709140f748c5a12a19ca45ec4a70622133a458c40d1d9122a60fc9190914310e40a6483189fa13ec416c831286a239a3dfc431099e3bcc39f478f8c3617fa33fc3c520e513963c788b109ca19fc4628009001a0a04142889d114220b49ef88a90f7e048c74d48a98cfe2314004800d09ca227441693df117a22a43c788b107921efa74dd44b10f522f61f19440913b0a0c14292c2905b19fc462882d11520f84a20482d8f1e228445887fb105a0f1417590b50de61bc438387110f7e3cb430494008f1f139433f8af7118913963fd81dd0cfe2314004800d0f1e4f7c2728281050a21ee1f583308f1f3a6c3c7914d1162049c44e83c30cfe231431d87fb105a139c8a988a9216a41cc378887b0e22173c1f885ff0c5e159445e51538cfe50da8a6c89d0cfe0f9c462489d861a19fc46294411152510c44e88a125ae22c288fc087024e029a74dd443114122d603680a6914b0df41d4489d850a510c89d88a0912f125c16e4863824e447c1f8467f8f7e19fc43193b71161218e43188bd072e49e445248639d361fec4168863116218a409183d5229a229444e88a901ce16e49748b49112e1d0445a88a109fe3bae392837d07063bac1d448b585020a0c14282dd069211bc24b84f50a3a22d274dc7fb105a0a0c142808701164b943c7489d90c622c4142828720da429443d48638cfe1d8e321851e8cff17743b1841b10c6510c45092650cfe1e3c1ec91528cff0a1c14285dd0ec6106ca2188a124ca41b443d87fb105a022c44e83d7023e01cc33f48638bba1d8c20d8283050a50c474d47638506218c3b18e9b289e489c45a4e9b9162048c314889d07ae1fec4168285050e22841f887110e261bc47a38745216a42cc454906d10f64fc418c91548ec7218c45881230c5222741eb85dd001a0a0414282870f1e01fc3b183f107da1c4c8368f471d3621eaa27c89d0ff620b41418285218a4b0c3c75265915222741eb87fb105a0bac9328e7c90c722740068281050a218c45a8e95289b076403f544385060a14a1848638ff620b41418285218a1e3c43192e5a5862282431c7fb105a43143c784fd0c4e0f5c1428287205622a4836887b25ca1d7c8af886321f222f2a1ed43d28861f92a25c4c509ca22d427d8d50a8930f74a2047fb839e1fea7f5c62d011213ec23d8feaa88f049c6a85445a88a24bc3198934a88b18b4317892a8ff707343fd544392660f244935441850a0a1c8e050458b764112a1ed43d079e0f5448e543d8fb20f1c3ea50c7a076431c796467f8cfe3a6e03993f090c70a0c143856f0ada218c74d88a4a86f0f8446247fb83a21fea974c28707360e5445e939111494b5e44e878f001a0a1496b87bf00fe22a403992e8a4f30a0c143909f81960e323fdd09f0ff545362bd9278a13f50d445088b509f61e3c0448281050650dc84f88c50c4e50f4a2080a9218219d444b8741229a1472a20c11f0f7d50f6a1b94410f1d427ea1b88b50f1e427c454943d288301149788896a13f50dc45a878f286a22841408283213e011444b93a711620b8c23793cd23f20f0ca1f509f916a50d445084fb0112427aa1bc8b50f1e50d445084fb0112002401f8053286e2314a1e88a9213f5104458812f213e1efc44e811f05d602a47f8903aa883049c31980a91d7e19d438b87411fae14741e1847b117a50fe2b292a6a87b0a1414385cd0f7e0ee41e183e307ba2274458943b80e61baaa1bd43728730a0414193cd05b950dea1a9437114150d62879434a86f00fca1b9343116150de044812701523afc38b91150f7d50d61418285013a0d42a19c0db0b5950c62828348a16344dc83a90b08c0f0274303536f892e4dbaa17c4cb1aa150b61869164a85717e42f98620a85309047d25427848235c20cfc0ed033d5096091942387923eb2822c3d502464112648c3df192117b61ea8f670bda1b4aa10c4b3096a18828c5c43923154a962c392a4a83f13bc26f8422a83b15f48a453c79d6a4f1a8c9c4092325506e1888e16a6431dd40768ef09dc30f8c7704d6d8c3e18642d74d6ba64236046b684271ad5158e2ae856308454f8e32293e2a8330254a0bc067023546e631f91b8a82b19541025413a7b23462a08c57d045149b614182ad24da108a6a9cbd1072e2f326a7cd4f0b22354aa07c955046a2542a06ca9f046a2a02a05c32922e1464621c9190a81315ec1c754078332072aa02c5b92807039c5b4540182460f241f853ff9ab2060c65653fd87a63542594c23716513da67b4851683eb032491c40018a6607d400052598b0e49629fdc1a10bae09929e3d3c71f814fe60d381caa7ef001402953f58826102c24c529f875e1e5a1a0c08902424bfc8ee86d9253e0d029b8c57d26e10d0636b873d0db21be433a8635024a4dd427d8089084e0d0405384a700de134c765938ea7e7402c05250a7823e01cc85353f181ca03f283fc3cf19793b663228ed896d3048c1e48f6516d20ea278ac6d90df2)) (q (ReplayFast.packedGroup 6 0x1f4228bc22d1e3912ae4279343017201b41e189170c6208ec25594490fa24b8448544ab922e02e403683c312321f44201c553047618c4142828702424ab484380df01ce16cc1e0890a87ff039c1f0890a86b71b8414640b9916202e214fced903b902e625588cb0172100c1408285066a149c14f851708050a7e05c840306b612ac1ff88d50dfa510c481829f05020a0c7448e628dfb0a041428cf087ff02e467984028173100c1ad84ab01720a0414186fd07fe145c16e868706f2077c1e188df1f760fac1ef886f12661f6448e85750c4e039c2dc87250eba1a043a28f7f01f6152c09090730b59145e255839506b60de41e1828105060b7446f83df0f86145c46846fd86b612ac1e1892b072e24d41ef87dd1242145ea2590b487ff0d6c1ff86fd107611bc20184ab05020a0c14283350f124b0c481808b0f221d0428b479185060a14961890305021be4800945311a9145e26286870a2e189c1f589328f131314237879d010e0f0c28c83eb07be1d0449987d9123a047c5a446fd86b60ffc343846f095650d43fd89030c6a1bf43ce80890a3a4dcc3a0803f0df24bc480088d48dfb02442068415025602d4028849c8d0f13ec27e8903286a20ea1ffc46f080612ac05c81df07860a0414283ff0d0e4e8c7f946878c660e5c1e18283050a1e7c7dd83eb07be1e243d1877f0f3203142ba81230b72039c37e879306960d2404084f50d0d1bf631984fb1be50ffe67b83fe88070d6c255837901720f0c4788397072a23dc46484030bba15941f086fd11da1f2c237849711e620c48ec8791113a3eb447347cb85020a0ca1982e28807077c7dd886707da0a14143906d11020784424435b87ce12ac1ad89012206106c17988ff19ee1e4447988310c4e0f6447685b908060f0c3e5811f01ce2d2477544038112021c41642f385020a0c14384031a160bcc18c8cfd1a05100e14182871c5a100c1898d1f06f634321adc4ab122638c41cc835a9c630f944644cfd86f633f2179c28105060a1414382f29a170c7c1888d0a9c5b0a0414182871cf20dec7324d1185020a0c16692449a170a0c14282871a160dec68844aba4f212aa6f9c7250e325002679c28305020a1416e8cf18a4e0cd2480d103050210541418285066a4d0c78f82dc895733c448b890112320f9c255862f121d240667880b903be240447585dd122e107c2068281050a213c2b5855319a638dc1898e46920333c448b83e51202237a255ccf10fa20f9c1f5890f11be12ac4754cf18fa202e41e1858b1db21394678891907ce0f841f5890f12163eb471e4cf183be213c6788fbb10d133c6142828703c208b4442923d20da1b64485837f8d024b5a05cd27901720dfc3e846fd8f960fac3f2437f81720dfc1e187d9072e1f8476c908309c9100e1418285050e100a1bfc3e507ce0dfa201ce9906f63a121bfc4030f9502e605c837f11961bf420f83e507ce0f6447f8373235a212427285530d4e37cc5b4c24103dd244e1f3830d08070a0414291030805233e74084e48dfb02e41bf86fd119738e4678831311951bf61cb8283050e23c41f5893306e6214c2a98e5506f639021bfc0b924f20dfc467890f0c5e1bf447589018b160a04141828505ba0cd427493cc8dfb243c09183c3050a0a1c18684ab12320fb483690e5110912ae2558cf70f2912ae1f0890b01ce0f0c039877086ff0dfc1f3891886ff0a0414285dd07ca23ac1bf879516fe100e20d8e9486ff434c1f288ea817349e414280b906fe245c32183e507ce0f6447589191216100c48082eb205633cc489807316fe1e52201d4352022510c41a8795218a244a1ffc40d082a468a1bfc0b91c7233c4465831306b70f9447b83d907ce0f948d690b4817349e41e18285050e0dfc05c890f1216048c83683e1110a439448c40b986fe2da405c8cf085e739a41bd8e6081730e5414182871c72015c465801906260a3436f86e51dae1bf439a82f307fe100c25584af1c92048c1e1837b06fa0d6c05c80fb0cf20dcc3908e410c521562465c28105060a1c4654b6985020a0c143891d07be23c471c8cf10626232e718837b1c590dfe93c8283050a039c5b488cb125e243c4818ed909ca0484a21892b0c6a09bc1bf80810695232e5b480e724f20f0c8c888cb1c7b240414182851e324b0c3ca48cba4f2039c5b488cb232133de02892f091974f7c1ca828105060a1471e80810696232ca29879299e30a0c1438cf106f633da71ec6370246039c137837f85060a1c36c86d1021a489c1bf8e3ca7bf0f0c78c5179a2f24d329d6cb4927bd46460918283050a1fec27291911db22104483889d025a51440439445275a09daa22c22b0482446c4395191a88a1392722c07324092da693c83c31c8a0fac8c890830ff613945b494459db2245a5b4c1d703aa51440448ed90246039c4208935288a24ec27f85b90d0e0dfc5b4545380a20b7aa28ced90f3d513e48981db0f294646073892f126642d40909190a7bf1b648204687821a1a1c39287071149391693c83c31f5a243c72288f0a16b3b642724e4585d638e61418285050e38e41bd8e449f5b039c09190b511ee3b6427286371f5942d609180e7289613949ef8ed9216a245aa25c0e70c6e50de0918faca7bf1fec2728ed9108142d617590b509fe022c37983a30e0e0dfc1d352e985d639f2972c57d0b55) (ReplayFast.packedGroup 6 0x9dc42187cb084204fc207814101b63b642b587e91b6635840bc8cb48f9720942a98247107d145e07885168f870f540918fb3260247d4414883701be145a3e0c14502863eaa3ddc5cd0c3218e441f879910661ede17a90ea8f6718d4036807d039e20bc3d688290f66039429b8af707ae210a3d9c82f10721eb441483d326091ebe28481ca8f5718c48a1479988f61e623d1c50f25551e7e4b1895b072e257a3cec0090aca186c9b491fc8f3304a427d84028f2b017c03f4793984628941e78c168f231154216817b09091e2640088110996207a33ecb531e3a2cea329c67d0ca60b04660477f8c6e450a3aec0090ba6175c9c546fd87d61812364c7f70f16011443e46c78efa1e9c02287c08d0f33241648e868cfb32ec329c2c9059e398a2f5c1230242047c4d14517828a050c2ec826489cb0d749c8441f8242047c3c640a382460f4c03980a2882b0f542f5440da5a64f52201c63523b50ffe21d84f286af418497f4291886a0a42178c2f120ea14d2179c61d0c010a862be8226850f173c7ce42858c361802141ce7b1a0e0c5c73642818ca6012a0edc2a106ae3cda05dc8b5067102e637c86cf05d64cfc817400d84ba097c087861504ed002693c800905020a1c05d800d26ba1f641bb83ff0a9624cc05c892b050650f448e81db0d021d948cb915283b7039c96b80fb09ca047c0ed879c850702ec004800d26ba0ffc49987d910a60a1c14083770a96107c142906d111607c47dd886f03c2450436486b9240e08bc40740b981760024006935d07fe24cc42987d90172107c14282870d0e189c141906d0772222c0f885b31f7621bc2ba86c6850702ec004800d26ba0ffc49986270d0e1f64143828106ee152c05c943d123a039c2dc8f7f0eca1d7c36788a50e41003605d8283001a214a141c2f301760034407823d11be02e4140828305be036c28b42f38176003449740bb8172002420f840d05020a1c1cb80bb0fc20ddc4c6856b2882248c9808f470da60bcc849823910350bce33e86bd09ca04b43fd8841103607fc43982411f1507fe11792928177002420f840d05020a1414382f306ee0ffc76487ab0a961ecc3f281ff0ff613943d78fbd048e4dc43db81ef045e055c6cf8d8f1b3236746cb80bb1a5107fe1428287025249ac11c86d523aa1ae43ea81ff20da077c3dd8fbb03c21eda179c0b9072a0024140828705e60ffc1bb854b213223941798009050e0a041bb854b21320f2407391f51e8e1c4c1ff812305063d9444b893887ff0024a1f42f387fe0bcc31b86290c6613942b281d712710ffe00492a685e715942a580b900120a1414382f320da43f41dc83ff22b2037c2d983d51f762174449887703c203142ba882304a608bc92e86c885e7048c05c800905020a14493923b1fee01b4262833905e623b21ffc54b050a0a1c83690fd0772456406f85b31f7647d433c86810d8a1d942f4885d1126442443b40b980120a0414282870fa20ddc2a5884f001a243c09180b90aca24641ea862924c6242c836888522b243947dd81e110d102e63e8800d121e048c143800905020ddc20f840d122e15ac31794411216039ca11400d850e00241408377083e10348a640098172100c93c83ff11be002476c84e5082a1f64036800d289a0fac1ef893327de247220ac40324f20ffc20a88de801349e420183ff11be002420ad0b50786420a004c40307fe02e4004840d0502105414188d5093a1bf40298cb68dfb0a0414180b1196d106e1b985aa87ff100c05c841b07fe24aca1c806d05020a0c142880f19ee1e743ec811f1db20b7416f84e508de00fc9b98903286a0d2c41d8fbd01024dc4050886f21b219b21ffc41b24f20ffc05c83970dfa24d442b881319ee003403f806d07860fac1ef89390fba24843148ed901ce139411c92ac8dfb106c05c806d07860a0414186fd05ba0b7c01f8051279a1d74375877e8ebb02e476c84e500da0f0c1f583df1e321e8c9f787988dfb02e467b800d00fd145e14182871c2a0dec70e441b85020a0c44b851719ee49e41ff80b900da106c37e87fb0eba0e5c47b83eb12761f84a219123120d1d76201927907fe0f0c478892f107615b4043944312060fac1ef84ff12661f6448e86250b72047c5a487248dfb100c93c83ff0786049437e88f12886240c1f583df011224cc3ec93ad12391bf693c83ff07860e5c47b83df0fc2512c491441b880649e420d83fe8a2f33dc05c800d09570c3403f441b8f3a0e5c3cf44038172100c5bf800d07ca01fa201d27907fe0a0c201830d09561d7490a83e70836145c1cc89351276132c7168d1105823a3a28bc4030eba0f9c05c86fd00da0f0c46d88e50f86132c28b88ce8ebb12aca1c46fd895650e493c83ff07b2248c1cc88d08a2f048431a8cbc8807100c255c3e50172003487c807e8807100c1f288f6880749e41ff80b907320f94006807f19ee23221ffc3ff09ca12ac05c800d07d6100a255c4ab07fe139405c806d0a2e027ca27807d121e246431487d102460f0c142828711d60fb4265906d20aa221228bc3ff09ca12ac48787fb106a02e403683c30f2a481493244ab87fe233a201c1d500fd0ffe05c806d0786213c255890f0c6e145c48b823b0fa2100c95683ff1231145e25585168dc30914a0e4517921e213c1e1841f050a0a1c28b88691f7607c4836890b2896)))) (q (q (q (ReplayFast.packedGroup 6 0x772005c00b083a09744988e431c961f2c183425d8f0a420c460415f81ca1e1446081210786057c43a83a312620f241e9892511f60eac12e890887570bd472143a3828a05041fa81110f750976136808b09fe05140a090b307461bec05e86db107608820afc7851182048440f826d0282055c1198da904d21b447a78fef1212057c1d58925079209721d5c2f511f60f4c12ec12f1261057e1e1825d124a0bd447d83d302bd09761e183c902bf0fd449840758f0a05140a1851704be097433085b30c2a037c087815f1182207c43a89250fc608cc090807508421cb41d544218e1a1b6c7ea92ff1262341449b407584da057c40f866110ea055c3c288c1046605140a1825d0fc6037c125813f00ea06cc03684208e5b0f0c1e483f912611086090813f0282050c1348d871a5636c436c8f7708661a0476a872d01f901d6125815f103e198443a81430fc60ba413681570f0a04fc0a081b11b0e34ac66f8f770cce103c20e801700ea13cc47d81d900e61e8203ac26d036a05040a1830d09d2077404f918d00ea015c6c4415f8f0a09b4210815f02ae1ec2210c1450286097c2d986610a2e04fc430886b08421ed20afc141027e34ac0a28d910cc21e143d8815f045e07dc6ca8db30492168c3ea47b1828a050c12f85b30a2e04fc3fc88090f4e108609083cf27de2114846415f8f6200240a0813f1a56050c6c3814504ba045c12f861d0b66145c12587850842103c20e84170fde36c44198dad1092229c0af889b26c236a4175834d113d057e194832d1b52369c7bb8f6302bd2126090908c906705140a1825d021e097c30a851710651fbe0a2814304ba043c12f86150a2e1fbc419c3c307aa0f3c1fc891a8fdf04fc3c28517028a050c12e84c5036601b406f87ef114e18ac29b47ef827e1e140a2814304be097426281b300da045c30e826d27de03fc33c8f4f0e0a3fbc73e889f05d20d3207fc06d01fd1e160ea87848cc305140a0814304be097430d86608f0b1fbc3c2883303ae103c20b883e907b3da488947ef83ae212441e87811022207c3f787f70f4e16ec09f814307aa039490e8f4b108b13148f447ef8ef209b409a8673222a1e9a3c2c1d70842051409f840f1db2214c2b5878510ae1fba3c2c40f084215ac0a2813f10ae21143c2485781b637ba422c26d10aa26349b1884490a705140a09428909f04fc0a081431b0e05e469c48498c96075c28f8843827e103c20e814309e6210696981b2907b20340a081d7125220f476c892d279611ec6d7483f9db2126a41ec80d04da05140a08157285221b241dc22b04d120e61198fa510d920de4309259114520d623d851c906704fc0a09090906305140a08fa4905f032c9af480f8c6613ec7f49136881b0a5419c426d901e09b420681cf0f01083e0a281410286379c6e9820f1b551036206880f04da07343fc440d881a049c407826d0f8218dc4189083201220bc402483183a22042417c6d70e7a1b6437c8675078613ec9f6934b246a3c5468a92030a3a0c8401f829d08de0b94463440d901e1034406420f849a0836127820d041e3c5a416c64126f920ae31591552112222428b891a905318ec9df482781ca33fa412c13f02823cd2411c823027e0504999813f028236fa411c13f028211bc999817f030a34ba40dc0892285204e14a82dc901f04fc0a08d590fd336ac0bc8177195a036c6fe4357824a18d41ab47dd824a4bfa206c7dd0286050413686190396044c915840c8fcb08fc23d84028fbb147c20647cb87b60c2a206c26d03a21034207841d274e13ca206c1cf08191f0e09292348f83027428793508f7708a430b83f28f670bac86347ad89f64bea136c7ad1072440c13647ad8f5a09b43e5882b027e050c31b87b310861f0431d84e7105206cc036930507860f2430185cd106d1ece3e5882b0c6e1eb4090814502860f543d988290a2e097c41b85b327de423403684c527a91ece3e5882b0f5a04843d9806d26091ece13687cb10564f5426284e7108616ec846426d84da1eb23c1ce591ab607dc6f4426d8f861f2c4158121107a18d441287b304da1b6438c93a710723d943e18825274e20e43d983c307a60f2441788370f061f0c2e684f10bfa20f43e5882b0f761fa23e1c83d0f9620ac42187ad024220943f286d90dae1a0439e880f106e145c41487c30fba20e2407c7cb105604843f286d90d02039c1e780fa8ff70f3c96b47dd8f9620ac090863501ca3ed407b83d7079e01b4417883727aa2d5c262937510651ece3e587b310551e0e3c188430a961f2c4158421028a103c0a088250ad61f7441c86430f5a04843f286d10da61b143a287fb106e145c1ec882907f245040f081112822209a3fdc3cf232d1f763ee87ac8fcb1f2c415814502823d9c115822d1f4a209a3eec7cb1056413c42147b384721fa23c1c7ad107a1e0c3e5882b028a04fc0a18fab0fba1ecc0d984f10bf617d441787e107f220e23f0c3d321051f763e581dc8f0720f43ee88390f5a05140a1810f26fe20a43e5882b0c6a039409587831e3233fc1e49019105e20dc36c85cd16c6499c37c906310651f763e5813103b91f6608882768f9705140a087cb2852209a3e5ced9104a1f2c0eb883c8f971f2c414883f03c21fa40a2851308f64f2c6f547d581b642423e8c5cd1e351f2e0a281431f56097412f810f0c2a) (ReplayFast.packedGroup 6 0x1b485888830a0a03fc0dd815710be047436c8675109e028208ec14502823f549f3822b0446223a07fc7f704da1e2c04386b11e9e19d436880a127ce1b249be888e811705140a1800b1f5621e413681d9111a1fdc045887f01c313c42e2408b89fa048c1e98f6521ae3c74388817f140101d636b873d0db219d4136813f02864bec42290a080b340249a6879a804f08b42f2400b8f0a09b4013805900161fe40ec85c51022131482d87a680170164013800b00ea1e1404580e103b209b42e284c501fe21e445984fd0c4e04741e78f6b22250476453811d115a0f540919260823b04c41ed83f481ff1714262830d01fe0474098815b111a40b40af415ba0821b4c3a286d10d8a0484315826d026a13f497b847708e611ec100815f079e056a100d0f9111d056e13e85bb2282423c2f38533096242b48b9411da0821b4c3a286d10d8a0484315827d04da04d44448929105616ec8a0908f09fa4bdc1e785e70a6612c48b9847708e642b207fd0410dae1cf436987450c560c340a1841507aa16e42dd888d110e1eb43a883df1ba903863c2808b00b2009c13688c103b2171449b84c520b5022e01380590f0a07642e284c504da1ef43ed808b09fa1f5c0948ea880b3009c00582e900ea1e1413681b5027e05040a181dd09d206cc03680e100b21ef43f1877d0c56021c092826f0db219d4050803f0d8e424424b91030fbe1f5c89b83970f9a4eac3e7405980ea09b40da878503ba009c070813f028613a40d9806d0a260c34005841f00b222443d080e5010e04740ad80a1109e03fc8b98ecb09a1056e3378f4701ed047602c826d036a1e140ee910312620f2412e40598f0a01d413681b503ba009c070813f028613a40d9806d00160ba40a080590f1a047401f80452122225424b9103117222b48918397113e4eac451411d84da1e34043887901ca107c09f81b50286077427481b300da02843378f470e8a4fc408e83c3213501663c2841f00ea09b40da81dd004e038409f814309d206cc036830d001641049f786d90cea056c3c580870142213c258805922e63b3c0cb415ba0821b643408785083e056607280f681c31e143fc881f0fee1e9c0af83ab07aa2032013c00b0f0a04fc207841d0286009c3fc88c1113603840ec88b309e6132c0d980b1104903863c2889b0ff209b40da81dd027e05046d58d5902f605e47268cad0a4e45bc72783111c5d009e0058075081e107401384f301c21e2472740e18f0a09b40da81dd081e1074279851701c223ec43f88ef0f8e0f540af40e1827e05047278dab1ab20c640bc8cf5016232b2013c1d9027e050c4208075001607640138527027e050484880db1045009e09f8143103e1fdc40087810c564d343698745004e06cc2629155062e33d2013c78104da01b482f400b8016009c1d1808b83b21e9c81a8516804f002c3c287bd00161f8c005802701c2022a07fc13f028229da070c06d04da1f5c1e887c700fa42e43be408b801618ac04580270dae1cf4136813f028606cc26287d707a21f1c27491610fb5022e0a2814104d6402411588391019009e00590830fad002e03a878504da04d400580270116042407280e301c221e43fb877b111241041ea86d50db21b4435c86811e9e03fc30785b70b6a07040df815702b605640cb885f0d523b1c4188003080a08ac42381490aae080207fc13f0286212426280ff0365022e3c280750016009c04586d90eca4104456811d1e8e1c4c88a408b8f0a01d400580270d02022c36286d10ebe410408ec13f028621e445685bb0c5244cc422841481171c643c280750016009c04591151159022e340808b11120f548fa408ba0821b4c3a2914104da16ec315813f0286057c1ea83d711de022c2f384c5036601b403e90b90f35022e0af83d5028221440f0855310da4dc4496402780161e1403a91030842009c28b85c5098a04741e7808b110e21e44468b57024248d4441411d84da06d409f840f0282105c6d68d5b02f6395c0ee8ffd0935022e07284c504da05140a083cf08ae22cc453862716ae227c04593750e6e3d3c08e8f27106d0476136808b0c4e13f41a2811d24550d16378915f0cb20e141a24457879e03942dd84c504da18ac09090410db21b4436986d70d8a1d1439e9141211e179c33081b908ae4bec5ab891e8cc30c3409f81411a5636a40fb832522ca369a22bc6f90c5609b40a2814102ae06e40db92fb10e2241492c917f068a24441c2915e804f09b43bc87f90fee20443158121208216ec07284fd1f8e057c36c86d10da6064c1eb83cf0df23d3c3628745100220248a08b570b8a2014262808b22fe0d147f792f70bce457c013842908ad10868818785078610842dd866102be1fe2330c3c30f0a09b409f840f0282050c28b83db0b8a1314a0588491b52355c6e888b3114e06e40bd86271079171613681b5027e050c8ce81b28a2f04fc2078141082e050c42193c9036602c484890f9093510861e1878504da04fc0a08879111a1fdc09084fd20321b643678e7d110e0f6c43f93c9099636c46af817b25ed0eae3238fff02bf410436987450c56039409f814322aa211429b400b80ea22440af87851182002c84189308017057c00583a303b203943c288c1027e103c20e8143126e18d480c85370db201b436781b309e62d5c2e28924874709b43c281b52206)) (q (ReplayFast.packedGroup 6 0x245c3425d8012419a019c009006509560048fa684a300243a5424f80123d82126c0090ee5088e0048f3a841f002475d420d80123ae2100c0091d79003e004800e83c7002421141b9865247420dbc65d1e51064e282882c82bf057c46e88d3072e23320afc15f07360e5448a415f925a0e64486415b87aa47620acc019051904fe11f8798826b0f2c97441318b9a39aa08ec0bf03c5040e00d88a081ff173493340fd818e3e2207bc05f215d03ae192915a81c318dc99e40bd87be4a0a050c009036a09b47df409381364b42045cd8b02f2325a02cc0930699002e13681b50016016404581dc80b30284005c00b15ee0162050c00b00b218f409f814309ce06cc81f92d28117002c854805880eb08cc78e4059828a050c0058fab027e01d4050805910be1ed404588610c6e02f431d84e7036601b498283c30792180c2e6886a817b218400587e101c22192045c1450286002c7d5885f0f6a0394075826d03aa075c3c388710c661fd484a83f1280233fc1e1886b0fa2219202cc0a101d605140a1800b1f5609b409f8141017a1ee402c808b10f207540eb878b111a1fdc9f2815726221aaa045c1450286002c7d5826d0116055c3fb408b828a050c0058fab04da40243f080fd0db221fc084868101ed01660a2814300163eac3dc80a1011609b409f81410c1613f427f81b9111a220c0eb84e703b221e40d9805900da4b4c36c830d0d021d448fb8da905ea221a05ec141017a36aa07ed0091ea2070205ec08b04da064c05080eb001617740a2813f026a06e40db8163017a350407f80fd0c6e4024368811d02060394128830d09e21ddc3908ded0ae210cc152411da0121b44362826d02c6055c00582530b7e04742788130823b18dc0a2813f1a82002c2ee8135028606cc6f6806d08661e9c3bc930507a60a9207fc26d02ae03ac0eb88110c66083a07ec26d02ae1fe205ec26d02ae06dc0dc824d03c2083431b80bd03ae1fe2075c129024e048c3de81d50ef902f63198854814301d4436826d028a050c0058fab1112050440681571b22078442840758116050c005826d027e214c05088ad0fae048403a879b03b224a427e863520321b6436d80bd00da06cc262880d25ee11bc23d892d0afa251a05ec0eb11de05140a09259121a04840a1800b1f562224072826d260a0f0c1e6891b0b9a1b74496856d0ed2093c6c88ce9036e06c405e40758142214c45687d701d623bc0a1800b011609b409f8141013e01cc9698cdf036606e4273892900ea4062075c145028204840a1800b1f562224072826d027e13c40d9806d00fa1e6c04380bd0db24d3413486310456088c49640bd801605140a08681021a03f405e80fe8143214c0a2814300163eac09f80a101be056408184f1036601b403e90090db219d408e87b90efa03ac89b87d316c61f3208ec0df028a050c0058fab01ca039c3c58887226e2d8c4414103828a050c0058fab020621fc07287c6820705140a1800b1f56056431b8109027e040c04f92d320ba420c0d980730642139c08e415990f203943de41038206022c1368145027e05040ac80e5049a1ef43be8d411b2207640dc87db0f4e05dc0bd840282b305140a1800b1f561ee43f0887881430504136808b014206dc6d540f7827e002c0a184f1036601b407b40a190a605140a1800b1f5604fc05087b910f218dc3f0887f09e206cc036815b0a6d0476094820104d9028642981450282002c13681b5027e050c08e80a103ba139c0d9806d25a6056c0ac815f0246196405e822907d642f20afc145028249643e7839726e21f7a0acc6790da247cc0ac415b801605140a083c3217a4d12050c853028a050492c800b04da07640ad84c509e2028409490090db2043405e82290afa420c0af83d304031f6c27e8ea882bf23a41cb88f4814309b43de88b31136048c050415b83b204fc2078141082e050c0d980b121224dc424d4159a0121ef208ec00b0ff204740ec80e1026104763fc86371b4a1e9c005826d036a051409f81410286077480484e70db206cc086806d017a4c1407fc229078642f2045c08b03ae022c005826d01fe1e9c406881103aa13f431987811eda1ac47a787190e6e3f5ca00851b0786202426285cd0d3903fe045813f081e050420b81431a76362c0bd883f1bbd022e13681b5027e05040a1808b0f7a1fe4456812301fe077408e88b3113613f41e990d71aa211bc2628d27036602c464b40ff8ff2002c136813f028618ec0ec84e70f1a06cc03690b1113e141407f88b926fa26fc44a8045192d03fe0a1826d0ff2050407f886102ae361a07fc145028249641cb88a28117022c136813f0282050c6c38d3902b21f5c40680e5024205dc0bd82690db21b4436b86810d8a1cf407f8255125218247944159828604fc69c81451b8e05046c3826d036a103c20b812920121b6434080ff03ba0474098884f02ee05ec64a8dc91bae02c424d8f3119ca162c6ed801703ee1d22098c7a70fc2200208ec0e1001503fe0a1813f0016177428981d909ce06cc6ec806d25a60c3426887310dce03fc0ac87a681ff050c09f8d390282361c003884f02f632546eb805327260afc9128dce814313f49fe408b828a050c0058fab111205140a1800b1f561ee4045887904da06d40ee81450286002c7d587f704da1e2c04387b9024604fc31d84e70366) (ReplayFast.packedGroup 6 0x2af455b8eab14ad24466bd8cd9063235ca487cccd030635ea486ca6912172a541168a7c921336c465981811cb5241e92c9389220d24160b78407053520ce419898d047e2ca2481cc07181a287c1ea8901980e420c5de48ff8c7617fa47dc34d271123de2c08fb882eb04b47898f7502e923d626181e28ba7175c2e9874a91e7488479848f19f5244fa477ca8f0b762b82476c62f0c4a3182475c43508724b046c1417588c205d2474ca4b07aa0f1c51f48e78c3e18642d548e588be3e5a45ac6211e1e22d246fcccd059e39d246ecca1059e382a469c61b11a5236e23b85a691ab0f5496d48d389861602468c5d9246120e63228838919f4e0488b438985f20d321a3c389068e046a466cead02d9232e2c086209193031c01e48c19f1e05ca45cc4b5116b174c0f148b3a16e160c0f148b187aa27da051c109014522b6156846c8b0316142c081e2914f141c1df48a5836a09b428685091147171492948a1897a18821c4c0390711227e96f889d8b2e165472e45a988ee16a2000c5930852000244dc4d51d29225e2a1821f2842078a44ac6390bfd224e30d86150b51224655183971535223e23b824e911b17d49c0475b885a1d6c8cc488b8856472a059d1cd0b5a110c23b40ad816602b408d488981ce16e487448878056493a442c639044617f2441c507077922062ab83b890bb21744e140fb81f6263243fc5c5105921f603380631de121e6791830a90eb3e5419b408d86e20232439c54303dd0ede7c3937108ba127a046c08d009a0eda244c007000a122c24448678a4a4a3a422c4bd06150ede06d884503ae211429582db087e219c24f9221011a00bc22e8f87270e149c015800522de0edc19b81ad1ab237f46d5817710650ede18583b71de121b6994827090cf211429583750b56264c0468007087e11dc7ad88450a4a149c8b78867036603dc2614867898206a419b484585b64e34046802f0056472421f84a1093a4cac41793710826117406d884503ba072c0cc81a703da3ac44338dfd1ab205dc6d5486794de29a41ca8a72908b0dd443a481f8aae0efa3aec5cd01e5105e3ae862081f703ec40f408d85b6014c0ec808c81f70e6c1cc8b6e811b21cc1b882db10ce11741ba84a122de014c21f808d01b64522046c45d094211848e4882f082e104c06d88751ffa4dc44c985ab001e188c04690f71de2037c032884510da21e4090826f0db21a0407d8b510cae2e041ca8b7290f32d1443bcb41072a2cea43ac2470c8a16aa439c0db06ea219c22e846108263e1c7ad887183de37ba42eca4f14da29e442e8a7290df0bf41dd486d938627cc4f889ff13f227747a989fc90d70f541e38a2290d303b4007486785b6014c21f91a290cb10fc16d93a910a50e261c48b8290c3034c06b884890bf019c184485da60e445242bc0c9023521560778eef0781024609580910235214e9cf89be90a30d74951484f86ba0f7c8a54849a55201fa423c63d07ba0fe2422c385108702840e5484188523b1241fc5cf0c0120f6032811a9077022427d90c084a309441ff48398af616ba41bc61f08ce016415c414b8866052a419ca7b14c6263411a8a669063331c65c831d18dd20b623b85aa90571d4415c47b994861ee2412c02f2085208e209840b0939207e5a98397169d2046348880d8caa4662404c0e72849201622f82de90030b7c22f849a8ff3070c0d947f78816126a3fac01302f2316a3f7c31f25f912168dd84848fc70b3c8c542c98026008c0bc804a80530b2401442c7858e00a23efcfc302e51e665a18b45078e2d2a32bc79907aa0f1c4fd435988be0af2014c37b0052195c1ac47db8a4e12823ecc46109391f5e2938f1e8fab0f1c4e947d383960772014c37b00511f461b183768f9f30741e48a2a8f9b11e423e89d88f970e0408647bda59a283a3ddcbcf078e2f5a3dcc7b514720f1c51847b587920f5461e47b18f322e02114c1f104511ad632287d90d691e9e26d84eb08ed1b1e04b86c68f4310f42d191ee8f374a745af83cb16e91e664fe83cf16e919a636b873d0c4e13f482791610cd21472132c0df0b6609923c6c62b26091e2e0fb8d8e8f13189c26591608f0f15ec2d54785824a039c8bc47819d863c023bec6330a391dee043866e8ef3044c1fd44d3824e021c31984fd0df61bc435986770e221cdc7b681c10152029c1f891610a3a008c00883210952109c169818109a64604398477787a639123b9c35d071919a626484fd024e121c04386330db21b4438c86751e9e0fc405480a71eda07042f0801105a6060402a84550e42163c3344751807248423a5c495091e078a3a4c0731e5d1cb61b083768d9307c46f746c78136003a1a2d0ed06891aa68a489470aca3d7c1d591fe8cf3039c09191268cdf049c7cc466183a2461232ec41708c2117c2f3c03d001d1226248875d0aae03ca05cc3cb09f602e2088c3d907f2044488c448787a250ba1fec48907fa121a2b1c46326ad002600485628bcb0024a0f45d180123a322e2c009278515fe004939482cb00240b242ff80120bfa2abc0090ba1145e004857e8a0f00249dc44ff801226ea23bc00926ed115e0049070884700244b8442180124e2a20fc009261510760048e6e882b00242834405801247ea1d5c00924190e8e0049144811f002404743858012344a1a2c00920910a3600490d084d7))) (q (q (ReplayFast.packedGroup 6 0x33cc6fc4c939a6e36140bc8c929cdb255c54a8aa90f862ac225fc4bf0bb539ae1f386049cd3462c6fc4e678b0205a47c34649825a192413b4c17801619047dd857d0b56456429f8c168f0f1904065940906da1e1a118cab314fa08c45344d3f82263f7a694d40f12c529be537898d072e29ca644cb87178e08f459d4c7787921e12014cd2918ee00a469f4c67a596319c3e78c89063e06046d14e65821250da731c34f0136410a730d1bd1f09397691081e29cb710fc7d04ce38b02089a634c50f013a072a633cc6918ce06240be8ce29cab149c74a4e0f8f9e383a1cec00501e63ab21adc35b073903360668f849c8b10ac2188e2a9b9b10f424d4cef897612fc7744cdd9b9a324c0c08d8498d333bc634818119b939066d482e49c7b03cc3a84e399a6a0b7a718c3c7227a19bc38881090e0a3f8a6a5cfc105c5351e14a90e099530a545614c9998ee32a40fb8873193111a675690428053351c0148d4a87173bb4542838b071a11a491c40cfa78a05b469a816f019e3e5a716c45f0939389e8a5845904c138662e9825e9c2719d468a43af86760cd41d788449baf2f1c23d8bc49a1f375c15d4cb9a64a370218bccb91a1e0c5a0bdce9d1b7a05ec6bb4df388de204a6f8c4111f221eba6f6ce7703ee37c26f5c5b90cf1371e3828dc69aa713746a94dd98c32072a6ebcf6f0ac533666478cd9063a35da6eac1cb1ba3143c9624dcf80d23ad2687c31d1a1d371e07383a69b7f0aa417b81e29b5f05dc97e4da9a78e34d26cfc4071f9122b64568222849b17bc7c7824c9aeb190c9f04cd599aa35d2242c42d0909365ea108d969b3b406c3ba4cdb931a336c534847b16a9336e23f9352988b336c6228abf08f22b026cccd6727a63362225cf5b1d92112c2d64b7f8c7e2dfa6cbc565276922869459380897312e445048a38972142c451444f89de113a680d19327690c5e68083171ccd1e463c8842d23750c4e73983131d25363e1c293d6918346f44604d8b880e46526c4c4ed0b51361e1e98a2a9b07349c1ff4cd588fe33545fd4d7599aa2a826b4c60f2119359631c85a89aaf18e43004d4f9a9e323c70785911c250c4e1898d189aa713b45244d3b9b6a33841898db89a7334d416e4d2d8c5a429a2c2c585208d349e20884090939169e30d86150b4d347e034826123091fde20987f6987b13ec565472d87be1cb42f24a498c7230f23e6c7cd149211fc4eb4d17882a0d3a66dcaa7181611ec6044cd7888a0c9414d4cd588fa11e455148ed946a11ec51b40ab883202aa474c8e911da35a418b8cd491db0c3c1898cda91d3335c6b2831d1ae921be1f788e882eb20940ba44178c82105a33cc3c90cf108a606482288f7f0c7c3df4251896a09423dac3d30f69214631688ec8bab1754428486590ca0232077c0ef10dd20fe31f883e8d6b090c35a4d1386561e5212dc54704b5344616c93b089c3138426b800b03c5343608f91788f7f12a43df4c4d8c5a31322f6c1230bd9154631685509a170f4c86b40d18b0e0342259c4b32681340e57f8a9702ae2e2a67ecef502d249da44dc30d113533dea0d8e2299e73724678ce0519d312a457b48f5801623d2672cd5317a9019603080651de10ec61d88334998f0cd41858cc187be0cea65ecbd707aa283a107c2252502083a65cce911a2e0c4c73848f191e2127a65accb5197208ec5c38ac099732a5c11e8bd4996b29ac5c38b3c99672e1c4f9823d14350c1618183050822001479c43c187820d9c40f4457a502115a33fcae9166a2d0c5a2867f167d32c67118e0b0636387a004c0090b55328e1888e18993f28fc5578f1d152932764e58aaf18f62a52644cc9f063e329a1c9c0cb07252e4e5a68c0b176630340838b92990f2a045708a7315be041c5474831862e20c263ec6250aa61662100c201071d23d612a88f4976f30a451490a5176d2e5e5878157172d31e61e883d3143931be41780cb23920372459c8b30c4102460fa812b1d5a024479c4c618c76180a62dcdab1ab205e46564c3d88ee236c2f7862090f321e40f14c179e1e10825c3c239047e26325c1cd3518e92dfe2e6862096df18743014b519c9e33d418f8e2e96932d245a78d5d030632c25a7c185031231e25a4ce031a86061c64e4b2996524c5c6584b29831205fc6444a019402350c695817f1ab92806500818502ee36ba281c52d0a02140c2e24829a50e20a257bc431265e133a53dcd2d193d298e9588a6294ef3e3c0b74a63a0a20952525c31f22c9167e32085250b3e105a521c6150c3a14b2435ce35195606046d347cf9b2e060464f47938f2621ac3e74a3f956a2abc1ea89ca940336540bd8e0293a7356c65781871cad26ee08a806b041d25c61e283d313a524ce1e8893284b7096c0f6495b90e6097a42fc50710bd24ee6518e27030e3532240c42b23d6120249cc631260924de1e683c9180d24d656a83cd13a924ce1eb89d4926329ac5328a6d14e6293c33f8a709257300c4958c0a87270e4c7cb81e2915b160c456492f9fc23362496c445053524ae1cb8c06906729ec4194929801600242ff49278aca4d9a492c63b0a5a1874643423593b2271411a89c8807300e406582bc9247185c8e149218302361a48fc3271e550ec618583b10675247603385070615246e193921e923331f46b349178016003a48ac1e30b02150c0664913952e) (ReplayFast.packedGroup 6 0x187c45944cfa2562a1463444c38986133a1c9c16f1f1e173c1c9467f880e104420981f111ed0e4e0b7816d119a3e3c002875c819f060c0c48d7e8053033c014430f9fa204c211ac9c900e62552014c67f07260764005802911a60c3c69e81d709b2138c0d7878718ea2e8411a8d2900e631c2187c0290cfe0e4c00581d709b2138c0d78787061e0b9c5c448d389d200a243acd0f000a38f242ec9a907aa250a41ec941130e20244c447d598820e6461840618ea2046c030800e8f17083401e47878b023e1a149c29309a11c3e030883c82971344781814a8d370f641fc467f836200a2281c00b0a0512fe12c84be8cc3190400584172411191e7178e430622393a2f3c31f00324692261cef3051d0c3e63a85131c423524216830f18da053225ec11913750c3e3488655090611546cd42bb861e0aec18d8ca2861f3844714830f1c350e4e293802885170f3c62b41a387aa1f52067c029001601ae29384d9016500a603580290516074425e81d707263dd469f84c3034501ae014828b03a234d492d84bd019e0e4c7ba8d3f00d6130e0978857119901ae0ec8513098601ac49544c3a3a60c345a481a719e512f63208d6d1f0246f453b43bd83a234d215ac5610ad2078a145c28b005219046b6852c8517075c1de828b1eea34fc097885710650a2e1de903d0c8e00a417381d703b2144c1458d3d12ae272c553812f274e01cc1fc83d905690a2e63a8d3d034e06b414543bd83ae07441de83930345124e29a817d01510ef60eb802903b2144c1c983bd034e06b469e828b15663f4444f428b9c1e33746338e4505161b8c3978ef9194e368c0c08e2a877b31d41de8d3d091b327455343bd8016474c7ba8c911a7a2abc5598a9512ae272c556862f18ed0e4e01482e6860b2af454b89cd15760f2478e42bb9c1a0c5470442b5955a272c54a93ef156900a68818028843f2a344e68ac3214a2af2035c30d043d00d66448a9514d208ec559402980d6075c0e880290346122c2488787182e34fc292852b001621fc7ad8419006a0a6c1b8837510ea264c182403583b2002c248848b0a5621fc29283930ca600d415d82b522f60d3433081b28727122c0e8816f03ae363448641a390664f1407d91d3047a08e49598c88805301ac292852b001600a4248848b03460a6c1b8837510fe264c394841910ea0c16261891b0365068e01488dd0916074460b816f09221e1c7ba806b0a4a14ac0eb81d9001621fc7ad887327f64c4c5458aaf12ae29545558a7d139629a407281e11b4a021c88d402980d61494295800b270e068c21f869b06ea0dac7d483b7072621cc07d91d30e5200a464c81790f1634ca0d1c8dd00d607440ec8f5b0346087c5538c0b180e0e5c98980cf1805087e64987952661068e7ad88dd00d64e1c69f852503a2144c18681a323a64c4c2308d351e720d3c0028cc7035233ca0d1c30d1eb6074406793130e1d00d615d82b5006a0bdc1a6406b8a561494249848d00d6087c33082e903ae125c0d18d3f1eea07440058ec9106632d448a84bd060a06842f382d506e20dd41b58f09077a17f44b8885d20b23a822f3cf7505be34d47d2832b84c64822182c06b03a214ac292848d0016124c0eb8497034620cc48a84bd043e3b2469f8f75190a0b541b8836b1e120c1210fc29503a20b7c69a806b03ae125c0d18f75091a124c292852b001620cc48a8fa50832130425e91e283432b7c54f823b14e501ae0d18d3f1eea123424b84930a4a075c005834d0656179c16a837106ea207c7648cb5034201ac5398a6d227629c2035c1d10a561494246800b0926075c24b8833122a10640648ec90cfe01ac4888e1703e607e410f8df48cff06a46f78d3703e106860e8852b0a4a1234005849303ae125c4198915170e4c4c70b88d3043e06846f7867e8bcf125c0d1832b0bce149469f834d03ae076416f835922f6395465a45e783ae07449e2883286570a540d18497092614940eb81d100160b7c19a83311a6a0cac41941a3892e075c0ec81a30bce244c53d82d506e20dac07b909f19ee2ae253dc2e903b20b7c14e8ce919622af45608a9712b23f5436c86f9067e2adc1538a7a99d307641e18d1326623c12489c29512260c340d1833b035a1c3a489c30d0bce068c24983231d921c3e6508e0b0d6e35222f3c1a31a7e125c15f852503ae07441a685e70e1e244c16a836b213e33a455ccabd158229ee1cb8ab89227144c649891319e2382a387c3c306e2324c78245e78346124c8458ec906e20afc6c241a39a7e3dd424684930a4a14ac0e885130bce068c73786611d9229ec16a8f0906d61c3c182c3bd060a4c4a53dc2bf05be32c469a8a7a9cdf179c0e88513052a0c3415f82df067634d40d481ad14f5068e2f381a319ee124c0e885e703b2422c764917b20864c4a0d1c1d10a561494249848d0bce3dd4005881f2116068c764837526263e1470b821f1f3e37bc5b286571c01385e246800b09263e1448a88b527b5179e24981d106e2068e16f8d351d924c4a035c03d034601ac20e85e68347068c0074cf79c46387c676c32119d933a670b8e23062a387a330cf950cc201a42a1826090eb06a443a44cd899a0532649ccf71c15321616f8d35262529ee6428c9319d229ea195c1a900f60cac46984569b0b0c346fc92fd1a8534de00588b50c3623d42a1825e99e7)) (q (ReplayFast.packedGroup 6 0x31964a083d31311316620a834c98870f341eb8bf2987f3acc0074c33879628525ddc6c706992cae172803b1c8234d4a0c800e94cb0bcc96e417182e209224e9c6c7069d24766f68d668713003c363838888c7118c8ba457f8d8e15fc1a549158bea245248dc39d1e71244612c92088a2f145c882490d98860f3462c4907872e2dc2479c5ef0bea4d5246ecc33187d1e2e3c5800e9143270c5398a79208a2992145c28b18c5223e5738adf07aa276243acab5156629a45579257139521465dd8107188520c645688b29057263457989fd16fa2d7c6968988900b20c455e478393b201cc4b1470b82ce092233ec113227116769c48332865331e465e41718b022caa068d1cf235e0c22048c0db01a20244194930d0122034406d8329012203440b884b30c861d8c2ce44b3a22e4edc05541718122036c0d581af036213141738e8100164d0c05a817110560772194c80507ca24320b8ccdb1aba323c71a409181223b6406d8171057e0ca46638652865305c40d880db012206ac19484b303ba151600580b4896722944214329996e091454241718016036c048832902e206bc128cc5b193105c625985a50876168c3ec82df0e9634d40b880bd054e151412883768653024406d81ab035e06c4262832888a74b2463b43298b16002c12280b505ce07741948435950a0cce7268cad1ab2114c71d4317a122327a0b6c16d1f0a3f0a05eca8524da3f02048c9070942024426f84ef01a2036c00581ab035e06c418b84351b3e445c29c8f791e9a09241398275114202f443a8cb706e60cca21ac90709420c5c06880db035e10d413981d504ea073498684c511ba19f44e58ab51566495c557467d91ba19f4848433386660bd4385467d951a4b2221ac9070942092418bc0db001606c405a80d1062e445c120864d08690c5e120809109be13bc48380db001606ac0d781b1098a07743c180c9062e0f0c98681dd045619f4415c32923064b2218bc1dd06660ddc06c80a128323b9c1da9358812303446c58f1f0156241c06d81af222e02440ea81cd048205bc0f790912592263446e839b14e5024604880d1120e06ac0d7824907da3f34055911707da473c2f980fa812303446c58f1f01b606bc04881d5039a02ac88b8d8b098a09040b781ef062e12de84892c912250c5e96489ba812306c406d80d11b163c7c48381af04560c5c81b812b1ade02444159091196e327a18bc2490156445c6c58f1f03ba0ddc06c80a110ae214418b8067076a12da428d30d12051c2e250879313a5158e42886290c66319221ac5390a7e33c49c041b99fa60dda068c1b101b606e400584dd09da034423b856509e206bc4a38cc71046219c3298f5f2856173c2e683771fa64d7c88381ed0232345c3cb92c9062e2d320dcc00b09ba13b406886390aca177406d81ab035e06c415f879d0e161b742e883e10a5e0b7c653888f001611dc2c58ed91e9a02d40ee8c691eaa37440dc800519323b9c079824b195a3b4c21a8da7195605e46aa4435886a33ec7238ddb1bee3582068d3a7120e03442fa85ef0016137415a8f8f0bf613c406d81af1222002c26e80d1056a17d42f780db11e6158c65b491191e642446428aaf154e0f4c4e5490781b633a2474d18b1aed03469d380d08be707c4964428389e20bcc64e8b7f05520d241a78097096d034614181cd04ea075413980db19d212840d884f1035606bc47480d107c217cc120891b07263eac96490911261034614282f306ee20fc3008b7f241215143cb92c91fa60c5c4c680d1122123a6141827309ba13c400588e9120e1b1c77292010695241e06d828311d217cc13a8ce90942002c2b185d11d8231c48e948e984ea0a141798377193a2dfc2a28fd305664412141c0db001606c414180b58256023c05a428381b606c426e84f109da06ac0d781dd19d2128400582490b021e0c14185f30bf250ac9e081c9254a42448e9428380160bcc05088431dce085c9c481670a0e241c9648cb7123a0a0c5a647838b0231a489581691e9a40e2141c8e90f0626346478a6f050616440c38cbe85e71864179483199ee27523c1c8310f0624d64b8893499ef257c56e8a5d1a5a2b7a679c61908d90a1630b828499e307740e48b2ba68a0922450c1cd1141234e7c785d08e8f2cac9b18a68871f234c1c74435852210d43a34cc7887638b2638c00b035e13b426e85f30bf2331a194cc6918e1094622f8f55087607247e08ca7069a0ca41284ce985ce3c8416f4cdd88ba50aa663cca7212132c674982d11989329e54281711195328e9108f1e993b002c27682230c013266717918b1ab131de6ac8c8f1c5d22b630e88ac90631e0c4748cd318ee20c2402d35d1e3e20142504c9398d20772648c84303b932260c38cac93a7274c642cd5b231638ca63bc187063a0a0a638d0911cd91d0e3a192fe98cf4e44776824898af032c1c78c318c2e234a60bccaf1ab645dc7194c0388f6146255dc47b1e512ae62e79384951b05bc466825b1f1d29ee139827507f529b603980a49377260c5b28a6b16c22bb45968627010e4332082c4fb02091d0e3a185189237246c0f6928b2709246e4ad928b03dd24562b085ef0ac61742489ca7514e6253c5278777138524465768b2d130629ac9b18b60921b12cc1ff48dd96562d545348b5313022bac66d86aa8b3b16746cb48d38c36) (ReplayFast.packedGroup 6 0x2c46d82490192036492a80db06d62cac65340cfa4f624bc0c28312817b033c6688185190101ae0d782bf001601ac27884e909be13bc05e81cd02320a540b581750fee3f2c3c3887118ed05ae005806b09e213bc08c80bd025a09dc30c84df02d6367c3da8d9f052a002c41f929482d702f409682770c32073403584ef09be06bc005883f05e637bc1b1845924ee1dd43c3816b187d0d8e14a8c5705ba4a5469a84130f0e07ba179c4f3023302f403584ef09be002c32284770b5e123c43f40bd80d606bc0058119017a13bc26f84e909e20afc7e592eb1b3e0a5447b87df10660bca05ec1ab035e01ac274811903ba13bc26f800b014202f43eb8eff08b6072a05ec295057e02f41bb836324ee399c22c43639bde23dc4c688331a9d02f60508295148a0d9c16e895b009e315c05e8dd485e72804486411985e601ac27481dd09de137c0d5800b0abe17143a583850232210a179c1ab035e01ac27884e909be13bc0ee800b08ee4d0c47385ad091e16ac31182f3098a0a543da872d06ee0d8c41f88431bde3eec7f6883d182e1e643d8865710de1f0c5b542f3857e0cb40758c76823311ac409406b8b5201ac0eb8ed9268e3402035c5a90016046429484e70a4601ac46741198b52110c00581dd0232340426e85ef0bea0bcc4198dfc823316a42b285a9276a12d40ee844325ba3ba48b88d8b03560dd41b681188167149c05941199d6a4a5417394091dda04646f845a9922606ac0d7852909c6139c26c85230a4e440c00585a9113e263465783ed0516392a657cdef239e3bbc4659128937721c42a18dee9227002c0068caf0c8a244c26e84ed1059244e0068caf0c8a1a9c0e681af0362131405585ad11ce264c24a91bd14ee45c443889bb12264c4c8b7927b125e05dc69d4caf801a002c65784dd09da18e44164caf801a16b400580ab0e96264c47381dd035e06ac15f8caf0142210c6f89383003a39446ac8dfd229e32b2657d3710afa3ee48de8167187e07c2652ca17078a2852469c5610bde17d4469475b83e637e22fcc4dd0bf23622161c2c30eb51ed66188f4c850b1ed4142456387de158a64ec145001d1e060c0878083b709fc0ed48c58c6623121e0c55707811d762e7875c91130f3c444475b830e1d6a44bc145112d0596005816498bb33f46b849298c7224a25c1c4f709f21c7a532c1f91bf12916196880094832b641e48ade92b7143c41fc80507110a2e1458a45149a0f1c52044bd897a338a402c2ab13a51f467388ca51aed199e14a8090832b01548b5866703290a2e14583d50792317225bc61904ed10766a481511c150c5e6e78c6885070a9c303421f824e25fa075c83f1bf90036141800d088a087c07593d11b1606bc0d881ab062e073425b84c500160dc41b58881083a20143dc8e4a883b002c096841d01ba227c82391ed02f5087e18b8283268d00360d781ab062e073425b809112b602ac532821f001a473c0f783ed278a1f4210fc21f03e237bc4894a6592b64f440558d8b012206bc18b81cd025a09dc30b889d208e1e5e7c3879692b702449a38316913b2e0c1714317835e0c5a2f9c3d328750c5e0ee85f3096e0c5c6fe844506e2299405081ab03963e8444e898d107f39440fc8d588be7077441f84b7062e06c44ad80ab27a217cc90c83ed06ee02847e990771dea35c48e8819f051917ce0f885f292b720fc25b831700161374276895b0b021e1c47b81c90a9250ac1bb4c43833207c241fc1dd096e20fc621480190020b9a621c31701564f443cb483f857e12dc18b88330356002c276883f1bde2634621838510863e846a74c43931a1fdc6a7483f83d620fc61bcf7501da013c007495b89ba13b473385d09263049c934490d9cd2350a45cc8b904c520fe0f781eb1f0602aa415c61f108512de74093a727a202ac192882b009e12da415c12f01ba032417384451d921e5a25bc447096d1e5e0f785f2896f002c00785f303e203b425b45f39bde13ce44f898c896f3bc405081dc85e703242c088cb0392089a142cc3712190a0e048832506e2430c1b58445098a06bc0d5827304ea073406d8241050603ac96e84f301564f440f7895b1c8217cc25b89ba85070dc486184c5050a0bcc5bf883f193a18041c9882b05061e5a415c41319e217cc6ac882b126227ec6de8179195d0c9619293b7062d0c9618b9343049202441928d8b1e3e111427980ab25ba06ac0d781dd1886085c4214c439dbe33a2619c37127191e6e94c8a0e8b3b310c6198a1c864b4e9c18bc091088a1e6c14d84df035e06ac1b5832509e20c5c2c580db03ba3ad40508cb7114a1674421431781b6002c11584a1197a315c8c1831721222b4265ec4a1259232fa65bc7d92636072a64fc16710851e6e04881af196e32f414a83710156111427980eb098a0dac9ce8e9b0456077475a92c91c961e6c64f4cbd81220a5465e4cf78552142c1a44cf185520d2265eccb71b163c7c048844509e64b7432681ab035e256c0558ce892b712d476f8cbd12b533a62f98cbf991e263265ec21b284132de65b81dc93f727ec8f04cb7801632f465b879d1aad32f665b800b03560bcc048836b01b6036406a88431cb62caa65bc3710121329e6478cf51fea1e0c56049fb878a0f4c4fd4c9f970a2d2c82b8b6a991f39342c88e50990b3a842c88e9c98e327544ec839713a1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ee215ed259227e0af2217d31f1acd103e7268dab030232b2187ca4113b104ae60d847b183103f60d7830e81db17ec2fc40bd8f9a272c514847b144d02b62188ef70ec1023e475842e80fb050401d800e80f318147d5931c80a3002c45c4049817a24ea023c0510162014403e81d900f249cc05680c902564aa49e5800f0942011c0e78799011e197406e8f311e3e00747ad82bf18b6027c07680491acd02b602382e700a201e4064812b2552002c00780fd00f2032402880ad01be07540d481ad02564aa40368047261a103c808938d07b2188c30a83c301e6097c10b9091152a14dc4e5440f80a201b4023930d03aa01e406480ad01be08ac20781ad04a339346448d58841b090405acf870c2e09da03cc051016201e2049c25703d501e6028807900160834023812b03b206b40e781d5016a0afc17382df0f32107c22f800f1e62092404985a5106e114a05ac1d5039e01440d680790016083403680470256107c11582490b1643e405a80ad01be103c21a8f8504a110d621a9090816b0144095800b00f20764023807d035a073c0ea841f049243e498688231f0a168c0f78c5b02564b2405a87b8881f2a5455789cb0c6e4aba202d30d22ce194a1c7c5650df90bce1c7829785e60a5a1c7cb6511622d7a0dcc907131904ee6678c7f03ee326a076d18b1cea32ec2198f0680933d740248c7e80a3002c047800b081e04ac2a280510192215c07681cf27ae16a47d28f870c2e4822028c1d50a8a014420780fd0016011c0ec81b91d82032c00784bd02760e3c1b6909f2812245488b438f8a8a0764023840f01fa01440dc80cb0016003c76084bd0276111c1c7840526be331c2d644059066217a09dc00b080a04ec22588808277032c3b684a1106604ea202c00b1fa2220209dc00b1c0a36546fc8ceb1bc6380c703876100ca372422a82790a6604ec36f41b98a8a014420780fd001604ac44b80d3001e24040dc869f06e615942af91af26ba3ec422384c503b2073c8b18eb1080a349c98d85a10b36176c3104405940222820dcc9010016103c07e800f0a8a034c44b844700a2011c0ec85ad1326239c1c7846f104610ec9c1849d2442101403286430372072c1e1887e9203103c2a28897088e014441989010d3e0764758885e920320cc0ec8051001603f4007885f071f44a41c78dee912f002c20780fd008e1514028889708963f444198ec908163d6c203917524b6003c25e91af266224049d390351725240675780fa912f151420780fd0016220603281b290ff21fc841887690bf128466d8e2086730f7c17e8338906f07bc94588728f2f002c1064429955e225c610440f81b615121d1c901143e24dc60243478f3a225212ec6170c36477c85e4145a072072c63492b8815f248464a404d809a341c692831b1a4101360268e7f063a3a9a026c321063e39ea023c25d0162097402881450536102c203844d03b20e8c026804706ea04ac05781cf1e7216b41a383fb0c2e1e5a1a3c0510536103c2058409089a07641d1804d008e0dd4095836b001e12f44408f7d213e20dc214885f068d12f60f8838f920a067a0a2c2991d920dc414c825d009a011c05781cf071e051464e8065120a0cdc0cf84df03d616a425e4905809a32740338ef0871f09741b580d3008e0dd40ec8051074640d414c88811efa185c005838e910316b46f780fa82bf057c9964429a1be484c2c18f7c84bb10a4095804701ba031c005825c8ab311dc72544298256011c97980dc856310a42ac429794060f4c5c040b594d6270c1eb83d314f20fdc539404786d60dc406d80d506ea241414a8297271a002c0478047016a073c0d8825d0c0a24bc17282ab0562392c1e5914b110207c420c891e925f0b5401e82171f09011e0058905057e1ca406d809f016a24bc0d8825d003a35646568e4f0866011a497c3750e524b22489cc41189a30b223bc9fb08ee4782482c72906d60dc406d83752066002c05a832f0c0a07540e7807d18ce0a6c90f840b120a07bc122891323a524166338729259203ec12289052122270c5398a6b07a6392a489d18303e232348a583ca90ff2bcc5a28b7d10fe27f2486ccd51bad225e23f847b183d20f655884cb156915662c88558874710fc1d1415f9afe05dc6e240ef8196057c14580ef04190e8e716886481db03b41d1438f9efa427c41e838e85171e4c1458a210732314451d8c4a90ff13f4801486f983e313c1cc8c5e907b160c909803105ee20da409c3c915ad1f5e95f8a1a88ef11dc1e68b748f7b0fbc3de83d31949145628a92428f770f3c1ea8ad48f73299c8418a728f33209471c47759e16086c13045e78952179a396c8d5256919fe2dc8bec878b1eec1e883c48ccf31ac0c08cde86270c4c4c640a3814633fa2d4d0470cfe458a1acd11106b23122279c9b7072e26d223bc9fb13f911ae30b8cf2878b1eec1e28bf2843f087c5a2416b926605ac4ed43cb850a1ee45198a47079628f21b1d1af001d0d668888a4d07a6318a189c989072e2612179c3d107ae27f2163c89f01d626320bacde91ca638fc72b82c71b5905ae1e98ae08233225c47b406580ca003a035c35905bd0036035800d09d2199a006c06b0232075c04883750232075c76c800c823301ac08c816b0a4e0dd492a416b823201ac1ba8090823301ac19284d909c614a429381af0362) (ReplayFast.packedGroup 6 0x224c6ab46158baa30c20f1c43d2702078a25ac52703ce0eae25a85e900160eaa25ad3c91b1612d22f4c8f30bde3ba225ac3ab087a4de425a81e28223044430b86150bd1171e910849e80ef1bb403b4577884e3b3225ac4b51dd101fe03f80d501b24aa2058c0b10f2912be00c84312365054e0e68152894b1dbc29a41e583ca16d487f42b7922236d2109d18303923d7a0c7c7dd2522480a0c6c1252691057635381dc82931d4415b411d823e2222085c6d70e7a1b5435e86a3008a11f431a8519228614740c7818d0866042c0418611094a0524109811d03ca05721d2c8230aee28f2001c56f08f6049c31684fb101e31347f591f91db6004439d874100821af43a786f9023a166463e90050aaa153402b83a5095e057400191570b8d310e3139130955b18c43ab8aac91e7002c4794a53886640940a64921a17a11b411148cb919621ca129c0e504a51ede28287b680b301648ba94309223338418f8dc0921b00340d947758c76173491045e9a2320d747ac458d806245f228ac90d12ae1dd45598ab1156a10a42b180bd147e445438887130e8a244454585bb22aa17a42c6851492231ffc3fe81cd118a2952486c1d50eeb2a5455a8429209e02f2330c3d5024644547a493f08cbb07846734511848a106e2be864308364d7225dc12509f6022432e87dc88cf431483c8a5284b34c3471686528433243466a8a94838b036410c81c50b4a3d7c90485cf124221cc904877508cd071610c85a5038a036c0d489210cc212ec6a2829e843324840a180d918be086462181c512221fdc9e781f104b2095c310811b0d8e1442488c52512223dc2621c0470a5609d43fb8c4303b9317e62f8275049119862928660838b06640e2920898bf07bc43985250fed21466208b9d10a22d7a62cc11f0242266e023899a8e1f1c3c0074c5186522f42627c54b2371236e27184d90c82149c00588da9897110c0a0853f25d6078c2f785f51f1d31166df8c588657185c30d861f065530fe0f384a0985b14148958e6286ff0f3c1bf86d88f670f343d94c1ba6e207ba1b1c00b06c51e46009817905a61e4260bc0470fa51d8621c801b029a1a5c3738760819b11840664c07a44216ba600c63525192e4e31f827303860e4a1a5c6c706950806618820096df11ec55a4b2ba7f20772556c121235126d615f8997264520d601882d700a50d1e2b283468edf491c35646bb9e9e1aec3b7412b82562ab20e0c4fd0381180e3168834886b182421a422383c6088ca1086029263346419083711d39018e03186c7060d22f606592a9157121a60058868897712ec4da4805886222f2106c12d0419001e003880491a70504469424d89e20932490c61f124112f627184bc854704a4023893083b70a8c0ed48c5824e2312261c431098501860a180609573011c03f40d19dbe034249bc00b1c31231e0848cfe8d3704bc34d46018c4a15bc30944eb8c5a189c614400989d64d549108008849b079c12684e709da0a6c048424d8c022ef450f812109ce30242628ea9126e06ac3008bbd09ce302431a8a1f024209bc36b873d118e13b426e84c520b61464584846f18d20934622493789f63002300c1d703aa26ac2628c0915722cac50f83c30d4e301c1ea8937181a301431f8f8b0b9a043c80b860096571a9c6038633024e3d9438b873d22c207345844ab9812212f414d4a4d81523c343be45678ace12542d6450b8a1618bc3188bc28a17308431b8bc68227044c31a862b188d044e5e9862717ad0166285834d0226045c02c8cf71ff10bfe79182fe949313a44964a478306461a522c02f00a529060f3892c90cb011c4324a2594820f5c1e88a249483361c6114499887649bc24c8cdd1b15051681c8c69269e051251ec6410b5528ee02381dc83cf011c00640e98b7e079c0744a21805e3272479c44309ae23ca4fdc047275d26de213872a88a7114c5af49b5838a144249dcd6d149121a64348f82925f1cb499d45378c36185c7c785369243185c10d8872923f191412192e4920f002c3ce4905a646484c9864901813e4af2475c4a11f5200a209bc437002607e40c181368f03008c3c048b98016274a458c04705b2265a450c02f22f9204621681871e020b2c40848978a4a274a029c04700a52236274809090cb3b8c4324881865a24b243fc3270535217e9f987dc849b18e41268d648fa706a43e945f7834e32422f8c5f70be24e0472e452d8c7614b2266c433099920de21f87d88f9b10842d347bb9b6634ac0fb8d9082bf4cb4698815e8f73414c5dc4521881646d226bc63b087a17bc26b8521111a39723d3c047132d1de622c914b03d51836306877885d70bac802479b85d2412a3c7c62709964dd23bcc2a726da1de41a7465d98e61b6433a86f9245e029a306c2a70c32187c92045f98bf218cc92845f995ba18b456f406b80d60b9a2edc6170f1d16a62af8d168b13264c44a41978952065a2c2d1252081002631c87a709b600222a2cd4d225e38322a1c61916dd0fe61fc89d515c22b341ae87ba87f30fe41ea83c915a60d7456d43f993a2276c1ae81a282230f641ae811107f2186c92545418b3a1e6a159c2b30f6914de10e816e81f3047c03980f88a670d741e544bf8c724b5455c8894897b111404844678a8612fc3104387870e119c2a0858888a7420c59e44358c1a1662110c2210b0a)) (q (ReplayFast.packedGroup 6 0x10b42588387148a3fd21c3ccf51c9648b43478ed706d6468472443519c9a35640bac1851bf9052630f838706a103be0ba80ef025a09dc30b86a71db2002c350814901ba3d1420f80c7080a0dd4759912901f505260ba80ef025a09dc30b86490d4e3b64005862300a503be3248ed9008e03bc2508997072103be09682770c321a9c76c934700163dd406e8f45018e1014226838906e20dac0a480ef0d0d188e002841f094200bc0188a0123a50e46394932282eb04b413b86170c921a9c76c84a10062474c0ba8f13169207347e88153113e2ca45cb8d9482eb04b413b861702ea0e44350869e87233b6432484a1025a09dc31186a7268e011c7fc80df113e1dfa018c0cb00620e420bac12d04ee192476c84a1008e265c029802f00164fdc13580df0c461a9c9a3877f113e3f441ba836d06e61b4c0ba477f9852308451483d5286d009e5348a9514fa009c545476d99da388a0e9c16f03a609223acc2d31081156e0238860826f10dc0fc85950ab604da38dc5211f411bb616091f11fca44b2370c87d001d1b4e0238053005e128450089b5147d1a867898a451f0d12f69c680db03ce08ac25e8527035e13a427181d705364c34128848c8bdb2ad45578a9514d208ac1248ab30aa6474c2f691d51f9a288a25ec04700164e3406d81e7012212f41ba836b05360c9426f9237048e315c25e8ec9098a094456888748cd314647868a6c8c1b0a8c2f58a16862f0c5c0e184ce8c171594376458788f239320fac1f51f8914f676c87d28a031b9c8b4411187b2044227fc0cb2155119631c813081ef03dc1dc44218c7a17ec1f943ab9c9e0e762f18e4a86af0e740b94309824e293217fc3351d2a000a101c3ab0ac202aa0cac1c908c9064e2cd84b903c50636220872904b1042e1ec909a800706340018a2f02160e5c3da418d800628bc0858a35072e28cc9d38a391d02283c9c683c307b2182c2dc8a308007042c0018a1f0a7a042c0c68357141d06360018a1f02163a0429e40038b0e075c0c68a33008e2514085858b0f8a1f2451a80cb0d4204b44e68f131e8623b4503822b0d5627dc4f18003145a0a9c04e8607213e1bfca0c836b076a0b8c9e78308831b3a042c3410b831a08ac0c98a350eb20fbc51b8047048a091c4e68a0713ee283c38d810b0daa28bc35e81ff18a606544f18203141506364e684ff141e063450382331bf9063627f8a0f139a1db451b9371031a064c51a875907de13fc5078047128a1f1c7ea8f1d08420f0c50f8567283a28e41e5866913c605a40b3850705fd063651b8193146a1d641f784ff141e042c51789cd008e251451684fb032a281c9b8818d02aa27dc4f18239241d06560c98a35145a13ec3ac8945024e03142ba82330e36100c30686d50302491a0c6c1b5008e1d644a28127032628d431989cd145a20ec50f800d146e022427f8a0f26e2070c4fb86e1047228e4711860d1b9606342638043032913fe76c8a368327075c2808a2d141e28dc0ec84ff0842064c50f44218eb228dc1ca8421145d13fe2808a2d0a0a283c3ac8a3704561b4c50f839509fe28ba280c1d9128a1d645078a37139a140450f84970efe00fc3d58fd50da23d3c4228245140e4dec3ea48458b5a3f445a447ab845608cc9b5857d140d1dfe04487590efe1db611c89f68a030224022877f072a14045174759946e4d0c51946d383b2064e00681928c1b251451a8635103628b2305c047128a049430692ff0da61d1469189f68a7b0e6c5194501845610843068a368843099c2c3800b019615ec41793910f5619042d591cd0a7a108447284910a021d640188621025e155c51983cb2105161e5078047128a211401f876d139a281c883858720ee0a7416c8a2d0c164fac115823f146a473451b4845941e211451b93910f560db49b74845941e1834318858b008e251409282710db21be4444829d054e211451692031469224e23782e49113427c1b582de8edb011c4a2800b007e2734119860b145a41ec153861f13a51a860eb804f1f6e002c06586a11e721db41c58241001e3bd405093208d4328d441c8a37139a00fca138a07039a08dc4f186bb02ae1a849ee4839825a032c1238ed118de20e2422ca370c62011c4a2812504e21b6437c829d054e28b483787d583a2278a1abd10306ae183611d89f686af0d5c914803f146a18c402389450fba182c36a86d7145a1d3c39e860c86af28d43188047128a08ac3ee86d50dae1d3c39e83570c1b183450f930308f218442cc93a71472154c4fb4357808e251451a822b0fba1b6437c8675024a28b4044920323ba0d5c14e8a1f21e20dac84f47ab946a4d0c085c82f053a011c4a280cb0f921eac5168ed1143e1f5411582450fba27344fb810b140d1f563ea871d0db6011c4a2863526991f560238945146615ec7eb908122920f2a3d5c63524061bec36d934c89ff15ec3e391030c8228cc3108f1d21020f2c27f89ac8c170494044881b1a2a1eac305866d146e1bc485f882e8f6b440c51942038332080c6348155150a44d44178a2e8bfb002c3da845f0a2d00c6023800b1e8600c49fb800e89c313842fe42b9a2f60ae22fac92b0faa0e541cd8c348a7704bc42b45398a7614e47b845ef912e21121c2c43d2442127212ac00b04a909b60da826d0709135e2f785f509ae328a107cc9d041d1dbe75681728ddb) (ReplayFast.packedGroup 6 0xfac1f08abf09e62b5a3e0c78d15ba2a843e287c107863c723e0caa10f1a2b7402387c913ae1f147ea86d90e32042c00690bd072e2b3c84087c115ad1f263c6810b15ba0e6c558478d8f061e323e3c46f05cd1e364eb93b7274e2b9474087c70f1a2b5a3e3c04712c22afc0398aa127de2b923c6c047157e3a0455089610f1a2a4490c81dc8f1b01cc3c647c5845608ec116810b283a2a0a3e0c121079246aa22bc00502ce115a3dbcd3518591ed60278916844308848b147ab81ca16ec78b4327864e0cd23cec50709fd1e6e2d6810a8eaf10cc641474996921f6498946a988be3eba32ec00b122918c623081dd03860e2230dc3d70e91161e6228d168b070fac00693e889c30fc48348cfe8777152c2ed907a877306240c08214864b047c03983b8834308fc23d87e504e218443ab416b83421e0c0b541a1a74e0c942708a9f07760f0c49a804712be01cc2e686dd021618c42c18c6115ba06848ae8109255d160e085800d09ce2abc250858715b913861dd8325274e0f0c49a804712be01cc2e684e1021618fc0eb869d03622b746518cf9001a11e421444e18b9a1b721ddc325274e2752192c3c307de0c344b883d3064a13844e583bb06ba31c2270c3c3061a25c4192858302150eee0f3832502160e5c4e890bd1ef90d8606e804f0dc10c9602385cd0aca249c19283bb06ed0c962e68927008e0d8400680470016173431c856508ca1aa42bc84e1263216b412383248b071e0c023830d00160f0c2c5839b15a2257c7608935126627541ae8fcd210213fc57080732296185c30d861f0b06043c5479385117a2a042e8869d034229cc124865c8f070f0c9c6453b9eea34fc29d477fa082330c818476787be4eca369c3eb0f3a249a350c629118e4482343c3d721ba48f21d5c3ab1ca1140e32081b10a064712339ce351b4e1e046554649842e21ca18ac315271d14e67e785391f9518ee9b181cd15d918ae599898f15f24d8c5c24623808e00340774615a6263cc484841298252049c4d345ff85f20cd22f8c4331df115fe3168aba89d715e4603434780160d1a1a4c497069111962b28464892311047d0448b83ce2922163c5ad058d118e21e85f0880b0afc4824221819208821c8c2bf0809050e609886e80cb050c03243218f82256a187cab10642255c4e58aa709d6429c52a410b8216118c52f830f0721118e0e6810a861f27642458ae7061e2b7c08581330c96147c6828ac1218a2b8a1aacd691d51042e085830f15be4e9c231410b93b2122c5738355158207643c18aa3061e2b7c9f7810b15b1122e18793a715bd0d56248830f861e2b9c4ec8355214a2a4a1c8c1d512c50d561f7830f111e0d548418aa286ab0d5452f83ef061e223c40c881503aa258c1c881d715c50d5618781cd03a2118a187c3ef0afe2a8c1aa848b24320c3c841448b8afe122c51d457f808e258c1aa85cf09162b8c4ec8819102a073452f87770ce62b047eb83c31e3512c67f8913686ab0d54549434587d60d121aac9d907de122c2fc84b115460d5456090230b9a202456c435589162b8c2588aa303aa258c4ec877706a912c64ec80e50962011c4b144b184ce0fbc24585f913b2048c78c8cff20120f0c1878ac1013e2b8c78a81dd20422b22245c9d907de205c0ec863b12c6139c0eb8aa30c6e15fc54980e519fe2b041f58a632012122c36c830f0cea173425890070c422b2430a913723a601b4807457f83ae2a8c31b84e703b2258c4ec85cf18c20f841f58ad9158213ce0738cfe89630f8c3db4491a07a2b7a245d08315bd118e57389d90916118c559804715c62a8c4b19041269641e436c8ac915821b3c5ab8ad9206243540ee446389162b9c4ec849109162b8c5738aa313b2048481a8463158112465718aa3024218ac4b1904120f21b6456086cf001a12c456c93ef00da1242258c3db16ae3c5456444918f3640c2245caa315be223c841446387ae132c6b4907c86ab073452f426183be09820edc35503b50d9685e83650bb5114e55e8ac307aa000a226ca630a590fce27989b88777003449643b98996310a1c8c6731fad0e260d9890d1f5d0e1e5e88809179d0d7e1dd83b9022a443a1a5c97f168e2d0c5a58e3116890d2606d8349069612447648053005e4dc447386411326149c76c89bb0bfe4d0c1798047132e219400581b3112e226c229434b80a6035c7ab85270922122c320859b0696106467784b9091223d21a5c48b0c82002c0f1c52503c50d26029804701ae3d5c29393f710ca122c320800b06920d2c2cd8193097214141d8434b81b60d247ad852709221904005882d098206ca1a4c52710ca0cd2197c6c7001e505c1a64327a2a2505a191c3711c950c8641e8aa6851716ec3b38fb2811b0394884402d81b600b4046828b05af0dd42d6428b805a02341ba8729058d00b601682d70016013c370834a805b002c016828b06420a6402980b1110d0c8643f88870c3e0dac7be84630afd0a2e016800b051620d41a4939f0f290a2e1938bba805b1ca41b8802d089210fc14c828b065e18147278e4d1c9633d472883210bc63034623847d15850a2e0ec9398805b0a6c1c382f506460cbc0058865106a014c429802d005e18642a1841511460d7c1f9828b02f6474a197c1e719ae0cbc1c3c88700a50cbe04681e71102335c19781af035639347218d591ba6))) (q (q (ReplayFast.packedGroup 6 0x3c1ba81e3087a23ac41785a110ce34fc01483b7006e194c989834f049d09562cd914880bb003c0f1843d00ba0dd447581e300ba34fc005843d0b52078c02e815526e220bc2d0800f06ea00a401b86532626093e2378aab020e29f45578385155213ec2ba86330b663b6a02ec155001e011c21e886510ce4fdc035805d06923ba410183af035608b676c8c9080bb003c21e886700d6011c9fb886500164e1c250851722060172035c047137d017621e849f08ba3dc42939387075e0c1c72a85f4806f0dcc9c6400f86ea003c01b81e3268e14e2007c03700d6011c005843d09ae0dcc007822903523e8424d81dd0676117c050819b04061e2a007c00f00d63e0c8ac8047001600dc26b836d03c610f41b9825d0a863ee4419805d1a7e06cc1148fa10fa508a62118c6080bb45640f182d90071003e023800b03c6043c08a8f75009e003c387805d121901ae01b8538807337fc6f18df91bf61bb46a140378b36168424b848f0016078c21e824f040600dc01c837505be079c15f837306ea3dd49a180470016207c1b68da926e20a7c74a82ff001607341148615050a044c1c3830514fe08b43e8403986ea0b7c0238ed90f2a45ec0ee8eb500d600e41b69408849f079c2cd85a1091e002c2e2837306ea12e419842298aba09b412741e38b46078c250843d03c6168c114820306ea2002114c5a3087a078c14a80db1001086e31785991f460fc20f1c1d70b4610f412481e30a7e085c3d0821b04aa16c411441e3887a075c2d18249019223c4005800d03c614ac292842304ba18820f1c5a32326367c00581e2839f0494090894a82cb02240a0c4fb1e7e40ea03cceb7199900de25c85c4800b01e401b800480f3102c0b281f10882059420586c908764b542ed8287087e10240a080cd03a2073c0e184f503660afc3a58fb9270620cc8bd830d083900de0e181cf088210ec0d986fd00fd00162058165087611042049043000a06940f881b3006e11a403c85cf808e45ea01bc43b0bb63e142058165208607c401b822508c200cc0878ee6850f11840e68b7f20863e1448d803704e643ca0b2c409050e10ec8dc8461081605942e789290c1606a42508eb3087e21a403e802f05bd182e250843f088218c40e7879882cb173c0b244f589ea1282304c39b131917b65a88f250c8d09960ef82648baf0f4c43145ab81963b422c4d3e9001a3e2a286c2a705ea409a285c6090c1e147225ec245099e27ea196c50b184226c451480a31815024610b8a8c801b0cb40068a410121106649e895f07aa2592196c4f1111a0cb425e400d808e003406d84188a132e342ba8be483c714ac0f144f58b1203b631c80ed26324c6c2bc85e90b5503b600580ed0c1512660cc8c688923413c0014445995a0b4c72641c7838e215c3b744198a4e1064986837506e2111414d88290979106627381d7088e12f48818527098a0dcc46d82510bd90ffe69a8a852072317477643f38c8a20b21d6d2330e7d080e2ad80631d02011c0ee8203033602549a18f7b0c32072c24886308407002c101802f001d080e10183ad05b2018c740804703ba44ac3d1830709aa072c33e93ce8407036c031820322de3a546fe8e81268632d21d6c06326861282031c55b00c5089e006849880c7089c8b782031d2a1dac031804705b2344469384a127ee0eb49c84203808e00348b780910405018e1138047001645bc74a876b00c6349c9fb9201060e44ac0ee812d04d5018e1f9916f044e1dac74a841900c50fce8b78f5b044e3a541f98495091e3e540d943f3844e45bc9e7876b1d2a018e900800b00c63bc2113c4f507fe0fcc6e6845d087a3e8406480db044d0fce27a83ff087a1fdc458800b0a1a13d421e8047001622c41ff93cf0a2e152c01f846f0a121b1c46e83f30c5208dc316856f0b321d4c39e8c4d0bae244a314cc41051630ba2ebcc2b072e30ba1ffc4f5087a22c4023800b22de00fc237858b0b46157c7ad83ff0a1a175c31486c7957a2afc4ac828b156d175e2af859b0b42168c21e800b1f7603241138d8f08c200bc46085c50bae4562314c509045e382c70a8d4900360b041ad837b06da3872284c509132114363638d168a132e7c5ce828b17350c2627e830889eb036c7ad88b1008e11bc07583fe89c3327477788a706ce21521ffc00b007e2d7c5b0898305162d6c89586c7069e2bb427a8309810e0c22145c08909f60c22101c4a11a4e0ffc98c82030c7215e42d5410785161e3456e850d02160e6c5588397159e032c28484e115ca275c1208a8314ea041c2a98a910c52426456b462981e21dcc2ec884f239e419415384d4851714243c68add0a1a042c0968397159e138457289d707aa18a40238961024e3d0c01f8a7501460a2c9448abf1522213c56b450993ae138457285091541160e14a87668a1b143476c8aa08a1b275c2708ae50a131e348278adc89e71424473850d0b8913863c68add0f822a8431b858309c2159402389610dba18142e684f115ae2afc27989d68da7079c36947c19db213822c1c78d15ba13841f589d707c22b5c0738ed913ae2afc0238961154218dc67f44e1808e1f244eb878d0bf22b7453a87c10f8a13842c18a9114ea011c9a3800d04821a743028a8322da17340f088131bd11386023896115ba049c55f816b00e613823e2c04713ae1e342fc896115ba) (ReplayFast.packedGroup 6 0xa3c371872f08a6122c6bd8d490986134420085dd11161204500858b0b26411c6cf8d7c8917016497e8151140203ac0ca90470a5a4e6c6cf44539af20d4497e441f805a38ba1ffd199040a118a1fbc4a91a6a4c8c26143b380b2393a1c5c0591c9e33d43948e2f0a26069c2f38dd285cb01642898ea5199e1efc6f042db82d60c740e942678512074a004c00b144e307c3f0908318120f0c1ea9335184e173431c8927200e003400484db127508fe11f87e1183d08fe95b8047135e01cc82e8089181e041c0978c2504ce08fc51d809d05b6037c072912b10ae2ed4542849885b7011c4d7807302421a1c16bd3a7184d075603990da823b4b9c099811d07ee309a08ecc19144e30940ea89af0c962d543128553023a01cc28f8c088567028459541e9940207a214fc0a7021203e20f4c9cb15162ad42c28a948127480c801807109921caa02cc09300b2141445c409b8136025c48b41d7a0163452067c2bf019d057e0b58452812701640ec800d03ce13a404981af02be122c29381b11692272c55390d3053d057e04981e700b2149c067d20b026d02ce00587868127122c27481e709ce01640ec800d0a4e06bc0d881d726464fdc88191bf0126033c481409392ae272c8698aa680b3079c26c84e3001a0ffc27480930166057c02c8d3f2741057e86f829b005102ce8818527035e079c26c84e3001a0ffc00580b309d2139c0658c57186214cc976815f0216387c07dc5971d39024e294852309b213a4271800b0126315c45983b305660c0a049c1e709b2138c00683ff00161e1c88185290a4606bc05984e7001a233c4dd80fa80c312241ba806101b20dc400585ad087e123c0f3888505120ccc0e9838a80c30dd4049806105ae1ca400683710512169c9b381e885af12240498729001a01841b882890016078c21f848f110a07a619981d3259229e2049c28905ae10fc1ba81d3066610741c54061891201841ba88e70b5a002c16d80dd083e03244398eb303d5018624482950e52091406a80471092036c486809300c207a41724489851204da21bc4370ead0806609835d040104660b4811888d3039408644639d1634d46e0442b85123d74218842b001e3a8a22fc0190cd5117669a8a0088b710f42144447a5ea14621d0c3a1266e068c1e489da887b11e423e810a87173b241c5441d9c5e04dc0f38422804b079c01283751c9e00b465682bf02161ca46ac80130866053434b8663191e0b548c78e3a873b109c76e84cc804b0d1c39480251c9a162c15f802d195a35640098e4f090a1004529816b0645009672787291ab210cc0168cad057e11bc16a84971db238ec0128901154a041c4b281dd148e44ac8ee8aca86670ccc09b8e2f03ce393c1ba839d1ca10cce1b88e2e826f38bc0e983330e520dd4016836b026d0f4644f879a871703ac53c433398660ccc1ba810b191e474c21f93870bf90cce619800d06ea0ccc90f836b06e20e3c7288e4f1c96178c1c543338b161ca4199802d195a356472687911b550e2e5708ab5072a4e44569433386e24e341e8872906d60e2c81c80db23a6162c20e8837066510761e8800d06ea47140e882451f090f461ba841d07a2042a09bccad1ab237f47288e490a6204da1e8c37507a110762c5889f087e3ea21e8c5ad11ce264c41b81d10c823982170c3cb052a1e4a10ec4271af5074e7178417087e0f4420e80d903a607261228f850b4a118400581c903863d7c43982e10aae0d5a0e9c4610016078c21f87291cb63ea40eb81d32206460c10e92c91ee2155c1b882950ab1107620e8e2e88470dc4302441d882e21943948c5a882f0f4406d872904a10f4639483d106ea0b1a1e8c8650e520d3a1dbcddf030e325a1d7ccad031239321c2d315261e322c0bf8cca869f4ffc6fe432d921e388a0c1cd7d199e060c71243059db228ea170c59f126e1f6216cc21704e609d454642218442280215bcd3911410a7e99182e112ad0a1e802910d1fad0a165db8c2084db0664468406381ae011c1fb8053005e265c06d8f8b04da018c1ba836d1fa2159414284f1217a3e1c34f8039906600e2142c4a12646280401a848c80c7181422384f100c60b1a136c03f07d60dcc1b880630b5a227c991832c84b73fe49fb80f284ab003c48f424f95ea055c59841f3965a2bb45b0898314d61aac5af41e9801a07140d9419b89821eba0c9c4cb07a23fca08dc19b108503362e693ba80bb01ec2ff400f9fa2003a01bc52524fd003e01b800f008e10f402e87d9019a046c0298867005614f208dc00f087a01743ec80cd006e12740f18d3f008e116c29e40cd801e128402ec037001e0dd4023800b03c610f4293852b0a4a01749c3849f11d614e42e3845f10c24fdc23187750bde0cc202ec3750016166c774841722b201748be80d301ae00ac244811a80bb078c01481d1019900de007800b03c610f401b845f093e16844588d3f06ea01742928029032623ea02ec43d006e003c7164037806e0174007837503c610f412a88ea80bb00dc007837500ba078c21e886700a617a401782b7076e36d46db8d9b1a5e1a7c160815103e6364a01bc00f06ea0174023843d006e035c433853900a63fe477485a10b3600bc0f4825b06da36d46db8d931a5e1bb46dd4037801e0dd400581e3087a219c47585a10b3600dc23087d9116a07448ac80cc806f)) (q (ReplayFast.packedGroup 6 0x5c06d8019005201e425093231ca237f46d58de70002393203cc047002e239c1164029808e265c029802b01ae096c97c8ff927ee005c01480791a4e069203cc19d035606a41d8402980a600bc06d85ad113e042c0d38a008033011c9fb801703be036c0698c9d00c6035c4cb8ff9005e006401486e901de0774045819d019e07b44118078819f0a8405984a1089d022e37481df1086073447384a100f34c8c0f44029808e005c077825703ba210c30f88e71f0e1284991801b971237f200cc0170d3e45641068f8704ae20ac0ee4017803600640a5801703a603dc06d80eb020250b42ad401b802e074c07b802901ee35641d981a9003603dc00b81d30512022c62d401b802e074c00d8289019e01640ec85131c96374c68984a90c8e130a00bc0790716005c71780298052356200bc07901f6005c0078289026e0ccc20e8ca881f7033c191838b00b238bc0148d9880f303ec71781d9035a005c02c815f1a2601e46bd81030d2e1b9c0bb92fd11be0b044588e8a82ef01647178017061a156c0078f3322d23a9203cc15f03b2344c07d8e2f035a005c02c8079061a0c44217855b0206003c66286970a023a5a03cc0fb1c5e10c40af81d91a2606b42898177094e201439887330dce1a64081818300f238ba0c1ce2f002e144c458891915ed05de00b8d7325fa1adc1608cc511623a0a0afc0fb1c5e06b4067801700b2144c6bb8e9f02061a4c39788051d22017c0af92fd0d6e0b0466488b11d0d057e0ec84aa81f706b4067801700b20a24432813706e20afc16a8d771d3e332474384332311033e00b805900160f0c07d80cf1c5e074c09b8333045232a2067c017001e05dc06781ad02bd05de06781ad02ee03ec1e1801700b2144c0f180db075644bc6bd8c7f002a0a4a0bbc17700b20f0c07b814b0756040407d80170a56149402c80db0296006c289916505264b243248f3482ef03dc0a5815f820203ec10e414b801e005a07dc05902d6074c18d8e4e819f33d416d80590786005c00783ab0716356406780590a2600a40e9814b1c9d033e02c838b0366005c00781c501d501e61d68c7e802f005c726402580da218a00bc1d10202005c2378513004a00a471781d3026e0ccc15f8176804b033c03c830d08de057c080801701ee144c07d80250512060a012ce2f026e0ccc01240fb83a60edc848841700360fda067c07900f60c3423780f701b6033c5008a210441033e080846f03b2107c14489b525f901e62ad815f0202005c237805903b2144c03c80cf03a6061c1db8289003612a426187951e65033e0af807908de0164080801701ee03ec0ec8513019e0a2408181830d220c4418d8655040a120c22881f71b72344c6de40cf80b238bc4928e2f00b20dd419991c51586042c1b8816b190901e6237810101ee0afc06783bd212201e400d813680f30afc080805901ee03ec0a686930e5e04dc080801708de01640ec8513051220140c18cb105a2344c03c41f7a2f63ce20c1c1030d261cbc97e85f11bb9057e0d4815f002e040401481d308de060a0afc10100520afc09b410181ee356200bc0f700b2005c6bd40f7835a0e2a00bc1f703a610b402c851301ee33d40e88019002e333416990f51022040434840f782be07dc0e9846f01ee140c08540f780b211bc66682d31c5e290c00585911d4a0dbc22680591c5e0dbc74f909b03b20da407b82e082bf01640fb81d31c5e11bc491800b106a4414281810b0b223a941b7909b1d3e474c14a844d02bd07de00d842d08de016428982cd03ee370465c91e7040907de014828908de07dc0e882b683ef01642898ccd077a0b0c74541838a2600a4717833302ef33d493886910caa1a4c3978017073a24c42684029851200641c5805919ea00a40bb800f199e347416780591d4a1fbc1728151038a060a0bbc28900320e2c0bb402985120e2c014801902ef074467a930d00b2144c0bb825108720164289922d0fde1a44751880d1d1505de21c829d1a6a424491687ef0d223a8c080d41508c500a61448029020200641c5805919ea316c3b08e4e82030064045c1d11a6a194a014c0290a9610e467a801700320e2c0e880590a26040414792fd02a21b8c0fb872f01163e1410b8de681173cd477c81c501150406014828900320e2c02c8cf5063e346c0808f352315040602c876b061a07443db8537253e3dc2014c28900320e2c02c8cf50052040418f9331065a22a2080c34f25f900a60e88289003200a469a854b0716016467a923f02020b1452540198716006400788651c5e05dc0fc80db1162246410ec0eb22c907e60ec801902ee0afc1a4938727ee21947178059061a346c9cc830682ef036c0bb41c5838a4b220bbcdfd043a00644328e2f03a220941a4805907fa16540fc810b02a205dc48843fd843a00644328e2f03a2209400780591a3a36bc6e1421d8716356200cc0db003103ee216821c8033006415f813703a20e2c00c82892646117400c838b01f60ff48978d7887fb0b3400c40fb80b20a2467a82cd27b100661c581d100b2144c67a801901f60a246c093d3063e4f64998818502061a4432a83fe81f700641c580590a2633d471781d301f638846a4876d002e43d470f869106de195444f83fc81f700640e98e2f00b2248c0b591cd0216227c1b780fa80330e2c0e88cf500b2144c20f80191b02) (ReplayFast.packedGroup 6 0x34221800f0a7e13c40d591ef1f0235b48de93e30716002c6b8846b028a28ea005c1691475000602c800d01de28ec000800f001a002c6b681ab148a210a005c00d01de06c427884ef09be016432682270166065400580f6844f00340778001001e06c427881af00b2089c5008107021600a421e839b281a3882113c059001a03bc0d884f10c9a00040ca88ce800306c411388650001089e00681af058d06c602c800d0536089c0f381b11b0616b20d8c059044e06c40d781ab1b160a6c0068389058d089e14d800d09ba13b4113863908c5089e0d8805903ce290471781af0536003407583ff0406089c354865319b209321ffc1af05360c7600682c68537110c0f381b105360ffc0078cf5035e38bc2fd800d0cba234c9918a01063a09321ffc3ff00b234021ffc1e708860a6c2218059001e00346b681e707fe45c46c581b11c5e101499181af001e00341a8440599ea35b44de857b0b5e191420290e312051016202809b06990d461a88c98863b0c7447444c18ee2042443144b99b3a3cb2255c5530eaa1d9421ac4351a450c5603082e280ef041c13790830db21b5c33a86f90e7a273c20c908302d60f0c9a59137200a1eb4036801105d2131402b8ab5081a2b0a02bc057078e01dc18a41d7820e075c16189d5139e2724070900c83af12ac55281f71596075c80c44ab89560b0454c8a9f01120f5433744aba032413c36c8ac71c260872220c0170881129e00b8cc904063a72227c0870d09078611e847b0c06184463e411d824a078208cc543089d011e023811c8017002c08c41cf808e073a0f9c04703e5127e00584f287e7002c1f9449d8016138224dc00b186d089e02382268833011c20c449780161b4a094c04702511236023862a86c3002c1b0448b80161e72241c00b0f150e260238388861f011c187434b808e0d2a197c00b065d0d1600583448903011c306415d808e0572231c00b1059117600586e08573011c15c407f808e01fa229c0471219113e0058920889b002c46544478016161a111c00b044511060238b2a8873002c3e64433808e17da189c0470625087e023821e8863002c41f442f8016220a20fc04718c905c60058170882f002c4564415801630c2200c00b10610ffe0058d52846b011c11a43fd808e217215ac00b05690f0600583c087ef011c9fb43e7801621e21dec00b0ba50ede00588f68767002c2c043ad80161d2a1d0c0470bd50e76023879e8717002c2f2436f801617421b4c00b0b890d260058506866f011c361432d80161052135c00b04d50c8e023897c8637011c4c74319808e25fa188c04713010c1e023897a85cb011c4c242db808e262216bc04712990b46023894e858b011c4a842c3808e24f2160c04712a90ade02389948567011c4a942a1808e24fa14cc04712cd0a4e0238978851f011c4b54285808e25ca12dc04712d90966023899c84af011c4cc4251808e26ca11fc04712ad08ee02389aa845b011c4b44229808e2692110c04713150876023895e841b011c4b74205808e25da100c047130507e6023894083ef011c4b241e9808e250a0f0c04712910776023897483b3011c4cf41d1808e268a0e2c047134d069602389a88347011c4c34183808e25720bdc047134105de39482e682bf0e8456d81a315a90566220849a800b003c002414b805a4c8a031c0171eb6018c06d80ef01ae29140238fd1034e07742d6899700a61ca476482b30816187c30c861d08ae486c12d9323113e1a6c142406381ae011c7e881af00c64fdc7fc875d11fd048600b84a081ef011c07b411d834e324a080c2bf04b103d611c823b021502de07a87ca813f0f7c27f40919fb6425a018c12d0af600c2004cb55016e04b409080b702020734004811d266a027c2c48c271db2041c61284a1047a154c7008e5904ea02447b9817a8243040408e8c1f144e048c00480b7013e30640908c271db24a246124121a5421622080c009023a4cd405b809f176a041c08081df03c22e5435a8c25047a090470041018012047499a8a27176a30640738c1f1e221b2c34091f4816f047460f8bc500124cd4841409f808e002404f811d07da047460f83c3016e420c5e240b7813e309c4d7830d144e002460c80e7023a307c09388d711b244f438887170e3a1c1475f81cd25de041c58681d3010e1a1405380a9004202dc03780710c9e056204fc101144e0fac604809f00e633d40d68b5506e601fc075411d85ae04745e28a27001230641e780fb276e302208ec11d00123064513935d07860f941f38c09184e03ec7408bc481f704849f7877f06324222004c14b181200241ec935d25ce03ec5e2414ba76e00260a58c1f0012309c0808c090d42289a0a5cc1f0012309c1ef90a3144d00260048bc5028717341f081038d3a00349a34009983e420c1e181030296309c51387e118120bd48e0835d0012050a0a5c101183e049c31b826f0db21c640a541038202307c093863704de1b6438c8103184e052e88a8a268207307c08081270c6e09bc36c8675181e44dc036800b21060f0c51387e1181209340668cc108ca0cdc14c82fb0401040602389ae81f708fc51340f780b207740068622819f0a54717408b85d21dfa03cc125088d00a65578a95147e420a000c019008e005c06d8053005e000407781dd0332210c30e825e8003014c0178047132e)))) (q (q (q (ReplayFast.packedGroup 6 0x4440018009047618d4686401b844e48a4097934301ba14ec740938d018e0dc41c8801a844f036c0318017040604bc1fa8373058d07ae5e9910301a10446068934302822ef40888bcd07322f520a0c0d1272e04445e681eb17aa15b4068910317a6266c0a0822717162e8418b80c515fe340c27e84a4844f03440a081db819206567bd8619000e04bc1974141832a2f5c5e785b901a2150454b910317a607ac5ea847b0226000c62c8111179a22644cd8bcb01123fac27d81410c06010c17682ef0e821ce436786f90e8a4bbc1a1855103b507ae9a180d0832f15341524195a74e0342088c0d102222f3c9d3800317ae31649a18bd5251202c2068c01701a1040614e889281a306540768aff17a22f4c319899b024e065c67280cb000603441538101213e181c3b983f106a60ba45e781ab9b8e1c42068c19717aa06540688bd313362f445e58089152e11ec0e98f410512407a0cbc19501a22f4c4cd8bd1032e2f2c0448a9703a60a2417382df08de0a747a04197832a03b457f8bd117a618cc4cd81270b562f3405881ab171603140f583f10e2a1af40cb41eb820206520d5c0ed15fe2f445e9863326e23eec0b38003122e0e1c180849c832f2a5c2ba822f18a608545d281550931065600b8bd317a22ef44cd819500b2314454b804508fa129c1f684e5072a2f320cacbd1177a0e6c5ea410580460152080cbd1000231443de846519ca032c153877281db06d40d840bf817e0a02074c4fd010e18cc0939203242e0f54269405589520154008804b0502197c76a871f01d2065a068c0db002e000c54b8bd117a6080c31980ed009e03446728f810b5a0dcc1b6842f070d03b61018bbd0f4e3a2409b40d184062f4c01f8bd10f6a21f40688bd527220db42d640d19336049c23d8feb06122f2c1418afe816303441e1831913e602c419e8017168e02240768b3d03d601cc1ec8b450c66218a076c0d107ca2d144f98017168e0c6405883df16860fac5a585b928060d4c1e184fb023e02243199217053a427c1bd8b4081a30004076938d02020a540828b4b10f627cc9c68b45032a0f245a18001020204145a580d1131a03b414a82fb072e2d047db80f6832b03b49c68101002e2d1c5a286330162000418c8089004b0a1c174802508190416076938d02020a545a289f30162000418c8017168e0f5414382e9066104065a2831913e6047c00b8b47016213ec0448b3b02022d2c1ea92d923f20b2c33740ed863227cc08f80b1067a005c5a38b3d03d601cc0768195020a2d2a076c9f306322cf403980b1002e2d1c0448b450c66175a068c907124d02c659f801701a203b49ae80b10ec603b60d889f30b16005c076912a81a32cfc0d58017168e263418c89f3023e089c5a2839716820a9c065909f0ee60d4c5a183c92806183c0688df30e01089e00b812f271a48ac058c3d9016106ae18c81ab023e27ca0d5c98d1676089c0d593b7167906ae4f9898d1676089c00b8b47063201cc0d58017168e132c9d38b4a844f0e6c5a240d1802e034210fd07b01960a9c1b2838c81a32cf418c89f300e62d0c0739297168d02c69d381eb167a0c645a38b4b13e601cc862832515d22cd40cc8c6914ce33d475a84cf035a02c40688217069d07ae18c8b43168e2cf459f82eb0df619dc0e589f283cb02243d941aba196299a082c089020904060808b3a832b0f847c940f7856a358a076c319168e06540398b3d053a2d14319821f0002263407b8b3f011213ec90b83d5079203b207bc06d01ee2cec4c682ab000201842ff8916832b03dc59d829d168a2d1c3198319031a2cfc1538b41072e263402c8b4b07aa13020c6c4b1240503de07b8101968a016430440f7968a0e6c4c68b4506320afc533804510ee4e441a9835d032903b65a58465168501660d58059071e3b642b280590c0a0dc431c813101da22542e585c90bb645244a3843913f6091410184bf062e38bc94f81e50202194c0c68407057206cc964923301ee45920f2c647074503b62b28e6b00b3003402c80ec83ab23141f840fb879a03ea0e5c11f03a902ae2c880aa8063091c01841b1802e28ea0d5c1e7068d065610f834a826715c40f2411d89760d0207bc001113502ae0c0875880a30e948d3400b87420a8c08e84808003079c0288059094202ac028843b00b21f64000800b001a239c0d58d2707e628ec69f81ca815701440058059001a079c05591470af24c62055c05100b230fa028c1af063a002e0068623001613c421081b08017016400581e7088615ac9fa8051000206bc1ba800d261a0d42028c0590966002e00780ab088601640d5800d1f02014400581af03ce000412f8749088a009a055c00d1ada3e04055864309d64e041c540aba68606c2028c059001a01440d880ab1a0212d46ba40518016003422184df076d002e0d7805101ee002c0f78413001a04bc099405183ce002c00681ef000207ac7ba840b0826014207bc00b03de151c0f580f703ce102c209800d00023dd4028c1ab00a103de02c80f7025e28ec0d5911d022e37641fd41339f223dd43b740f78266089a005c1e70016003407b8d75032a0c7429f9117189610441b74227801a192c13b4195801a089c0ca86171f0d089e097800a832b0fec00540f7801a106c3ed400b8362016400684df09de0ecc00587d91f0d002e18e81b100b2) (ReplayFast.packedGroup 6 0x1354196844c822707141a5819103322c147b686b11e9e1be439b90050f122f845ab811081a713f40ad40979d0206c204ac0d701a6013c48b80652552114c019cfd1006501960278064806706b40f387290066013c22e8334808f0ffc53c403381b63b24203804f040616b40d681e708ba035c01986170c3e097413b81b107a2227c74a81c717aa000c0898cb506924a345bc825e8067035c069804f08ba245c0d380331d92101c1b182030b5a089404a8ef101be1f7c2d681ad03ce0b7474a82ff012e46c402384b70699025e0f38f7d06ce18141fa88510a660ecca1b4095812a025c0d8815d252a4d1c12892ed1c9500ce0d687b510fa3b2437484070816126c0cf81ef065600cc7c34251913e0d620cbc07b064d05ae76c807682cf065c042411d82ce04740824167823a30a45b78008823b01d49a18c22815b01d47408c2280eb02b45cc807502d6059c5ac83c307de28ac3c98a2509ca303408e8c1482d705ac03a83c3015a0fbc3c981ad16b21de4758416b80ea0f0c0b383ef00022894606806106750476062816704a20024115824717923f5408e86d518221af480e8c53177101d60568b9902ce3b6403a40ad82ce0fbc51580ad183a05ac5e4806104aa420c0008a251982303212ac1671f762f245159371001218cc12883ef00da13045128c0d00f6417c1468b1083af1fe40d840dd848a4dc40648a4501b905ae122825482cf30a40048ab508f604160908e4c816f04140e040ad84a200241e488e311c2051458880ad016e2e620a2c63328021c5c39e8ebf0e221b147a7871d01ce0f2409384fd010e113c0e08f6d223e1dec84a916123b2008422a842700a902b607383c9001218cc1288127156a05140569126828b0944004863328021c5c39e8ebf11c6238430785c10b7a142c28d842708e607341528bc918f6062453640ad956a0024a0183531dda0ba412880090c66500438b873d1d7e1c4437886c5028a181c60881d305d644dc9ba82ed015905160a2819103321ee205bc1cd00eb2ad403a8bc88127183c28585770a35022e1248167122d01de02c810700ee4d0c045800b154a07dc4ed809302d6057c561856709ca2b4c80486d90dae19d437c873d03ae157c20d8acb0112480c05b91368837026c22341d7820e16b4473846f0efa10c461e409380ee2a949a19083011701645704077a686041c31385dd0126272420d808b067a27244ea800b00ee075a049d3430016041c2c58093209e0b042108a9908521a840a04429820e189c0d890211d6a2a741748dea8843445438b873d1d7e0f5431384fb0112448c8fc92171a2a4dd403889b681274d0c00585dd0b16041c10e8a9f0836406404586d9067a13ec9f687c30df2024c0eb408b8bba022c4ea89cf036240840af90828117413c56381b120423ad40458ad488374d0c20d84911579106e9a1800b020e05ac26583548827299c82789c2844f10f40834017802e089a0ebc01703ad01de00b807682b3005c0ac4009802e0022023c017008d104600b845a839f005c0e7424f802e093a0f9c01703e5101600b84bc8407005c1014107802e041a1ffc01709190c3e00b830e82bb005c0ae43fb802e27ea1f9c0170a2904ae00b812a8227005c08943d1802e10ca1e7c0170bf10f3600b8428817b005c05e41b9802e06e210cc01704310ede00b87d88767005c2b143a5802e336a1d1c01710450e6600b8d268723005c3fb438f802e4f3a070c01701c10e3600b927c8717005c7d04389802e27fa1c3c01716610dbe00b8b3886db005c57a4365802e2f7a114c0170451088600b822086a3005c50c434f802e2dc21a5c01717f50d1e00b8b7c8687005c5fa4341802e2eb2198c01717dd0cbe00b8b2483bb005c0ee431d802e2e1218cc017163d0c2600b89ea860b005c5f34301802e2c6a177c01716c10b2e00b8bfc858f005c5bb418f823a0e040c742a396b20a545b2405b802e1c6a01cc017060900ae00b800100b206b4015803907d62ae402d82a3268e0dcc96a8c17057200147d042b996920f42151c03907d601fa079ce3d122d00e601c80010c0a003c2b08569217a150c01581a900b201fc06c807b122e0a8c0e6863f27d22dfc7898223072603cc3a8846c8547005c51d8c9f049100e600b80010c0a42f42a1802b035201640d6934714760dd41b68f7510863e0c8ac8fb9150a00e2015c55b005601ec3da402b802e000402c805311421634250802b0b9e005c37e83eb0ad215842a181190c7e305a14dcfd10c090a0e00b8b8109962df2042c085015109c665681871c99098600b92191475093600b824c84ab15f432282550b5d093676c84a0806320e4018423b8c4a11ec11d86110c1e1d342cc423b8c4a147439d87390e9e1d1421a41978042008c62a416d848207340b6401b825e006c1b883f48037006c0cb807f001a2d420cbd397274e08ec9a19103003608ac1268e810006044462c811304e21b64340825f032e30e49448c4684bf30ec3fd8c48832f11e40898c59022209c436b873d0daa1d3c98187430c2213dc27c8c7d155a23f447c8555032d0936001820116c226345b28b5d0c5a039c1e7824d1a1a0442126cb6104020904535863b165908ee00d934322063a04004822b025e08ec3c182268477000c0888c010daa1ae45a68c0b01ca039c5d98c05108e30341308726844f)) (q (ReplayFast.packedGroup 6 0x18cc09f8043209e0f2402c81b705e62dec02b8075107640845b54057829e018c1e480f7209e2dec17983c320422dac2728b73031e408411582330ace2ccc0648fbb26e212e40b482fb05fa0d8408783e6808704fc02c814f257602c409f80f7029e0f0c0318633052e06dc50182f3008608ac11989f11f764dc425c816905d20bec17a836913f216b42378164808703dc0a78063024e1f7436c86d70cea1be439e902113f201e468a91370f5a010c02b413f80c6049c0a780b101ee263409f83c30c66000430290bd0a9606844e183c914e24204537413f931a03dc058814f00c6049c31981b708f62e1c09f81a10e860e5c1cd85e316e604749b28b6a836f018c2098a78836b3e040078992829f018c0e68f19016102167eb87131e8e049c7d940838996131c0da86330d1a1a2c332865b010a448c4318083029d02167eb87170e7a3afc38886f1024e01c48cd91f9240631348cf8d148083010404241b588e213e486b417d81ee018c172884d10962bc40a28b6c82bb0a9c84f4155854e1ed416f4151839a02c207bc06302a2263431780f701620884083812d071207341b680870736055418e863f268e09041c9824f02ba14d40c581bb095a05f20c5c0730bad05f600081d315ee37020aec06301ee02c41108151131a07340838155063a4d1c120824f070e08ac1c4862f024e000435686b10d7a1c6489a83f128020d3c1e180cd058d05560318151131a041c11080f7016207341b68087071218bc093800107aa4454852912110c61c4438b836f05de01b47a787051d7e02a40aa91cf03660b1c394903102b30ba419a415584420db40438191034e06ec127817d02f209046a4415181ee3b6405840f780c603dc18e904f071103de0a8898d00c603dc38e86db27ce041a07bc98d0c6e088409383f103720e6c06580091f360e241e9940105de0b1c2ea829501ed054603190090db21c640a880590639054688a8388804b02243198024822b3ad40e982e905f20bdc144912707863f6203cc1f9071240144fc4063822a018c03c8b5f00020a0c72740638162018c02c8b8714e501e616d8115016204941a3863500c629cc5c38233165e4dc40aa815115e609bc36c867500f206240ae8d1516ce40842b2815880f3045405882db024a0d1c31a826f0dae1cf403c851c82bb018c115846f0b5905664fe80b105b60d1c31a8b750f621e1203cc11514e60b6c1a3806301622e1c1198b2f26e205540a88af309f62d9c190807900c604540588a73170e0b6c1a38233165e4dc40aa81590c1e13ec5b386c513fa3eec0ef815d16a6011402c8b8120821b5436c86a30cea062c0528efd0d1e3b5c8db877f21ce2dd20aec9fd04a62cda0acc2db068e02c409286d12029054631a84fd05e214d40c481b6822b3b641a382db14e60454031898d039a2bcc27e80870afe1d0439b86751e9e124a08ac2db023e27f204ec5bb01ca02741058209021a4a1204ec5bb0ed2045436682072281018e0a88729035a0d1c16d8a7300c60afc6fe800103a633d40d381e7016206c431a87dd036a1b6436b86f90e7a057418f84af16be1b7c19a8ed505d2488c8028b67013a4e942028159131a11ec6ef415d868e29cc6fe8c0326ea26342028b6682a30d1c16d8a7302ba37f400081e7016204940a88743199a061c6bd415194e6074c0a88283063e067a0a8c1d300c60afc0a88d5882bb37f40ae81e714e5057601f8063068e0b6c05881b10c6a217c40d8b6713fa01cc1908b5e80c737f41a382db16a60574539847d044a00cc0f380b1036218d4092885f1036100c4fe886d00da2d9c307815500c612640c88fc7166d079e1a382db039a091c12081e715e50896656815d96a6057416d41e7965e4d8c4c641c780e6067e0158cf482bb0114539415b812a328208ac11f0f55044e9d38e8126ba1d8c18d80b107b207e410080fb034503fe3da8f1281a34e9c5c38a7881871a7c929887280c700340d940338066018a060c47f044d022e060808b17fe044c5fb8a1b01860f7c06890a5175d03460458bff02262fdc50d83d5038a0d2c80e901b17c20ba414340c3838a044c50d90d301a103060458bff038a0d2c0898bf714360f540368661240a2ebc90c8b048117286c045815d0b9a03045f490810baa185c80384148183044c5fb81c50696177458284d3010e05741f1800101822f846d0900105d2030a060c1c5160a021c1a584fd02ba044c5fb863302520d140ad408b818205741f1800101162fa4066d0bd2101022e045815d07c6044c5fb8001072a030e5e3802b0819022e0788115021e057406683e302262fdc17d83b5072a2f1c826836122b215a404581708183057418685dd0696044c5fb86330252071445d88b701fe3b845b182e917c2022427d90050df61bc437b84d30cee1cdc58290cf06ba2ebc5f480e5072a1a2406180c10706184c28585bf0b86029c9ba8d15084e0a94038806f08e60a020aec11317ee07141a580d114361ddc582815d01e2433a0aec34b0c6607144138bae8227286c0898baf069607140ae8bd5064a4e9c5ff415d87b64e320adcbc72182042a089c15b07d2056c07885d907b60efc1748bff0226098a0adc34b02b62ffc5ea80f10bb2071490c8b0509fa021c3c487371e9e06fc0c8826282b703c42ec93bd0c7a0f7492490bb1f1a3e0c26e84ed0a92) (ReplayFast.packedGroup 6 0x27c497800b071a033423d800107e21c5c39e857f01a2069450e8bf3160e0a2c375850b01ce2f8c036811481a303340898063009e24bc1c6800b07e21c5c39e87150e9e0784021409f809e02ec10181010282044c066847b00c600042ce80d107da2fe42658ea6809f040405d804f007e044c066847b00c6027c0a080d1142e074407f8bf881a3018c0058101028200fc08980cd08f60ca47b287170e7a146426581a50be6287204fc3490002160c04f80d108f60494145839717b104961cb81d881a307445ee800b1fd502ee031838d0226033423d8101000203440e88a1717f2002c09283c307ae4ce40888583052a2f740448c4d02ca1d0417486750175049603180d117f2044c0668057808608f402b804281a3044c066810100c6049450e81e90016010c659855301a2032c09783c311aa1dcc157848a825f11ec8ec861104350496031838d0226033423d8101057e04940d288c3117e04bc088839717d604fc7ba8134827f044c0d2810100c600041248c6720ee3f341b38be3125e009209ac09f17e624bc0a291f9160e4d945f1412f834a043e1e9810e824b044c066847b07aa445438c8043047a12aa089c06304520d0c1a583510086044c16590a50aa60d041cb9099060a0cc442786a103d5044e015810106a208a4000819f00e6351c08841018432041207fc4cb0cd1006e9db801a81ef501c0d84063a76e006c03193b70221029e27d92031e7a1bba031d343272e0c349d380cd0a8203dc07f80a700c62ffc5f881c502022f82031c0630996300c3a086810cea1b3c0898073023e0a7a089c259026a05ea07fc22906a20b2c1b28331026a1c2475f81ca81ef4e5c18681b103b60c5a053c351143a28440538a1480c706940318be2819b033454f93a7154a041c07b862d0582272408f80ff152e08d4265832508ce2a2490c907f153904062dc81e481ff033454f83e5019a4e3454f40cd820e03dc31680cd1512098454e8809139103364e480ff07aa033455240ff820e03dc316867b1391033600080f70b160f2454e80cd112103ee08883eb0056403a053c0a70f1d03de07b8a9b01f603fc1ca8a9481ff272408582c101f603fc54c8059154a1a84214811081ff042c07d81070582049c31980890842062c5528497022103ee07d810a81ef042c07b80fba6862a7a07bc10702164e441a980cb0af6016455291191392501454e40d3a25606c2068ca1714360e5c50940c7940200cc1c240c18b160302029cdef008500be01787b500a502e61448295026d02c630d87410eca404a053c0b90e8101e688a87131e8e0f547d9406383963c3462640578aa608ea021c04300ae02c2023c03f0201010e02180631319010e2c58079008e049402193a701a603dc501812f01a2300491586d916ca19d403984bb014e42845b5819501022be49d280c9018e3ad49c68cf502e6066c96740f781a6010c0238125025e48ac07b800309964e341e1835481ef010c097922b271a011c06990410db21a0483c804307860f6496b8b5c81a7010c9d3831d071204bc91582ef01f64e5c163407980c604841d28e4c80c74d0c02140478086044c02380579d02010a023c0b103f2015c02193a7063648f41bf93970345010e02181f9008e010c07b8063024601e405881cd05320b4427e80d300b20c6c1ea9115090e354486b8711099211bc23e8f4f27c60c1c0ab81bd08be074a069c0f7008601e405881cd053213f41688063024626342bf847b0e6e1c0435d831307920c1c7e681a280f3018c021807901a6015c78e40d38086018c03c898d209e0c6c1e1841f079208040d1831307360d7406587730baa0c4482682ad056901e60218063209e016418d4057970e0b42023c0470086018c0fc8057209e0c6c03c898d00020c4c1cd8311019a068c1e489391e3a0c8c115849b219d03361f080cc808f010c07b8079131a015c03181f902460a6427e804680af01e44c6804303f2018c07b86330162034c18d81430346500438b873d02a2015a069c079131a018c02181f901ee445438b873d039a015e02b829880f3010c0fc80590636018c76c904f0161015e2bf82d0808f1f941684043808606c407b80791db22634031839b008e4d1c120874701fe1ddc069805681ff270c9b189f081a7011c03c8063024e03dc31983c307d63f5c84a8a6a80af011c0a1812d0c7e010c9a382410726018c76c898d0736000408186050a86172c2b4800f072e10040be404781ee01e40318ed9131a0e6c02b80430002216c42c8a03015a1ddc0a2804716ca0a8c5bd80ff00f60ce203cc04300ae2be402c898d0c7e018c07b863300024d1c527824113ba11ec1cd839715d62bc47608fb701a607cc03c810f80e61302069c3eb0dfa42f42b4822280af010c03180f700ae293c76c898d08f627741ea8ff323f2132c5778aed0086018c000839b072e2bac578829500ba055202bc0d3010e03dc27e8063024e18cc4e1935b00ae27d435887410a6a3c9c301851d030205fc4f8898d0486056a069c063024e03dc27e863307aa445406992050ef6511c3889095084e3d3c36287f10fda3db429a845500460b4c02a405781ee018c38c86750df23f5c88a911f078601e432b806d00ad010e0e6804280f30f0c17984770b9a040a02bc00100ae10344fa405785d20bd403c404381ee02c40a78063024e))) (q (q (ReplayFast.packedGroup 6 0x1a8450a40458082002c00380fb0222011416586a106a1011606682670016001c0888041024e03ec0708025078a0fc402287131e8e031402380691439011e26587c71fe50116020800b000e03ec088804500ea1a845064045819a03ec012800702220104005812701c20f141f887171d7e1cf40e98045014e028c1a84007808e001c01280410016049c07d80e10002033439683f10e221c5c3828ebf009a015c5df809f0011015e0e98289008a029468a806d17c60564068404d97820cc441d8bda808f001c012800b01f6010402680cd067a0384396805d00ae0d4c9c88809008d017639680e117820cc450a80451cca19ba02bc12701c20fc438b873d1d7e1c44382805700ea4bbc5064057808a029405481090109011e50683951425001e01280410016049c07d806300020a54497800706623f5c38887170de23afc023805717b5001e03180fb004a24bc14a80410016049c07d80e1000203341f887110e2e1bc475f8093059642540238b0717c6143c02e8007122d024e020800b024e03ec07083f10e2e3afc38887050002033404980d306ca44dc0368351016240c2069c12707e21c5c75f87110de2011c4048a1081a340c4508409381a6034415582f9122d02167f183a9074e024c16540258016010407d80e1004a044463c80850d4201cc0c582cb02123d2a042c12718f20212062c12701c231e41f887171d7e00fc536808586a2287426584870c1e3f72012c3df009a1394020800b024e03ec0708001019a02141a88a1d14260e545068583142213ec0128043018a0ba480281650dea1bec37886b90cee1cdc68a9375205206040c485e10bc607f492681df1f762812062c04306a2160c50884fb09ca284c50e83df01c2103480d84b900da06b403d8a090f6a3eec4078b4f0b7644045024085809a139400580fb0082033406280010b06439c07183d501ca0e541828085175103961ea8009010a2e8a071cbeb072a0472062c3df09ca049c0708001018a0b2c5f58be3072a022403a804301c60ba4206901b00da2ec40c680e507024322071c2cb024e038480281650dea1bec37886b90d7a19dc39b8d15205206040c481fb226a077c7dd8b90818b0f7c2728127222a1c4438b86f11d7e0314852830506ca0d041ca8d1520364a6c004803f05d20bec14a833f075a497a062d1150e2e3afc1ea83df09ca049c84a809f17b22c041ca8bbf052a42945d385d904da406c94d90f70ef20bec3da9371075a352a04fc001226e0a1c03680b0801703ec020804d00c6000411481a5018a05ec07182570202027c2c183df052a002c0f483fd04b213ec38090a508de0adc0d885d904da43dc3bc87b51a964dc204fc0fb013e0442080c04d018a13940bd40e3872a038c1ae81d8818b03140f440e3872a038a062c04101f6069403183a1227a16e4070867905d208a4a0183530e320134068825909f60314071d39103b103161be872481630ba493a81d2814f4c24265831f034a029602280a4813f07a40d28229171e0102027c0011981010603181d1013e2f0c0668343009e0e84026805917f2189c9ad8b0310762f7423e804501fe044445788ab0002074c8108eb508562fb499c82e901ce40c47f387090e1a01c40378ebf0d063bec020906b0c9d027e031804d0162010c04f804f00c6033408080a7171a08bc06240a78202038c0278063013e01342be8be50686189c5ee84fb03a202547c38f751f820c542378495091e059405386ef05d20dec3a083c10d9e4bbc5f6410181c6013c031809f17ba0e841a181d1009a033408091071dea0a740ef80a7240643bc2378189030e1bd42d686b90a9607f2080c37901c6013403181d10686013c045809f17ba0afc2c580cd171a08bc0ad8095073e1c0c41786e5053a2a1403080a723ca1f3a071c0630686027c5ee804f03a20134066822b048a03142bd9391105e0d4c14e92030de61c1c977908117d903165c681d10686022c3138bdd011213ec1d088af11562f9428480c50f5604cc5d5810102261b0435f86bd0df2043439e872301ce038c9ba851d0b6e13247fd4113818a0d0c3138bdd09f607fc87d83b91606077c76d826d0cfd040606281d117ba02241a184fb1a2a4f94338866d16061af432c87210332099487d40fb80b2013204fc063009a027c058c05917f1027e031804f06860744000808b02220a5402bc05d0f6a000402b408b8c4e132c1eb80b080af0a5402e82df0556245a027c063142d0136089810100c603340268bf701160714094863317e2013c5ff913d212a015c582406981ce03e202bc08b17e204a489e87171d7e1c4438286f1078e07140238be11d6a0ba48188a1a808f47e490180471a29013e026808b17e2044c0318bf70c6604040008a1b0fae50043898f4701f6022c5f880e701f20712026c10100c6013c02b8141009a07440e38a16809b0334133804f00ae04040a08001009a0f84015876a809b044c066847b009e015c04f81010282000408a802b009a03440d88069000a31a208ac113019a11ec02780570202050403183c300163d9438b873d0a3200ac05d4005800a0e2a068ceb5036102ee0e9831f19e9027e0808141000203340e9802b1a361daca0983e1071e0c0a02bc04f07d6040414a800100560cea027c113019a018c027892f013e015c5fc409f80c6013c08980bb007e) (ReplayFast.packedGroup 6 0x127c421402781b60064018802f148a035c06d8d6d1f0203742d6869f00821e9c042814b004d008e11f89cb023e3a040158022806300640128dfd0462019401a402f81b600c200cc01904ce036c04a802f006300041fb80d7006209aa017c09507ee036c01780c680630fdc101800f02420e641d888e700d50066018803f0032036c0ad404b84d2475c0e74019828e012c06d8018809722847fa4031830a393411580688033080c01b800f0032014a011c107155e08fc08e89cb0ffa1ffc88a8079151607344628066801706c4001ce81057e019c08384fd001600c4319808900460b0c4ed87a90f4a2714093848700063b64085804b138e07540af884f18e1012e2b7812709fa021c31985bb22be180476d84a30ed219b4357847508e21b3488f80830151008e740800b011200c40338ed90246041c31984fd025a042c01181f708320b142b7808b0e223d3c8af8721056616e40c191cf01e206440df80810dfe0e72011c06f0246041c27e82bf010e01541ea911500f2511c902877b0e22131c038802300963d3c32f8d09037d015608380870272048c31984fd057e208454381450ade058c0b08adb011a1c4438b8f4f0d8a1c8475f873d037e142c88f80a922c211d402a408d820e1ddc5618fd7072e0f0c1fc8ad30a1a427c565829d01d101be091810709fa0afc04680870a6a1ab43588f4f0d7a1c6433a8737222a447c054877d0b2e163c410881d150e01bc038821502ce02fa046c1070c6613f40fb8419058a15bc04587111e9e457c39081bd056616e40c891cf030500c60338031011309040324031950208740838ae113aa431455e808709fa010c0188ed9021602242dc8ad507be389a044c56f020e2b84313821d09fa180439086af0ebe3db46918191239e057a018c0431502041c5708627043a047c54788ef190e027488080311599002e7408067268e0904005808902862b52044c05902162a042b78043079e041c27e80012216024c547400ba68e09047408059079e042c033810709fa000404482c3058a048c005856f0c7e041c0008f650e221c842d991df0d39002e1e183c90015022e7b2810681134d1c120822b1d0201641e7810b0bba041c033808709a6022c044827b04fe09f43d4906f0eee201c401834510160f240d594008117041c09c813d0fe607049718210811304b431f934704820e4c02c810b00ce041c27e8001057e022c1e192050112511a045c1070bba134c02c810b0c7e040c30285cb0b9215a400782b502320e5c20b829d055241bc5624089810e13f47eb91d90ef61c4421384711e9e1b14041c0b71ed9019e033808280e700041ba842280cf06c476c808900ce01cc1978205011627b2044c073011a022401c8b27274e2c82046c073040a0164149408980e606c40449347048e27b4039832f0c66043c033408980e606c476c8b2680eb2424019932680e7019c039807508f602240c9862d011a043c4f7408d8002019c01580bb1c9d02262c58067004a00040d88091045901d603a8097050901d604489e900e611ec0338075007e06c49d389ef09961464789873b13be1d3c2b7823718fa010a044c1b11d0206c4033807308f602340444093a7d20dcc8dc408d8c7e0004186858b1c9a00dc1c7800f026217b2044c08b164501ce0d880731d020c62039c06703ba0c24039862f07a6130203ac09700ce01d40ee83190c5e028c1844075812e11ec316807500ce00040d88089050a27a407f8a6d164619c43368675268e1d3c3628741008608ac120851d0a162bec308808d0b32313c57e40898362019c04480918542048c68583d30c2213ec7b2825b0e2e1cf428c84cb05264d1c115839704360eec106408980ce0a2c2f989e5032627bc1cb821f13cd01d6033858b004a00241168b0b0be62782033c0890106019c1fd802500ea024406d908481233934587847b001101d604483fb072201d40d84089836201940448ed9001e3d6c021839110e102260d8812d011202448b18f751199024604181b101de02540bb8c74811306c4032c0c9025a3c4c05a8033025a291401780652552114a033c1b11db2019c0128b0880cf020c001809716322c74180847b072e2c540658089162641dc04a830101062c7423d81b1025a025c58c8003072e2c547db80cb02de022458982a720f6057404d84830292019c37f4089851e0c0404491f91e820f2414e8773162d020e0d880831d022972041c1b105ae049c08387e70fd6270401c810b0086024c530855307aa01e492b86a121322944264809114ae296c2da90e701060a1c52c409380722704083863305ae050c52d80e7079250043898f47004a295404980f914ad024e01580011a8d02160d880f7022e4472034cf5b001e03ac021403780c210fc1c5800f010a122416a88651a7e232401b8c9d0e52014a01bc085087e0e2c01b838f01660e440078069025a09dc75981ed1eb6014a042c08503c608ac24482d5051211bc0d880072256074c0838333083a2b2c8ee81f6810b3b641c880759eb6078c0218b69259101a608d81b080c711643bc837705c20176030802480af10dc0a6404da2961de48c2835e80930dd4029404780921512022c1210746306a020c0db01dd009602080c1004901060858025059a074a012c2bf0209002e19b8102800f010400580fb004a001c088804517e6)) (q (ReplayFast.packedGroup 6 0x22003c0591db2001c11c930d005214444854009875e0fcc726400181b600340058f5b001a002c0028121048a093402180070b16003c1d180370456023c02c81ef0276247413c82cf002a002408e91d70c6a005c00c80010bbe153c36884cb098e0a4409e835b0dbe2e0c38f85730e4100160028f5b0005001604a8004800300046a040198002358200bc0011abd0046675801119d637247268e05266237e491184270d49004e07a80068017036c0058017048e0092005c0170006002c009827501fa01649d380091c9a104405e812b0c662022005c017048e000c0d38017039a004c13981ad0e5209040a9801900363b24204801d01aa0f7c19a81970616245c04d803d01e6092c726800b07e50076207830e80373f441d580ac803329ec00bc0030e524c3400981ad0e523f4476484090362009c00d80a10816101c0d380d9002e006412288a50b4e486c220801d009e0d5a00bc0df1fa20a6c37e83c3002e480474a401d96a2240a00cc007023a39341e6904f0179004e06d8004801739343338075015e1944435400582ee000e6ac80018002010c0018005028e002c0078dee8017010c0018005028e002c029803906ea1f8c01f400b800605d472640038086000c00e80050032051c03f81b30056078c09d81790f76070c0eb8f131f09000e021800303c600dc0a3808f0032007403f8c6d000a053434b86e7123a04ec66982cf22d200b2001c019003a01fc0058c6d261a051c6b580050366064400981cd04ea3b641208003008a347c74a4013828e00640d887f9005d002e021801d06ea0a2409b800b00fe001400c8147039a04ec0eb80130f7500761868021061a007400f807b00460a5401880050032051c021803b03c6125409d81790f7603640e44031857e001400c814725fa010c48e81e3006201f41714023806a008c00f807b003a001400c81470086011c0f1813b02f21eec0b689170e1606c201ac023003e01ec0d4801d057e0c3497e800b039a1e5c0028019028e010c124891d03c60b8c190807d0081007e1868005028e00d4029800f0046007a01ac0350086001400c8147008e078c09d81790f7611843fc816f1e26075a023c02324aa0072020d09d01320af201dc01d004600641734035803a0afc18692fd019d008e14a801d803a0c34010c005028e014c0078375003f051c00c80430072010401f401d803a010c00f802b03c60014963401f8086007c02c8ed9000e00844e5811d209e4d0c5574021800a00640a3844503c64b2200fc22b004a008c012823f1396047c0908107035201b40028019000e06c402593ed195a393436c8aa9085a44ac63491870076007c010836308d22a2a00ec01d061a001400c8147008600d40298039007e003c020cb490d6d00d601a801d803a0c340028019028e010c020804703c6093448e813b03ae4bf40bc87ba808f011c0208147003201241fd4047808200740a381b3003204846b5804700931fe4015802f805e32b2023c30d003231b40d8827502420644120802b008b002403384fd003208fc97e810b029a29f47b6862d0d2e15bc35986630ed216cc53b8da7059232b2020c0610086010400e81470366001402281cd0ff206740b8842508921fd43dd404583620dd40218041006e00740a381b3000a00640158e4d1d02004c78983f317261eea00ec147000a0064021805d003a078c48e82cf027501060028019028e0dd409d403f8eb600146f24039803232b201ac147000a0122018c01d00fe0c3497e803e805f393400e800d0f0200fc66f87ef1b61007600c930c8027006422284370fe900160028375000a004c01b8039017201fa009c00506ea004c0028037028e0074353800106d616b403983711c9600940e681b3009a0b8200ec013000a00dc0158371218601cc13a803700aa042c12080631909004e0028375000a00dc0a3801d001a06c40d9819903e20dc40158037001a06c40a387f90032004c0308025195a00bc7264013803232b400980371c9a14bc00680570d22195434a873501560ac46d885e31b5900be3c08db2803b010c0a380ea800b010c00e800f006a00640a3802f006204841c880410386016c23086c910e2473c0028453051a07d403d83ed0796392a020c7e9005d00c600e80351db21fa40228069003900be021801d001e0104012803100b600ba020c01d006a3b640208031008b14848e38213077a0eda018c01d001e006465681470002023c02282bf00610116022801c80833b64021800f0032051c03b81b51eea014488e86c8803b0074015c01904e1007601a81cd028e00ac0068d6b0032011c124858b195a39349868013230e121400e845102e60102023c02b042e09140128147001a35ac020402b806a00640a381cd000e010c00080390d3e45640cc921903660dcc0158f750a760cac1318457041e3e0403d805f01ea0f2c15d8046807300640a382b8806b00640d8803500720e4478981ee806b00d40d882d904ea00340a38d6b00aa00940204055a7c6030a020c019028e32b48488031a31600c201fc0190ce500d60d880351db20e4403281ee806b051c00c80ef113a000a018c7f51b4d00be8c58a651c6d00b63f78e5e804f0284773401981b6009c01f815b008600640168027003205aa016c00b01ea07340034027805a036c013803101b603bc0d48a450362) (q (ReplayFast.packedGroup 1 0x400181af035a069c003800901de1ca401281210066328407680108013000c000844a800f000c0198001000a010c3948f5b000e009400993470d4e) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29819 : (runProg 6 (evenMask 217) (s29819,get4 s29819 0) p29819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h40 h74 h76 h84 h86 h88 h94 h104 h106 h108
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6505 u30 30) u40 40) u94 94) u104 104)
  have u95 := (R (R (R (R Z6506 u30 30) u40 40) u94 94) u104 104)
  have u47 := (R (R (R (R Z6507 u30 30) u40 40) u94 94) u104 104)
  have u111 := (R (R (R (R Z6508 u30 30) u40 40) u94 94) u104 104)
  have u44 := (R (R (R (R (R Z7713 u30 30) u40 40) u94 94) u104 104) u108 108)
  have good : Claims4 f s29819 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4218 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1314 u10 10) u30 30),(R (R Z5113 u78 78) u90 90),(R (R Z1314 u10 10) u30 30),(R (R Z1314 u10 10) u30 30)⟩,⟨(R u49 Z2514 49),Z5753,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3226 u94 94),(R (R Z7639 u30 30) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z300,Z4480,Z300,Z300⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5243 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2668,Z6760,Z2668,Z2668⟩,⟨Z3456,Z7768,Z3456,Z3456⟩⟩,⟨⟨(R (R Z697 u10 10) u30 30),Z4628,(R (R Z697 u10 10) u30 30),(R (R Z697 u10 10) u30 30)⟩,⟨Z1912,Z5456,Z1912,Z1912⟩,⟨(R u127 Z2834 127),(R (R Z6994 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3726⟩,⟨⟨Z980,(R Z4816 u90 90),Z980,Z980⟩,⟨(R u44 Z2198 44),(R Z5583 u90 90),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3057 127),Z7290,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4251 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1388 u95 95),(R Z5151 u78 78),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2538 113),Z5784,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7670 u40 40) u104 104),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4524,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1782,(R Z5265 u84 84),Z1782,Z1782⟩,⟨(R Z2698 u84 84),(R (R Z6822 u40 40) u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3508,(R (R Z7829 u40 40) u104 104),Z3508,Z3508⟩⟩,⟨⟨(R u15 Z761 15),Z4700,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1944,Z5504,Z1944,Z1944⟩,⟨Z2886,Z7031,Z2886,Z2886⟩,Z3769⟩,⟨⟨(R u86 Z1058 86),Z4854,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2295,Z5623,Z2295,Z2295⟩,⟨Z3108,Z7340,Z3108,Z3108⟩,Z4046⟩⟩,⟨⟨⟨Z147,Z4364,Z147,Z147⟩,⟨(R u76 Z1426 76),(R Z5185 u78 78),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2571 113),Z5812,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3295 127),(R (R Z7704 u30 30) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4550,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u44 Z1820 44),(R Z5283 u84 84),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2745 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4754 u78 78) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5536 u90 90),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2952 113),(R (R Z7216 u30 30) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3831⟩,⟨⟨(R (R Z1154 u24 24) u31 31),(R (R Z5058 u78 78) u84 84),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R Z2347 u111 111),Z5712,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3138 63),(R (R Z7381 u40 40) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4150 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4426,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5221 u84 84),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2624 113),Z5870,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3352,Z7733,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z619 15),Z4585,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1867 u104 104),(R Z5309 u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2790,(R (R Z6925 u40 40) u104 104),Z2790,Z2790⟩,Z3633⟩,⟨⟨Z934,(R Z4781 u84 84),Z934,Z934⟩,⟨(R u106 Z2115 106),(R Z5556 u90 90),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2997 106),(R (R Z7247 u30 30) u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3874⟩,⟨⟨Z1236,(R Z5092 u78 78),Z1236,Z1236⟩,⟨(R u106 Z2380 106),Z5730,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3185,(R (R Z7473 u40 40) u104 104),Z3185,Z3185⟩,(R Z4184 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4234 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1345,(R Z5127 u78 78),Z1345,Z1345⟩,⟨(R u113 Z2526 113),Z5758,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3232 63),Z7644,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4498,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1712,(R Z5247 u84 84),Z1712,Z1712⟩,⟨Z2673,(R (R Z6768 u30 30) u94 94),Z2673,Z2673⟩,⟨Z3464,(R (R Z7779 u40 40) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z732 15),Z4646,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1922,Z5464,Z1922,Z1922⟩,⟨(R u127 Z2847 127),Z6999,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3738⟩,⟨⟨Z990,(R Z4822 u90 90),Z990,Z990⟩,⟨Z2235,Z5598,Z2235,Z2235⟩,⟨Z3068,Z7299,Z3068,Z3068⟩,Z4000⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4322,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1393 u95 95),(R Z5155 u78 78),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2543 49),Z5788,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),Z7683,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4536,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1797,(R Z5269 u84 84),Z1797,Z1797⟩,⟨(R u49 Z2707 49),Z6828,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,Z7852,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z768 15),Z4710,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1958,(R Z5510 u90 90),Z1958,Z1958⟩,⟨(R u88 Z2900 88),Z7176,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3794⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z4858,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2318 u47 47),Z5657,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3119,(R (R Z7345 u30 30) u94 94),Z3119,Z3119⟩,(R (R Z4123 u78 78) u84 84)⟩⟩,⟨⟨⟨Z164,(R Z4388 u90 90),Z164,Z164⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5190 u78 78),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2575 113),Z5816,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3299 127),(R (R (R (R Z7712 u30 30) u40 40) u94 94) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4556,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u44 Z1827 44),(R Z5290 u84 84),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2764,(R (R Z6865 u40 40) u104 104),Z2764,Z2764⟩,Z3593⟩,⟨⟨Z878,(R Z4764 u78 78),Z878,Z878⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5540 u90 90),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u113 Z2958 113),(R (R Z7231 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3849⟩,⟨⟨(R u88 Z1162 88),(R (R Z5062 u78 78) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2352,Z5716,Z2352,Z2352⟩,⟨(R u127 Z3151 127),(R (R Z7423 u30 30) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4155 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4448,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1627 u24 24) u30 30) u31 31),(R (R Z5225 u84 84) u90 90),(R (R (R Z1627 u24 24) u30 30) u31 31),(R (R (R Z1627 u24 24) u30 30) u31 31)⟩,⟨(R u113 Z2635 113),Z6719,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3373,Z7742,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z630 15),Z4598,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1871,(R Z5420 u90 90),Z1871,Z1871⟩,⟨(R u86 Z2795 86),(R (R Z6960 u30 30) u94 94),(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3641⟩,⟨⟨Z961,Z4803,Z961,Z961⟩,⟨(R u106 Z2170 106),(R Z5564 u90 90),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3008 106),Z7253,(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3880⟩,⟨⟨Z1259,(R Z5098 u78 78),Z1259,Z1259⟩,⟨Z2388,Z5741,Z2388,Z2388⟩,⟨(R Z3200 u30 30),(R (R Z7584 u30 30) u94 94),(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R Z4194 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4242 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1363 u31 31),(R Z5140 u78 78),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u113 Z2530 113),Z5767,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3241 63),Z7650,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4510,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1736 u42 42),(R Z5255 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2684,Z6777,Z2684,Z2684⟩,⟨Z3489,(R (R Z7799 u40 40) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z743 79),Z4682,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1930,Z5472,Z1930,Z1930⟩,⟨Z2855,Z7010,Z2855,Z2855⟩,Z3758⟩,⟨⟨Z1023,Z4829,Z1023,Z1023⟩,⟨(R (R Z2240 u108 108) u111 111),Z5607,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u44 Z3085 44),(R (R Z7321 u30 30) u94 94),(R u44 Z3085 44),(R u44 Z3085 44)⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4336,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1398,(R Z5160 u78 78),Z1398,Z1398⟩,⟨(R u49 Z2547 49),Z5803,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),(R (R Z7691 u30 30) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4540,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1801,(R Z5274 u84 84),Z1801,Z1801⟩,⟨(R u49 Z2719 49),(R (R Z6836 u30 30) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3542⟩,⟨⟨(R u79 Z793 79),Z4718,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1971 u104 104),(R Z5518 u90 90),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2920 49),Z7184,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3816⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z4866,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2330,Z5662,Z2330,Z2330⟩,⟨(R Z3123 u108 108),(R (R Z7351 u30 30) u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R (R Z4134 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4406 u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1467,(R Z5210 u84 84),Z1467,Z1467⟩,⟨Z2594,Z5859,Z2594,Z2594⟩,⟨Z3318,(R (R (R (R Z7717 u30 30) u40 40) u94 94) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z557 79),Z4572,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1834,(R Z5301 u84 84),Z1834,Z1834⟩,⟨(R Z2777 u22 22),Z6878,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3614⟩,⟨⟨(R Z889 u22 22),(R Z4771 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2029 u111 111),(R Z5546 u90 90),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2976,Z7236,Z2976,Z2976⟩,Z3861⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5067 u78 78) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2362,Z5721,Z2362,Z2362⟩,⟨(R u127 Z3162 127),(R (R Z7436 u30 30) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z258,Z4458,Z258,Z258⟩,⟨(R (R Z1631 u24 24) u31 31),(R (R Z5230 u84 84) u90 90),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨Z2652,(R (R Z6724 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3394,(R (R Z7750 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z660 79),Z4608,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1894,(R Z5425 u90 90),Z1894,Z1894⟩,⟨(R u86 Z2799 86),(R (R Z6983 u30 30) u94 94),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3680⟩,⟨⟨(R Z966 u84 84),Z4808,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z5574 u90 90),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u63 Z3031 63),(R (R Z7258 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3884⟩,⟨⟨(R (R Z1286 u73 73) u90 90),(R (R Z5102 u78 78) u90 90),(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨(R (R Z2478 u40 40) u47 47),Z5745,(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,⟨Z3209,(R (R Z7590 u40 40) u104 104),Z3209,Z3209⟩,(R (R Z4199 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4247 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1370,(R Z5145 u78 78),Z1370,Z1370⟩,⟨(R u113 Z2534 113),Z5780,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3250 127),Z7663,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4517,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u106 Z1755 106),(R Z5260 u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2694,Z6806,Z2694,Z2694⟩,⟨Z3496,Z7806,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z751 79),Z4692,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1934,Z5477,Z1934,Z1934⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7019 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3762⟩,⟨⟨(R u86 Z1051 86),Z4849,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 Z2250 44),Z5616,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3093,Z7335,Z3093,Z3093⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4354,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1405,(R Z5164 u78 78),Z1405,Z1405⟩,⟨(R u49 Z2551 49),Z5808,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3291 127),(R (R Z7697 u30 30) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4546,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1814,(R Z5279 u84 84),Z1814,Z1814⟩,⟨(R u113 Z2738 113),Z6840,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3566⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4728,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1975,(R Z5529 u90 90),Z1975,Z1975⟩,⟨(R u113 Z2940 113),(R (R Z7191 u30 30) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3827⟩,⟨⟨Z1142,Z4874,Z1142,Z1142⟩,⟨(R Z2342 u111 111),Z5671,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3127 63),(R (R Z7370 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4417 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1491,(R Z5214 u84 84),Z1491,Z1491⟩,⟨(R u49 Z2610 49),Z5865,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,(R (R Z7729 u30 30) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4579,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1854,(R Z5305 u84 84),Z1854,Z1854⟩,⟨(R u86 Z2783 86),(R (R Z6910 u40 40) u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3618⟩,⟨⟨Z923,(R Z4775 u84 84),Z923,Z923⟩,⟨(R Z2107 u42 42),(R Z5550 u90 90),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2986 u42 42),(R (R (R (R Z7241 u30 30) u40 40) u94 94) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3866⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5071 u78 78) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2375 106),Z5726,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3166 127),(R (R Z7442 u30 30) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u86 Z276 86),Z4470,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5234 u84 84) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2664,(R (R Z6753 u30 30) u94 94),Z2664,Z2664⟩,⟨Z3451,Z7757,Z3451,Z3451⟩⟩,⟨⟨(R Z693 u10 10),Z4617,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1901,(R Z5430 u90 90),Z1901,Z1901⟩,⟨(R u63 Z2811 63),(R (R Z6989 u30 30) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3686⟩,⟨⟨Z973,Z4812,Z973,Z973⟩,⟨Z2189,(R Z5579 u90 90),Z2189,Z2189⟩,⟨(R u127 Z3049 127),(R (R Z7275 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z3907 u84 84)⟩,⟨⟨Z1303,(R (R Z5107 u78 78) u90 90),Z1303,Z1303⟩,⟨(R (R Z2504 u104 104) u111 111),Z5749,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3217,(R (R Z7633 u30 30) u94 94),Z3217,Z3217⟩,(R Z4210 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4219 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1341,(R (R Z5114 u78 78) u90 90),Z1341,Z1341⟩,⟨(R u49 Z2518 49),Z5755,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3227 u94 94),(R (R Z7640 u30 30) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z302 15),Z4482,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5244 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2670,Z6761,Z2670,Z2670⟩,⟨Z3458,(R (R Z7769 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z726 15),Z4636,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1918,Z5460,Z1918,Z1918⟩,⟨(R u127 Z2837 127),Z6995,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3729⟩,⟨⟨Z984,(R Z4817 u90 90),Z984,Z984⟩,⟨(R u44 Z2199 44),(R Z5584 u90 90),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u127 Z3061 127),Z7292,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4252 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1389 u95 95),(R Z5152 u78 78),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2540 113),Z5785,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,(R (R Z7671 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R Z375 u40 40),Z4530,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1783,(R Z5266 u84 84),Z1783,Z1783⟩,⟨(R Z2699 u84 84),Z6825,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3510,(R (R Z7830 u40 40) u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z762 15),Z4704,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1955,Z5505,Z1955,Z1955⟩,⟨(R u88 Z2889 88),Z7032,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3773⟩,⟨⟨(R u86 Z1059 86),Z4855,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2300,Z5653,Z2300,Z2300⟩,⟨Z3112,Z7341,Z3112,Z3112⟩,Z4048⟩⟩,⟨⟨⟨Z153,Z4366,Z153,Z153⟩,⟨Z1427,(R Z5186 u78 78),Z1427,Z1427⟩,⟨(R u113 Z2572 113),Z5813,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3296 127),(R (R (R (R Z7705 u30 30) u40 40) u94 94) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4551,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1821,(R Z5284 u84 84),Z1821,Z1821⟩,⟨Z2750,Z6854,Z2750,Z2750⟩,Z3579⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4757 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5537 u90 90),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u113 Z2953 113),(R (R Z7227 u30 30) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3832⟩,⟨⟨(R u88 Z1156 88),(R (R (R Z5059 u78 78) u84 84) u90 90),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2348,Z5713,Z2348,Z2348⟩,⟨(R u63 Z3139 63),(R (R Z7382 u40 40) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4428,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5222 u84 84) u90 90),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2632 113),Z5871,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,(R (R Z7734 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z620 15),Z4587,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1868 u108 108),(R Z5310 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u86 Z2792 86),Z6929,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3635⟩,⟨⟨Z935,(R Z4782 u84 84),Z935,Z935⟩,⟨(R Z2135 u73 73),(R Z5557 u90 90),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3002,Z7248,Z3002,Z3002⟩,Z3875⟩,⟨⟨Z1238,(R Z5093 u78 78),Z1238,Z1238⟩,⟨Z2382,Z5731,Z2382,Z2382⟩,⟨Z3194,(R (R Z7567 u30 30) u94 94),Z3194,Z3194⟩,(R Z4186 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4235 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1351,(R Z5129 u78 78),Z1351,Z1351⟩,⟨(R u113 Z2527 113),Z5759,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3234 63),(R (R Z7645 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4500,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1733 u42 42),(R Z5248 u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2678,(R (R Z6772 u40 40) u104 104),Z2678,Z2678⟩,⟨Z3465,(R (R Z7780 u40 40) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z735 15),Z4676,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1923,Z5469,Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z7001,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3739⟩,⟨⟨(R Z993 u24 24),(R Z4823 u90 90),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R (R Z2236 u108 108) u111 111),Z5599,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3071,(R (R Z7300 u40 40) u104 104),Z3071,Z3071⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4326,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1394,(R Z5156 u78 78),Z1394,Z1394⟩,⟨(R u49 Z2544 49),Z5790,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3268 63),Z7685,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4537,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1798,(R Z5271 u84 84),Z1798,Z1798⟩,⟨(R u49 Z2712 49),(R (R Z6829 u30 30) u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3536⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4712,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1959,(R Z5511 u90 90),Z1959,Z1959⟩,⟨(R u88 Z2903 88),(R (R Z7177 u30 30) u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3799⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z4859,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2319 u47 47),Z5659,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3120 u108 108),(R (R (R (R Z7346 u30 30) u40 40) u94 94) u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4124 u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4397 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1447,(R Z5191 u78 78),Z1447,Z1447⟩,⟨(R u113 Z2576 113),Z5853,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3300 127),(R (R (R (R Z7714 u30 30) u40 40) u94 94) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4560,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1828,(R Z5291 u84 84),Z1828,Z1828⟩,⟨Z2767,(R (R Z6866 u40 40) u104 104),Z2767,Z2767⟩,Z3595⟩,⟨⟨(R Z886 u22 22),(R Z4765 u78 78),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5541 u90 90),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2965,Z7232,Z2965,Z2965⟩,Z3854⟩,⟨⟨(R Z1181 u95 95),(R (R Z5063 u78 78) u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2356,Z5717,Z2356,Z2356⟩,⟨(R u127 Z3152 127),(R (R Z7427 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨Z244,Z4450,Z244,Z244⟩,⟨(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R Z5226 u84 84) u90 90),(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R (R Z1628 u24 24) u30 30) u31 31)⟩,⟨(R u113 Z2636 113),(R (R Z6720 u30 30) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3380,Z7744,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z634 15),Z4600,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1873,(R Z5421 u90 90),Z1873,Z1873⟩,⟨Z2796,(R (R Z6971 u30 30) u94 94),Z2796,Z2796⟩,Z3647⟩,⟨⟨Z963,Z4804,Z963,Z963⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z5565 u90 90),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R Z3013 u90 90),Z7254,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3881⟩,⟨⟨(R (R Z1282 u73 73) u90 90),(R Z5099 u78 78),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R u106 Z2391 106),Z5742,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3201 u30 30),(R (R Z7585 u30 30) u94 94),(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R Z4195 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4244 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1364 u31 31),(R Z5142 u78 78),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2531 113),Z5776,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),Z7651,(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4512,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1737 u42 42),(R Z5256 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2685,Z6781,Z2685,Z2685⟩,⟨Z3491,(R (R Z7800 u40 40) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z744 79),Z4684,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1931,Z5473,Z1931,Z1931⟩,⟨Z2859,Z7012,Z2859,Z2859⟩,Z3759⟩,⟨⟨Z1038,Z4833,Z1038,Z1038⟩,⟨(R Z2241 u111 111),Z5608,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3086,(R (R Z7325 u40 40) u104 104),Z3086,Z3086⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4338,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1399,(R Z5161 u78 78),Z1399,Z1399⟩,⟨(R u49 Z2548 49),Z5804,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3272 63),(R (R Z7693 u30 30) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4542,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1808,(R Z5275 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2727 113),(R (R Z6837 u30 30) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3543⟩,⟨⟨(R u79 Z794 79),Z4720,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1972 u104 104),(R Z5520 u90 90),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2921 49),Z7185,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3817⟩,⟨⟨(R (R u86 Z1127 86) u94 94),Z4867,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2338,Z5663,Z2338,Z2338⟩,⟨Z3124,(R (R Z7352 u30 30) u94 94),Z3124,Z3124⟩,(R (R Z4136 u78 78) u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4408 u90 90),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5211 u84 84),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u49 Z2597 49),Z5860,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3319,(R (R Z7719 u30 30) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4574,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u44 Z1838 44),(R Z5302 u84 84),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2778 u22 22),(R (R Z6906 u30 30) u94 94),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3615⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z4772 u84 84),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z2083,(R Z5547 u90 90),Z2083,Z2083⟩,⟨Z2978,Z7237,Z2978,Z2978⟩,Z3862⟩,⟨⟨(R u88 Z1217 88),(R (R Z5068 u78 78) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2363,Z5722,Z2363,Z2363⟩,⟨(R u127 Z3163 127),(R (R (R (R Z7437 u30 30) u40 40) u94 94) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4170 u78 78)⟩⟩,⟨⟨⟨Z262,Z4464,Z262,Z262⟩,⟨(R u88 Z1649 88),(R (R Z5231 u84 84) u90 90),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2654,Z6728,Z2654,Z2654⟩,⟨Z3395,(R (R Z7751 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z4612,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨Z1896,(R Z5427 u90 90),Z1896,Z1896⟩,⟨Z2800,(R (R Z6984 u30 30) u94 94),Z2800,Z2800⟩,Z3682⟩,⟨⟨(R Z967 u84 84),Z4809,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z5576 u90 90),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u63 Z3035 63),(R (R Z7265 u40 40) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3885⟩,⟨⟨Z1290,(R (R Z5104 u78 78) u90 90),Z1290,Z1290⟩,⟨(R (R (R Z2501 u104 104) u108 108) u111 111),Z5746,(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R (R Z2501 u104 104) u108 108) u111 111)⟩,⟨Z3211,Z7604,Z3211,Z3211⟩,(R Z4201 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4248 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1371,(R Z5146 u78 78),Z1371,Z1371⟩,⟨(R u113 Z2535 113),Z5781,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3253 127),Z7665,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4518,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1761 u66 66),(R Z5262 u84 84),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2695 u84 84),(R (R Z6811 u40 40) u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3498,Z7813,Z3498,Z3498⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4694,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1941,Z5478,Z1941,Z1941⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7020 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3763⟩,⟨⟨(R u86 Z1052 86),Z4850,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 Z2259 44),Z5617,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3099,(R (R Z7336 u40 40) u104 104),Z3099,Z3099⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4356,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1407,(R Z5179 u78 78),Z1407,Z1407⟩,⟨(R u113 Z2568 113),Z5809,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3292 127),(R (R (R (R Z7698 u30 30) u40 40) u94 94) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4547,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1815,(R Z5280 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2739 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4732,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1976 u104 104),(R Z5532 u90 90),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2943 113),(R (R Z7195 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3828⟩,⟨⟨(R (R Z1150 u24 24) u31 31),Z4889,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R Z2343 u111 111),Z5676,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3128 63),(R (R Z7377 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4419 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1492,(R Z5217 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2621 113),Z5867,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3326,(R (R Z7730 u30 30) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4580,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1860,(R Z5306 u84 84),Z1860,Z1860⟩,⟨Z2787,Z6913,Z2787,Z2787⟩,Z3619⟩,⟨⟨Z924,(R Z4778 u84 84),Z924,Z924⟩,⟨(R Z2108 u42 42),(R Z5551 u90 90),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2989 u42 42),(R (R Z7244 u30 30) u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3868⟩,⟨⟨(R u88 Z1228 88),(R (R Z5072 u78 78) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2376,Z5727,Z2376,Z2376⟩,⟨Z3175,(R (R Z7443 u30 30) u94 94),Z3175,Z3175⟩,(R Z4178 u78 78)⟩⟩,⟨⟨⟨(R u86 Z283 86),Z4472,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5236 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2665,Z6754,Z2665,Z2665⟩,⟨Z3452,Z7763,Z3452,Z3452⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z4618,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨Z1905,Z5439,Z1905,Z1905⟩,⟨(R u63 Z2814 63),(R (R Z6991 u30 30) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3688⟩,⟨⟨Z974,(R Z4813 u90 90),Z974,Z974⟩,⟨(R u44 Z2191 44),(R Z5580 u90 90),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3050 127),(R (R Z7276 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3927⟩,⟨⟨(R (R Z1309 u10 10) u30 30),(R (R Z5110 u78 78) u90 90),(R (R Z1309 u10 10) u30 30),(R (R Z1309 u10 10) u30 30)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u111 111),Z5750,(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R Z2505 u104 104) u108 108) u111 111)⟩,⟨Z3220,(R (R Z7634 u30 30) u94 94),Z3220,Z3220⟩,(R Z4212 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4222 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1343,(R Z5116 u78 78),Z1343,Z1343⟩,⟨(R u49 Z2524 49),Z5756,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3228 u94 94),(R (R Z7641 u30 30) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z305 15),Z4492,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5245 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2671,Z6762,Z2671,Z2671⟩,⟨Z3460,Z7774,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z728 15),Z4638,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1919,Z5462,Z1919,Z1919⟩,⟨(R u127 Z2840 127),Z6997,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3733⟩,⟨⟨Z985,(R Z4820 u90 90),Z985,Z985⟩,⟨Z2209,(R Z5585 u90 90),Z2209,Z2209⟩,⟨(R u127 Z3062 127),Z7295,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4314 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1390 u95 95),(R Z5153 u78 78),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2541,Z5786,Z2541,Z2541⟩,⟨(R u63 Z3265 63),(R (R Z7672 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4532,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1789,(R Z5267 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2701 49),Z6826,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3517,(R (R Z7832 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z766 15),Z4706,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1956,Z5506,Z1956,Z1956⟩,⟨(R u88 Z2892 88),Z7034,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3774⟩,⟨⟨Z1075,Z4856,Z1075,Z1075⟩,⟨Z2303,Z5654,Z2303,Z2303⟩,⟨Z3115,Z7342,Z3115,Z3115⟩,(R (R Z4121 u78 78) u84 84)⟩⟩,⟨⟨⟨Z160,(R Z4370 u90 90),Z160,Z160⟩,⟨(R u76 Z1430 76),(R Z5188 u78 78),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2573 113),Z5814,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3297 127),(R (R Z7706 u30 30) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4552,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1822,(R Z5286 u84 84),Z1822,Z1822⟩,⟨Z2753,(R (R Z6856 u40 40) u104 104),Z2753,Z2753⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4759 u78 78),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2003 u47 47),(R Z5538 u90 90),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u113 Z2955 113),Z7228,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3847⟩,⟨⟨(R u88 Z1159 88),(R (R Z5060 u78 78) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2350,Z5714,Z2350,Z2350⟩,⟨(R u63 Z3140 63),Z7392,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4153 u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4434,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1499 u95 95),(R (R Z5223 u84 84) u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2633 113),Z5872,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3359,Z7739,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z621 15),Z4588,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5311 u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2793,(R (R Z6935 u30 30) u94 94),Z2793,Z2793⟩,Z3637⟩,⟨⟨Z941,(R Z4783 u84 84),Z941,Z941⟩,⟨(R u106 Z2168 106),(R Z5558 u90 90),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3003 106),Z7249,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3878⟩,⟨⟨Z1239,(R Z5094 u78 78),Z1239,Z1239⟩,⟨(R u106 Z2385 106),Z5739,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3198,(R (R Z7578 u30 30) u94 94),Z3198,Z3198⟩,(R Z4188 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4238 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1355,(R Z5138 u78 78),Z1355,Z1355⟩,⟨(R u113 Z2528 113),Z5760,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3237 63),Z7648,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4502,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1734 u42 42),(R Z5249 u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2679,Z6775,Z2679,Z2679⟩,⟨Z3467,(R (R Z7781 u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4678,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1924,Z5470,Z1924,Z1924⟩,⟨(R u127 Z2850 127),Z7007,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3741⟩,⟨⟨(R Z995 u24 24),(R Z4824 u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z2237 u108 108) u111 111),Z5604,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3073,Z7304,Z3073,Z3073⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4328,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1395,(R Z5157 u78 78),Z1395,Z1395⟩,⟨(R u49 Z2545 49),Z5792,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3269 63),(R (R Z7688 u30 30) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4538,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1799,(R Z5272 u84 84),Z1799,Z1799⟩,⟨(R u49 Z2713 49),(R (R (R (R Z6832 u30 30) u40 40) u94 94) u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3539⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4714,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1967,(R Z5512 u90 90),Z1967,Z1967⟩,⟨(R Z2906 u104 104),Z7178,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3810⟩,⟨⟨(R u88 (R u86 Z1114 86) 88),Z4863,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2326,Z5660,Z2326,Z2326⟩,⟨(R Z3121 u108 108),(R (R Z7349 u30 30) u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4399 u90 90),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1464,(R Z5192 u78 78),Z1464,Z1464⟩,⟨(R u113 Z2577 113),Z5855,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3316,(R (R (R (R Z7715 u30 30) u40 40) u94 94) u104 104),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z555 79),Z4566,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u44 Z1832 44),(R Z5299 u84 84),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2775 u22 22),(R (R Z6867 u40 40) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3596⟩,⟨⟨(R Z887 u22 22),(R Z4769 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5542 u90 90),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2969,Z7234,Z2969,Z2969⟩,Z3859⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5064 u78 78) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2357,Z5719,Z2357,Z2357⟩,⟨(R u127 Z3153 127),Z7431,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4158 u78 78)⟩⟩,⟨⟨⟨Z247,Z4454,Z247,Z247⟩,⟨(R (R Z1629 u30 30) u31 31),(R (R Z5227 u84 84) u90 90),(R (R Z1629 u30 30) u31 31),(R (R Z1629 u30 30) u31 31)⟩,⟨Z2645,Z6721,Z2645,Z2645⟩,⟨Z3392,Z7745,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z658 79),Z4604,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1885,(R Z5422 u90 90),Z1885,Z1885⟩,⟨(R u86 Z2797 86),(R (R Z6975 u40 40) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3661⟩,⟨⟨(R Z964 u84 84),Z4805,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z5572 u90 90),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u63 Z3024 63),Z7255,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3882⟩,⟨⟨(R Z1283 u90 90),(R Z5100 u78 78),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2398 u78 78),Z5743,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R Z3203 u30 30),(R (R Z7586 u30 30) u94 94),(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R (R Z4197 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4245 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1366 u31 31),(R Z5143 u78 78),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2532 113),Z5778,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3248 127),(R (R Z7653 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4514,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u106 Z1749 106),(R Z5258 u84 84),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2687,(R (R Z6782 u30 30) u94 94),Z2687,Z2687⟩,⟨Z3493,(R (R Z7801 u40 40) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z747 79),Z4686,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1932,Z5475,Z1932,Z1932⟩,⟨Z2860,Z7014,Z2860,Z2860⟩,Z3760⟩,⟨⟨(R Z1046 u22 22),Z4838,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2247 44),Z5614,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u44 Z3087 44),(R (R Z7332 u30 30) u94 94),(R u44 Z3087 44),(R u44 Z3087 44)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4348,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1401,(R Z5162 u78 78),Z1401,Z1401⟩,⟨(R u49 Z2549 49),Z5805,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3273 63),(R (R Z7694 u30 30) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4544,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1812,(R Z5276 u84 84),Z1812,Z1812⟩,⟨(R u113 Z2731 113),(R (R Z6838 u30 30) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3553⟩,⟨⟨Z811,Z4724,Z811,Z811⟩,⟨(R Z1973 u104 104),(R Z5521 u90 90),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2927 49),Z7186,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3823⟩,⟨⟨Z1129,Z4870,Z1129,Z1129⟩,⟨Z2339,Z5669,Z2339,Z2339⟩,⟨(R u63 Z3125 63),(R (R Z7355 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4410 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5212 u84 84),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u49 Z2598 49),Z5862,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3320,(R (R Z7722 u30 30) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4576,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1847,(R Z5303 u84 84),Z1847,Z1847⟩,⟨(R Z2779 u22 22),Z6907,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3616⟩,⟨⟨Z917,(R Z4773 u84 84),Z917,Z917⟩,⟨Z2095,(R Z5548 u90 90),Z2095,Z2095⟩,⟨Z2980,(R (R Z7238 u30 30) u94 94),Z2980,Z2980⟩,Z3863⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5069 u78 78) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2364,Z5723,Z2364,Z2364⟩,⟨(R u127 Z3164 127),(R (R Z7440 u30 30) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4466,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u88 Z1650 88),(R (R Z5232 u84 84) u90 90),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2658,Z6748,Z2658,Z2658⟩,⟨Z3397,(R (R Z7752 u40 40) u104 104),Z3397,Z3397⟩⟩,⟨⟨Z680,Z4614,Z680,Z680⟩,⟨Z1899,(R Z5428 u90 90),Z1899,Z1899⟩,⟨Z2806,(R (R (R (R Z6985 u30 30) u40 40) u94 94) u104 104),Z2806,Z2806⟩,Z3683⟩,⟨⟨Z969,Z4810,Z969,Z969⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z5577 u90 90),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u63 Z3037 63),Z7268,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3886⟩,⟨⟨Z1292,(R (R Z5105 u78 78) u90 90),Z1292,Z1292⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),Z5747,(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,⟨Z3214,(R (R Z7617 u40 40) u104 104),Z3214,Z3214⟩,(R Z4202 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4249 u84 84),Z88,Z88⟩,⟨Z1376,(R Z5147 u78 78),Z1376,Z1376⟩,⟨(R u113 Z2536 113),Z5782,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3254 127),(R (R Z7667 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4520,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1765,(R Z5263 u84 84),Z1765,Z1765⟩,⟨(R Z2696 u84 84),(R (R Z6818 u30 30) u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3501,(R (R Z7827 u40 40) u104 104),Z3501,Z3501⟩⟩,⟨⟨Z758,Z4696,Z758,Z758⟩,⟨Z1942,Z5479,Z1942,Z1942⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7021 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3764⟩,⟨⟨(R u86 Z1053 86),Z4851,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 (R (R Z2266 u12 12) u42 42) 44),Z5621,(R u44 (R (R Z2266 u12 12) u42 42) 44),(R u44 (R (R Z2266 u12 12) u42 42) 44)⟩,⟨Z3101,Z7337,Z3101,Z3101⟩,Z4036⟩⟩,⟨⟨⟨Z139,Z4358,Z139,Z139⟩,⟨Z1409,(R Z5183 u78 78),Z1409,Z1409⟩,⟨(R u113 Z2569 113),Z5810,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3293 127),(R (R Z7699 u30 30) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z512,Z4548,Z512,Z512⟩,⟨Z1817,(R Z5281 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2743 113),Z6846,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4751 u78 78) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,(R Z5533 u90 90),Z1977,Z1977⟩,⟨(R u113 Z2946 113),Z7199,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3829⟩,⟨⟨(R (R Z1151 u24 24) u31 31),Z4895,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R Z2344 u111 111),Z5708,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3136 63),(R (R Z7379 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4420 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5218 u84 84),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2622 113),Z5868,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3328,(R (R Z7731 u30 30) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4582,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5307 u84 84),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u86 Z2788 86),Z6920,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3620⟩,⟨⟨Z925,(R Z4779 u84 84),Z925,Z925⟩,⟨(R u106 Z2110 106),(R Z5554 u90 90),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2992,(R (R Z7245 u30 30) u94 94),Z2992,Z2992⟩,Z3871⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5088 u78 78) u90 90),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2377,Z5728,Z2377,Z2377⟩,⟨Z3177,(R (R Z7446 u40 40) u104 104),Z3177,Z3177⟩,(R Z4180 u78 78)⟩⟩,⟨⟨⟨(R u86 Z289 86),Z4474,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5237 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2666,Z6755,Z2666,Z2666⟩,⟨Z3454,Z7764,Z3454,Z3454⟩⟩,⟨⟨(R Z695 u30 30),Z4619,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1906,Z5450,Z1906,Z1906⟩,⟨(R u63 Z2815 63),Z6992,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3697⟩,⟨⟨Z978,(R Z4814 u90 90),Z978,Z978⟩,⟨(R u44 Z2192 44),(R Z5581 u90 90),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3051 127),(R (R Z7277 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z3978 u78 78)⟩,⟨⟨(R Z1310 u30 30),(R (R Z5111 u78 78) u90 90),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u49 Z2509 49),Z5751,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3224,(R (R (R (R Z7636 u30 30) u40 40) u94 94) u104 104),Z3224,Z3224⟩,(R Z4213 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4223 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1344,(R Z5118 u78 78),Z1344,Z1344⟩,⟨(R u113 Z2525 113),Z5757,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3229 u94 94),(R (R Z7642 u30 30) u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z308 15),Z4494,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5246 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2672,Z6767,Z2672,Z2672⟩,⟨Z3462,(R (R Z7778 u40 40) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z731 15),Z4644,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1920,Z5463,Z1920,Z1920⟩,⟨(R u127 Z2846 127),Z6998,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3735⟩,⟨⟨Z986,(R Z4821 u90 90),Z986,Z986⟩,⟨Z2229,(R Z5586 u90 90),Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R (R Z7296 u30 30) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4318,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1392 u95 95),(R Z5154 u78 78),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2542 49),Z5787,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),Z7682,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4534,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1796,(R Z5268 u84 84),Z1796,Z1796⟩,⟨(R u49 Z2706 49),Z6827,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,Z7849,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z767 15),Z4708,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1957,Z5508,Z1957,Z1957⟩,⟨(R u88 Z2898 88),Z7173,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3793⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),Z4857,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2317 u47 47),Z5655,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R Z3118 u108 108),(R (R Z7343 u30 30) u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R (R Z4122 u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4374 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u76 Z1439 76),(R Z5189 u78 78),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2574 113),Z5815,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3298 127),(R (R Z7711 u30 30) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4554,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u44 Z1826 44),(R Z5288 u84 84),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2755,Z6859,Z2755,Z2755⟩,Z3591⟩,⟨⟨Z864,(R Z4763 u78 78),Z864,Z864⟩,⟨Z2016,(R Z5539 u90 90),Z2016,Z2016⟩,⟨(R u113 Z2956 113),Z7229,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3848⟩,⟨⟨(R u88 Z1161 88),(R (R Z5061 u78 78) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2351,Z5715,Z2351,Z2351⟩,⟨Z3149,(R (R Z7412 u30 30) u94 94),Z3149,Z3149⟩,(R Z4154 u78 78)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4436,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1606,(R (R Z5224 u84 84) u90 90),Z1606,Z1606⟩,⟨(R u113 Z2634 113),Z6715,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3372,(R (R Z7741 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z622 15),Z4592,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5312 u84 84),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u86 Z2794 86),Z6959,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3639⟩,⟨⟨Z960,(R Z4799 u90 90),Z960,Z960⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5562 u90 90),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u106 Z3005 106),(R (R Z7250 u40 40) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3879⟩,⟨⟨Z1254,(R Z5096 u78 78),Z1254,Z1254⟩,⟨(R u106 Z2386 106),Z5740,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3199 u30 30),(R (R (R (R Z7581 u30 30) u40 40) u94 94) u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R Z4193 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4240 u84 84),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1356,(R Z5139 u78 78),Z1356,Z1356⟩,⟨(R u113 Z2529 113),Z5765,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3238 63),Z7649,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4506,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1735,(R Z5254 u84 84),Z1735,Z1735⟩,⟨Z2681,Z6776,Z2681,Z2681⟩,⟨Z3488,Z7794,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z742 79),Z4680,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1929,Z5471,Z1929,Z1929⟩,⟨(R u127 Z2852 127),(R (R Z7009 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3756⟩,⟨⟨(R Z996 u24 24),(R Z4825 u90 90),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R (R Z2238 u108 108) u111 111),Z5606,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u44 Z3079 44),Z7320,(R u44 Z3079 44),(R u44 Z3079 44)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4334,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1396,(R Z5159 u78 78),Z1396,Z1396⟩,⟨(R u49 Z2546 49),Z5794,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),(R (R (R (R Z7690 u30 30) u40 40) u94 94) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4539,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1800,(R Z5273 u84 84),Z1800,Z1800⟩,⟨(R u49 Z2717 49),(R (R Z6835 u30 30) u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3540⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4716,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1969,(R Z5517 u90 90),Z1969,Z1969⟩,⟨Z2912,(R (R Z7181 u40 40) u104 104),Z2912,Z2912⟩,Z3813⟩,⟨⟨(R u88 (R u86 Z1115 86) 88),Z4865,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2329,Z5661,Z2329,Z2329⟩,⟨(R Z3122 u108 108),(R (R Z7350 u30 30) u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4400 u90 90),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1465,(R (R Z5208 u84 84) u90 90),Z1465,Z1465⟩,⟨Z2593,Z5857,Z2593,Z2593⟩,⟨Z3317,(R (R (R (R Z7716 u30 30) u40 40) u94 94) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z556 79),Z4568,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u44 Z1833 44),(R Z5300 u84 84),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2776 u22 22),(R (R Z6868 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3613⟩,⟨⟨Z888,(R (R Z4770 u84 84) u90 90),Z888,Z888⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5545 u90 90),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2972,Z7235,Z2972,Z2972⟩,Z3860⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5065 u78 78) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2358,Z5720,Z2358,Z2358⟩,⟨(R u127 Z3154 127),(R (R Z7434 u30 30) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z249,Z4456,Z249,Z249⟩,⟨(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R Z5229 u84 84) u90 90),(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R (R Z1630 u24 24) u30 30) u31 31)⟩,⟨Z2647,Z6723,Z2647,Z2647⟩,⟨Z3393,Z7746,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z659 79),Z4606,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1886,(R Z5423 u90 90),Z1886,Z1886⟩,⟨(R u86 Z2798 86),Z6979,(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3668⟩,⟨⟨(R Z965 u84 84),Z4807,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2179 106),(R Z5573 u90 90),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3025 63),Z7256,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3883⟩,⟨⟨(R (R Z1285 u73 73) u90 90),(R Z5101 u78 78),(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨Z2454,Z5744,Z2454,Z2454⟩,⟨Z3208,(R (R Z7587 u30 30) u94 94),Z3208,Z3208⟩,(R (R Z4198 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4246 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1369,(R Z5144 u78 78),Z1369,Z1369⟩,⟨(R u113 Z2533 113),Z5779,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3249 127),(R (R Z7660 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4516,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u106 Z1752 106),(R Z5259 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2690,(R (R Z6786 u40 40) u104 104),Z2690,Z2690⟩,⟨Z3495,(R (R Z7802 u40 40) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z748 79),Z4688,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1933,Z5476,Z1933,Z1933⟩,⟨(R Z2881 u24 24),(R (R Z7018 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3761⟩,⟨⟨(R Z1048 u22 22),Z4844,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2248 44),Z5615,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3091 44),Z7333,(R u44 Z3091 44),(R u44 Z3091 44)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4350,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1403,(R Z5163 u78 78),Z1403,Z1403⟩,⟨(R u49 Z2550 49),Z5807,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3274 63),(R (R Z7696 u30 30) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4545,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1813,(R Z5277 u84 84),Z1813,Z1813⟩,⟨(R u113 Z2732 113),Z6839,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3563⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4726,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1974 u104 104),(R Z5528 u90 90),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2932 49),Z7190,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3826⟩,⟨⟨Z1141,Z4872,Z1141,Z1141⟩,⟨Z2341,Z5670,Z2341,Z2341⟩,⟨(R u63 Z3126 63),(R (R Z7363 u40 40) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4412 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1490,(R Z5213 u84 84),Z1490,Z1490⟩,⟨(R u49 Z2609 49),Z5864,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3324,(R (R Z7727 u30 30) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4577,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1848,(R Z5304 u84 84),Z1848,Z1848⟩,⟨Z2781,Z6909,Z2781,Z2781⟩,Z3617⟩,⟨⟨Z922,(R Z4774 u84 84),Z922,Z922⟩,⟨Z2096,(R Z5549 u90 90),Z2096,Z2096⟩,⟨Z2983,(R (R Z7240 u30 30) u94 94),Z2983,Z2983⟩,Z3864⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5070 u78 78) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2368,Z5724,Z2368,Z2368⟩,⟨(R u127 Z3165 127),(R (R Z7441 u30 30) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4174 u78 78)⟩⟩,⟨⟨⟨(R Z272 u22 22),Z4468,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1655 u94 94) u95 95),(R (R Z5233 u84 84) u90 90),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2660,Z6752,Z2660,Z2660⟩,⟨Z3399,(R (R Z7753 u40 40) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R (R Z692 u10 10) u30 30),Z4616,(R (R Z692 u10 10) u30 30),(R (R Z692 u10 10) u30 30)⟩,⟨Z1900,(R Z5429 u90 90),Z1900,Z1900⟩,⟨(R u63 Z2808 63),(R (R Z6986 u30 30) u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3684⟩,⟨⟨Z972,Z4811,Z972,Z972⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5578 u90 90),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3045 127),(R (R Z7274 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z3903 u78 78)⟩,⟨⟨Z1297,(R (R Z5106 u78 78) u90 90),Z1297,Z1297⟩,⟨(R (R Z2503 u108 108) u111 111),Z5748,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3215,Z7622,Z3215,Z3215⟩,(R Z4206 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4250 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1382,(R Z5148 u78 78),Z1382,Z1382⟩,⟨(R u113 Z2537 113),Z5783,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3257 127),(R (R Z7669 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z353,Z4522,Z353,Z353⟩,⟨Z1770,(R Z5264 u84 84),Z1770,Z1770⟩,⟨(R Z2697 u84 84),Z6819,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3506,(R (R Z7828 u40 40) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z760 15),Z4698,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1943,Z5503,Z1943,Z1943⟩,⟨(R (R Z2885 u24 24) u40 40),Z7025,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3765⟩,⟨⟨(R u86 Z1057 86),Z4853,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5622,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3106,Z7339,Z3106,Z3106⟩,Z4044⟩⟩,⟨⟨⟨Z141,Z4362,Z141,Z141⟩,⟨Z1412,(R Z5184 u78 78),Z1412,Z1412⟩,⟨(R u113 Z2570 113),Z5811,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3294 127),(R (R Z7701 u30 30) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4549,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1818,(R Z5282 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2744 113),Z6847,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3577⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4753 u78 78),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5534 u90 90),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u113 Z2947 113),Z7215,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3830⟩,⟨⟨(R (R Z1153 u24 24) u31 31),Z4896,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z2345 u111 111),Z5709,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3137 63),(R (R Z7380 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4148 u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4422,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5220 u84 84),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2623 113),Z5869,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3351,(R (R Z7732 u30 30) u94 94),Z3351,Z3351⟩⟩,⟨⟨Z618,Z4584,Z618,Z618⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5308 u84 84),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u86 Z2789 86),(R (R Z6921 u30 30) u94 94),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3632⟩,⟨⟨Z926,(R Z4780 u84 84),Z926,Z926⟩,⟨(R u106 Z2112 106),(R Z5555 u90 90),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z2994 106),(R (R Z7246 u30 30) u94 94),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3873⟩,⟨⟨Z1235,(R Z5089 u78 78),Z1235,Z1235⟩,⟨(R u106 Z2379 106),Z5729,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3182,(R (R Z7471 u40 40) u104 104),Z3182,Z3182⟩,(R Z4182 u78 78)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),Z4478,(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5238 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2667,(R (R Z6757 u40 40) u104 104),Z2667,Z2667⟩,⟨Z3455,Z7766,Z3455,Z3455⟩⟩,⟨⟨(R (R Z696 u10 10) u30 30),Z4620,(R (R Z696 u10 10) u30 30),(R (R Z696 u10 10) u30 30)⟩,⟨Z1911,Z5455,Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z6993,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3703⟩,⟨⟨Z979,(R Z4815 u90 90),Z979,Z979⟩,⟨(R u44 Z2193 44),(R Z5582 u90 90),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3056 127),Z7287,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z3980 u78 78)⟩,⟨⟨(R (R Z1311 u10 10) u30 30),(R (R Z5112 u78 78) u90 90),(R (R Z1311 u10 10) u30 30),(R (R Z1311 u10 10) u30 30)⟩,⟨(R u49 Z2510 49),Z5752,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3225 u94 94),(R (R Z7637 u30 30) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩,(R Z4215 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29819 ok29819)
