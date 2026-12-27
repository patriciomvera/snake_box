import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s13899 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 120952453365768) (lf 90117) (lf 90117)) (lf 35737953558581) (lf 138554908754100) (lf 85766202163216)) (node (node (lf 3154239495) (lf 9002956940865608237068) (lf 3154239495) (lf 3154239495)) (lf 680003) (lf 3293443) (lf 98960341893164)) (node (node (lf 103914386137229) (lf 118754504278052) (lf 103914386137229) (lf 103914386137229)) (lf 647245) (lf 3342661) (lf 112155286896704)) (node (lf 59927477723179) (lf 1135028616763637916) (lf 810737553593761820) (lf 105015306240038))) (node (node (node (lf 2483101701) (lf 972885277557686280) (lf 2483101701) (lf 2483101701)) (lf 9224227824150620029098) (lf 13872528070710259286072) (lf 113254932676624)) (node (node (lf 1220629) (lf 9002812830075578630164) (lf 1220629) (lf 1220629)) (lf 117661570228418) (lf 3277077) (lf 102262634922028)) (node (node (lf 1269911) (lf 93465736577066) (lf 1269911) (lf 1269911)) (lf 64327135158341) (lf 3162467) (lf 9298140910026889052236)) (node (lf 92487031319406406334308386) (lf 133056612024482) (lf 13086818348) (lf 105014769844266))) (node (node (node (lf 108861718642823) (lf 882782497342259212) (lf 108861718642823) (lf 108861718642823)) (lf 68723839311925) (lf 68727329366109) (lf 918820090991181852)) (node (node (lf 1499287) (lf 801734195516096548) (lf 1499287) (lf 1499287)) (lf 129207314800843) (lf 3309861) (lf 117655797940268)) (node (node (lf 1319069) (lf 846774593728774194) (lf 1319069) (lf 1319069)) (lf 1777753) (lf 3539321) (lf 105012756004876)) (node (lf 29140480991253) (lf 15772246187) (lf 1135006073083625524) (lf 1098983325056270396))) (node (node (node (lf 42334217707533) (lf 6936777489418304241676) (lf 42334217707533) (lf 42334217707533)) (lf 138551150149788) (lf 1056879) (lf 85769960554524)) (node (node (lf 14698127515) (lf 7248216100) (lf 14698127515) (lf 14698127515)) (lf 7315496973) (lf 3277113) (lf 837769590544482358)) (node (node (lf 10846928735012479320070) (lf 118754504278072) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 6241869909) (lf 10939121680) (lf 972882532805312532)) (node (lf 134702859460757) (lf 7718199347) (lf 119857706909760) (lf 76973061799944)))) (node (node (node (node (lf 1106053) (lf 93465736462344) (lf 1106053) (lf 1106053)) (lf 1405158271937331252) (lf 8121147479) (lf 112155286667280)) (node (node (lf 1140957193) (lf 1098955282677858316) (lf 1140957193) (lf 1140957193)) (lf 1728707) (lf 3457287) (lf 1135006070465789996)) (node (node (lf 6936696433977169445004) (lf 93462246801446) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 5167980561) (lf 3260747) (lf 113255335444544)) (node (lf 59926403915789) (lf 1827023) (lf 918823944650850332) (lf 108864469516326))) (node (node (node (lf 4630683653) (lf 1098989367538040840) (lf 4630683653) (lf 4630683653)) (lf 1548349) (lf 8389615675) (lf 113254932742160)) (node (node (lf 83418980840616371454885892) (lf 7748515297854340235284) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4899528773) (lf 3391773) (lf 5637668908)) (node (node (lf 1237135) (lf 7748479281151949111338) (lf 1237135) (lf 1237135)) (lf 48933972254741) (lf 3244397) (lf 12818087944)) (node (lf 6863008549520194945170) (lf 7852564549) (lf 10939433004) (lf 909832140035276850))) (node (node (node (lf 5033271307) (lf 76973061996556) (lf 5033271307) (lf 5033271307)) (lf 33538661785629) (lf 114852675792889672658288700) (lf 6715425576528734748700)) (node (node (lf 14563942549) (lf 891806189405683748) (lf 14563942549) (lf 14563942549)) (lf 1679437) (lf 3326247) (lf 6863008549512073887796)) (node (node (lf 352291) (lf 9002920932959310135346) (lf 352291) (lf 352291)) (lf 5973385289) (lf 3391869) (lf 882810539720867852)) (node (lf 33538930286613) (lf 13429788191944845590572) (lf 100066497855542) (lf 107764958199876))) (node (node (node (lf 81000834017453136398098442) (lf 972854491232010252) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 516143) (lf 2056383) (lf 85769960620060)) (node (node (lf 15944730714125) (lf 103361341259812) (lf 15944730714125) (lf 15944730714125)) (lf 112713566560397) (lf 3506491) (lf 9297996782744185028662)) (node (node (lf 58827831894059) (lf 891820485607211076) (lf 58827831894059) (lf 58827831894059)) (lf 68725718605853) (lf 10939269136) (lf 12818104356)) (node (lf 1098981675319574676) (lf 16443662515) (lf 113260637044808) (lf 909808493555515400)))) (node (node (node (node (lf 1138823) (lf 107756703383560) (lf 1138823) (lf 1138823)) (lf 32439015923739) (lf 16577880247) (lf 98960878764048)) (node (node (lf 5570207763) (lf 945837291111481364) (lf 5570207763) (lf 5570207763)) (lf 97926681115943859833552900) (lf 3293449) (lf 918834384642424876)) (node (node (lf 270363) (lf 103358120001574) (lf 270363) (lf 270363)) (lf 102158438002440724053245970) (lf 3424599) (lf 112158239719496)) (node (lf 25841409253391) (lf 942181) (lf 1134996726765027356) (lf 12818677798))) (node (node (node (lf 13221666949) (lf 1098999263142838280) (lf 13221666949) (lf 13221666949)) (lf 68723839311931) (lf 16980599003) (lf 927853678659469328)) (node (node (lf 10537312389) (lf 9002920916466635718676) (lf 10537312389) (lf 10537312389)) (lf 4899512329) (lf 3408159) (lf 113254932742188)) (node (node (lf 8191210140627507527822) (lf 7969876238833885413418) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 64327135043605) (lf 3482023) (lf 107764957872136)) (node (lf 8929061901273685835922) (lf 7986798631) (lf 13087211564) (lf 107764957872184))) (node (node (node (lf 11476770955) (lf 6567806579146423091212) (lf 11476770955) (lf 11476770955)) (lf 103916399665309) (lf 139105067049149) (lf 819740898920677404)) (node (node (lf 14496825492) (lf 1098971775351734308) (lf 14496825492) (lf 14496825492)) (lf 59928551710789) (lf 3391789) (lf 837768492375031860)) (node (node (lf 10773132750418740527108) (lf 972880879511109688) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1794139) (lf 3383707) (lf 860280997248581652)) (node (lf 64325255864341) (lf 13429788191944442740780) (lf 918836589504331834) (lf 115461539594322))) (node (node (node (lf 85771370446980) (lf 9002857861673805905932) (lf 85771370446980) (lf 85771370446980)) (lf 11806208975238779568160) (lf 8658067521) (lf 1134992876326518812)) (node (node (lf 85835946946058649289785356) (lf 107759387836452) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 112713499443340) (lf 3440961) (lf 100063611715638)) (node (node (lf 128655344099490) (lf 9002956971651933814852) (lf 128655344099490) (lf 128655344099490)) (lf 8389369885) (lf 113260637044752) (lf 105015977410596)) (node (lf 31339772796951) (lf 16846315699) (lf 10939727944) (lf 93461307228168)))) (node (node (node (node (lf 1335435) (lf 882808885621522440) (lf 1335435) (lf 1335435)) (lf 94905178124558541550600218) (lf 70926621122617) (lf 100060390408208)) (node (node (lf 12013707411) (lf 765693307761541140) (lf 12013707411) (lf 12013707411)) (lf 112163408068740) (lf 3293453) (lf 102258876825644)) (node (node (lf 1319063) (lf 6936777505910978658346) (lf 1319063) (lf 1319063)) (lf 1089990970752647314) (lf 3408225) (lf 117653516222536)) (node (lf 1466419) (lf 106994141370981130044981282) (lf 100060054863916) (lf 860290894329774122))) (node (node (node (lf 4765048839) (lf 9002677717688710758412) (lf 4765048839) (lf 4765048839)) (lf 68723570860077) (lf 16846250203) (lf 810733698323677212)) (node (node (lf 1237015) (lf 1098959680724369428) (lf 1237015) (lf 1237015)) (lf 120410416455883) (lf 3178789) (lf 138546787188780)) (node (node (lf 270365) (lf 972870985248866346) (lf 270365) (lf 270365)) (lf 135804250415303) (lf 3342709) (lf 134148203733000)) (node (lf 31339638579221) (lf 7315742763) (lf 98966985769012) (lf 134153237332024))) (node (node (node (lf 13624500363) (lf 7305676342096147333132) (lf 13624500363) (lf 13624500363)) (lf 103916332548252) (lf 139104999932092) (lf 837755297430192156)) (node (node (lf 3959644179) (lf 1098976173398310948) (lf 3959644179) (lf 3959644179)) (lf 7315497029) (lf 3162419) (lf 1135006070465888308)) (node (node (lf 88255274414894044026257412) (lf 972885277557686328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 8191345281055680184474) (lf 89620667195420) (lf 882810540257738772)) (node (lf 64324987297813) (lf 1990771) (lf 1135009371618508858) (lf 76968229961736))) (node (node (node (lf 918820095354028164) (lf 882782500026875916) (lf 918820095354028164) (lf 918820095354028164)) (lf 11806492703664705568800) (lf 3162371) (lf 4295344172)) (node (node (lf 85837127663781805736230924) (lf 972888576092618788) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 5302214727) (lf 3547567) (lf 927841584434233398)) (node (node (lf 33538124898341) (lf 9003002015344788996178) (lf 33538124898341) (lf 33538124898341)) (lf 139103053766813) (lf 119859854393360) (lf 120959097602084)) (node (lf 104465887019158) (lf 66528305913909) (lf 119857706909780) (lf 107756703219720))))) (node (node (node (node (node (lf 155653) (lf 7248052232) (lf 155653) (lf 155653)) (lf 66524279136309) (lf 16443654324) (lf 85766739034128)) (node (node (lf 5301985295) (lf 972854492574449676) (lf 5301985295) (lf 5301985295)) (lf 1614019) (lf 3318163) (lf 98960878764076)) (node (node (lf 121506572181645) (lf 1098999263142838308) (lf 121506572181645) (lf 121506572181645)) (lf 647241) (lf 3211591) (lf 113254932742208)) (node (lf 59926403964941) (lf 138553297830044) (lf 837759151358033948) (lf 12818251814))) (node (node (node (lf 4630585349) (lf 107759387836424) (lf 4630585349) (lf 4630585349)) (lf 9224227824150620029082) (lf 13872528070710125068344) (lf 5637668880)) (node (node (lf 46732801187861) (lf 846758097833099284) (lf 46732801187861) (lf 46732801187861)) (lf 113263053914246) (lf 3293461) (lf 1135009369000722476)) (node (node (lf 1269903) (lf 1098971775351849002) (lf 1269903) (lf 1269903)) (lf 46734814781461) (lf 3260771) (lf 113257751412814)) (node (lf 92487031301390908245950482) (lf 7852630117) (lf 112155286667299) (lf 1098983323848310826))) (node (node (node (lf 1188959098322862084) (lf 891789696731217932) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 35738221912093) (lf 68727329366077) (lf 85767544471580)) (node (node (lf 1761431) (lf 93462246801444) (lf 1761431) (lf 1761431)) (lf 120410416439435) (lf 3326245) (lf 98961684070446)) (node (node (lf 1335331) (lf 9002857882564526833714) (lf 1335331) (lf 1335331)) (lf 5973401685) (lf 3187075) (lf 860285394758287372)) (node (lf 64324987412517) (lf 137454725709994) (lf 837769597188259894) (lf 891820491177246788))) (node (node (node (lf 24740957888517) (lf 9002812825677532119052) (lf 24740957888517) (lf 24740957888517)) (lf 1564735) (lf 1007727) (lf 1134992876326354972)) (node (node (lf 12550627467) (lf 134148203675684) (lf 12550627467) (lf 12550627467)) (lf 59929625468997) (lf 3326265) (lf 7527109351664846848054)) (node (node (lf 10847144912192639614982) (lf 120953527566392) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 8389369947) (lf 98966985670672) (lf 990896931314827284)) (node (lf 103366241173652) (lf 16577896691) (lf 10939727936) (lf 81366276538376)))) (node (node (node (node (lf 1138821) (lf 1098971775351734280) (lf 1138821) (lf 1138821)) (lf 1405189058262908980) (lf 8121147447) (lf 113254932512784)) (node (node (lf 10035172900632860393480) (lf 81367618846740) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 46734412161093) (lf 3178761) (lf 837769590141796396)) (node (node (lf 8117414157133615939732) (lf 846770192460890150) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 630801) (lf 3342667) (lf 927853678659469384)) (node (lf 59927477723149) (lf 761945) (lf 927831143905607708) (lf 111063492804646))) (node (node (node (lf 4630814725) (lf 990907372917112840) (lf 4630814725) (lf 4630814725)) (lf 35738222026805) (lf 8255135803) (lf 5637734416)) (node (node (lf 10182981059645553156100) (lf 8117450179329202356244) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 5973286983) (lf 3490077) (lf 8053588012)) (node (node (lf 1564823) (lf 7969840210036866383914) (lf 1564823) (lf 1564823)) (lf 64327672045637) (lf 3309933) (lf 12818104328)) (node (lf 8929061901273753084066) (lf 7852564517) (lf 117658683621420) (lf 990896933328093234))) (node (node (node (lf 5033517067) (lf 1098955282677268492) (lf 5033517067) (lf 5033517067)) (lf 68723570810925) (lf 114852675792889672121417788) (lf 810733699129049116)) (node (node (lf 10738647188) (lf 945849385739436068) (lf 10738647188) (lf 10738647188)) (lf 5167996997) (lf 3162411) (lf 819754092523339828)) (node (node (lf 417827) (lf 9003001997752602951730) (lf 417827) (lf 417827)) (lf 8120901717) (lf 3416479) (lf 945860934504169484)) (node (lf 64325524332597) (lf 13429720636300764741676) (lf 1135007172595253302) (lf 1098986074036666436))) (node (node (node (lf 81000834017453136196747268) (lf 76973062160396) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 1564859) (lf 137455464071358) (lf 1134992876326420508)) (node (node (lf 18143888187405) (lf 1098981670956531748) (lf 18143888187405) (lf 18143888187405)) (lf 121509793849485) (lf 3350935) (lf 100060390490166)) (node (node (lf 90068884478223274941366282) (lf 7969903274725300846660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8389369941) (lf 10939334672) (lf 105014769303588)) (node (lf 134153036538004) (lf 16577880275) (lf 113262784528456) (lf 990873288056143880)))) (node (node (node (node (lf 1204359) (lf 118753161838600) (lf 1204359) (lf 1204359)) (lf 67623924949035) (lf 16577650871) (lf 927840484519739408)) (node (node (lf 3422740499) (lf 990873288056274964) (lf 3422740499) (lf 3422740499)) (lf 13691822274) (lf 3326217) (lf 100061195714604)) (node (node (lf 221199) (lf 103361341259814) (lf 221199) (lf 221199)) (lf 102158438020455122562727954) (lf 3539287) (lf 113255335444552)) (node (lf 61026049810471) (lf 876647) (lf 98966985670700) (lf 134153237332006))) (node (node (node (lf 1105927) (lf 134148204101640) (lf 1105927) (lf 1105927)) (lf 33539064504365) (lf 16980598971) (lf 981897974504865808)) (node (node (lf 12147990677) (lf 8117513229723985657876) (lf 12147990677) (lf 12147990677)) (lf 5973286921) (lf 3473695) (lf 5637734444)) (node (node (lf 1318945) (lf 882798992701292586) (lf 1318945) (lf 1318945)) (lf 12618104419557713788950) (lf 3228021) (lf 108864469516296)) (node (lf 1482805) (lf 6912794663) (lf 138549404860460) (lf 111063492804664))) (node (node (node (lf 13624254603) (lf 765688906225369100) (lf 13624254603) (lf 13624254603)) (lf 139100906021045) (lf 139104664395965) (lf 7527091322972686172188)) (node (node (lf 1269787) (lf 97860293378084) (lf 1269787) (lf 1269787)) (lf 59929625469003) (lf 3457325) (lf 9297996781644673400884)) (node (node (lf 10773348927599370608674) (lf 103361341259832) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 121510733439179) (lf 3441023) (lf 860285395295158292)) (node (lf 33538661720085) (lf 7449960495) (lf 102265520816186) (lf 1098993770618060882))) (node (node (node (lf 918820095354028164) (lf 7453367388276404027404) (lf 918820095354028164) (lf 918820095354028164)) (lf 11806492703664705601592) (lf 1056889) (lf 9298140883638609985564)) (node (node (lf 85837127663781805736280084) (lf 972886377069330468) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 120960038027404) (lf 3473729) (lf 927841584031531062)) (node (node (lf 128654337392778) (lf 972885278900027460) (lf 128654337392778) (lf 128654337392778)) (lf 68725718556701) (lf 113262784528400) (lf 107764957872164)) (node (lf 31339772698647) (lf 16309182643) (lf 138549404860488) (lf 97859890610184)))) (node (node (node (node (lf 1335443) (lf 891816085010481160) (lf 1335443) (lf 1335443)) (lf 103916399648939) (lf 13872528070710259515480) (lf 100061195714576)) (node (node (lf 14161191059) (lf 9002776801278559600660) (lf 14161191059) (lf 14161191059)) (lf 56630687883271) (lf 3375377) (lf 102259413696556)) (node (node (lf 1319055) (lf 801734199408476202) (lf 1319055) (lf 1319055)) (lf 51132995625029) (lf 3440993) (lf 119852807913544)) (node (lf 32439284441139) (lf 1990891) (lf 102265520603180) (lf 882810541734133802))) (node (node (node (lf 79187223900077411688054791) (lf 765688905285795852) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 68723570860061) (lf 16846250171) (lf 819740897712635932)) (node (node (lf 5838659591) (lf 93461307244580) (lf 5838659591) (lf 5838659591)) (lf 129206509478091) (lf 3195173) (lf 112158239719468)) (node (node (lf 4362346513) (lf 990885383758381098) (lf 4362346513) (lf 4362346513)) (lf 135804116066455) (lf 3252619) (lf 134153237331976)) (node (lf 64325255864371) (lf 7181262891) (lf 98966985834548) (lf 882810542942093372))) (node (node (node (lf 1155085) (lf 7969759128750899150860) (lf 1155085) (lf 1155085)) (lf 138551150198964) (lf 139104597278908) (lf 837755300651417628)) (node (node (lf 3959644171) (lf 103358120001572) (lf 3959644171) (lf 3959644171)) (lf 5167947789) (lf 3227955) (lf 927840484519903284)) (node (node (lf 30239724199943) (lf 990899676335603768) (lf 30239724199943) (lf 30239724199943)) (lf 9224371956933029675162) (lf 138549404860483) (lf 891817739512496148)) (node (lf 103915996995733) (lf 7852679251) (lf 10939334720) (lf 765688905285599240))) (node (node (node (lf 112160656171140) (lf 891789699281633292) (lf 112160656171140) (lf 112160656171140)) (lf 565315) (lf 3187075) (lf 5637521452)) (node (node (lf 86322065875085) (lf 990907372917112868) (lf 86322065875085) (lf 86322065875085)) (lf 122059683872966) (lf 3227973) (lf 102259413745722)) (node (lf 24741897609229) (lf 139103053652125) (lf 10939727888) (lf 12818677796)) (node (lf 135252682399922) (lf 112434676557187077582389300) (lf 138549404860500) (lf 108856349065224))))) (node (node (node (node (node (lf 155655) (lf 134148203511816) (lf 155655) (lf 155655)) (lf 66524816023607) (lf 16913440948) (lf 98959536521232)) (node (node (lf 13892706443) (lf 990868891083964428) (lf 13892706443) (lf 13892706443)) (lf 1630403) (lf 3326211) (lf 918833285130780716)) (node (node (lf 121508719730837) (lf 134148204101668) (lf 121508719730837) (lf 121508719730837)) (lf 647185) (lf 3162443) (lf 5637734464)) (node (lf 33538124849165) (lf 1827035) (lf 89620667170844) (lf 105015977410598))) (node (node (node (lf 2483134469) (lf 972886377069330440) (lf 2483134469) (lf 2483134469)) (lf 9224227824150619963546) (lf 2056315) (lf 8053587984)) (node (node (lf 10182981046450943836164) (lf 1098959680723943444) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 117661100425350) (lf 3326229) (lf 4832362540)) (node (node (lf 1564827) (lf 7231970447087142141994) (lf 1564827) (lf 1564827)) (lf 64327135158293) (lf 3342691) (lf 1135026961187029076)) (node (lf 92487031319405306755432466) (lf 7315693637) (lf 112161125400620) (lf 860290894866645042))) (node (node (node (lf 1188989884648439812) (lf 945832893064970252) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 68723839311917) (lf 68726792364093) (lf 85769960390684)) (node (node (lf 14429905047) (lf 846770192460890148) (lf 14429905047) (lf 14429905047)) (lf 8634058123378647646346) (lf 3162407) (lf 837769590141796398)) (node (node (lf 303139) (lf 9002893911361545863218) (lf 303139) (lf 303139)) (lf 5973401673) (lf 3219847) (lf 105012756152332)) (node (lf 64324987412501) (lf 68726792429613) (lf 100066497396790) (lf 909834889686761540))) (node (node (node (lf 42334217805837) (lf 846753699786588172) (lf 42334217805837) (lf 42334217805837)) (lf 532543) (lf 14093889000144529899582) (lf 918820090991411228)) (node (node (lf 14698373275) (lf 882808885621522468) (lf 14698373275) (lf 14698373275)) (lf 59929625468941) (lf 3359035) (lf 837769591886659638)) (node (node (lf 32438747504683) (lf 7305793462074738245692) (lf 32438747504683) (lf 32438747504683)) (lf 6241869853) (lf 100066497314832) (lf 105013293449236)) (node (lf 134153036538034) (lf 16846332147) (lf 138549404860480) (lf 801722100888010760)))) (node (node (node (node (lf 1204357) (lf 1098976173398310920) (lf 1204357) (lf 1204357)) (lf 1531963) (lf 7986798647) (lf 819754091852234768)) (node (node (lf 1204243) (lf 846758097832935444) (lf 1204243) (lf 1204243)) (lf 97926681079912863791333380) (lf 3211529) (lf 100059853537324)) (node (node (lf 8117414155484147122316) (lf 93465736462374) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 598033) (lf 3162451) (lf 112155823800392)) (node (lf 11068316684945203691532) (lf 1585337443753328672) (lf 89620667334684) (lf 115461539381286))) (node (node (node (lf 10000375941) (lf 1098993765584617480) (lf 10000375941) (lf 10000375941)) (lf 35738222026797) (lf 16980599027) (lf 119852807815184)) (node (node (lf 10537312403) (lf 9002893894868871446548) (lf 10537312403) (lf 10537312403)) (lf 4899528713) (lf 3522845) (lf 138546787123244)) (node (node (lf 1826967) (lf 8117414162626811232298) (lf 1826967) (lf 1826967)) (lf 51132995510293) (lf 3342701) (lf 105015306240008)) (node (lf 8929043885775664726162) (lf 6778560549) (lf 119857706909740) (lf 105015306715186))) (node (node (node (lf 9597722763) (lf 765688905285812236) (lf 9597722763) (lf 9597722763)) (lf 68723570810909) (lf 114852675792886373586534460) (lf 9297969746852769595420)) (node (node (lf 14496743572) (lf 972870983906312228) (lf 14496743572) (lf 14496743572)) (lf 7315497035) (lf 3244331) (lf 819754093060210740)) (node (node (lf 1400995) (lf 1098976173398786098) (lf 1400995) (lf 1400995)) (lf 8120901705) (lf 3539325) (lf 105013292859412)) (node (lf 31339638464533) (lf 13429788191944845393964) (lf 102265520652346) (lf 111063493083210))) (node (node (node (lf 81000834017453136398098436) (lf 1098955282677432332) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 1564855) (lf 8658067577) (lf 981870486714220572)) (node (node (lf 33537050976269) (lf 891820483057057828) (lf 33537050976269) (lf 33537050976269)) (lf 121509793800333) (lf 3375425) (lf 918834384642506806)) (node (node (lf 90068884532266470469812234) (lf 909834884116725828) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 6241820701) (lf 13086818320) (lf 105015306240036)) (node (lf 1499191) (lf 16577880243) (lf 10939433032) (lf 81371108376584)))) (node (node (node (node (lf 1335431) (lf 7248216072) (lf 1335431) (lf 1335431)) (lf 94902964506261946789871642) (lf 135805928128694) (lf 98964099989520)) (node (node (lf 3422773267) (lf 1098959680723779604) (lf 3422773267) (lf 3422773267)) (lf 112163408068740) (lf 3195149) (lf 963870381587218476)) (node (node (lf 10551816850932691550222) (lf 972885277557686310) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 981902380672499858) (lf 3318163) (lf 981897974504865864)) (node (lf 11142112669538808283150) (lf 942183) (lf 98960543219756) (lf 860285396771553322))) (node (node (node (lf 2617319431) (lf 7748299120674179547148) (lf 2617319431) (lf 2617319431)) (lf 68723570860085) (lf 16846315739) (lf 113257751363600)) (node (node (lf 12147925125) (lf 9002956945263654748180) (lf 12147925125) (lf 12147925125)) (lf 99740291179273090748661770) (lf 3490079) (lf 117653516124204)) (node (node (lf 2214830097) (lf 891806191956049962) (lf 2214830097) (lf 2214830097)) (lf 119311441748167) (lf 3277173) (lf 115461539381256)) (node (lf 33538930286643) (lf 1925227) (lf 10939334702) (lf 120959097602104))) (node (node (node (lf 11476787339) (lf 6936741460621285212172) (lf 11476787339) (lf 11476787339)) (lf 139100906021021) (lf 139105000128732) (lf 819740899725983772)) (node (node (lf 3959660571) (lf 846774590507466788) (lf 3959660571) (lf 3959660571)) (lf 59928551710733) (lf 3359023) (lf 98960878862388)) (node (node (lf 10773348923200854310916) (lf 1098981670956531768) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 138003407855819) (lf 3506559) (lf 105013293023252)) (node (lf 64325524299813) (lf 7449927727) (lf 981886984287633466) (lf 120959097733212))) (node (node (node (lf 112159649513604) (lf 7969876222341210996748) (lf 112159649513604) (lf 112159649513604)) (lf 96718788228421268288241696) (lf 8658034753) (lf 98959536537644)) (node (node (lf 85837127663781805736280076) (lf 108858899480612) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 120960037978252) (lf 3506497) (lf 100061195862070)) (node (node (lf 1053944578863022218) (lf 990899677409542212) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 139103053766861) (lf 10939432976) (lf 111063492804644)) (node (lf 30239992635415) (lf 2007157) (lf 1135019267223158860) (lf 3758391304)))) (node (node (node (node (lf 7158066364012550996100) (lf 1098981670956531720) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 138001394393267) (lf 13872528070710259515448) (lf 100063611633680)) (node (node (lf 12013723795) (lf 801722101290909716) (lf 12013723795) (lf 12013723795)) (lf 98531217785703672605851654) (lf 3457297) (lf 918836583665713196)) (node (node (lf 1564833) (lf 846770192461004842) (lf 1564833) (lf 1564833)) (lf 64327672045651) (lf 3490145) (lf 8053751880)) (node (lf 32439284424723) (lf 1925283) (lf 10939269164) (lf 945860936517435434))) (node (node (node (lf 13355835527) (lf 76969572335628) (lf 13355835527) (lf 13355835527)) (lf 35738221977645) (lf 16846119099) (lf 85766202294300)) (node (node (lf 1237139) (lf 103358119854116) (lf 1237139) (lf 1237139)) (lf 113813212455051) (lf 3227941) (lf 1135019264605519916)) (node (node (lf 270353) (lf 846774590507515954) (lf 270353) (lf 270353)) (lf 9076798002144061571222) (lf 3424633) (lf 860268902083624972)) (node (lf 33538661834789) (lf 16846250187) (lf 918833290969448500) (lf 945860937725395004))) (node (node (node (lf 24740957921293) (lf 765688909715030028) (lf 24740957921293) (lf 24740957921293)) (lf 1135011022429913244) (lf 1056891) (lf 85766739329052)) (node (node (lf 6107389979) (lf 107756703383588) (lf 6107389979) (lf 6107389979)) (lf 7315628109) (lf 3277107) (lf 963869282075738164)) (node (node (lf 56628540203047) (lf 107759387836472) (lf 56628540203047) (lf 56628540203047)) (lf 9224371956933029609626) (lf 89620666875920) (lf 909832138022010900)) (node (lf 134702859460787) (lf 7852679219) (lf 113260637044800) (lf 882782497342062600))) (node (node (node (lf 3154255887) (lf 909804097791148044) (lf 3154255887) (lf 3154255887)) (lf 581699) (lf 3219847) (lf 819754091852234796)) (node (node (lf 88521223348365) (lf 115455969345572) (lf 88521223348365) (lf 88521223348365)) (lf 122059683872910) (lf 3260741) (lf 102260219052090)) (node (lf 59926403964965) (lf 121510666272924) (lf 138549404860432) (lf 134153237332004)) (node (lf 1107989974220161174) (lf 112434676543674628493180980) (lf 1135026963804553306) (lf 111055640756232))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 93462246801416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 66524816023605) (lf 2023543) (lf 4832198672)) (node (node (lf 13892706439) (lf 9003001976861882023948) (lf 13892706439) (lf 13892706439)) (lf 1663171) (lf 3350935) (lf 98961684070444)) (node (node (lf 121508719730829) (lf 801734195516096550) (lf 121508719730829) (lf 121508719730829)) (lf 630857) (lf 3195211) (lf 8053653568)) (node (lf 59927477723173) (lf 1827031) (lf 89620667236380) (lf 107764957872166))) (node (node (node (lf 2483200005) (lf 108858899480584) (lf 2483200005) (lf 2483200005)) (lf 9224227823600260169882) (lf 8389615707) (lf 112155286896656)) (node (node (lf 10182981059645083369476) (lf 9002857866071852417044) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 963883583311200390) (lf 3375389) (lf 112155286831148)) (node (node (lf 1826971) (lf 7453331375972059414570) (lf 1826971) (lf 1826971)) (lf 64327403610181) (lf 3178861) (lf 105012755791880)) (node (lf 102816619602099) (lf 7315693605) (lf 112155286855724) (lf 882810542271004722))) (node (node (node (lf 2885787659) (lf 972854491231846412) (lf 2885787659) (lf 2885787659)) (lf 68723839311901) (lf 114852675792889672658419772) (lf 1134992876326191132)) (node (node (lf 14563860629) (lf 882798990016725028) (lf 14563860629) (lf 14563860629)) (lf 8634058124478159274122) (lf 3309863) (lf 100061195714606)) (node (node (lf 319523) (lf 9002902918560800620594) (lf 319523) (lf 319523)) (lf 8120901719) (lf 3375485) (lf 860290892316508172)) (node (lf 33538930286629) (lf 13429788191944845590604) (lf 100066497462326) (lf 945863686705791044))) (node (node (node (lf 81000834017446539126980612) (lf 882782497342423052) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 516155) (lf 2056439) (lf 981870486714122268)) (node (node (lf 1286173) (lf 990895278289027108) (lf 1286173) (lf 1286173)) (lf 121509793849541) (lf 3391803) (lf 837769594302578742)) (node (node (lf 32438747488267) (lf 7969885260326791331908) (lf 32438747488267) (lf 32438747488267)) (lf 51133398294557) (lf 102265520603152) (lf 1098983322371915796)) (node (lf 134152566751380) (lf 16443662547) (lf 112161125400648) (lf 891794094777597960)))) (node (node (node (node (lf 1335429) (lf 103358120001544) (lf 1335429) (lf 1335429)) (lf 33539064487979) (lf 16577880279) (lf 98960341893136)) (node (node (lf 3422724115) (lf 891794094777729044) (lf 3422724115) (lf 3422724115)) (lf 97926681115941660810297348) (lf 3260681) (lf 100060390408236)) (node (node (lf 8117414157133615890572) (lf 1098976173398310950) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1728595) (lf 3293523) (lf 963882476215304264)) (node (lf 11068532865973856059404) (lf 876645) (lf 981874339434151964) (lf 120959097602086))) (node (node (node (lf 13221601413) (lf 118754504278024) (lf 13221601413) (lf 13221601413)) (lf 35738222026781) (lf 16980599019) (lf 8053653520)) (node (node (lf 12147925139) (lf 9002902902068126203924) (lf 12147925139) (lf 12147925139)) (lf 5973286981) (lf 3359007) (lf 112155286896684)) (node (node (lf 1564815) (lf 846770195682263082) (lf 1564815) (lf 1564815)) (lf 64327672045589) (lf 3285391) (lf 105015977410568)) (node (lf 8929061900174174208146) (lf 7449927719) (lf 10939727916) (lf 1098983324385181746))) (node (node (node (lf 10403029131) (lf 846753699786440716) (lf 10403029131) (lf 10403029131)) (lf 68723570745373) (lf 139105067245789) (lf 6863008536317934354460)) (node (node (lf 14496825494) (lf 93465736462372) (lf 14496825494) (lf 14496825494)) (lf 5167996941) (lf 3375405) (lf 819754093865517108)) (node (node (lf 1466531) (lf 882808885621522488) (lf 1466531) (lf 1466531)) (lf 1777878) (lf 3359103) (lf 105013292875796)) (node (lf 64325255864357) (lf 110016824868412175078228012) (lf 102265520717882) (lf 990907379560972370))) (node (node (node (lf 112710479093899) (lf 846753703007846412) (lf 112710479093899) (lf 112710479093899)) (lf 70922862534689) (lf 1056893) (lf 85769960718364)) (node (node (lf 51129237020685) (lf 972885277557686308) (lf 51129237020685) (lf 51129237020685)) (lf 120960038027460) (lf 3408193) (lf 100061195796534)) (node (node (lf 102266058326154) (lf 8117513256112264724548) (lf 102266058326154) (lf 102266058326154)) (lf 6241755165) (lf 112161125400592) (lf 12818251812)) (node (lf 31339772796967) (lf 16846315731) (lf 119857706909768) (lf 1098959680723648520)))) (node (node (node (node (lf 1204363) (lf 134148203675656) (lf 1204363) (lf 1204363)) (lf 94905178124558541550665754) (lf 66528440393785) (lf 100059853537296)) (node (node (lf 5570453523) (lf 6936741465019331723284) (lf 5570453523) (lf 5570453523)) (lf 13222035588) (lf 3260685) (lf 100063611633708)) (node (node (lf 1319067) (lf 801734195918815274) (lf 1319067) (lf 1319067)) (lf 1089988771729391762) (lf 3375457) (lf 113257751363656)) (node (lf 11142328850567594852366) (lf 942187) (lf 100066497314860) (lf 105014769418282))) (node (node (node (lf 4764803079) (lf 8117234002149041668108) (lf 4764803079) (lf 4764803079)) (lf 33539064438813) (lf 16846315707) (lf 8053751824)) (node (node (lf 810733704834072708) (lf 9003001981259928535060) (lf 810733704834072708) (lf 810733704834072708)) (lf 99740291233317385788735498) (lf 3522847) (lf 8053653548)) (node (node (lf 4362346525) (lf 945849387484594218) (lf 4362346525) (lf 4362346525)) (lf 135804250415315) (lf 3309941) (lf 12818677768)) (node (lf 31339638579237) (lf 7315742795) (lf 837768497676632116) (lf 12818677816))) (node (node (node (lf 11476885643) (lf 7231889365801174908940) (lf 11476885643) (lf 11476885643)) (lf 139100905971869) (lf 139105000128700) (lf 819740902141902876)) (node (node (lf 6107144219) (lf 891810587452260388) (lf 6107144219) (lf 6107144219)) (lf 6241755205) (lf 3506479) (lf 98961684168756)) (node (node (lf 10773348927598900822020) (lf 909834881834975288) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 138003407855771) (lf 10939293712) (lf 860290892853379092)) (node (lf 64325524299797) (lf 7449731119) (lf 102265521111098) (lf 1098999268176199772))) (node (node (node (lf 112160656171146) (lf 8117450174931155845132) (lf 112160656171146) (lf 112160656171146)) (lf 11806492703664705601568) (lf 1056833) (lf 100059182383148)) (node (node (lf 85837127663780156267462668) (lf 1098987168514752548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1695823) (lf 3522881) (lf 100063611781174)) (node (node (lf 1053944578863022218) (lf 9003002007648207601732) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 121510733389981) (lf 119857706909712) (lf 115461539381284)) (node (lf 65424633258023) (lf 68727597867061) (lf 113260637093966) (lf 103358119837704)))) (node (node (node (node (lf 1089541) (lf 891820483057057800) (lf 1089541) (lf 1089541)) (lf 7010609527555859234970) (lf 13872496543863466033208) (lf 4832362512)) (node (node (lf 14161436819) (lf 7305712375291212873748) (lf 14161436819) (lf 14161436819)) (lf 118211393151111) (lf 3490065) (lf 102260219002924)) (node (node (lf 1826977) (lf 882798990016839722) (lf 1826977) (lf 1826977)) (lf 51132995624981) (lf 3514795) (lf 117655797940296)) (node (lf 63225878470707) (lf 1990819) (lf 10939334700) (lf 990896932791222314))) (node (node (node (lf 13355901063) (lf 846753699786424332) (lf 13355901063) (lf 13355901063)) (lf 35738221977629) (lf 2072701) (lf 85766739165212)) (node (node (lf 1237127) (lf 118753161691172) (lf 1237127) (lf 1237127)) (lf 129207314784459) (lf 3260709) (lf 8053751852)) (node (node (lf 532513) (lf 1098976173398360114) (lf 532513) (lf 532513)) (lf 9076798001593970114710) (lf 3449251) (lf 105012755988492)) (node (lf 64325524299827) (lf 16846250155) (lf 981883685752750132) (lf 105015977803836))) (node (node (node (lf 42333143965709) (lf 801717703244398604) (lf 42333143965709) (lf 42333143965709)) (lf 138551150198940) (lf 1056887) (lf 85767544635420)) (node (node (lf 12550643867) (lf 118753161838628) (lf 12550643867) (lf 12550643867)) (lf 6241755149) (lf 3309875) (lf 98964100153396)) (node (node (lf 56628003266567) (lf 111057922768952) (lf 56628003266567) (lf 56628003266567)) (lf 1810525) (lf 10939105296) (lf 945860935041040404)) (node (lf 134702322573461) (lf 7986896947) (lf 10939433024) (lf 990868890009567240))) (node (node (node (lf 3154239499) (lf 8117513225325939146764) (lf 3154239499) (lf 3154239499)) (lf 614467) (lf 3285391) (lf 837768490630152236)) (node (node (lf 103914654638221) (lf 1098993765584617508) (lf 103914654638221) (lf 103914654638221)) (lf 122059683840142) (lf 3293509) (lf 102262634971194)) (node (lf 33538124898317) (lf 138553297944732) (lf 89620667007004) (lf 105014769303590)) (node (lf 135252682399894) (lf 16913441010) (lf 138549404860536) (lf 118753161674760))))))
set_option maxRecDepth 524288 in
private def p13899 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18724d1c3e908050d6e233841108260c5c1ad499f813206a24c8c02d00e1155613585548a8710c42a1485b92fe03d425584f48dbf030c19f4615881e11aa2aac43704460fb61f6846a87af0f5c0b6454f887608922a4c2470a9105ae11d816a8a9b0354214821889c70e1c271451988e225fc225852309dd145e058854e89ef059410c440d88620f56070854284cf185418686de842f130c28041298252032a0b5c42901aa099c1b8846f0272145c28c84e50952148c10c821701e603d4225844909ee011c1dc83dd011e017c1e5852709960344259816b034610341ea84b480e700b403944b1895212c2256c4ad0a99154e06e842b0431154642d8189127114ee26a84e50a7605b22a7c0ad0039152e06081fe8a9311c44bf454385720d7229fc993079d14ee23182188a6b11dc4bf453180a601e222ec45d12fd14be09480ce8a3f015402c82fc8a2b045423244f98012004c05b44f788920e8c22540fb805a03ea20dc34b08350ec60a383b089b30e8c29d442f87562642172c3a305c90c46217846a856f09ec4d942b58312268a13cc27b133d09961dd84d882a305140a8419784ca09e20b6c269032d05260a4816c82d705240b5427f84fe0ada0b1c14702c505860a38160832b09a40ca41a584fe0ad20abc14502ad054e0a2815282b305140ac414b829606920d0c14b034109d6132827484e70994139427184ca09c2146c27b05190a4613d8290853b0a04188427d84fa0a72244c4f9091113ae27c84f6822b147c08a44ab8a3e12aa24fc51f093d001e2758006898713ac261449389d6124a240c5150901126628a84988a1f1454287403b8a6200ea269c53109a5144629f85108a47152c2a444e78a96139a268c54b09a112d62a884b4890b154424244e58aa21392290c52f0a69138629784e08967150c25944798a8611e2286c5430a1911962aa8464896f154c23244b58a9e11921ccc523073112ce2908398822b12d408a44af89660452244c4b70229121625781148077122401d4007890a001a240c481000d11e623c8006842b099c10a421784ce085a10cc26704310c4e1408312931305344e14979827e270214cc26b12f10a0e141829892f70e1c4da4525829a26f2144c2890a490b1614382c487a309ec4c440fd874e03f214ac28305290e2614183d082df05340b74173829a05ca0b8c14d02e10e16143897a85270a0c14942c7850e0b1a17dc38905f50bfe1c482fe83f709b40fd41ff84da07fa113c26b044d08861358220843f09ac10f41a9829e06a20d6c14f03590c561448314854b0a14152433f870e0cfa19ec387067907e613681f883fb09b40fe41b1829e06c20d5c14f035506be0a781ae82ef05340bb42a7850a0a9a151c28505450a8614282a086330a2418c435b870a0d6a1acc38506b10d761c2835c82eb05340ba410f829e043a282c26d0a0912c62588114938701540b9428f84f60a3a4e0c477071926fe12189ab86da269a4b7c32512dd12b627c84ac934f04fc4df4979886608824bbc387069d146e13680c103f1106e23989a70836146c29ec53f0a79198645b8977064625e232dc46708a9191613d8029014e26ac14744918922198432d822d0c8926fe23b838d133625fa4dec28707820e82248c4910d5608bc35049bb805a0f3214cc02f0531088e13582228dff045c09080ca8a4b026c18c41a38296068a248c23704861bfa18bc28901360c5a243c289062d0f7e28a849087630ec41ef81f70732058c2438524844b09ac1124175878201640ba446d88da0fdc22449b98292011c0b649b78c4e199402e86ae936b030c19e49b3874a0a4227fc51509fd26c608b8121019d26be4c180a68947145425149ad88a610124d5c501094b13ac252482d93560cbc18f882c935720ac19288309353028c07949a786960e3213bc46f04ca04fc1228276934b0e8c22183ce93470e9c1dc8149008e03f40b589a1899612e226cc04b02d503462a184d8819b033408c80d0933f008c14644d58aa21352254c54b0951267606180ce80f710bc21683a080ef01dc005807a858b014c162499b89ea147628f851c8a8b09ac21d846a852b00c414a410f87e6027c0d6410d821a045c08744bb897612362a2848c933300dc0224997886611aa4cac155071e264e29484bc85cb110417283ce8a77110419783fc81fb0514012818902b103ee03880fb01fa04c2294c53b0a5126460ea898f88860ff2241c4ff0906263626081548a0b104c06281fc88f7141423d84b902a9262e158881293130ea4014833105210a661768298930f0c9404880a8930b02a44c1c4bf094314bc25043d1805e0a521e6c05100e10e3e1e8838f07990b4e1db82d3079d250e0a781df1285132606080ca85fb0e2417e4487890e1322283c5430a09140e14182988997150c265447d88fa141a271c0c30261137624384e288ff11fc26e447d88fa140a14bc283052d13162a184c4899b136c29d84cc893b026c05b40bf8a62127205ec0bf017a00724c0c38505720bf22a3c4e50aa2151a4bfc26504ed250e04c83e9035905560a28154837f06fc4a1897e90e3218441f81c310e1250e4c088eb036e250a0dfc1bf039606d40e388d8930306ec0e788d492ff25fc0dfc981037e0754469498191c606f449f497f91b624f40e1895492f700bc4bd497d805a02da4bdc2e90531) (ReplayFast.packedGroup 6 0xa4416c877a814f1df4135826d0d9e1bbc37281e101661dc4117865480531db401981ef011e00a40dc80a70c8a128427e829104da0c2430d423b872a068a055c9c7015610bc3b9873f0eee0b4c0d982c50efa077c0ee874d0e760c8c3a6877113061dac3bd83b903020b64014826b0522140427d84a50a5202a41e7824704761bf2162c0ab0ef602ac4e3877707b610bc39f82d303661dcc19082c50f0a1d34135826d03620034046801707a20ff421f83c909b21e2a1e8c029064214dc25184ff01520f4407382c900f10b163bd839b0e6a1dac4e3877706420ee416280030f0e1d340ed8771088606043a5850f89fe0b6414842c587361cd43b583b9138e1ddc19083db03661b4c3a681db0ee2110c0c083fd0e9614cc2878529062626941a882c905891b4e1cd89c70eee0c841ed81b30da614dc1fe843f0f251b4e1ed86d28f2709ac22184410f171dc41f4c9cd0ef10b4e4e3826b04da06a44cf81ab011a0fa4169825b08d209ac12c810708a91b4e27f86d305920f423a5c52b0e6f0b641e746d38646143c27f831307a20d44162c2d1058a1dd2169c77d0eee1dcc3a687710da60b4c3bd46d388d2115a169c331005209ac0eb844307921b4c36c8537045e0b4a217c0ab0ee60a3e1d2877a815702ac1d68199874e1f22055c9c7051e066401580ab0e961cf404883230f16066414780ab0e7a271c39b874a815702ac217473780561cda3c5c78b13691e461dc83ca815700ac4e380ab06460cb419887d30f9e0fa41ff878b087e114c0ab87bd0fa212f40c385290f220f3c1da83b90e6a1e723c8c2d90fa102ae015879303b2055c26084a309fe0f443c880e701551e4e015873b0f16055c26084a309fe02a414880e70f230b2403b478b84d609b40d981cd03560fa43dc442f8eaa271c3af802b0f161d5c0e38157097e14843c8876706420f6c21787648f231d5c0e3826b04da0fa40d887570eca061c00b800d130601d43a882c9077227723c5c9c704d609b43c583e903ba06aa3c5c75f00561d9c3c8832102ae130427f829105921d9403b82e3020e1d8a39dc08d0f151cde0ec874e83330a3c0cc87490eb21cec39b474f82ae0c9404889ae8e7706cc0ec87688e6f1f24013803313061e6c398817d077200d40ab89dd098212ec1ef830900850f2619283db131d0a3e135826d12861e144cf839b0366076c14787490f761cd43cd817902a612f429487bb02f21f2c1e487c882bb05740b484b28793110c1dc83c8851f09b4135899f036600ac14787930a711cd6135874e8e5f0ac4022428f84da09ac4cf81b30056055c26084ff07be076c3c283d912860a3c39a82b10e761cbc21787368e6b09b44a189c705621cd2147c26d1286271c019828f0e6a00d402247358e6a0c8439d474183120552296c3cb0e8214b223ec47d03491e460e781d90ea9085e0ab821705191e3e01580230e511e2e048826b04da271c0d883e90fa51e1e04780910eda271c3bb4047808e01243cd872b0f890ba601182e88f0b09ac1368099036112ee01384ba8f070ba4147477f89fe0a3a3b4c26b04da1f2c3c187a68e9f01440bb474189860552395c26b02e90ba6280849300890b4e25180a8852b11e425c8156821f1204260403393a21d3c4e78787052a1da44e187910592273c3c3872b0f1e1da401981b3021e1d04174878b0f0a0b4c4d9817d0efd0b4e1d3815913260b4a3c2c72b0f1e27443a7803308821e12087c10f0ed20e9c395878f13a21d3c01981b3031203f425e8529079e0b943c2c4450f09273e395878f05ae27523c9c4c302ad1cae3b480330366273c4ef8787075a00ac0ac84c109fe275c39547858f0a07843c949d793be1e1c4eb89d10e9e0b6c16587410f1614c601681030a61277e4eb89d1052a1d3a4eec3cb0a5a130c0a949d7939e1da401981b30592275c3c382ed0f221d041d3810f13b703f44ecc4bd0a520f2a4ebc2c913ab273c3b4803303660eb40158159098213fc395c28d05621caa4e9c3530589274605089c0939f1da44d9877f02fa1e424e6c10704bd272e083826b1393114c12f49b38ed2260c4d949c784d609b44e2c09f07e606c24e1c0210e5513360188296821f0ee4087877e829300040018149099a052a4e0c12b023a032a4c1c26b0f111e3608082588f070fa40d5403380661da23c0c04700d5043e13583b5076e05dc02c878a8067043c3c08033036e1e0a3c4c05102dd00ce01983170f0d1c5e01389b487e3260c0ab4317825604741f8403380560eb40ab84b901a21e0c087878100661e4c133840307b20f9c3c680970346081436b831b0f1e26b43c28791030e1a02019c3ad0056055c26084ff137a1cac3c182b1006500de19a8316806700ac1d6828f0e2e0c8401980370f1a1e2419a82a4937b04ac08e80ce821f09ac13681ab0352043c4cf83e9011a1e343a78793064a076401383ab136b26bc0ab49b38f2206243a043f1852e00c406543ed87e20fb2391c42908951c5e01083ab039e12ee02284bb02ad153612781650a9918d61fa81e88aa7031419f45358e460c1431b44e7845a05942a9442b827e0594116842b01ba14d410c84e709dd134e09f8534899f070c491440d86ea10320c7c165045a063c26784d309aa13cc0b6846112fd18a63148635060618ba314c30d060a1c5a180c30106160c1c314461d8402)) (q (ReplayFast.packedGroup 6 0x1ff40de81a50a0e149c1e540a5864a024407782e50a56128c052414b803e00c4149819f001600240c187f104ba0b9c3fe814b0a1206940dec2f705f20a8c3fd414b874606f43fb83db012211fc0b7820d04361fcc0e2814a84bb0a4c017800b05e6082e1e08172841300c40cf800b076a0ee40b987f0833f0c94048801f03b2067a018c2930062007c00487e30fde0eac10482e70fda1fa40c4847b034a0bdc17c82a30fcd082601887ef0fc60a4c164801f0fd61fb40c48441075626520acc1d301da26140ac41a580920edc0d241bd83ae0f2407685370946261a0dcc189036607040e9880d103a06bc106821b0372202a0d2c2d5034906e61dc8155134226e20cfc9af01f90666209855282cf009401087dc8213077c4d141078212055a009c0290156004c3d38759004e0704047810702ce12e40cc815682cf00cc26280d103460e540b180350e6105861d583dd02ae068c084c0d10971041e05580a78f4e00cc022c1ef0f61004e0538029015600cc01583ad00261d0c39e81c1011e1d140f781570972131406881a3072a058c01a8726802709ac08480130ea60cb419887ab02ce1eba009c109075a00ac0cf8013065a0cac18d87670ebe0f9c20183ff036610fc3b2817d07720b8c29f8156802704240cf8229006609ac136801306460cc402287d70f9e0f9c20183ff04ae1ed43ea81ef02fa1a2c346863b0d2e084409b847510b5011608389cb04d6079c12c40138ec6272c0b08767064e1d84190875f075a00ac0198157008a12e41c983b30a0e1d6c19a82a1054a0bdc009831506a20d4c3ae804b04fd01161d6802b04f600cc0a383dd03860c840ab875f097212cc1da83bb008a1d720dac13710b5067e4c1826b0ea20cb4198879f0f46059e08389c88213260c0848751130606f43ca4109875a00ac08481670ea61ebc0ec815709821dfc158872c82cf04240b38161075a00ac0cf416782c2059c0be876482cf06d4019826b0d3e19ec0ce8167037105860e181c10ecd042608481610ea600cc0da81ef0ea9058601981610f5a06d40f787b683730eb4015827b028e056c14a41b584d609b437286c702ca1a4a0b0c3ad005605f416882910a02130c0ac81b3038206d40dc410982120eb401587a90eba07043e6817d02c1042608487650f5a06f61d6802b0382067e0ab808f135d05261f880a882130eb4015817d02121d4c0cf84b90982143427f829105920b8c3b1810708a60e041a883530ebe025c0a4419f875a00ac0aa410982fa0eb4015827b033e06d40dc81c102b2042425c41b9875a00ac3d582e309060a420dac26b020e114c12e419f82fa0eb401581b302c3056428784c082930f8418940a7805202ac05387a50f761d5c3a3802b075a07040ab84c109fe1efc0a482d9056d05260a489830f3105263ab87bf00560eb43d281c102ae12f4294817d07721cdc21f81e3066210143e041098066051c135826d0d9e1b44361819f02b9029e01480ab023a04940538743021206f40f18033051e07bc3a240a7805202ac0a481e3014e05e40b040a781561e9c0de826b1306029c3cd416193061e6a0a4c1e304d605240b08753037a1b4410781b482c309ac0e986d10dae08b4343414982921d4c19887af03a60eb40158157097a14a40b08179080a10fc3d683b90e6d05864c18794829300cc135826d037a05840dc81ef029106e61d6802b04d606e43db8187076e0b440ac84bd0a520f3c33f81bb84621a020dcc7970e561eca0dac9830ea105860de826b02f2029e107867e813713ac2a0402981561dcc014876e808b0bac4e940298e7e00a404d804504d6029c3a6832d07d1029e135810104bd026e022876d006607bc135826d0ee2260c3b5820f0dc21ba4122868a808b01143b6803303de09ac13680a70ee205840f1809b0eee1b9c378831b045e1de4081865682c306d401981ef04d609b40a4c6c90d9608b433e409b8eda078c04d81e4814f10fc0a4816103c2029a0b0c1b3008a1db401981ef0efa0ea41ee83fb0a721374105414982921ddc13581610ef2041c12c4161865a1d3401682d282930c8418d877d08a61de2022c76d006607bc1358045036606d40dd81b90ee21df43a6810104ba026c229877706361de2022c0a70ef60e943b6803303de09ec022877d07ba0cac20c84170ef2040c394878f006a260c3b583b90e5e00cc0f781470916123c26280d1096613840b081a3075e082404981a100660644131826d0422084c0b284650c7604dc08a40458ef6026c3bb83e1012e0c6c0d1877909be136c23f810307be14a4022840503c21dc40a4820f0ed61cd41cd83fe829309ac13686e10dd2091c3274045874a09ec019814704d609b421f84530ee2260c3b583b9041e06041cc86c502920f3c0af828b008a1ca2147c26b04da1b24365822f0c91026e016877b08d2049404d83e706320a3c3bc835d0e561dac162845903c20b4e080849c858b09ac136840503c21dc4222820f0dd10a3e1f3809b063200b43bd810306a602dc3ba81e105a21dc4147837507fd0a3e135826d0ca61bb411786e2814f1d341918331065a1ddc3be877907ce029c22981e30805029e1358405139a078a014c28f0eda1cfc014874d014e09ac0d981b50f1a1dc2053c0a70006001439482b10f05029e3a6803303de1e3c053803303de0f740d184df09fe) (q (ReplayFast.packedGroup 6 0x246136826b138a1f1c14087730156009402381b3012200ca0a2c26d04d627143e382810ee600cc0558025008e02460488045828a1cc2001c00304d6011434c87b1040a1a82022c033020e02ac02287a6800709ac136868b020e02ac00980030f4d041e3b981890f91000e001826d04d61a2c22f87bb0ee6041c0f087cb02c20084398410784da09ac3b986c9011b06dc3d8400384da09ac345845f0f7602343d380030f610236046826b04da27140d481db0f8e02443ac40038ee6000c135826d011e06dc3ac86c903c21f2c1d581070341117e3b981870f910a6e1d389d905351136135817513061f1416a8748888b1a4435382050d75110e16d82d711091106294879088730e7c1ff4375857e0dd41774435886a10e41d043a5881e0e820d0c3dd03860682026c04d00a60bf2180c3a506020c14385442f82ea0bf21f7c00f003201d210dc061043506ae1f681aa87d70fbc1f5846a867f103c23583ef067d0f962a3821887c70f941f1846a884704d4127805d01e910862198226883f04ec116897e881705ec3d04405827625fa00ec59f0b4200720ddc67f03761a221f9c4310aee15e403d4145828a00d4087c10f02a10a6e1d3829a818b104c0624343880a102c1a1871e859b0fcc16c82e1059a21ca20ec41d05b20b84433441d92ba0b6c43544198312230a1c6c4730719105e1668956832f085c0cb440b8696101638e83470e310fc61f881890306231a1f8c85702fa210210bc3f1042d0fce1f982cf05b625b21f9c879059621f21f8c18b0302061c41d4217842e20fc0be8854842f06241f9402b875a00ac10b43db87b60fc21fec3fd07f11006205841c87fb230c0c1883c87f32384435817b12410fce0c1818b11890f7e1f983de87b70f6c4668183108d0fce0c181890fe10fc649c888302f624021f4c6a90c8608bc34f432391f6224c192890282930c8c0a443e78dbe0d3a1f0c7010e1a26fc33243df8fb605f43ec406b8fc201ac40143db82fa15421ebc0bd019d027e1f9809e87ab0e9c0ab43d183c6114c0f343cf879e197435282370df50f3e1e78243045e1a6a1e7c63f045a19621e4c0cb019a030c1a7419790de24bc0bd88e8813711d404d819680f3003c00c8078878f22cc19088aa87830d942f741a5875a06921d7c6130606184217bc3050e05026e04d82f6813f027c18c42e9875e0ba431243af875e081c102860c875f187413343a5860206e431340ef8816081407743a387f2106a1ccc137047e03ba13ac3b9056903be23a8274800303bc000439786ca0db438d4395840e1bda027c04f009a04c21c9c05702610c9e05e832700390e0605c81fc86e716842cf83a0868b0c3416241af80760ab40d74327815e032a18ac401037d03ce1b980f2849b093431e43138b5e16c41d04069840a01a2187c34d068a1b0217bc42308be107a171c1390c010b1630583030c0d03ce22484ad01e5086e02f863e807700ec16241ff88de0dac1c6406d86e2091c0364121824207f20d7c1af05c5031606281fe834b00ac241827c800300940d28000807700ec3f781c1101903e610d81e681ef03dc08880f885d3185c101860e85cb237415887f485c723dc44781c511ad0ade15b88f105b62122169c37508a90b4616882b3055e1fe2168c7ff056223ba162c03b100909d613a809b08410046004801084e709cc34b82010d5509ce10182070d1901b64bc899b04e5005e00b807080d3102c210400180da00040344235846a090411586a2846b1a6411a86ac856f0b641708840856b0e9c4ee41618386058214ec1cd097505ce1b28172853700943a0429584d6265a13ec3ad04f9059e0158166852304dc2a4428f86ea150a145c37707a909ce23b827284fb00ac146427b829e053413cc25b04c2099606f822684bb097431683050e29097618683030c65083610682b1055a259a106c82505522082104c377063106f601e813083730c1c18683030c6106be0d781c3038222ba0d7c89f03b2251a0cfc3ed035d05ce06b817282ef04e40794173827203d20a4c0270291057e006829682b304044c8414b8a520f1a07ec05102e500be017829681db0ba413c403985f200e2075c13f08ee065c4cd897881d30d94334403980720ecc13e4011802201c205dc21b04b1020e04183d6815311bc22640a58ce20d8c336406b82f6202201dc03b038607143f1403b8fca07643f94031803e0c3c14982c900620294402803b105a0b9c419882903120e9c0aa83b713b100ee05288050176029400f8031100a00ec1c883d9072e0a4c164800d106606e44ed403b814a2014018809105260b2400f81591052012401d881d03a60614076806b0152128424b403b814a201401d80bb831220ca01dc0a50076202c0ac8031052620a440282c9001a002c41983a7076e276c0d981c1101a086c0d7839b02ed00ee052815910521ce44028031003e20cc0cf83a7077605ec024814501220a0407e814b056a12e407580e90a1a11e4259815f053a02ec040829b007612ba0cfc1cd102d057e1dd84cb08f212cc0af826482b30294402803101220a4c164801f05ce20cc4188189074e03bc0ac881d02960704406819f034b12644c6419f81de1e04405821b02e9052e4c280fc814b00c400f80a5100607641d5874e814b0e8c01882930592007c004819f0412052c052880105ce) (ReplayFast.packedGroup 6 0x3c00c80710abe15fc427805f0536244a033c03700ce00640078071029a065a033c14f029a001c14c829f02ca160c12185cc806f019c01b814f029a001c14c829f0b3a15fc2af822f01aa01f4269853b09d9019e01b814f029a001c14c859a806f053c0a680070532019c01b85cc80cf00640078071006e16140a6823710aa01742b44037801e0064038814f029a001c14c822f032d001e14f814f0032050c0a6800f01e6023411880df00ce00dc03c8071042e048407080e706a211c41088165047210a427684ef1232231442a84d509ca148c01280830a9a086422385590b16044c04a80db02c20ae40b6815b124e0f4c00340e786e2160a070c3710b0900de03c829f029a03cc11880e702ca019c1af808d073e03dc2b4836307160c142f0892b0bba038401b40f7853e03cc0738165029a08c403c808d00ce10a41af839f09a613b426a84e50106139c10c80d306d60e2c49585f70bf200de4c082b905f6046c1ac8037021501e60798231029a01e2073c0df011a019c1b585d280cf037c03380a98ace0c342e7407987de065a033c067046203cc14f814d02ca24b4497814d04620a7c0798165118a053c48c80e7011a0e7c00d8217078a040c44b808f03820fbc1768209124a0524494406781be08c404680f3053e00640a6800f00f216142c18165043e10a423880670222146203cc0df011a03cc14f80790b9a03540d0407981be08c404680f3053e053414884f509da12ac272854d04da02a40c1821702fa03dc03c88e705da174c4728329134d02a6079829f011a0a4427684ef09ca153429184f50956037c118814f0032003c05483f500e20d541c988710b6d09b6118814d125e03cc00c814d001e087e03882168343153427484ab084615a2090c37104d9037e0798121011a11c40a7814d043e088421280df01ca08c400c800f00e2084410b84ef0a46112c0d0826d86c6163a090c14f029a087c06980df02420394118808d01e60a7c1348019001e17842e2858506d215a4038826f00ba09b442781f510c108c604680f3029e0534122824f0556077c2c2408d81e6053c0a685e5011a08b412185d903be1642046c0f3053e17940a7814d062a05942ec821f0242037c06985cb0b2204dc04685c1040208c427a8270862b053c0a6890b123224740f7851b0b9508c614f8269029e0534100893d122224740fa819102290846238840505221572079c14f0b3a16cc2388231073615fc09b829109de148c18a859303c6079405083f5042216b4072859b0852035407985a887370a1c18a8592846316740a7814d0462091c10f80df0afd0c561cf814f03660c521c9c14f01ee02a40508634846308c42ce4381880e0e021c3c409096904860a7814d0442087c233812084730a7c0a681650472242a1aac58300ba159a1a9c3ef06310cce0a7851a83ef084c0fa81f70a2907fe2ba834b03fd09960a7814d04c908c6118859a845f0ccc2bf822f0b350cce11682430b050c660a6806a855716742f282390b9902ae2fc858d0b52177c2fd805d01550a7e2b0830d0b690a1e0a7828684230da410842878166078a140c14f113a070c44540e581ca0a02142c14f029a094c14c42238446087c1df80fc80e7014c039420d841a0abc15982ab103d0a060a7814d087a089a137c137026a15a20d0c3710895062e13781a103160c0c2b9406b87be01aa13fc22909a509be18681a084db01f42588422822304441f241a18ada0c140d04263848e02aa10dc8e3124605ec4364211884e11c42244127824e11aa107c1b30805082e0c4886883bf037c10f4007800e142c13f415182a225620dbc021074e14b20d0c18b0bd5066e080807083170a1414382fa82e309244d440f981f207aa0aec46b06aa0512033c2310e450126024806682a30b644b0409f86a6027a0a3c21b0c0d016602c820a828b0fac18c410f853e0bfa042c16f010a10ba083c3870c2903461f681b0815711c406b83690369029e0b780550725025e16f82dd10f10246424817910b902360a7843903c9011e16c8442808b062c41e403385c20b6443a400587e224cc478817b10f1000e3b98003008a00140488047004a02343ac80330f4e1da40ec8144806700cc13681c1012e029c33e408d8ee602440128047008a0014001803304d609b44cf87a7012e029c046867c814f051c0ce819b02b61654087409784da19d40cd867681230114002800304d61d24055801313061e9c3cd820f0f1a1eea022c773020e1d244c1879b02fa1f22002c1b300061dcc019826304da02443d380a70cee1a3400287490026260c050879b041e08440c887bb03c204043e5863b07560f7409b815301e212e425380d1090a024c0d1400583661dcc012815101221e9c001877304d612e425e84c50a52011400280d90126023c04b875902ba1e6c0b887c9076a11341d383ca82bb1f1c13680a70d1a166433b80910f4e000c3b9803304c6083c1098193032205a43dd81e10f621f2c1d5816307620ecc3e189bd06820cd434a83330a261444244826f096d01163b98025008e09b405385990366011401940a7814e02460d980030ee600cc0a3826b04da271405587c7004a0a04048875903b61e140ef87b10f760f641cd87cb02e20eac0a8879b097212fc29081a1036e057433c41b7846208141fd41a184da1a3411780b30c75)))) (q (q (ReplayFast.packedGroup 6 0x9c047847910ba12e41ea401b803a00dc2b18007002a15f412b855d050a159c06a855f01060a7c0b28569026e09a40a7814d0042159401d801b120d00ee14f8269029a025408a4021803a00dc2b18007002a15f412b855d050a159c06a855f010615a409b829f04d2053c03c401d802a00dc0a4801d0b8216e4010847504cd00862c980070452101427a84ed09561394010858104b2017407281730b7d00862c9829f000e09542db84e70b7e103418585bc803b0a7c03e8149000e08a400c800f003a0a1412b8071007600842bf858302ca11dc20284ed09aa13940b684e708c6163c27b80d3051e162418485868043028c003801d050a095c00c800f00e200ec010814900be024c27a808b01a6035c2ea828f0ba20c242e7409384fe001a045c05d000e08a425580f101420ccc06685c3068203bc2eb405f80ba00dc003801d050a095c00c800f00e200ec010829f00fa08a4134814f029a059406a818f1076214404183a70956045407a80f101261c5c196829707e100ee010829f00fa09a40a7814d0b3a017c2c285cd00ba05940418851109a04540fa80b903f21712010c13b026a161200ec015003a04ec2f2401d802a001c00e85d901ca09442fe859101ae16cc02e85e5000e08a401d84f50956008201dc0070452101423a85fe804303d41b380aa803b00542d98037053e01f40a48165003a035406d80dd01b216442fe85e50042126c05f84d509e605b4230841e8043001c2f2829f02ca156c03e82290286134c27684ef09aa13440ca809b031e022c0c68021006a00ea04dc05b00c217d415c837705e5007614f816500fa020c14f8269029e045405c801d03f2172a00ec14d003a02560f881f51211020e14f8165000e08a426b84e902da118c27b401d800e08a414f8269029e053410a890709d2006e08a81f3122d005600a855f0ad209dc27a851d0af604fc0ff4015802a0c341b585ec802b020c21f80370292001c054801501ca0ddc15c828b04b610940b08083000e08a40a7813b08e225fc277852305e611240c9809a802b001c05b8251061a006c00a8019001e007404a85ce816f0c342dd40a981520c342c340a9800e10fc12f80e50146017405485e108de035c1868124815301740728263061a17ba051c01b002a0064007830d0039026e1fa81e681070c2c0a683ef0b4a003c28185e7000a0ac41a9403b890213041ea4037829e00dc01d80e7040e146c2e4403b83da080c0d040378106001c114829f0076157c2ce807d027609c427884f50a7a127c045839f073a0c4c2cf82b3006e038201dc03b01460994233800704aa053c0fd80a9013615f41fb857a81530c3404d85f107ee17ca051c29f0146059405440a382d2062a041c08300b6006c00a8019001e022418683190039020e01d8569027e15a42af81690366001c114827109da1394051857d0106096c21280e502b615da051c29f000e09542b384e70aee0fcc1bc8454807705a40d980070452053c0a6825904c210cc21080d308aa0d7c01d855d0abe15a4137827109ea12ac0b88574807700640a6800f00e205a4051857f032206cc0b4814f0036003c05b80890075028e0d9800704c205a412c8433029a053c210845506be034c1148135037a01742ce827109ea16a425580a302ed06f609a81b3000e09840b48259086600640a6814f084211541af80d3001e01c411480f5095213bc138859d0323086c0c8883c8373076444e41b588620b4a0d0c5c90402178a0cdc1831209064e0038019001e066a0c8c1690316001c0a78019001e05ec0e181d910be066c140418b829e053448b84cf118505a60d9839f0805026e04d856902c30c342ed409b8366001c114847709a613c429e809b0be2171c1038400813704fc186857b05d20d3404d414982c2052418685e882c30c140a4415b86c615a42388007045225fc277852308da15ea0a4c571060615aa09cc03f0379049e41782b112e5049600382290b0e176c1e081b482430c440794113831610d2088c18b074901ee0c5807a821f062c1eb410b83160c9a07bc18b0a2d02f60c580bc81e7062c1d040e7829e146c2e240e18666165a06fc14d07f9025614f85db085617ba046c125024d021e0dc8300810709ec0034069810e043a033c207073100de23a8068800f02340038083006e0a7c04a806706f611641f9842b0ad1019e04a829f010602340b2814d00ce00dc003856f07de21542b482df085624b41bc8576812b0c2c18685e7053e020c0468165029a019c186830b118a001c01b839f001e0dec22d8297124a083c015408d873a0e7c2af830d06e5020e003814d029e0a64054406781060234116822b00ce164a046c0830b3a08cc03385b88107053c0a680070532173403385b7047a166a033c287006d017e2e680d50b0900de0338037029e05340038299045e167201bc0670afe04e40a7814d000e0a642cd80d5006e017c0a7814d000e0a642cd88d504260a7c45e81910326020c2cb859d053e09a40a7847709a613d42768115070212d2041c29f0322064c134808c80f3045405c81f880bf019c2bf8139029e053400382990b36035401b829f02d20064007855f00e201e4041886100be0a6c4a04083853e064c2af807d04d2084c0418597011b07dc23b859c81070a7c134814f0a0a16ac2ce847709a613b41c385ae80f3) (q (ReplayFast.packedGroup 6 0x53402e807700a60804177817303ca022c0ad854a82e701f41ff844f02d901b603681c50155014606181730791008e0358005017e008c4cc84930a0209f4028828c828f03141a7404f809e2642030c9b700c2051a0cec68f079e1adc07786a4827704ec07740ff800e03fa0c8c07b08a9025619b809480cf1a9431f86b700ce1a0a07ac0050056064419081b081c303d407083cc831b0014158806a830b10744098959031a0ac4101415182a22544409895912c2237c1588187034905ae02c82f0802b19042d186bb0b4e1af434e8609002a05aa00cc019060a14d410286f882eb001c0ba819d0a490606248841b07d105e60bc8181030901fe079811100fd01ce1648073083a040c0fa41f78c560c14389407383ee01cc20e420b824e0ad4168403d854a0a8401e82bb05f908260a8820283ef07dc20b895c840725640d288de8403001c135813708ce05b4031822083ff07844d641ed826a07b42168431051105360bb802d019902f6026899080a30ea40c8402d829a00b40288983017a01720d8c8cb108a060c47e419b818a0a820cbc54f01e5064e0f381b1002f003400b41919096066c46841818302061c461417982f22382022c045032e064c4704045832e064402241fd847a269a072c0e511b5065e43288db0312254a0a1c0910273021c02c82fc812f0db41b58196808f011c04b897505c221da00cc0190c45024610b809080af04e402b832f028507ee12782430db10746209812905760a9a0bbc11b0a5d04ae0bb81d0813b04ac04e401586de00520fcc2eb0a6107560c4829a82d705ac1c641d383a607544524033806625cc16d888283ef0b64165895e807324c44b589150072259a0fac1f703e9012e02588cc82db001c0b64143863e050c4b841f785ae0b744ae4115822a08041ca407f80fe0cf20fac96305b2256a0f6c1ed12f504e6330813912de015a0f9c6a50d6e081c34141f18d6e07be35282050d1d07160e881c483b31a240ec8680837708d40dd41d183a20934356406d8c7e1ae403686a483db119c09a41e980fa100a0d3c1a706920d2c35b41d9848e18e20e8c241047e191a0b1c46702c50716340868900da18e20dec341133a02e20d5c2ad11d9069e359834d0d7d03ae07586a48347269c353417f82ee192c122864c8293098412f814902fd068603e83fe833f1c3c1a38710833b103c09b40b7816e0e5c335419786c219ca0c2c91d11b605f44a9417f834e089a048c197012205fc0c288ce82d305a4087404b917e23cc47c80398776012c17c847d007105e6490817912a5065641182ad12d1004e009819508161dea0cac18303121daa0c9c18510d506460c3818910c9063e1fc818f030610620c7c83d02fa214a0c6c9610416237a0c5c07d00c607a20bbc23d0492092c3314173809e05620b8c12903f505b61e180f282d300b40664165844e04b621b812c821702d408540fb81f6205209bc26b006e00ec09b416387860442093c12705660abc411416185660abc408415d931625620adc467078604a204ec09d01b1055e17882f5057e0dfa0a9c07f090d006e00d82a4811f04bc047414f88a200da0a4c467043a07f20a2c8e311a607144454143865a015a09cc0570662198209bc43701e504d608380f28263188c31b82050c3504b621d80f2825310440794125877a00da090c037044e018c20a411f823e206c1548818823f0ab41588964822b1bac101870681ff01ec22c40fb85622572055c80f0562253a01fc03f0155019640382b1123d018603280610c0503d6028822302dd03c6181862081cf050427140e592aa076445140e1801a036206fc1d111d5035e08980d681bb186431782050c3d036e139867d0d020814133404980920b1206ac2e9061a18a406a820501a501261a283050d6100960128048803b007413340d980c606b205fc0bf01b221ec0bd893481b305f40c4885881af0ef4163408d86ae023206ac619060a1bca069c2f70c3d0346089835c803b0d3400e40bf908623d40c188c881730c3c35b83470d6902de1b883630ccd02ae19d82a48153046c09440a78a4a0bc202bc057014e22d419588a8814f0c6c18e88ac80af0f1c45b402180ae0082051c3a702a5006e00d81388143006c090409b803606aa04ac01b02b9024e00d8144811f006c053408b80360342041c01b067d020600d819e809f006c027407f80360faa03ec01b07c501e600d829480c7006c1f6405f8036155202ec01b01f500ee00d8544806f006c2354021803604c200ec3470db9006e096811f12ee033a00cc3050e1100561b283710e41003e07f83cc800f00dc0038229053e005400e857d0ac60a1412b85690ace15742af813701aa003c27484f508ba13da007c29f003601fc040801d006e158c00380150afa095c2ae82850ace03542af81650ad204dc00c800f00e2155c114814f02860534255802100ba00ec0ce83330ac9017600e80150afa00dc2b1855f053e0a142b38165029e05344608189123500ee0a1801d002a15f400380370ac6157c12b855d029a053c11485570032003c0388569026e0a7c142856702ca035400d808100fe0084031848109be131c23c84b9007601740ab839103460fe40f7890c80bb00dc00e8563002a15f42af829f050a159c0b2814d119d00ee0a681891176037c0f7823b02c5008641d885101e2) (ReplayFast.packedGroup 6 0x541af810506f60d3c06280db003202ac0dd826b01b201640ef4029800e0f24037816901ee0d3c03480488027001400181bd0592004c011802d05ea0bc41af8015069e031406d801905ca03ec0b383a702aa05d425e844100c9008e06586ff01522704061801b05fe0122009c005000606f4003801305e205ac00a83c9069e00ac011802904be01ec01981348053001c09b825302ae0442011c34f018a02bc0018005004600a2015c007025e012417f806902160af41514029800e022c0f2807d006603ca011c0c7000e04dc02f83390246038c020810a803f0194172827501f5006635b81ef01d500564de80cf136226740c280c1003608340f84013800a000c1e480bd0091000e00280130792000c17a82f1020a016404840038026001400383c900060404037810302d203dc177834f00d2031402c80d502f1004e00180050592004c17a82f100b20634048825904c201e422983c909f2008c01f82a50672033a009c003000a001c00a802d01961bfc264809d0026005e0b282588027004c06584c9013a028a00ac0050029000e0028003001f02cc1e44003801e0d040d982c9000a000c17a82f106be01640c6809104520d3c1e481ff0046269c19a80f50e090046034810a8007003c0028011002e00641a783c900a202f400182a305620aa4399401980220f2405e82a30261005e002800f00b606cc164834f0792030c0278003005600a200ac9bb0791003e0d982c9000a001c06689bd1362267405a801b021e0064106834307b6014c01c4005800e050400a801704b204dc2038005003e0d04033800f060e0652007c0070282005400b8259026e101c002801f04c210cc08e8117001e059403180f302da00ce15d8048803f001400a8141019a007c03b80a10066061200fc005002a001c02b81a702ba0822002c0070282005400b8259026e046c002809f000a0d040038141002a005c12c8137080e0984219811d022e003c0b2806301e605b415d82bf007a06340c7801f003900f60a08015002e098412c8433000e04dc2038005001e047408b816500c605b417581e90cb5007e069825d040e03a40fe401d8c220c1436d400f859203241a0814104c210fc114811b0266016405d82fd05de0bc41af89ad0022003c07e82a3003e0ed400e81af00b900764d387050daa0e8c38340058282005400b826104b2047408d8117000e033401e8077027205940c68005031e0f6c030801d0132031406c401d803a067c15b804705b2073c2298888807b0334003813708660b240f484f900320594031809902da06b44be81d1031a008a00cc059029a0bc200bc0150282047408d8117000e0064025805f002e01dc0a1834f03d2031404d80db037e10743424017800e045c00c805f00960d0400a8141023a029c00b806d037607cc06d803d023d005e00381170032017c00a8141023a024400b80810a36028a053c00700f607a422b40a382f20ba40f481bf04ce0c3403fc6cd040a1b5202fc05f032d012e00c801502820334025809100fe02840a8803380661a1435d82070d4d028605c80c501b601cc0b086ae80ff00640a08015009602440038057034e054202bc1f301b6083401ec0c50a9600f4094404b819a00b600b897c803300540a0811d0236045c02c8173029a051c07040158282047408d8119022e001c00a802d0032015c064807f00f600dc025809f869e0ce4038404b8366001c16482f505e20f44229809f069e012c09a407f800e097c0a4813702ca119c031812101e60ce40ab807185fe021a02bc019005a005411481b30282047408c81170266001c06680af03b6078428d816504be01ec22a803706be015c1be80a107b601c4043807f0582058a050c1a70066068a02bc43f000e0b240da809300ae07b403883db033a049c168838f1326028a038c0b9031a0d0a02bc2f10592012e15d8049031a03d40fb4019805a00540d98141023a046408b8133000e01dc164804b0682032400c825f087e01ec01b834f080e0314083813502c60ce40c983b506ea014c15d83f500e2007c02b805d821204941ea83a7029612f202bc19d03ee09741b0805c80330d0403b8229000e094c09b81650292119c03181dd024203cc0b6833706720bac15f82bb00ae02840248019021204940be8064814302dc4d387048097050403b82c9002200b400a81b3023a045c00380cd03b6056405e805305460bbc106816504be053c0b18343007300e4015804a805b005408e811b00b20bf40ad802d0f1203e412981a0802b050408e811b022e04cc00380150192062c0f580f3030e029c048854f028e0fd41a08007033a0d3c1ff80ff01420d7c20383390302047a053c059014e0b340a181a58d5e06561868608830f001c08e80150192062c07981e30282045c0c3854f002e051c0454187828201dc0088007023a0054064818b01e607ac1fa8341023604cc3c4805900760bf4177840705460d7c024805d0263047c0848187024b065415482b1104d042608481ab0ff1042615482b10ff5006600c813080bb07dc06989a70486106c33440158366050408e811b0232045c0998007019a02bc02e817300b202440d38151006604240f2806301e604941de8457044a055c1c1801506b6022a084c0cd000e01f408480f30a360ed410581f082e70bf40adc2f1010d017606680af000e))) (q (ReplayFast.packedGroup 5 0x1c12d812d04f100ce266802705ce02a417e402d82be00b4021803f01a20cdc0464025822600da00ec025003900a601d80f2804f0a4c00140138026106a000c1450052009c0e080008053070c0dc4015805200540bd8189113224ec18f8936804300cc010402d806600b2023c0330341010e0198152808300cc073403f8066024a01ec033010500ee019807c807300cc0314037806600da01ac03501e2034a01ac30d01a5005e00b836506da0dc43924033862e000a018c65d0cd203bc3284013827e004a016c09502a500ae07982bf02d9005600a802b004e0c7c440402b863a0cbc41a4029864600a444a831f11fd00a618e832f1121009e001802f1072009c44d88b900b222c416a83b703aa2252013c8b907721fbc0138839112a05f40db82c90711009e45c83b90fde0b840c181b71129009618683ae8003243c406803511b200040138945075a0ac401280ec804f1334000402585ae0b2c16d894b129207e443140019142243c46c80011292203401a8027128a00a41c4886301120b3c0124029929200a4017886280530b24487803511b20224012c02503122532000c80d00520b2445088d9004e25141c282e710c625344a58089074e06240004029901a009c1498944804f243c01a88d911420eb4158829d127d00960138025092a1234021402383360662010c03700f6068200fc82b00621f7a00dc7050dea081438e4019825607640fd817e800b001406c4017812e029200ac837110e0c9443f4011802a004400b80df1119005e0e581c91129005607281d311c6075c4454013827a0b8a008c1cd038e073c453400f8caa19bc102865e800b09ac0d440038052000c0028013037a005400b800f000a004c01481bd002a000c00880178046051c06d8073034900460028013005206f400a8003000e06cc00c834f018a005c00d8445059a011c1be80490586004200dc073003e1aba00bc007009201a428f810a802700a40018005004200ac1a780c5002e06340c781150025005e0028003002e00ac1e4834f00b2021c003806905fa015407b4017802e051c00b834f000a000c014801b002e031c1a0802d00b2021c17e82fb13120ce401d808e802f00840148003000a001c06789b102ee030404e81430272005a010c003000a006c0598005000600a400d802b0682031c1a780c5005a00841358085010d00b60c6818f01ba0c2c1f04021800e021c034810b00aa008200dc0cb0dfe02a44e080c3003500ae4de89b102ee267400dc01b00e1003e002800e8053000c03b8019016201d40268086803300141e4401380fe099a001c005000606f400983c9016602b401482f505e2) (q (ReplayFast.packedGroup 3 0x3c009862880170d7c4d38034801305041e44005807e010c19b80248003004400a829700120a8c006800b004e0b9c2668007002e0d3c1f3816302de03e4002801d000206bc08a40158022001c0168015002f008c1a74015869e0a4c0038011099a0d0437f80a901860f240178297008204cc17980090016016415180d7007a00ac00a804701fe08a4024818f00d602fc01a82ad003626ac0184015802200bc003829700120a8c01684cd0322005c00f804905e6016400a80bf055a07da008c02f00660d042668293000e0bcc15d805901e600a401c819102e2079c01b8011021a024433e82670032181409d8680806f) (ReplayFast.packedGroup 1 0x400184cd019900060018341000e1334008801506be0a0c14b800d000a005c004800107ea011c0108453080e002c00780450091003e01a80490486)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13899 : (runProg 6 (evenMask 217) (s13899,get4 s13899 0) p13899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h40 h48 h76 h84 h86 h88 h104 h106 h116 h120
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u88 (R u84 Z1215 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1226 84) 88) 120)
  have u72 := (R u120 (R u88 (R u84 Z1227 84) 88) 120)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u84 Z2680 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2686 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2691 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2692 84) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u88 Z2892 88) 116) 120)
  have u118 := (R u120 (R u116 (R u88 Z2898 88) 116) 120)
  have u128 := (R u120 (R u116 (R u88 Z2903 88) 116) 120)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s13899 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6760 u68 68) u82 82),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1395,(R (R Z3013 u114 114) u124 124),(R (R Z4757 u72 72) u96 96)⟩,⟨⟨(R u15 Z317 15),Z7026,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u49 (R u1 Z1679 1) 49),Z3325,(R (R Z5329 u86 86) u96 96)⟩,⟨⟨Z714,(R (R Z7285 u82 82) u118 118),Z714,Z714⟩,(R u48 (R u40 Z2032 40) 48),Z3641,(R (R Z5708 u96 96) u100 100)⟩,⟨Z1085,(R Z2399 u106 106),Z4134,(R Z6242 u83 83)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6843 u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1495,(R Z3096 u52 52),(R (R Z4851 u72 72) u96 96)⟩,⟨⟨Z459,Z7106,Z459,Z459⟩,(R (R Z1812 u100 100) u115 115),Z3417,(R (R Z5361 u86 86) u124 124)⟩,⟨⟨(R u79 Z747 79),(R (R Z7432 u92 92) u118 118),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2144,Z3765,Z5810⟩,⟨Z1257,(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R Z4276 u86 86) u100 100),(R Z6342 u118 118)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z6907 u82 82),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,Z1513,Z3194,(R Z5079 u86 86)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z7189 u82 82),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1911,Z3495,(R (R Z5406 u86 86) u124 124)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z7586 u118 118),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,Z2242,Z3864,(R Z6038 u83 83)⟩,⟨Z1296,(R u113 Z2745 113),Z4418,Z6530⟩⟩,⟨⟨⟨Z263,Z6960,Z263,Z263⟩,(R (R Z1552 u86 86) u96 96),(R u63 Z3234 63),(R (R Z5146 u96 96) u124 124)⟩,⟨⟨(R u79 Z648 79),(R (R (R Z7236 u82 82) u92 92) u118 118),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u40 Z1940 40),Z3585,(R Z5587 u96 96)⟩,⟨⟨(R Z938 u20 20),(R (R Z7680 u92 92) u118 118),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u48 Z2349 48),(R (R Z3990 u72 72) u87 87),Z6150⟩,⟨Z1333,(R u49 Z2932 49),(R Z4534 u96 96),(R (R Z6729 u68 68) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6791 u68 68) u118 118),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1415 u12 12) u20 20),(R u63 Z3024 63),(R (R Z4790 u72 72) u86 86)⟩,⟨⟨(R u40 Z366 40),(R Z7036 u118 118),(R u40 Z366 40),(R u40 Z366 40)⟩,(R u113 (R u65 Z1705 65) 113),Z3345,(R Z5339 u86 86)⟩,⟨⟨Z718,(R (R Z7295 u83 83) u92 92),Z718,Z718⟩,(R u40 Z2043 40),Z3666,(R (R Z5725 u96 96) u106 106)⟩,⟨Z1095,(R u127 (R u79 Z2447 79) 127),Z4154,(R Z6258 u83 83)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6862 u68 68),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1500,(R u63 Z3128 63),(R (R Z4860 u72 72) u100 100)⟩,⟨⟨Z484,Z7131,Z484,Z484⟩,(R u40 Z1819 40),Z3452,(R (R (R Z5366 u86 86) u96 96) u106 106)⟩,⟨⟨(R u79 Z751 79),Z7438,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2151,Z3813,(R (R Z5962 u68 68) u82 82)⟩,⟨Z1282,(R u49 Z2549 49),(R (R Z4286 u86 86) u106 106),Z6418⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6915 u82 82) u118 118),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1517,Z3200,Z5102⟩,⟨⟨(R u76 Z604 76),(R Z7193 u82 82),(R u76 Z604 76),(R u76 Z604 76)⟩,Z1924,Z3506,Z5509⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7611,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u48 Z2253 48),Z3874,Z6062⟩,⟨Z1300,(R Z2775 u56 56),(R Z4462 u124 124),(R Z6562 u118 118)⟩⟩,⟨⟨⟨Z271,(R Z6977 u92 92),Z271,Z271⟩,(R u63 (R u15 Z1573 15) 63),(R u127 Z3256 127),(R (R Z5155 u100 100) u124 124)⟩,⟨⟨Z676,(R (R Z7246 u82 82) u118 118),Z676,Z676⟩,Z1957,Z3595,Z5597⟩,⟨⟨Z1038,(R Z7739 u118 118),Z1038,Z1038⟩,Z2358,(R (R Z4006 u72 72) u96 96),(R (R Z6170 u82 82) u83 83)⟩,⟨(R Z1339 u82 82),(R u113 Z2947 113),(R Z4558 u100 100),(R Z6740 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6819 u68 68) u92 92),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1464,(R u127 Z3057 127),(R (R Z4816 u72 72) u100 100)⟩,⟨⟨(R u1 Z415 1),(R Z7047 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1737,Z3357,(R Z5343 u86 86)⟩,⟨⟨(R u15 Z726 15),(R (R Z7332 u83 83) u92 92),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2107,Z3719,(R (R Z5759 u100 100) u124 124)⟩,⟨Z1141,(R u49 Z2511 49),Z4186,(R (R Z6286 u83 83) u118 118)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6880 u68 68),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1504,(R u127 Z3153 127),(R Z4868 u72 72)⟩,⟨⟨(R u76 Z496 76),Z7151,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u40 Z1831 40),Z3462,(R (R Z5374 u86 86) u100 100)⟩,⟨⟨(R u79 Z757 79),Z7448,(R u79 Z757 79),(R u79 Z757 79)⟩,Z2156,Z3830,(R Z5990 u68 68)⟩,⟨Z1287,(R u49 Z2609 49),(R (R Z4308 u86 86) u124 124),(R Z6454 u92 92)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6933,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1532,Z3213,(R Z5117 u100 100)⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R Z7201 u82 82),(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,Z1930,Z3528,(R Z5525 u106 106)⟩,⟨⟨(R Z885 u20 20),(R Z7638 u92 92),(R Z885 u20 20),(R Z885 u20 20)⟩,Z2295,Z3881,Z6110⟩,⟨Z1304,(R Z2779 u56 56),Z4478,(R Z6666 u118 118)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),Z6991,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,(R Z1627 u24 24),(R u63 Z3268 63),(R Z5177 u106 106)⟩,⟨⟨Z692,(R (R Z7255 u82 82) u118 118),Z692,Z692⟩,(R (R Z1973 u104 104) u118 118),Z3616,(R (R Z5606 u96 96) u124 124)⟩,⟨⟨(R (R Z1071 u86 86) u87 87),Z7758,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,(R u48 Z2364 48),(R Z4018 u72 72),(R Z6190 u82 82)⟩,⟨Z1344,(R u113 Z2956 113),(R (R Z4582 u100 100) u124 124),(R (R Z6749 u68 68) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6829 u68 68),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1471,Z3084,(R (R Z4828 u72 72) u100 100)⟩,⟨⟨(R u65 Z440 65),(R Z7080 u118 118),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1763 u106 106) u114 114),Z3378,(R (R Z5352 u86 86) u96 96)⟩,⟨⟨(R u79 Z743 79),Z7412,(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2134 u106 106),Z3759,(R (R Z5768 u100 100) u106 106)⟩,⟨Z1235,(R u49 Z2524 49),(R Z4263 u86 86),Z6306⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6900,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1509,(R u127 Z3164 127),(R Z5074 u86 86)⟩,⟨⟨Z512,(R Z7172 u118 118),Z512,Z512⟩,Z1899,Z3488,(R (R Z5381 u86 86) u100 100)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z7481 u118 118),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,Z2223,Z3849,(R Z6025 u68 68)⟩,⟨Z1291,(R u49 Z2707 49),(R Z4378 u96 96),(R Z6490 u92 92)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6937,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1547 u86 86) u96 96),(R (R Z3227 u118 118) u128 128),(R Z5128 u100 100)⟩,⟨⟨(R u15 Z630 15),(R Z7226 u82 82),(R u15 Z630 15),(R u15 Z630 15)⟩,(R u40 Z1936 40),Z3553,(R Z5541 u96 96)⟩,⟨⟨Z889,(R Z7647 u92 92),Z889,Z889⟩,Z2343,Z3903,Z6130⟩,⟨Z1308,Z2912,Z4510,(R (R Z6714 u68 68) u82 82)⟩⟩,⟨⟨⟨(R Z298 u86 86),(R Z6999 u118 118),(R Z298 u86 86),(R Z298 u86 86)⟩,(R Z1631 u24 24),Z3317,(R (R (R Z5316 u86 86) u87 87) u96 96)⟩,⟨⟨Z697,(R Z7267 u82 82),Z697,Z697⟩,(R u40 Z1978 40),Z3620,(R Z5625 u106 106)⟩,⟨⟨Z1081,Z7839,Z1081,Z1081⟩,Z2384,(R Z4032 u72 72),(R Z6218 u82 82)⟩,⟨(R (R Z1388 u83 83) u92 92),Z2981,(R Z4654 u106 106),(R (R Z6754 u68 68) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1398,(R (R (R Z3015 u106 106) u114 114) u124 124),(R (R Z4758 u72 72) u100 100)⟩,⟨⟨(R u15 Z320 15),(R Z7029 u118 118),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u113 (R u65 Z1695 65) 113),Z3326,(R (R Z5330 u86 86) u100 100)⟩,⟨⟨Z715,(R Z7289 u82 82),Z715,Z715⟩,(R u48 (R u40 Z2035 40) 48),Z3644,(R (R Z5709 u96 96) u100 100)⟩,⟨Z1086,(R (R Z2400 u106 106) u112 112),Z4142,(R (R Z6246 u83 83) u92 92)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6846 u68 68) u118 118),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1496,(R Z3097 u52 52),(R (R (R Z4852 u72 72) u96 96) u106 106)⟩,⟨⟨Z478,(R Z7107 u92 92),Z478,Z478⟩,(R (R Z1814 u100 100) u115 115),Z3418,(R Z5362 u86 86)⟩,⟨⟨(R u79 Z748 79),(R Z7433 u92 92),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2145,Z3771,(R (R Z5821 u106 106) u124 124)⟩,⟨Z1259,(R u49 Z2546 49),(R Z4277 u86 86),Z6346⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z6908 u82 82),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1514,Z3195,(R (R Z5081 u86 86) u106 106)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z7190 u82 82) u92 92),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1912,Z3496,(R (R Z5424 u87 87) u106 106)⟩,⟨⟨Z811,Z7587,Z811,Z811⟩,(R u48 Z2243 48),Z3866,Z6050⟩,⟨Z1297,(R (R Z2750 u118 118) u119 119),Z4422,Z6534⟩⟩,⟨⟨⟨Z264,Z6970,Z264,Z264⟩,Z1553,(R u63 Z3238 63),(R Z5147 u96 96)⟩,⟨⟨(R u79 Z658 79),(R (R Z7237 u82 82) u92 92),(R u79 Z658 79),(R u79 Z658 79)⟩,Z1941,Z3587,Z5589⟩,⟨⟨(R Z941 u20 20),(R (R Z7683 u92 92) u118 118),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u48 Z2351 48),(R Z3994 u72 72),Z6154⟩,⟨(R (R Z1335 u82 82) u92 92),(R u113 Z2940 113),(R (R Z4546 u96 96) u124 124),(R (R Z6731 u68 68) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6792 u68 68),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1418 u12 12) u20 20),(R u63 Z3025 63),(R (R Z4791 u72 72) u86 86)⟩,⟨⟨(R Z374 u24 24),(R (R Z7041 u82 82) u92 92),(R Z374 u24 24),(R Z374 u24 24)⟩,Z1723,Z3351,(R Z5340 u86 86)⟩,⟨⟨Z720,(R Z7296 u83 83),Z720,Z720⟩,(R u48 (R u40 Z2045 40) 48),Z3670,(R Z5753 u100 100)⟩,⟨Z1096,(R u48 (R u40 Z2465 40) 48),Z4158,(R Z6262 u83 83)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6870 u68 68),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1501,(R u63 Z3140 63),(R (R (R Z4861 u72 72) u100 100) u106 106)⟩,⟨⟨(R Z485 u12 12),Z7133,(R Z485 u12 12),(R Z485 u12 12)⟩,(R u40 Z1823 40),Z3456,(R (R (R Z5371 u86 86) u96 96) u124 124)⟩,⟨⟨(R u79 Z752 79),Z7439,(R u79 Z752 79),(R u79 Z752 79)⟩,Z2153,Z3816,(R (R Z5966 u68 68) u83 83)⟩,⟨Z1283,(R u49 Z2550 49),(R Z4290 u86 86),Z6434⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6916 u82 82),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1518,Z3201,(R Z5104 u96 96)⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),(R Z7196 u82 82),(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,(R u40 Z1925 40),Z3517,(R Z5510 u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7629,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u48 Z2254 48),Z3875,Z6078⟩,⟨Z1301,(R Z2776 u56 56),Z4466,Z6566⟩⟩,⟨⟨⟨Z272,(R (R Z6980 u92 92) u118 118),Z272,Z272⟩,(R u127 (R u79 Z1595 79) 127),(R (R u127 (R Z3263 u119 119) 127) u128 128),(R Z5156 u100 100)⟩,⟨⟨Z682,(R Z7247 u82 82),Z682,Z682⟩,Z1959,Z3613,(R (R Z5598 u96 96) u100 100)⟩,⟨⟨Z1046,Z7743,Z1046,Z1046⟩,(R u48 Z2360 48),(R (R Z4010 u72 72) u100 100),(R Z6174 u82 82)⟩,⟨(R (R Z1340 u82 82) u92 92),(R u113 Z2952 113),(R Z4560 u100 100),(R Z6744 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6824 u68 68) u92 92),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1465,(R u127 Z3063 127),(R Z4818 u72 72)⟩,⟨⟨(R u1 Z420 1),(R Z7049 u82 82),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1759 u100 100) u106 106) u114 114),Z3359,(R (R Z5345 u86 86) u106 106)⟩,⟨⟨(R u15 Z732 15),(R (R Z7351 u83 83) u118 118),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2108,Z3724,(R (R Z5761 u100 100) u106 106)⟩,⟨Z1142,(R u49 Z2514 49),(R Z4258 u86 86),(R Z6290 u83 83)⟩⟩,⟨⟨⟨Z88,(R (R Z6883 u68 68) u118 118),Z88,Z88⟩,Z1505,(R u127 Z3154 127),(R Z4878 u72 72)⟩,⟨⟨(R u76 Z497 76),Z7159,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u40 Z1836 40),Z3464,(R (R (R Z5375 u86 86) u100 100) u106 106)⟩,⟨⟨Z758,(R Z7451 u118 118),Z758,Z758⟩,(R Z2212 u47 47),Z3845,(R Z5994 u68 68)⟩,⟨Z1288,(R u49 Z2610 49),(R Z4310 u86 86),(R Z6462 u92 92)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6934 u92 92),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1533,Z3222,Z5118⟩,⟨⟨Z618,(R (R Z7215 u82 82) u92 92),Z618,Z618⟩,Z1932,Z3531,Z5531⟩,⟨⟨(R Z886 u20 20),(R (R Z7641 u92 92) u118 118),(R Z886 u20 20),(R Z886 u20 20)⟩,Z2326,Z3883,Z6118⟩,⟨Z1305,(R u63 Z2821 63),(R Z4486 u106 106),Z6670⟩⟩,⟨⟨⟨(R Z295 u72 72),Z6993,(R Z295 u72 72),(R Z295 u72 72)⟩,(R Z1628 u24 24),(R u63 (R u48 Z3270 48) 63),Z5186⟩,⟨⟨Z694,(R Z7260 u82 82),Z694,Z694⟩,(R (R Z1974 u104 104) u118 118),Z3617,(R Z5609 u100 100)⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R Z7761 u118 118),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,Z2367,(R Z4020 u72 72),(R Z6194 u82 82)⟩,⟨Z1349,(R u113 Z2958 113),(R Z4586 u100 100),(R (R Z6751 u68 68) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6830 u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1478,(R Z3092 u52 52),(R (R Z4831 u72 72) u106 106)⟩,⟨⟨(R u65 Z441 65),Z7081,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1785,Z3392,(R (R Z5353 u86 86) u100 100)⟩,⟨⟨(R u79 Z744 79),(R Z7421 u118 118),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2141,Z3760,(R (R Z5769 u100 100) u106 106)⟩,⟨Z1236,(R u113 Z2534 113),(R Z4266 u86 86),Z6310⟩⟩,⟨⟨⟨Z113,(R Z6902 u82 82),Z113,Z113⟩,Z1510,(R u127 Z3165 127),(R Z5075 u86 86)⟩,⟨⟨(R u15 Z530 15),(R (R Z7173 u82 82) u83 83),(R u15 Z530 15),(R u15 Z530 15)⟩,Z1900,Z3489,(R (R Z5388 u86 86) u124 124)⟩,⟨⟨(R u15 Z766 15),(R Z7484 u118 118),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2235,Z3854,(R Z6026 u68 68)⟩,⟨Z1292,(R u49 Z2719 49),(R Z4382 u100 100),Z6494⟩⟩,⟨⟨⟨Z247,Z6941,Z247,Z247⟩,(R (R Z1548 u86 86) u96 96),(R (R Z3229 u118 118) u128 128),(R Z5136 u124 124)⟩,⟨⟨(R u15 Z632 15),(R (R Z7227 u82 82) u92 92),(R u15 Z632 15),(R u15 Z632 15)⟩,(R u40 Z1937 40),Z3557,(R Z5543 u100 100)⟩,⟨⟨Z934,(R Z7648 u92 92),Z934,Z934⟩,Z2344,Z3971,Z6134⟩,⟨Z1320,(R u49 Z2920 49),(R (R Z4514 u96 96) u100 100),(R Z6716 u68 68)⟩⟩,⟨⟨⟨(R (R Z299 u72 72) u86 86),(R Z7007 u118 118),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,(R u49 (R u1 Z1669 1) 49),Z3318,(R (R (R Z5320 u86 86) u87 87) u106 106)⟩,⟨⟨Z702,(R Z7279 u82 82),Z702,Z702⟩,(R (R Z2024 u104 104) u119 119),Z3635,(R (R Z5653 u96 96) u100 100)⟩,⟨Z1082,Z2394,(R (R Z4042 u72 72) u124 124),(R (R Z6226 u82 82) u118 118)⟩,⟨(R (R Z1389 u83 83) u92 92),Z2987,(R Z4670 u106 106),(R (R Z6755 u68 68) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6763 u68 68) u82 82),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1401,(R (R (R Z3017 u106 106) u114 114) u124 124),(R (R Z4785 u72 72) u86 86)⟩,⟨⟨(R u79 Z341 79),(R Z7032 u118 118),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u113 (R u65 Z1701 65) 113),Z3327,(R Z5331 u86 86)⟩,⟨⟨Z716,(R (R Z7292 u82 82) u118 118),Z716,Z716⟩,(R u48 (R u40 Z2039 40) 48),Z3661,(R (R (R Z5710 u96 96) u100 100) u106 106)⟩,⟨Z1093,(R u127 (R u79 Z2443 79) 127),(R Z4146 u96 96),(R Z6250 u83 83)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6851 u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1497,Z3124,(R (R (R Z4857 u72 72) u96 96) u124 124)⟩,⟨⟨(R Z481 u12 12),(R Z7117 u92 92),(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R Z1815 u100 100) u115 115),Z3420,(R (R (R Z5363 u86 86) u96 96) u100 100)⟩,⟨⟨(R u79 Z749 79),Z7434,(R u79 Z749 79),(R u79 Z749 79)⟩,Z2146,Z3774,(R Z5846 u106 106)⟩,⟨Z1260,(R u49 Z2547 49),(R Z4278 u86 86),Z6406⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z6911 u82 82),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1515,Z3197,(R (R Z5086 u86 86) u124 124)⟩,⟨⟨(R u79 Z557 79),(R Z7191 u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1922,Z3498,(R Z5431 u87 87)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7596,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u48 Z2247 48),Z3868,(R Z6054 u92 92)⟩,⟨Z1298,Z2771,(R Z4426 u96 96),Z6538⟩⟩,⟨⟨⟨Z267,(R Z6971 u92 92),Z267,Z267⟩,(R u63 (R u15 Z1563 15) 63),(R u63 (R Z3247 u47 47) 63),(R Z5148 u100 100)⟩,⟨⟨(R u79 Z660 79),(R Z7238 u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1944,Z3589,(R Z5591 u106 106)⟩,⟨⟨Z1025,Z7688,Z1025,Z1025⟩,(R u48 Z2352 48),(R Z3998 u72 72),(R Z6162 u118 118)⟩,⟨(R (R Z1336 u82 82) u92 92),(R u113 Z2943 113),(R Z4550 u96 96),(R Z6735 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6817 u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1447,(R u63 Z3036 63),(R Z4813 u72 72)⟩,⟨⟨Z406,(R Z7042 u82 82),Z406,Z406⟩,Z1735,Z3352,(R (R Z5341 u86 86) u96 96)⟩,⟨⟨Z722,(R (R Z7305 u83 83) u118 118),Z722,Z722⟩,(R u48 (R u40 Z2048 40) 48),Z3697,(R (R Z5754 u100 100) u106 106)⟩,⟨(R Z1097 u24 24),(R u48 (R Z2477 u47 47) 48),(R Z4162 u106 106),(R Z6270 u83 83)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6873 u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1502,(R u127 Z3151 127),(R (R Z4863 u72 72) u100 100)⟩,⟨⟨(R u76 Z486 76),Z7136,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u40 Z1825 40),Z3458,(R (R Z5372 u86 86) u96 96)⟩,⟨⟨(R u79 Z753 79),Z7440,(R u79 Z753 79),(R u79 Z753 79)⟩,Z2154,Z3817,(R Z5978 u68 68)⟩,⟨Z1285,(R u49 Z2551 49),(R Z4294 u86 86),(R Z6442 u118 118)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6917 u83 83),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1519,Z3203,Z5114⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R Z7197 u82 82),(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,(R u40 Z1927 40),Z3521,(R Z5511 u100 100)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z7632 u118 118),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u48 Z2259 48),Z3879,(R Z6102 u82 82)⟩,⟨Z1302,(R Z2777 u56 56),(R Z4470 u96 96),(R Z6622 u118 118)⟩⟩,⟨⟨⟨Z273,(R Z6981 u92 92),Z273,Z273⟩,(R u127 (R u79 Z1598 79) 127),(R u63 Z3265 63),(R Z5173 u106 106)⟩,⟨⟨Z688,(R Z7248 u82 82),Z688,Z688⟩,Z1968,Z3614,(R Z5599 u96 96)⟩,⟨⟨Z1048,(R Z7746 u118 118),Z1048,Z1048⟩,(R u48 Z2361 48),(R (R Z4012 u72 72) u100 100),(R Z6182 u82 82)⟩,⟨Z1341,(R u113 Z2953 113),(R (R Z4562 u100 100) u106 106),(R (R Z6746 u68 68) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z6827 u68 68) u92 92) u118 118),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1468,(R (R Z3068 u115 115) u124 124),(R (R Z4824 u72 72) u124 124)⟩,⟨⟨(R u1 Z423 1),(R Z7052 u82 82),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1761 u100 100) u114 114),Z3373,(R Z5346 u86 86)⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z7357 u83 83),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,(R Z2131 u106 106),Z3756,(R Z5763 u100 100)⟩,⟨(R Z1150 u24 24),(R u49 Z2515 49),(R Z4259 u86 86),Z6298⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6895,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1507,(R u127 Z3162 127),(R (R Z4881 u72 72) u124 124)⟩,⟨⟨(R u76 Z499 76),Z7162,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1894,Z3465,(R (R Z5376 u86 86) u100 100)⟩,⟨⟨(R u15 Z760 15),(R Z7459 u118 118),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2217,Z3847,(R Z6006 u68 68)⟩,⟨Z1289,Z2700,(R (R Z4330 u87 87) u100 100),(R Z6478 u92 92)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6935,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1536,(R (R Z3224 u118 118) u128 128),(R Z5120 u106 106)⟩,⟨⟨(R u15 Z621 15),(R Z7216 u82 82),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1934,Z3536,(R (R Z5532 u96 96) u100 100)⟩,⟨⟨(R Z887 u20 20),(R Z7642 u92 92),(R Z887 u20 20),(R Z887 u20 20)⟩,Z2338,Z3885,(R Z6122 u92 92)⟩,⟨Z1306,(R u63 Z2824 63),Z4494,(R Z6694 u118 118)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u86 86),Z6996,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,Z1629,(R u63 Z3271 63),(R (R Z5313 u86 86) u87 87)⟩,⟨⟨Z695,(R (R Z7263 u82 82) u118 118),Z695,Z695⟩,(R (R Z1976 u104 104) u118 118),Z3618,(R (R Z5610 u100 100) u106 106)⟩,⟨⟨(R Z1074 u86 86),(R Z7764 u118 118),(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2382,(R (R Z4022 u72 72) u106 106),(R Z6202 u82 82)⟩,⟨Z1355,Z2965,Z4618,(R (R (R Z6752 u68 68) u82 82) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6838 u68 68),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1480,(R Z3093 u52 52),(R (R Z4836 u72 72) u124 124)⟩,⟨⟨(R u65 Z446 65),(R Z7095 u92 92),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1788,Z3395,(R Z5354 u86 86)⟩,⟨⟨(R u79 Z745 79),(R Z7423 u92 92),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2142,Z3762,(R (R (R Z5772 u100 100) u106 106) u124 124)⟩,⟨Z1247,(R u113 Z2536 113),(R (R Z4270 u86 86) u96 96),Z6326⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6905 u82 82) u92 92),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1511,(R u127 Z3166 127),(R (R Z5077 u86 86) u96 96)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z7177 u82 82) u83 83),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1901,Z3491,(R Z5389 u86 86)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z7567 u92 92),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,Z2238,Z3860,Z6030⟩,⟨Z1293,(R u113 Z2743 113),Z4386,Z6510⟩⟩,⟨⟨⟨Z261,(R Z6944 u118 118),Z261,Z261⟩,(R Z1549 u96 96),(R u63 Z3232 63),(R (R Z5138 u96 96) u100 100)⟩,⟨⟨(R u15 Z634 15),(R (R Z7228 u82 82) u92 92),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u40 Z1938 40),Z3559,(R Z5545 u100 100)⟩,⟨⟨Z935,(R (R Z7650 u92 92) u118 118),Z935,Z935⟩,Z2345,(R Z3978 u72 72),Z6138⟩,⟨Z1321,(R u49 Z2921 49),(R Z4522 u96 96),(R Z6721 u68 68)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z7014 u118 118),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u49 (R u1 Z1675 1) 49),Z3320,(R Z5327 u86 86)⟩,⟨⟨Z708,(R (R Z7281 u82 82) u118 118),Z708,Z708⟩,(R (R Z2027 u104 104) u119 119),Z3637,(R (R Z5656 u96 96) u106 106)⟩,⟨Z1083,(R (R Z2396 u106 106) u112 112),(R Z4046 u72 72),(R Z6230 u82 82)⟩,⟨(R Z1390 u92 92),Z2990,Z4706,(R (R Z6756 u68 68) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6781 u68 68) u92 92),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1407,Z3018,(R (R (R Z4789 u72 72) u86 86) u100 100)⟩,⟨⟨(R u79 Z344 79),Z7033,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u113 (R u65 Z1704 65) 113),Z3328,(R (R Z5333 u86 86) u106 106)⟩,⟨⟨Z717,(R Z7294 u83 83),Z717,Z717⟩,(R u48 (R u40 Z2041 40) 48),Z3663,(R (R (R Z5715 u96 96) u100 100) u124 124)⟩,⟨Z1094,(R u127 (R u79 Z2446 79) 127),(R Z4150 u100 100),(R Z6254 u83 83)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6854 u68 68) u118 118),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1499,(R u63 Z3127 63),(R (R Z4859 u72 72) u100 100)⟩,⟨⟨(R Z483 u12 12),Z7127,(R Z483 u12 12),(R Z483 u12 12)⟩,(R Z1817 u115 115),Z3451,(R (R Z5364 u86 86) u96 96)⟩,⟨⟨(R u79 Z750 79),Z7436,(R u79 Z750 79),(R u79 Z750 79)⟩,Z2150,Z3810,(R Z5954 u68 68)⟩,⟨Z1262,(R u49 Z2548 49),(R Z4279 u86 86),Z6410⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6912 u82 82),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1516,Z3199,(R Z5087 u86 86)⟩,⟨⟨(R u76 Z595 76),(R Z7192 u82 82),(R u76 Z595 76),(R u76 Z595 76)⟩,Z1923,Z3505,(R (R Z5436 u87 87) u106 106)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7604,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u48 Z2248 48),Z3873,Z6058⟩,⟨Z1299,(R Z2774 u56 56),(R Z4430 u100 100),Z6546⟩⟩,⟨⟨⟨Z270,(R Z6972 u92 92),Z270,Z270⟩,(R u63 (R u15 Z1569 15) 63),(R u127 Z3253 127),(R Z5152 u100 100)⟩,⟨⟨Z671,(R Z7244 u82 82),Z671,Z671⟩,Z1955,Z3591,(R Z5596 u124 124)⟩,⟨⟨Z1037,Z7736,Z1037,Z1037⟩,Z2355,(R Z4002 u72 72),Z6166⟩,⟨(R (R Z1338 u82 82) u92 92),(R u113 Z2946 113),(R Z4554 u100 100),(R Z6739 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6818 u68 68) u92 92),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1452,(R u127 Z3056 127),(R (R Z4815 u72 72) u96 96)⟩,⟨⟨(R u1 Z414 1),(R Z7044 u82 82),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1736,Z3355,(R (R Z5342 u86 86) u100 100)⟩,⟨⟨Z723,(R Z7331 u83 83),Z723,Z723⟩,Z2083,Z3704,(R Z5755 u100 100)⟩,⟨(R Z1100 u24 24),(R u49 Z2510 49),Z4170,(R Z6278 u83 83)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6876 u68 68) u118 118),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1503,(R u127 Z3152 127),(R (R (R Z4866 u72 72) u100 100) u124 124)⟩,⟨⟨(R u76 Z488 76),Z7144,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u40 Z1829 40),Z3460,(R (R Z5373 u86 86) u100 100)⟩,⟨⟨(R u79 Z754 79),(R Z7442 u118 118),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2155,Z3823,(R Z5986 u68 68)⟩,⟨Z1286,(R u49 Z2607 49),(R (R Z4306 u86 86) u124 124),Z6446⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6921 u83 83),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1520,Z3209,Z5115⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R Z7200 u82 82) u118 118),(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,(R u40 Z1928 40),Z3527,(R Z5514 u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7633 u92 92),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),Z3880,(R Z6106 u83 83)⟩,⟨Z1303,Z2778,(R Z4474 u100 100),Z6658⟩⟩,⟨⟨⟨Z282,(R Z6990 u118 118),Z282,Z282⟩,Z1625,(R u63 (R u48 Z3267 48) 63),(R (R Z5176 u106 106) u124 124)⟩,⟨⟨Z689,(R Z7252 u82 82),Z689,Z689⟩,(R (R Z1971 u104 104) u118 118),Z3615,(R (R Z5601 u96 96) u106 106)⟩,⟨⟨(R (R Z1070 u86 86) u87 87),Z7755,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,(R u48 Z2363 48),(R Z4014 u72 72),(R (R Z6186 u82 82) u92 92)⟩,⟨Z1343,(R u113 Z2955 113),(R Z4570 u100 100),(R Z6747 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6828 u68 68) u92 92),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1470,Z3075,(R (R Z4827 u72 72) u96 96)⟩,⟨⟨(R u1 Z426 1),Z7071,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R (R Z1762 u100 100) u106 106) u114 114),Z3376,(R (R Z5350 u86 86) u124 124)⟩,⟨⟨(R u79 Z742 79),(R Z7411 u92 92),(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z2133 u106 106),Z3758,(R (R Z5766 u100 100) u124 124)⟩,⟨(R Z1153 u24 24),(R u49 Z2518 49),(R Z4262 u86 86),(R Z6302 u92 92)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6897,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1508,(R u127 Z3163 127),(R (R (R Z4887 u72 72) u106 106) u124 124)⟩,⟨⟨(R Z510 u106 106),Z7169,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1897,Z3467,(R (R (R Z5380 u86 86) u100 100) u124 124)⟩,⟨⟨(R u15 Z761 15),(R Z7477 u118 118),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2218,Z3848,(R (R Z6022 u68 68) u118 118)⟩,⟨Z1290,(R u49 Z2706 49),Z4374,(R (R Z6486 u92 92) u118 118)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6936,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1545,(R (R Z3225 u118 118) u128 128),(R Z5125 u124 124)⟩,⟨⟨(R u15 Z622 15),(R Z7218 u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u40 Z1935 40),Z3542,(R (R Z5535 u96 96) u106 106)⟩,⟨⟨(R Z888 u20 20),(R Z7644 u92 92),(R Z888 u20 20),(R Z888 u20 20)⟩,Z2340,(R Z3895 u72 72),Z6126⟩,⟨Z1307,(R u63 Z2826 63),(R Z4506 u124 124),Z6698⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u86 86),Z6997,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,(R Z1630 u24 24),(R u63 (R u48 Z3274 48) 63),(R (R Z5314 u86 86) u87 87)⟩,⟨⟨Z696,(R Z7264 u82 82),Z696,Z696⟩,Z1977,Z3619,(R (R Z5615 u100 100) u124 124)⟩,⟨⟨(R Z1075 u87 87),Z7765,(R Z1075 u87 87),(R Z1075 u87 87)⟩,Z2383,(R Z4030 u72 72),(R Z6210 u82 82)⟩,⟨Z1356,Z2978,(R Z4622 u106 106),(R (R Z6753 u68 68) u82 82)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6839 u68 68),Z35,Z35⟩,Z1494,(R Z3095 u52 52),(R (R (R Z4849 u72 72) u96 96) u100 100)⟩,⟨⟨(R u65 Z452 65),Z7098,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1809,Z3397,(R (R Z5356 u86 86) u106 106)⟩,⟨⟨(R u79 Z746 79),(R Z7424 u92 92),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2143,Z3763,(R (R Z5777 u100 100) u124 124)⟩,⟨Z1248,(R u113 Z2538 113),(R (R Z4274 u86 86) u100 100),Z6334⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6906 u82 82),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1512,Z3177,(R (R Z5078 u86 86) u100 100)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z7183 u82 82) u83 83),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1905,Z3493,(R (R (R Z5401 u86 86) u106 106) u124 124)⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z7577 u92 92),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,Z2241,Z3861,(R Z6034 u82 82)⟩,⟨Z1295,(R u113 Z2744 113),Z4402,(R Z6526 u118 118)⟩⟩,⟨⟨⟨Z262,(R Z6959 u92 92),Z262,Z262⟩,(R (R Z1550 u86 86) u96 96),(R u63 Z3233 63),(R (R Z5141 u96 96) u106 106)⟩,⟨⟨(R u79 Z647 79),(R (R Z7233 u82 82) u92 92),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u40 Z1939 40),Z3560,(R (R Z5549 u100 100) u124 124)⟩,⟨⟨Z936,(R (R Z7665 u92 92) u118 118),Z936,Z936⟩,Z2348,(R (R Z3986 u72 72) u86 86),Z6146⟩,⟨Z1324,(R u49 Z2927 49),(R (R Z4526 u96 96) u106 106),(R Z6727 u68 68)⟩⟩,⟨⟨⟨(R u15 Z314 15),Z7023,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u49 (R u1 Z1678 1) 49),Z3324,(R Z5328 u86 86)⟩,⟨⟨Z711,(R Z7282 u82 82),Z711,Z711⟩,(R (R Z2028 u104 104) u119 119),Z3639,(R (R Z5661 u96 96) u124 124)⟩,⟨Z1084,(R (R Z2397 u106 106) u112 112),(R Z4126 u86 86),(R Z6234 u83 83)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R (R Z3012 u106 106) u114 114) u124 124),(R Z4730 u124 124),(R (R Z6759 u68 68) u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13899 ok13899)
