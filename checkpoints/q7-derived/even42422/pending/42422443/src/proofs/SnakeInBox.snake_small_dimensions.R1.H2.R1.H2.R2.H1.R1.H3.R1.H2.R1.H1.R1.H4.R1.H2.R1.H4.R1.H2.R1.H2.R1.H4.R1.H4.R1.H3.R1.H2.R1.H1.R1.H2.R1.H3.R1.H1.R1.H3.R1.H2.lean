import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s15847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981388) (lf 57349) (lf 57349)) (lf 59927477723149) (lf 123709890928797) (lf 105564055535660)) (node (node (lf 85771571798148) (lf 6936714439023520940044) (lf 85771571798148) (lf 85771571798148)) (lf 66524816023577) (lf 136904835915945) (lf 9150404794865009737744)) (node (node (lf 10268885140) (lf 7231970434992514236436) (lf 10268885140) (lf 10268885140)) (lf 99740291179273090748661770) (lf 16712106216) (lf 1080947480969445400)) (node (node (lf 10773348923200854310916) (lf 8707709977384637136946) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 5704933445) (lf 3195205) (lf 12482723884))) (node (node (node (lf 872488965) (lf 1117015860944044108) (lf 872488965) (lf 872488965)) (lf 4362444841) (lf 1925349) (lf 16107724912)) (node (node (lf 114358941237388) (lf 891789696731381772) (lf 114358941237388) (lf 114358941237388)) (lf 35738222026781) (lf 1941613) (lf 8855391997673941401616)) (node (node (lf 85837127663781805736280084) (lf 7674611236765148987428) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 59928820162629) (lf 2072769) (lf 9297915703657241051164)) (node (node (lf 1384489) (lf 1062958370958917688) (lf 1384489) (lf 1384489)) (lf 121510330785989) (lf 3195219) (lf 136347495530540))) (node (node (node (lf 2617319431) (lf 738671705165299720) (lf 2617319431) (lf 2617319431)) (lf 102816619585683) (lf 7852597349) (lf 83572547584016)) (node (node (lf 10182981044251920580612) (lf 8117450174931155845132) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1135012671898730652) (lf 7584194665) (lf 8264898033328603856920)) (node (node (lf 1319067) (lf 8707745998485074772004) (lf 1319067) (lf 1319067)) (lf 1712209) (lf 3178765) (lf 1116985074618040360)) (node (node (lf 57728185999369) (lf 8560199080687033729084) (lf 57728185999369) (lf 57728185999369)) (lf 8120885333) (lf 3244397) (lf 9298239972726016966702))) (node (node (node (lf 11476770955) (lf 93462246801416) (lf 11476770955) (lf 11476770955)) (lf 1499191) (lf 16443547845) (lf 864770297587662864)) (node (node (lf 12282175639) (lf 7674584206371291693076) (lf 12282175639) (lf 12282175639)) (lf 1613893) (lf 112434676557187077582389332) (lf 8855256894083166552088)) (node (node (lf 12953329821) (lf 882798990016839722) (lf 12953329821) (lf 12953329821)) (lf 123159329751184) (lf 3309863) (lf 9150449844055423057960)) (node (node (lf 3020251173) (lf 8117477227315245695044) (lf 3020251173) (lf 3020251173)) (lf 120960977617050) (lf 1134996725959720976) (lf 116561118134336)))) (node (node (node (node (lf 1106053) (lf 131955623329876) (lf 1106053) (lf 1106053)) (lf 96218677297294) (lf 1135030266232471708) (lf 136350381572140)) (node (node (lf 13892722831) (lf 7674584201973245181964) (lf 13892722831) (lf 13892722831)) (lf 94905178124558541550600218) (lf 1117024664621465828) (lf 7822284257551779889168)) (node (node (lf 3959660571) (lf 8117450179329202356244) (lf 3959660571) (lf 3959660571)) (lf 1053962173196812426) (lf 68727329366109) (lf 8855401009271242670104)) (node (node (lf 1368103) (lf 945859281344233528) (lf 1368103) (lf 1368103)) (lf 46734814781461) (lf 3342661) (lf 1080969471201902636))) (node (node (node (lf 2483134469) (lf 9150666041026793046100) (lf 2483134469) (lf 2483134469)) (lf 7583834157) (lf 1925351) (lf 963886881576763476)) (node (node (lf 5570207763) (lf 1098955282677432332) (lf 5570207763) (lf 5570207763)) (lf 68723570860061) (lf 62129722466349) (lf 9150593946049359642640)) (node (node (lf 121506572230797) (lf 1062939679261130788) (lf 121506572230797) (lf 121506572230797)) (lf 59929625468997) (lf 1974497) (lf 102265050841116)) (node (node (lf 3825541159) (lf 1062977062656868408) (lf 3825541159) (lf 3825541159)) (lf 990909030104334484) (lf 3375457) (lf 1135030259721961516))) (node (node (node (lf 13355835527) (lf 1062930883167813640) (lf 13355835527) (lf 13355835527)) (lf 12013838485) (lf 7315693637) (lf 8855121781696298680336)) (node (node (lf 10537312403) (lf 7674755338759085572108) (lf 10537312403) (lf 10537312403)) (lf 1581121) (lf 16175177961) (lf 837753097467297816)) (node (node (lf 1269903) (lf 8560226089090658467876) (lf 1269903) (lf 1269903)) (lf 62128917192783) (lf 3293461) (lf 8264925063722461151272)) (node (node (lf 127554691580068) (lf 8707800054874742849596) (lf 127554691580068) (lf 127554691580068)) (lf 8120885273) (lf 3277173) (lf 9150449851752004452406))) (node (node (node (lf 11476885643) (lf 114354578456584) (lf 11476885643) (lf 11476885643)) (lf 100617260679318) (lf 7047274535) (lf 1080943082922672144)) (node (node (lf 12282159239) (lf 6936741465019331723284) (lf 12282159239) (lf 12282159239)) (lf 97926681115943859833552900) (lf 16980549861) (lf 105563317338136)) (node (node (lf 15100813465) (lf 7231970447087142141994) (lf 15100813465) (lf 15100813465)) (lf 50033618231379) (lf 3506487) (lf 131952670539816)) (node (node (lf 24741897609229) (lf 9002956971651933814852) (lf 24741897609229) (lf 24741897609229)) (lf 68725987057755) (lf 954870333587488792) (lf 136352327729216)))) (node (node (node (node (lf 1597573) (lf 131956428636256) (lf 1597573) (lf 1597573)) (lf 3154485289) (lf 1843297) (lf 1008908582051905594)) (node (node (lf 1187857) (lf 6936723446222775697420) (lf 1187857) (lf 1187857)) (lf 102816351084699) (lf 1117024664621465768) (lf 9664299024)) (node (node (lf 12550643867) (lf 8707809040083765051412) (lf 12550643867) (lf 12550643867)) (lf 44535388921869) (lf 16980484285) (lf 756690502258327580)) (node (node (lf 127005338443943) (lf 1098981670956531768) (lf 127005338443943) (lf 127005338443943)) (lf 6241820693) (lf 3293511) (lf 14227767340))) (node (node (node (lf 4630814725) (lf 9298240000213807661152) (lf 4630814725) (lf 4630814725)) (lf 7583637521) (lf 1990891) (lf 1117010368419266646)) (node (node (lf 12013723795) (lf 7674692288364302270476) (lf 12013723795) (lf 12013723795)) (lf 68723570745373) (lf 1135039063399416036) (lf 702645107706527768)) (node (node (lf 121508719730829) (lf 7674692301558441803812) (lf 121508719730829) (lf 121508719730829)) (lf 1695823) (lf 3187075) (lf 131951865233436)) (node (node (lf 3825541157) (lf 8117450201319434911804) (lf 3825541157) (lf 3825541157)) (lf 1098999269653250196) (lf 3514795) (lf 8855301942174068244526))) (node (node (node (lf 9739988966106397196292) (lf 90163711868936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16443220133) (lf 6778560549) (lf 8855139796094808195088)) (node (node (lf 10268876933) (lf 8707800028486463782924) (lf 10268876933) (lf 10268876933)) (lf 565315) (lf 132506990739664) (lf 6862972505321892069400)) (node (node (lf 4362346525) (lf 8707908128071660404772) (lf 4362346525) (lf 4362346525)) (lf 62127843418129) (lf 3522845) (lf 100066832859176)) (node (node (lf 32438747504683) (lf 8707854098070271393852) (lf 32438747504683) (lf 32438747504683)) (lf 8120967193) (lf 3187075) (lf 9150666024534118629430))) (node (node (node (lf 81000834017446539126980612) (lf 990895278289027080) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 35737953558569) (lf 15503777959) (lf 95667175669776)) (node (node (lf 1253401) (lf 891794094777892884) (lf 1253401) (lf 1253401)) (lf 1026937276495052932) (lf 8121147447) (lf 9298023787849274884120)) (node (node (lf 319523) (lf 8560136020396645777450) (lf 319523) (lf 319523)) (lf 118211795902611) (lf 3391803) (lf 8855446054063609479208)) (node (node (lf 4094009381) (lf 8707800062571324244042) (lf 4094009381) (lf 4094009381)) (lf 68725987057693) (lf 1116999920173121560) (lf 8855392024062220468288)))) (node (node (node (node (lf 1597579) (lf 138554572243056) (lf 1597579) (lf 1597579)) (lf 4362461225) (lf 876645) (lf 14228676692)) (node (node (lf 5435957257) (lf 8707628891700623392780) (lf 5435957257) (lf 5435957257)) (lf 103366643761306) (lf 15906726091) (lf 131951059927056)) (node (node (lf 14698111115) (lf 8560036937906308562980) (lf 14698111115) (lf 14698111115)) (lf 59929625469003) (lf 14093861976347205419070) (lf 8043537106642709839900)) (node (node (lf 8486322024707362447522) (lf 990899676335603768) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 64327672045637) (lf 3211601) (lf 16107044908))) (node (node (node (lf 11074183301) (lf 765688905285599240) (lf 11074183301) (lf 11074183301)) (lf 12550856883) (lf 1990819) (lf 6420151563962208682000)) (node (node (lf 7748434236364146507923) (lf 7305793435686459179020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16980091067) (lf 138554573168868) (lf 6715371531134182948888)) (node (node (lf 8117414155484147122316) (lf 8707709969688055742500) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 114912858300559) (lf 3211529) (lf 9150666010240467468316)) (node (node (lf 57727112224777) (lf 8117459208518689669180) (lf 57727112224777) (lf 57727112224777)) (lf 14430126278) (lf 3178857) (lf 131953073193006))) (node (node (node (lf 9740061028098951421956) (lf 1062939679260966920) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 134153036513444) (lf 15638241445) (lf 92368640737296)) (node (node (lf 7822122132367603810436) (lf 9003074034455920082956) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1614019) (lf 16443662547) (lf 8855220865286147522584)) (node (node (lf 4362346513) (lf 7674692302657953431590) (lf 4362346513) (lf 4362346513)) (lf 123709085573265) (lf 3260709) (lf 8855274917277769089064)) (node (node (lf 837765199679471754) (lf 7453376426261984362564) (lf 837765199679471754) (lf 837765199679471754)) (lf 121510733439179) (lf 3416479) (lf 9150593969139103825978))) (node (node (node (lf 702640716170477700) (lf 666609714423037964) (lf 702640716170477700) (lf 702640716170477700)) (lf 66524279136297) (lf 13282196222757368004648) (lf 7084369458605781860368)) (node (node (lf 3825410057) (lf 990873288056438804) (lf 3825410057) (lf 3825410057)) (lf 1035941177349128326) (lf 66528306077753) (lf 131951596797976)) (node (node (lf 1466531) (lf 8707755008982864412714) (lf 1466531) (lf 1466531)) (lf 8929206032956583854226) (lf 3375425) (lf 864786790262095916)) (node (node (lf 7315365933) (lf 9003074085033454960744) (lf 7315365933) (lf 7315365933)) (lf 123709890977949) (lf 1008895937198424092) (lf 13825065036))))) (node (node (node (node (node (lf 90119) (lf 16912449612) (lf 90119) (lf 90119)) (lf 1433647) (lf 139103322218653) (lf 1335340)) (node (node (lf 9731956875) (lf 7231862344203410636812) (lf 9731956875) (lf 9731956875)) (lf 66524279021593) (lf 132506789388457) (lf 8855274904083629555728)) (node (node (lf 10738671766) (lf 8707709960891962720276) (lf 10738671766) (lf 10738671766)) (lf 129207314800843) (lf 8389615707) (lf 8265069170114444247064)) (node (node (lf 11342749829) (lf 882808885621522488) (lf 11342749829) (lf 11342749829)) (lf 7852433491) (lf 3227973) (lf 1116994970222805036))) (node (node (node (lf 1409359877) (lf 1135030259721961548) (lf 1409359877) (lf 1409359877)) (lf 3020234769) (lf 1990885) (lf 16644595832)) (node (node (lf 114359947894926) (lf 909804095509299212) (lf 114359947894926) (lf 114359947894926)) (lf 68723839311931) (lf 68727060930667) (lf 8265105194513416765456)) (node (node (lf 85837127663781805736280076) (lf 8707628904894762926116) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 44535388872717) (lf 2040049) (lf 10469343260)) (node (node (lf 2751782949) (lf 1062960569982206008) (lf 2751782949) (lf 2751782949)) (lf 134704470319301) (lf 3277139) (lf 1080980466318344236))) (node (node (node (lf 4764803079) (lf 747678904554258440) (lf 4764803079) (lf 4764803079)) (lf 133603213631667) (lf 7047258181) (lf 7600743184681767469072)) (node (node (lf 10182981046450943836164) (lf 8707745985290935238668) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 532543) (lf 7584194641) (lf 8855193843688383250456)) (node (node (lf 1319063) (lf 7674737337554715590692) (lf 1319063) (lf 1319063)) (lf 53331750412365) (lf 3244301) (lf 7084333443002902364200)) (node (node (lf 128104447402149) (lf 8707773033276978577468) (lf 128104447402149) (lf 128104447402149)) (lf 5839167513) (lf 3285391) (lf 105565330604086))) (node (node (node (lf 13624254603) (lf 846770192460890120) (lf 13624254603) (lf 13624254603)) (lf 93696104730989123407855654) (lf 15369543845) (lf 9664036880)) (node (node (lf 14429659287) (lf 8707601874500905631764) (lf 14429659287) (lf 14429659287)) (lf 11953940565911115702338) (lf 13724918087124272316500) (lf 9150404799263056248856)) (node (node (lf 15100813469) (lf 909820588183715882) (lf 15100813469) (lf 15100813469)) (lf 131955422773392) (lf 3326257) (lf 11274911784)) (node (node (lf 4094009387) (lf 8707773037675025088580) (lf 4094009387) (lf 4094009387)) (lf 120960977551514) (lf 734172511369134104) (lf 117660629778496)))) (node (node (node (node (lf 1138821) (lf 136353669906516) (lf 1138821) (lf 1138821)) (lf 11745444006) (lf 794719) (lf 11678277678)) (node (node (lf 11745222795) (lf 8560027917512914272268) (lf 11745222795) (lf 11745222795)) (lf 103916399648939) (lf 9150666052579048063144) (lf 8265006115321614434320)) (node (node (lf 6107144219) (lf 8707745989688981749780) (lf 6107144219) (lf 6107144219)) (lf 8634058124478159274122) (lf 14020088513050138345532) (lf 8855446045267516456984)) (node (node (lf 88859811084653856798556166) (lf 990895278289027128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 64327135158293) (lf 3162439) (lf 1116998268757737516))) (node (node (node (lf 4630618117) (lf 8855446079352376918102) (lf 4630618117) (lf 4630618117)) (lf 7583670289) (lf 1990887) (lf 1008922877850550356)) (node (node (lf 5570453523) (lf 7231970430594467725324) (lf 5570453523) (lf 5570453523)) (lf 35738221912093) (lf 68726792233005) (lf 9150666003643397701648)) (node (node (lf 88521223348365) (lf 7231970443788607258660) (lf 88521223348365) (lf 88521223348365)) (lf 51132458639373) (lf 1974465) (lf 105563585773596)) (node (node (lf 2751782921) (lf 1099008059235991608) (lf 2751782921) (lf 2751782921)) (lf 1098999269653364884) (lf 3408225) (lf 1117024657037197356))) (node (node (node (lf 11208417415) (lf 1098959680723648520) (lf 11208417415) (lf 11208417415)) (lf 16443138213) (lf 7315693605) (lf 9150269686876188377104)) (node (node (lf 14295408787) (lf 7748542315054057996300) (lf 14295408787) (lf 14295408787)) (lf 4362575929) (lf 132507057856721) (lf 10200907800)) (node (node (lf 1237135) (lf 8707800041680603316260) (lf 1237135) (lf 1237135)) (lf 53331750412305) (lf 3326229) (lf 8855220874082240544808)) (node (node (lf 15570641062) (lf 8560235109484052758588) (lf 15570641062) (lf 15570641062)) (lf 8120967253) (lf 3309941) (lf 131953610063926))) (node (node (node (lf 13624500363) (lf 127550328602632) (lf 13624500363) (lf 13624500363)) (lf 12282380454) (lf 6912794663) (lf 1116971880478507024)) (node (node (lf 14429642887) (lf 8707628896098669903892) (lf 14429642887) (lf 14429642887)) (lf 125358554259650) (lf 16980549845) (lf 7600923333064909127704)) (node (node (lf 12953329809) (lf 7305757423382114566186) (lf 12953329809) (lf 12953329809)) (lf 102158438002440724053245970) (lf 3277113) (lf 136350717116456)) (node (node (lf 59926403964965) (lf 8707854102468317904964) (lf 59926403964965) (lf 59926403964965)) (lf 68725718605901) (lf 963859940656201752) (lf 138551351017536)))) (node (node (node (node (lf 1138823) (lf 136354475212896) (lf 1138823) (lf 1138823)) (lf 4362461229) (lf 12986944728738600452128) (lf 13087801408)) (node (node (lf 1140957193) (lf 765688906225369100) (lf 1140957193) (lf 1140957193)) (lf 846779546229620890) (lf 1117024664621449384) (lf 113259361976336)) (node (node (lf 14698127515) (lf 9002956945263654748180) (lf 14698127515) (lf 14698127515)) (lf 51132458688581) (lf 16980353213) (lf 6862945485923151052828)) (node (node (lf 100616656707719) (lf 891820483057057848) (lf 100616656707719) (lf 100616656707719)) (lf 7852433477) (lf 3342663) (lf 14362001452))) (node (node (node (lf 10000375941) (lf 9298276029010826690656) (lf 10000375941) (lf 10000375941)) (lf 7583834129) (lf 1925315) (lf 1135024766928781398)) (node (node (lf 14161207443) (lf 8560136003903971360780) (lf 14161207443) (lf 14161207443)) (lf 12953559227) (lf 131957302051044) (lf 6420169582758764707864)) (node (node (lf 6936696433977169445004) (lf 7748479277853414228004) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 44535523139655) (lf 3219847) (lf 138548935098396)) (node (node (lf 2751766537) (lf 8560172059089269456956) (lf 2751766537) (lf 2751766537)) (lf 1761367) (lf 3539297) (lf 9150449847353957941294))) (node (node (node (lf 9740061023700435124228) (lf 846766893925957640) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16443220117) (lf 15906709733) (lf 756683905188560912)) (node (node (lf 14295441557) (lf 8707809035685718540300) (lf 14295441557) (lf 14295441557)) (lf 581699) (lf 7852679251) (lf 7084333434206809341976)) (node (node (lf 6509830173) (lf 6936741474914936373286) (lf 6509830173) (lf 6509830173)) (lf 62128917192721) (lf 3178789) (lf 8264961092519480180776)) (node (node (lf 102816082649227) (lf 8707908141265799938108) (lf 102816082649227) (lf 102816082649227)) (lf 1794139) (lf 3219847) (lf 105565599039546))) (node (node (node (lf 86321394720907) (lf 1044938474622779400) (lf 86321394720907) (lf 86321394720907)) (lf 35737953558553) (lf 1908841) (lf 8855220860888101011472)) (node (node (lf 31337759285257) (lf 909808493555810324) (lf 31337759285257) (lf 31337759285257)) (lf 12027736546106338197510) (lf 2039929) (lf 116558433779736)) (node (node (lf 1351843) (lf 8707709972986590625834) (lf 1351843) (lf 1351843)) (lf 133604958691475) (lf 3506491) (lf 9298167911833444024360)) (node (node (lf 3020201997) (lf 8707809069770579001418) (lf 3020201997) (lf 3020201997)) (lf 68725718491165) (lf 864780749122306076) (lf 8855446067257749012544)))) (node (node (node (node (lf 1597587) (lf 138555109113976) (lf 1597587) (lf 1597587)) (lf 4362461201) (lf 942183) (lf 14362894422)) (node (node (lf 114908697059469) (lf 9002776796880513089548) (lf 114908697059469) (lf 114908697059469)) (lf 102816283967642) (lf 15906726059) (lf 136349106503696)) (node (node (lf 14698373275) (lf 8707610890496253411364) (lf 14698373275) (lf 14698373275)) (lf 51132458688525) (lf 2072825) (lf 8264898035527627112476)) (node (node (lf 8486285992611741450374) (lf 1044942872669356088) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 51132995510293) (lf 3244369) (lf 16643981356))) (node (node (node (lf 13221666949) (lf 76969572139016) (lf 13221666949) (lf 13221666949)) (lf 12282388627) (lf 8929278100447367282850) (lf 6715299469142098378768)) (node (node (lf 1220629) (lf 7453367388276404027404) (lf 1220629) (lf 1220629)) (lf 12953559197) (lf 7584211023) (lf 6862945483724127797272)) (node (node (lf 8117414157133615890572) (lf 9002857874867945439268) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 114363102478478) (lf 3260681) (lf 864783491727196200)) (node (node (lf 3825541129) (lf 8560181066288524214332) (lf 3825541129) (lf 3825541129)) (lf 14430126230) (lf 3211625) (lf 136351119769646))) (node (node (node (lf 5033271307) (lf 91263223513096) (lf 5033271307) (lf 5033271307)) (lf 134152365310100) (lf 16443613413) (lf 756683907336044560)) (node (node (lf 3691192343) (lf 6272631656766815633428) (lf 3691192343) (lf 3691192343)) (lf 1630403) (lf 16443662515) (lf 9297942723055982067736)) (node (node (lf 6510092321) (lf 8560136018197622521894) (lf 6510092321) (lf 6510092321)) (lf 132505178595473) (lf 3309861) (lf 9150422822457658785832)) (node (node (lf 1053944579064422562) (lf 8707755023276515573828) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 121510733439131) (lf 3539325) (lf 9150666026733141884986))) (node (node (node (lf 79174300680324) (lf 8707529812508821061644) (lf 79174300680324) (lf 79174300680324)) (lf 66524279136281) (lf 13282196226605860044840) (lf 100065222246416)) (node (node (lf 87971199107220) (lf 1044916484390191124) (lf 87971199107220) (lf 87971199107220)) (lf 1035945575395639430) (lf 8121131065) (lf 136349643374616)) (node (node (lf 1351717) (lf 8707800044979138199594) (lf 1351717) (lf 1351717)) (lf 8929206034056095482002) (lf 3506497) (lf 11677319212)) (node (lf 7315234829) (lf 121510733455517) (lf 1116982328255512604) (lf 14630469708))))) (node (node (node (node (node (lf 155655) (lf 123159127523406) (lf 155655) (lf 155655)) (lf 3154468903) (lf 9298167940976811344028) (lf 1597484)) (node (node (lf 9731956871) (lf 7305649320498383061004) (lf 9731956871) (lf 9731956871)) (lf 11511056563710617518104) (lf 136904835899561) (lf 105562780467216)) (node (node (lf 10738671764) (lf 9002857866071852417044) (lf 10738671764) (lf 10738671764)) (lf 981897982089117834) (lf 8389615675) (lf 8855364980474223640600)) (node (node (lf 15369314469) (lf 909830483788398648) (lf 15369314469) (lf 15369314469)) (lf 5704933397) (lf 3260741) (lf 12885426220))) (node (node (node (lf 2483101701) (lf 1117024657037197388) (lf 2483101701) (lf 2483101701)) (lf 7583670313) (lf 1876163) (lf 16912769148)) (node (node (lf 114359947894924) (lf 1044912086343680012) (lf 114359947894924) (lf 114359947894924)) (lf 33539064438813) (lf 68727060930637) (lf 9150548910053085855760)) (node (node (lf 86322065875085) (lf 846766893926121508) (lf 86322065875085) (lf 86322065875085)) (lf 59929625501773) (lf 2040033) (lf 1116978477548273692)) (node (node (lf 22542605918217) (lf 1098993765584617528) (lf 22542605918217) (lf 22542605918217)) (lf 134705007206597) (lf 3490139) (lf 1080987063388209196))) (node (node (node (lf 4765048839) (lf 81367618715656) (lf 4765048839) (lf 4765048839)) (lf 12685041829) (lf 7047258149) (lf 7895891089861657165840)) (node (node (lf 86321931657363) (lf 7453376395475658784780) (lf 86321931657363) (lf 86321931657363)) (lf 516155) (lf 7584161873) (lf 9150341748868272947224)) (node (node (lf 1319055) (lf 8707755005684329529380) (lf 1319055) (lf 1319055)) (lf 62127843434573) (lf 3293453) (lf 95668786282536)) (node (node (lf 11342758052) (lf 8117504244514963456060) (lf 11342758052) (lf 11342758052)) (lf 8120967255) (lf 3408241) (lf 7600923349557583544374))) (node (node (node (lf 11476787339) (lf 1062942977795899400) (lf 11476787339) (lf 11476787339)) (lf 93696104730989123407757334) (lf 9003074085041038983332) (lf 954842291477250064)) (node (node (lf 12282159251) (lf 747678905762365460) (lf 12282159251) (lf 12282159251)) (lf 11953940561512599404548) (lf 16980549875) (lf 7084387477402337886232)) (node (node (lf 10805780625) (lf 936842186350592042) (lf 10805780625) (lf 10805780625)) (lf 1080987069898670224) (lf 3359031) (lf 117659019165736)) (node (node (lf 3020251149) (lf 8707800059272789360708) (lf 3020251149) (lf 3020251149)) (lf 120410617757850) (lf 89620398571544) (lf 123158187999296)))) (node (node (node (node (lf 1204357) (lf 123159664394326) (lf 1204357) (lf 1204357)) (lf 11745443982) (lf 778331) (lf 864793393975787578)) (node (node (lf 11745222791) (lf 8707601870102859120652) (lf 11745222791) (lf 11745222791)) (lf 103916399648923) (lf 1080992019110461608) (lf 8855301925681393827856)) (node (node (lf 10537361555) (lf 9002893894868871446548) (lf 10537361555) (lf 10537361555)) (lf 44535388921925) (lf 16980549869) (lf 9150666008041444212760)) (node (node (lf 100617059377319) (lf 1044938474622779448) (lf 100617059377319) (lf 100617059377319)) (lf 6241820741) (lf 3211591) (lf 622636))) (node (node (node (lf 2483200005) (lf 9150666042126304673878) (lf 2483200005) (lf 2483200005)) (lf 4362412049) (lf 1892547) (lf 1117009268907638868)) (node (node (lf 10134659219) (lf 7305757406889440149516) (lf 10134659219) (lf 10134659219)) (lf 68723839311917) (lf 110016382146554406048989228) (lf 9298239956233342550032)) (node (node (lf 121506840682637) (lf 7305757420083579682852) (lf 121506840682637) (lf 121506840682637)) (lf 59928551661581) (lf 1843393) (lf 119857237147676)) (node (node (lf 7046766631) (lf 7453367414664683094076) (lf 7046766631) (lf 7046766631)) (lf 1098995421161226388) (lf 3440993) (lf 8855256906177794457646))) (node (node (node (lf 13355901063) (lf 747687700647411720) (lf 13355901063) (lf 13355901063)) (lf 16443138197) (lf 7852564549) (lf 9297843639466133225488)) (node (node (lf 86321931657349) (lf 8117477196528920117260) (lf 86321931657349) (lf 86321931657349)) (lf 11806208975238779568160) (lf 16175177937) (lf 1008889885857513496)) (node (node (lf 87971266216078) (lf 9002947946860493013028) (lf 87971266216078) (lf 87971266216078)) (lf 62128917192781) (lf 3391773) (lf 9150368779262130241576)) (node (node (lf 15570641060) (lf 8707809062073997606972) (lf 15570641060) (lf 15570641060)) (lf 6510256153) (lf 3252619) (lf 136351656640566))) (node (node (node (lf 7453250302387237781643) (lf 129749620293640) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12282380438) (lf 15638257863) (lf 6715398548333900709904)) (node (node (lf 14429905047) (lf 846758097833099284) (lf 14429905047) (lf 14429905047)) (lf 116561454579844) (lf 9298276040563618513108) (lf 8855301930079440338968)) (node (node (lf 15100813457) (lf 7453331375972059414570) (lf 15100813457) (lf 15100813457)) (lf 102158438020455122562727954) (lf 3309881) (lf 1008898681950797864)) (node (node (lf 59927477723179) (lf 8707908145663846449220) (lf 59927477723179) (lf 59927477723179)) (lf 68725718605853) (lf 963877532842246168) (lf 1080969471202000960)))) (node (node (node (node (lf 1204363) (lf 138553498501216) (lf 1204363) (lf 1204363)) (lf 3154485265) (lf 15101305041) (lf 1135012670153392192)) (node (node (lf 44531361882121) (lf 6936741460621285212172) (lf 44531361882121) (lf 44531361882121)) (lf 103366643826858) (lf 7315742795) (lf 116557896908816)) (node (node (lf 12550627475) (lf 747687701855387684) (lf 12550627475) (lf 12550627475)) (lf 59928551710789) (lf 139104664527069) (lf 92369446043676)) (node (node (lf 100617059360903) (lf 909834881834975288) (lf 100617059360903) (lf 100617059360903)) (lf 5704818709) (lf 3162443) (lf 14630469676))) (node (node (node (lf 11074117765) (lf 666609712007053320) (lf 11074117765) (lf 11074117765)) (lf 11216124835161132302352) (lf 1925283) (lf 1135039058432458864)) (node (node (lf 14161240211) (lf 8707709956493916209164) (lf 14161240211) (lf 14161240211)) (lf 106115557187741) (lf 138554573168874) (lf 7822122132363240767512)) (node (node (lf 8117288054694580748428) (lf 8117414159328276348964) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 100949364644900102929465358) (lf 3285391) (lf 1116978477548535836)) (node (node (lf 7046766629) (lf 8707746011679214305340) (lf 7046766629) (lf 7046766629)) (lf 5839151175) (lf 3162467) (lf 11677564974))) (node (node (node (lf 9740061028098481635332) (lf 936838887815544840) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 16443023509) (lf 16443580645) (lf 6420223621556246741008)) (node (node (lf 14295474325) (lf 8707854071681992327180) (lf 14295474325) (lf 14295474325)) (lf 614467) (lf 7852679219) (lf 95667712540696)) (node (node (lf 4362346521) (lf 1062940778772758566) (lf 4362346521) (lf 4362346521)) (lf 12396716465226540220432) (lf 3195173) (lf 9150404808059149271080)) (node (node (lf 129205167055019) (lf 9003056046445689634876) (lf 129205167055019) (lf 129205167055019)) (lf 51133398278219) (lf 3375485) (lf 9150449853951027707962))) (node (node (node (lf 86321394720901) (lf 1062952873400696840) (lf 86321394720901) (lf 86321394720901)) (lf 66524816023607) (lf 13282196226605860044900) (lf 9150368766067990708240)) (node (node (lf 1677893641) (lf 936830091722686484) (lf 1677893641) (lf 1677893641)) (lf 12027736550504384708614) (lf 66528440295481) (lf 117657945423896)) (node (node (lf 1368227) (lf 9002857878166480322602) (lf 1368227) (lf 1368227)) (lf 120410953375891) (lf 3522875) (lf 9150666016837537234984)) (node (node (lf 7315234853) (lf 9002956974950468698186) (lf 7315234853) (lf 7315234853)) (lf 123709890978005) (lf 13087506460) (lf 9150666030031676768320)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008926169741606988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 7583834159) (lf 106994141370981130044981282) (lf 14631329882)) (node (node (lf 114909770817677) (lf 846753699786588172) (lf 114909770817677) (lf 114909770817677)) (lf 1548349) (lf 15772246187) (lf 138548129792016)) (node (node (lf 1286173) (lf 765702100364902436) (lf 1286173) (lf 1286173)) (lf 59928551710733) (lf 2072817) (lf 8855193845887406506012)) (node (node (lf 8486322021408760414342) (lf 1062957271447273528) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 64327672045589) (lf 3342673) (lf 16912449580))) (node (node (node (lf 13221798021) (lf 846753699786227720) (lf 13221798021) (lf 13221798021)) (lf 12550824083) (lf 1876069) (lf 6862873421732043227152)) (node (node (lf 46731190542357) (lf 7674728317161321299980) (lf 46731190542357) (lf 46731190542357)) (lf 16980123837) (lf 1974385) (lf 7084306412609045069848)) (node (node (lf 221207) (lf 7674728330355460833316) (lf 221207) (lf 221207)) (lf 114363102445710) (lf 3293449) (lf 11274649640)) (node (node (lf 7046897705) (lf 8707755018878469062716) (lf 7046897705) (lf 7046897705)) (lf 14430027926) (lf 3309929) (lf 138550143057966))) (node (node (node (lf 9597722763) (lf 846767993437601800) (lf 9597722763) (lf 9597722763)) (lf 1098981675118133396) (lf 15906676933) (lf 8855193839290336739344)) (node (node (lf 10268893331) (lf 738671706507608084) (lf 10268893331) (lf 10268893331)) (lf 1663171) (lf 16309182643) (lf 6863008534118911098904)) (node (node (lf 10805813401) (lf 8707709970787567370278) (lf 10805813401) (lf 10805813401)) (lf 132506252353681) (lf 3326245) (lf 105564391079976)) (node (node (lf 1053937981793255562) (lf 7674755369545411149892) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 120410684874907) (lf 3383707) (lf 12885524544))) (node (node (node (lf 85771571798154) (lf 6272631652368769122316) (lf 85771571798154) (lf 85771571798154)) (lf 35737953443865) (lf 13282196226605860028456) (lf 819734302119346192)) (node (node (lf 87971199107220) (lf 1062930883168108564) (lf 87971199107220) (lf 87971199107220)) (lf 8486466157489704943750) (lf 8121032761) (lf 927825091357147160)) (node (node (lf 88255274378863047984037892) (lf 8707908131370195288106) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1744981) (lf 3547567) (lf 1080959575597105196)) (node (lf 59927477723173) (lf 139103053766813) (lf 92369915838504) (lf 15033172044))))) (node (node (node (node (node (lf 286739) (lf 123159530176596) (lf 286739) (lf 286739)) (lf 96218744414351) (lf 1135030266232520860) (lf 123156241842220)) (node (node (lf 11745239183) (lf 7453223273088327909388) (lf 11745239183) (lf 11745239183)) (lf 11511308769138242289688) (lf 136905372803241) (lf 864770298393133072)) (node (node (lf 1269787) (lf 7748515297854340235284) (lf 1269787) (lf 1269787)) (lf 1053955576127045770) (lf 2072701) (lf 8855392002071987912728)) (node (node (lf 1026913085091496068) (lf 936852081955274808) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 64327135158341) (lf 3293509) (lf 954868679756480556))) (node (node (node (lf 4630585349) (lf 8855446078252865290324) (lf 4630585349) (lf 4630585349)) (lf 4362444817) (lf 1876131) (lf 16913031292)) (node (node (lf 1204243) (lf 1062926485121597452) (lf 1204243) (lf 1204243)) (lf 68723570860077) (lf 68727060930605) (lf 8855446040869469945872)) (node (node (lf 103914386186381) (lf 1044925280483213348) (lf 103914386186381) (lf 103914386186381)) (lf 59928820162573) (lf 2040001) (lf 8855220867485170778140)) (node (node (lf 57727112241189) (lf 1098999263142838328) (lf 57727112241189) (lf 57727112241189)) (lf 1098999269653364932) (lf 3318163) (lf 1117015860944044076))) (node (node (node (lf 11208351879) (lf 936830091722391560) (lf 11208351879) (lf 11208351879)) (lf 12685041813) (lf 7852630117) (lf 8264825971336519286800)) (node (node (lf 10268876947) (lf 8707754992490189996044) (lf 10268876947) (lf 10268876947)) (lf 516151) (lf 13577312605488510992464) (lf 9297915701458217795608)) (node (node (lf 1269911) (lf 8707773020082839044132) (lf 1269911) (lf 1269911)) (lf 44535523155985) (lf 3277077) (lf 7895990182247599030312)) (node (node (lf 127554691580068) (lf 8560226102284798001212) (lf 127554691580068) (lf 127554691580068)) (lf 6510272537) (lf 3178869) (lf 8855301946572114755638))) (node (node (node (lf 13624270987) (lf 107756703383560) (lf 13624270987) (lf 13624270987)) (lf 100617327796375) (lf 7047274567) (lf 1008885487811002384)) (node (node (lf 14429642899) (lf 765693304271880212) (lf 14429642899) (lf 14429642899)) (lf 11953940565910645915652) (lf 16712114389) (lf 8855274908481676066840)) (node (node (lf 12953329817) (lf 1062942977796014122) (lf 12953329817) (lf 12953329817)) (lf 131956429430928) (lf 3424567) (lf 123156577386536)) (node (node (lf 7315234859) (lf 8707809066472044118084) (lf 7315234859) (lf 7315234859)) (lf 1810525) (lf 13087473688) (lf 131954281152576)))) (node (node (node (node (lf 1335429) (lf 136353804124246) (lf 1335429) (lf 1335429)) (lf 11745411214) (lf 778319) (lf 13087752250)) (node (node (lf 13892968591) (lf 9002749775282748817420) (lf 13892968591) (lf 13892968591)) (lf 103916399583387) (lf 1117020816129425576) (lf 9150449830861283524624)) (node (node (lf 10537361547) (lf 8117513229723985657876) (lf 10537361547) (lf 10537361547)) (lf 59928820162635) (lf 16980484317) (lf 9298239960631389061144)) (node (node (lf 96218610196615) (lf 1062952873400696888) (lf 96218610196615) (lf 96218610196615)) (lf 7852499029) (lf 3260743) (lf 13825065004))) (node (node (node (lf 4630683653) (lf 9150666047623862812768) (lf 4630683653) (lf 4630683653)) (lf 7583834153) (lf 1892515) (lf 1008923977362178134)) (node (node (lf 10403094675) (lf 7453331359479384997900) (lf 10403094675) (lf 10403094675)) (lf 68723839311901) (lf 1135039063399416036) (lf 6198808653873847435288)) (node (node (lf 103914386137229) (lf 7453331372673524531236) (lf 103914386137229) (lf 103914386137229)) (lf 59929625468941) (lf 1135043461647171776) (lf 123155772080156)) (node (node (lf 57727112241161) (lf 7674728343549600366652) (lf 57727112241161) (lf 57727112241161)) (lf 9003002017000365523092) (lf 3490145) (lf 105564793733166))) (node (node (node (lf 13356032135) (lf 765702099425329160) (lf 13356032135) (lf 13356032135)) (lf 12684927125) (lf 7852564517) (lf 6420169578360718196752)) (node (node (lf 10537345173) (lf 8707773006888699510796) (lf 10537345173) (lf 10537345173)) (lf 12953551008) (lf 16175145169) (lf 1134990677302935576)) (node (node (lf 2214830105) (lf 8707809048879858073636) (lf 2214830105) (lf 2214830105)) (lf 53331750395921) (lf 3490077) (lf 7084369471799921393704)) (node (node (lf 1400875) (lf 8560280145480326545468) (lf 1400875) (lf 1400875)) (lf 8120868889) (lf 3449251) (lf 1080963973643862070))) (node (node (node (lf 1155085) (lf 882808885621522440) (lf 1155085) (lf 1155085)) (lf 12282282134) (lf 15638257831) (lf 7084333429808762830864)) (node (node (lf 7896026202252887867526) (lf 882786895388934164) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 125357547602052) (lf 8121147479) (lf 9150449835259330035736)) (node (node (lf 303139) (lf 7674692304856976687146) (lf 303139) (lf 303139)) (lf 120410953392339) (lf 3359035) (lf 8265069178910537269288)) (node (node (lf 59926403964941) (lf 8707773038774536716358) (lf 59926403964941) (lf 59926403964941)) (lf 68725987057741) (lf 1008913529116033048) (lf 9150512907644345892928)))) (node (node (node (node (lf 1335435) (lf 136355548954736) (lf 1335435) (lf 1335435)) (lf 7583686701) (lf 843877) (lf 1597516)) (node (node (lf 5435957261) (lf 8560054939110678544396) (lf 5435957261) (lf 5435957261)) (lf 103366643826842) (lf 7315742763) (lf 123154966773776)) (node (node (lf 14698111123) (lf 6936723459416915230756) (lf 14698111123) (lf 14698111123)) (lf 42336231399437) (lf 1139544861982818492) (lf 7600815248872875294748)) (node (node (lf 6715398561535624495238) (lf 945863679390810168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7852433429) (lf 3490127) (lf 15033172012))) (node (node (node (lf 13221601413) (lf 738667307118723080) (lf 13221601413) (lf 13221601413)) (lf 1466419) (lf 1990851) (lf 5756068777307456864272)) (node (node (lf 14161436819) (lf 9002857861673805905932) (lf 14161436819) (lf 14161436819)) (lf 12685107357) (lf 138554371817700) (lf 8855139800492854706200)) (node (node (lf 8117414157133615939732) (lf 8560136017098110894116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 114912858300615) (lf 3178761) (lf 9150593952646429409308)) (node (node (lf 57728185999397) (lf 9002893916859104002108) (lf 57728185999397) (lf 57728185999397)) (lf 118211661586583) (lf 3195235) (lf 116559910174766))) (node (node (node (lf 9740061028098951421958) (lf 1044925280483049480) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 103366039732372) (lf 15638241477) (lf 7084306408210998558736)) (node (node (lf 14295408773) (lf 8707908114877520871436) (lf 14295408773) (lf 14295408773)) (lf 680003) (lf 7718199347) (lf 8264925054926368129048)) (node (node (lf 6509830169) (lf 7231970444888118886438) (lf 6509830169) (lf 6509830169)) (lf 12396716473473078755344) (lf 3227941) (lf 8264979106917989695528)) (node (node (lf 129205167022219) (lf 9003074060844199149628) (lf 129205167022219) (lf 129205167022219)) (lf 104576584825608357357895706) (lf 3391869) (lf 12482871354))) (node (node (node (lf 702640716170477700) (lf 6272559594774731063308) (lf 702640716170477700) (lf 702640716170477700)) (lf 31339772715033) (lf 13282160193960349040680) (lf 9297942718657935556624)) (node (node (lf 3825410069) (lf 945837291111645204) (lf 3825410069) (lf 3825410069)) (lf 1035945575865442498) (lf 8121131113) (lf 123155503644696)) (node (node (lf 1400995) (lf 8707746001783609655338) (lf 1400995) (lf 1400995)) (lf 133605361344659) (lf 3350935) (lf 9298239969427482083368)) (node (node (lf 4094009357) (lf 8707854105766852788298) (lf 4094009357) (lf 4094009357)) (lf 139103322218715) (lf 963877533110681628) (lf 9298276011418640646208)))) (node (node (node (node (lf 1089541) (lf 1080987063388209228) (lf 1089541) (lf 1089541)) (lf 7583686673) (lf 1892581) (lf 15033983072)) (node (node (lf 87970662170764) (lf 882782497342423052) (lf 87970662170764) (lf 87970662170764)) (lf 35738222026797) (lf 129758144315562) (lf 1080943082922934288)) (node (node (lf 51129237020685) (lf 6936741473815424745508) (lf 51129237020685) (lf 51129237020685)) (lf 51132727140421) (lf 2072801) (lf 9150341751067296202780)) (node (node (lf 8486322024707295297670) (lf 1098986069003108408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 64327135043605) (lf 3162451) (lf 123151745384492))) (node (node (node (lf 1105927) (lf 1062926485121237000) (lf 1105927) (lf 1105927)) (lf 16308986035) (lf 7315726437) (lf 7084234350616960499728)) (node (node (lf 83418980732527781374738436) (lf 7748515293456293724172) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16980091037) (lf 62129722695761) (lf 92369177608216)) (node (node (lf 221199) (lf 8560172045895129923620) (lf 221199) (lf 221199)) (lf 113813011087502) (lf 3326217) (lf 1080956277062205480)) (node (node (lf 7046766601) (lf 8117477222917199183932) (lf 7046766601) (lf 7046766601)) (lf 6510272597) (lf 3342697) (lf 9150666020136072118318))) (node (node (node (lf 10403029131) (lf 1044926379994693640) (lf 10403029131) (lf 10403029131)) (lf 134153036398740) (lf 15906676901) (lf 783705503087034384)) (node (node (lf 10268893319) (lf 6936714443421567451156) (lf 10268893319) (lf 10268893319)) (lf 1728707) (lf 2007157) (lf 7084369463003828371480)) (node (node (lf 10805813393) (lf 846770192461004842) (lf 10805813393) (lf 10805813393)) (lf 131956429430990) (lf 3162407) (lf 8855301938875533361192)) (node (node (lf 1053944578863022218) (lf 7748542345840383574084) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 120960977617098) (lf 3408255) (lf 113262583201856))) (node (node (node (lf 85771370446980) (lf 738667308461096972) (lf 85771370446980) (lf 85771370446980)) (lf 66524816023593) (lf 132506789404841) (lf 8855256889685120040976)) (node (node (lf 87971199107220) (lf 1098959680723943444) (lf 87971199107220) (lf 87971199107220)) (lf 50033081294923) (lf 16712114409) (lf 1008889885857775640)) (node (node (lf 10773348921001831055364) (lf 846774590507515954) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 6241820755) (lf 3178821) (lf 12214255660)) (node (lf 59926403915789) (lf 139103322218709) (lf 864783498371137576) (lf 16107044940))))))
set_option maxRecDepth 524288 in
private def p15847 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa24295856f105e175425387350a15299e004801300fd299624184d094c704440a64a61894e140c1f4850a94bf023c19e4a5d80c2296e24d81dc94970d0c1a786928927292c09144918922107c2494195811a06541074a5986de0eea410c5030a151cd639a873707e6208239ac3f107de1cd252bc0ed077929563cf820e94a7023c1074a51822204da527ca2f121a2922526c5510245292e2a785728bb7042428285db02452926047820c948b14cc2c04a418292028a51dc55d05cd1b1603a8a30821f0424362410d821a043c00e46c585521b1250ec5330aa927ee0ae810293d70fc4163474f82121b162828288819b118417840c5819a031400e42ed806e0bb22aec55d0b11175e0b285d70bbd1ae61f283e306de10222efc165013d177601980788bb7142c2a8c5510bb517660a285d7829603f22d9c5b3058d174e23882fa87af140c1eb45d1810e08322bdc57b058d173608481228b93018c03f45358a6a16122d9c50b0b8616aa271c44d09c516c64768077011608222d3c2890aeb15d42d945a58066287220dc4410835014616880508afb1bbc36240c180460302209c2210e9d103618e89ea8603009c52242778d7209da17ac2d1147505fe0b7817e858f102c209426585a60bd20c5c2c704c905c60b8818a85ab0b541804263858e098a0c0c16f03010b0e16189fa859b0b0c16642e585a20b92171c2d105c50ba616882e886d70b5c1b542f385a60bca1ebc40d07ad0cd620783348aeb15f42ba454f8b62153a2cbc5b10b2d15de2d885a48ac715dc2b1455d8aee157229fc5770a7d15162d385448b8717642eb45718bb215c22b7c5dd0add15962ee85648b6f170c2e4456b8b8615aa2cdc5cd0b35150e2e685428b33174c2cc45b58ba216d22cfc5d10b3d14662ef8518883b16dc20e45b58b6a1072144c2c505110db616b836c921f0e5448749fd85b227f2519c2dd146528d616e8a34816f137405b45af85ba16ba4eec2dd13b928ae1698a2a80770b6401d4a1b85b2286a508c3fd07c107660bb81d883bb05dc0ee41db82ee076a176c2d905d90bc616c82f085d70b64175430b85ba0c2a182c2dd060906760ba819c833305d40cc419f82ea067a0efc17703bd065e0ba819685f70b6c17d42f985b60be217bc2db05ed0c1e16e830686130b74184437985be0de24d1c2dd13450bf616d82fc93d3117c51b490d82ee29023e4c0371421173e01782e68acf173c2b345cb82ca028a271c4e305ce161c2e542fd809e11c417e479f811a022c00e47618096040a173c2d105cd1d56070826c8e9f088c112868c8ddf0e0c1cb8393120d1b7e043820e82330464041814c8aa315f42a846bd82ca03ea247c46f091d1ae636f86ef0d7a09d435c46ef850209ec3a746df850609e413f86de891711bc24546e388c61e7a362c90d070a27a213bc2770d8909f616f82d9075909de13b827d04e61d5213bc76104ee1f22362c6e30d8a09c4377447988ce010c23c80550b7b16f429ec5a70a79291e0ba846f0331290624e806b03bd05860b082ce9133226444a81e7116922660fc81e3113128160fb8a0491ab0f241e38812919b03e407a88789183233452088c1062a2352520c8cd14820c4c4614a4588860b9a521c17304da067a520c319119b233c46683291175218643080f511cd27ae18d831713d523260a380fc8b0f169c2c348238282051c08145498b4e15222a5c5890aee152a3cfc03d01010dee23888c8820b05b40c340c181ea0e5c06040a5814a129c2548822814b1e7c25287a8814302940a280a0820304040a18104816f02dc1bd4051804e0b940288a3f8a72160251ec459010128ee01382e49473116451bc035010128d603183049467044c08783049463039c00e810d029915362ec854c9417059c4f8c0e3020527960b58187810e028a040c173030d01f603e800b0101066e0ba819a93bb018c18348c982ea282a45ec8c913ca22f44ee48c991920c5c18a88d0919327c419688c8917b0c7418a88bc945f023c19d45af80c60c222bdc57b0b6216ba516c033015a0072177c0e102ce040a01dc03b05dd04ee043816b013d04e609c8141027505fe222817e945711ac02282f4945305940814a2782fa289602985550a73174c29c4a23826201fa510c16f02fd287e0108327012a01c207fc15d01fd287603b8125025605322e0c5830b9a17022acc0ed04d9006600c800b05dd151e07683ba8187030c2ac85c30a8d286e01b82ee943328640fa81f3107d286641b81fb10b123b603080768b770b7424e806b060d02be476825111fd02b605780ad0299157e2dd855e942f0b6422e82ee8b2b038407d45918b4e16422c5c5d10b2914c6298858a942b162c2ddc5d10b71168e071814c8a6b14d42d145338a6616ea20dc479083613822c6c5330b19284e16c846305dd284616c845705dd283e16c82ee897317442af40e781ce03ac00e44b58972108425a4a0d81d2039400e40dd81be037400e43e182260f82505c04f033928262b785dd0ba9281e0fa81f303c22262502c1fb03ca25ca4d1c10f02260c224caca0513460cb44ca4a05863a0c5c4ce417d82de05f2121c1750856090c0cf4a0382220a5a4ffca0313fe0d4e3fe83530d21280e3ff8a0190220d3c34c49ff869a0d144024047808e012c0a649fd806e0bc2487c381071a243a4fdc15b0599) (ReplayFast.packedGroup 6 0x1e600a800d013a04b403c4a4b80920532522c19304dd28ee0af8085029926fe11582330f0917b6044814c8bd717ac2f6843a935b26b41948315137d26b64d8831913590ff624e806b07fa0c2226dc4db09d9284e03081de93fb139c280412382a6048a061c02d01862882493c12f0bb9235650e8a20904b08340cf44b9897214da2c9c06103b9128e29f859288eb128c23a480f805211140f981b502f920162348041035e05c23edc49b03bd0f5618b82e482ff06dc0bf40ab87aa02aa38bc41f0e2d1c1622e8a1a807b00f450946fd86860d24380454b8dfa0d3438240bf8a9602fa05bc2df016d1f1e2c085330b1214fc233804308ee08ac02947a982ea05cc0e345d3809e174a3d0c2b9052d1aee52284768d4b06fc35d46a38d461a923c1c04502e11dd623682f88ee7126c25b476f893612ca3b6c499060d1d8627084a508e91d6e02d831d00e11aa60dc86a885e7119c02182f28eaf108420f833705f2004c18344d7802a01fa174c53505d102ae05584d706d91d4e25c81708e9f0054006807a8e830e54173473983fe05f239ac467098a11da2c5c215044e1ec22a0c46708ed0b562a0858b05a91b063608a208e4b1f0c13d87e88e430e7c173471f812201ea38dc453099612ca38cc02705ce28fc02946c380621b0a38bc429096d1c5600480808b87076c2e181d88e2710a42574711885212ca366c49913b91b1e02180548d8728ec51046c18ab6161c17246bb898211da358c429060d1abe0dc817e8d5300940bf46a387920f4435146a58d4a192c1e386a888f3110427b84788c7718ec13a863e8bb703d402a45d581ea13dc37d4347949620141a386968b8b11c4027819e8b8710a4009819e8b5312642d74181806211440c045a7866e16ea0c0ca3b030115e61ec85ae88c31184175457188c20e944fe456f893212ba2b2c7f504f61f1a2abc35b0145150e34782150f65146601e846305e113d62a18556898f01840ec448b88ce010c132440f88da0bea19ec35b0679102e2b2857885c700c417182c58aba05f2144c17702ea082a141c5050a1506562308a1a81fb126c25740e381c603f20a7c167059d020e04180850039041e15881d10e9d0296043820d029e041c29585210a5a02920a7c10702d6149c29580870276018410786b1029e14b416787710566077c210849b146e122c2634157927206cc43a414f820e05ac293852b010e04ec030820f0d62073c290814f0a5a0b3c14e82bb056617540ef8429084210cc24d8a3709160a242058195098e1d5c0ab8772829f103c0a784f482af1414162871b0ea61dbc3a784f102ad053e083816b0a4e14ac043813b00c2083c358806f0a5a0b3c15d82b30baa077c2108a3709160a0c38d8757029e0aa41f9876c85070a0c43544f5820e1ac4290852d0ee608943d4440f820e103c29682250d99103e08386b10a5a1b020abc571081e1462083c16b0a4e055c29580870276018410786b1039e1484167829d05760acc0ef8429086627941a0810709ea15bc3b0840a8adf169c36384a70d8513d6083813b00c21ac40b58087041e0b3c15981df085210cc4f283410a4e14ac15d829d02ae073c29084f50816012c51444f58b4e15bc25384f50d6d15be112870e89eb054c4f584a70b5215bc373410782760184358816b010e083c16782b303be149c2958421091628dc24d8107098f1dd44354107820e054c0b582cf0566149c0ab86b1027601bc29084c70d8e1aec1f882a8898f04ec03086b102d6021c10782cf0566077c214843305762354205449388a20b9a205c7a50b2a0672083c13b00c21ac40b58087041e0b3c15981df0a4e14ac210848b146e126c48682bb053a055c20581cf0a42124c2ed87750e421c4c388871d0d5e0b1428281070b8a0a24263871709ea146625d8518898f05ac16782bb0d6214ac38e89e506820a2426384bb0e2d0a26159890d057605ac043813b00c2083c358833f00fe0dec0198594820f14142b885c30512142c530810707ce0f8c38c45db935224a40da871489271c7c39242a98552176a0abc52b07a2203c0ab813b0d62073c03787a70e6a1ce438f82b10e820894249473982d61e8238fc739044a1c7a39ac7a70e6a0f44407815702d604ec037872507e21e843c1875a8e6b14ac1e8880f0e6a1eac25588248f071e0c154872489271ce43ed83f10e9e04242494775837a06c44a8475b8f06176c39247418e821d6c38f877507e2129c2ed486b90d606fc0d9892690d721ac0da8850945b283400e823b04d927de11e8296901f149c290880e93c3039c1de48d5801201fa407c3d110351e96030817714591b3e21084888d9321b407a88fc814b203c05287a48d6305ac29382cf0276018429582bb010e083c0c882b303be108403f8489006a07322d3c6c90d621b3c084815313d614142d3456f8ade1d3a06dc27b01b613c40c5483183f607d443f481f914e07cc494480f814a20c4255881e901b20344d484fb13f1203627b84fd13551bce37b88d5101916ce37986fa8a07140c2d946f593c2203c1e886f493c30f141e386fa816b230420689e1065a27da059c0b501660532419c16b059d202e1b783b88fb30cfc1af47a7857605823d0c2b3059d1cde1e6880a8de70f2c3794735894e12943d045d5810e0834290883305661f6428282bb0e6e04243d3829d039e)) (q (ReplayFast.packedGroup 6 0x2d646080b5081a0cbc19589e289cb139412e4679840a239a31dc3470d2115ee2bd863b050209ec33c457b8d1e192c139868081e303c42d9857b079e201a351c0f10d45042e157810a8dbb1b9413a86dc8e1320b441587090e1520ae1e883c910551c261e287088d4b119c3524789804a289a370c6e104ea1bb22b2c7890ac903a60748a2c95530ef43794aa78bda0d7a549ca570de51de60a187788deb2784379c6f50de527864bd89e09483050c55f481d8fd20f443f243f38c46187c1e2861a87db0fcc1f6881c941311245424a0780be01740a6423184622a4a024c04905f119c63388215155104a602f8128940b281c42c492180d20532475c0dd1586007246dc12500fd204e2e5814b14511cde3a286d48bff0504520457b8e6e204a1a1c7e506861f722b9c5ff1262078c490454f941e0ec21d7ca1b075d0a0e19987de820f0fc408382830ae607ec2a7857a8da72ab410a82270da50a0e158810714120a0a338caa70ce1226646d81e711c520c60f388968fe71fcc11386a6903f207c0fc81e312cd207e4af81e7131d18160f3891e8b57281444c454d9062207a0c5c1f503c223aa09ec2450399048e0a982c70b5a16ac2b3854d031604f409146038c0a180c21d4ac9879a1e42563c515096d2b163cd879107961e5a561c0c701f52b060ba81730389086e10d8784957f052c0514abd82220adc11c8296957705d40bc826a94fb08fc14b4911938629f44da490b92220e044854ab98f261e6c1e08790956f06340e54ab581a60402535c78504e61dfa4bdc2df05b60ee226ec17905be137421d486b878e1e4a094c12900fd209e53581bb10d51dee559821312f5086e10d877a8aa315444134ab392f60854342421b8436198a4bdc7af044e19c23dec7bd04261faa2a8c1f512f504862a8812092f725ec0f0894a9563057c03f434386861f7a3a2c2130dd108463a2822104221eba3a2c74504261d7242fc1b50346217a557c7970f1e0d0c3c642198f0a08643bd4919837e06ac0d98918940f078443242cd940e0b32556c639042618fa555c2390ab12aa633882110cb12a9e1118744954b010c24584a38946014a54ec2bd096908c654e82308ceb085c11586749547085c115866c951f148425a4a4d84561a5a3e8c649044e1bb23c4c28104e61f423bec51f096917360c681c68af7054c15285cc858715ec16146698f2e1b2c1e8879a8cbf162c32f86690efa1e2210ec75f043a1e624f5c6f904521ba24cac04311ab16f42a048a3932a229c44f831511451e0e46a854089d303b4137446589d21192329c0310ca5102e32b840a88d711ac3c1482f88aa097a205c40b0f31208615981da845f206411787988e7f027c54780a08ca70b144f544f589ea05f2085c10b149a2082116c4130ca61cfc1168668905b20bc38683c7105916463f481718452205a022c46b008a16440b84aa18516096a54dc7e70f9609cc37c4a87845208ac34449ab845208ac34748a983ce2472446c66f101a13dc0fd88a48f7f1efc10a86aa909b0914136466f915207ec4d5458b8b1608a411582170cdd1a36025819c8cbb06ec0d4884c859b0b34446465795361a3232ac06300f5089632e822b042e089432a4413950e104c114822b0cad1ec64a581fb11111d7e3d88229042e1eba254c4a70952200a3a1c75f0452085c11287428f732a843b482110f712a8610b82250e892a7e05288189053279440cca9f15411c1e383870d10520f3441747b18f72084c3f344ab903212ac3ff475f8f621d7c109874a90af013c0cd41ad909a06b442b4aa18ed208843f34a3f947e016254fc22504521d72446c92303ca223254ec2250456196254dc22b04521a1254cc07b0413022c1044805857601f22afc469100a157c23b484f83ce213a166c1fb03ce21f20aac1550599209e4a581e712411c1e413870b07961c1a413c3d1079e209a54bc149041d197654b865d042219ca54bc21504461d2a54ac649042a1b62549c76904461a62346c699044e1f9a2d9c7370b65162e2c5868d042619ca3d8c22104221ec2543ca8708261972548c15f06be028a547c16d06bd2a360708a2895170c5417a49bf80be049c03f440b937e198a118c73d0462198a166c0db08160b32515c0990e3108be3c2822f0e7916462b08591145508260308208951304c41d847798296027a2dec5bd00a508763c2821d0ef519ae0218a848cc308cc335465f8cbe087c10e86608cbf1de4119865e8eb715143ad4a85804e2a12543c22704461d7a39dc7990f3a12943c646538e76198411786528e7708c4119873a950b014c51f82f4950706ec42c477d84361df2540c8af062a22aa53fc08702be028a53ec317116929ee030807a94f305040a4809e8973009c02088050972014a53bc15f02651aee35d82e494eb29d40fc81f7111929d644081fb127129ce0af809e845b08b43c44a71916207ec4e443d580560f52352c43f0d49140e1f48502948b0e4c534473980521ce2016c02d1441173e22185ce8e6f0f4439b49eb88a229c2074c0e914890c060a989ea82d305a44f842d185a20c0219ec089067929c601882e494df07c40f089708bff07c40f0896e8bfb17fc10982190bf917fe2ff82110c0129b622182f494d721ac0d881bd10ad29a622682e694c30f64184412d87f604b21f0c06100ba0832096c36f07c1) (ReplayFast.packedGroup 6 0x9f6084861e82170f141e385f0821314a430b897b0c3614940a883ff06fa04241e0806f07ce188431382e9094a042c13e43c18a4a25ec30d861d07ea05461e086228217054408543df878e179a1e6c411086e1094219842d0bd218a41e685ea86d30d7c1b382db81120cfa13ec52d0c25042608483690c3d0426315861705b612841b483b305b20b7c1df83c707e6179c30c88c90212145451241098bea054c1f38627080e0f7c1e9860f021202ec13e43df855e27b216dc2d905b60b7c1ef88c513b20c7445c88be87bf0b6c16f89db13de0c5c46983b5118d0da630b852906d2188428f84a50c4d0da64f3862b0a520b7c1b4851f1176276c30c83170d850da64f3862b0a52109421989ef095e14541ef861d0c32276416e82df06d20e4c4fa49e78a520b6416e83ff117610540f548b9876a22e24ecc2d905b60b7416f89d8918b0cb418a88c493b70b6416d82df13ce0ed44ed48cb93e6179a462c2db05ba0b7c46283b5119518ae4bd861a85d30ba430c45ef81a6095a2f4c5ef0c560f1c2f445ef877e0f0c2f748c981aa09f6273827c82670574464813287830f0430c49ef85b60b7416f89ee93e70f0c30c49ef93e60ed44f749df85b20b7c2738a2493b3277c1da89d885d310042fa40ab8062114418982e90155289606983ac9443044414942e388a20b8a508c2df05b227e606983a893db149c309451788922a2a1fbc4eb0a2d0f7e1fb83de8c1f0b7416f860f023618724f1c2d905be03541d449ab85b20b7c27383a687bf0b7416f83de826f051c0a181368a07056c1518502934b1964113875c927f1344490c52906c1103620684089233116c48245838b060d52489c52d06cd242e1ad84d08e8f0f143a342c588a20b12482c43b093608323b0c49b0ba11a8652985bb0415138e1ca84468403138c1008941087e24fa162c031058919860a2820c858b0b1417345b38b661a844d58660872f0e5c480839312090e5e1ca8397136d1d5e1288a888d870e0446946b1864600ac17245c784a214022d0c409080e0f641d64475893611d2038c05b00e1163e1f0807a8b1b18ec26844e187c201fa23ac7db03b60194107444788a21b0a20ec08906b60cea19cc49b14250c16070868c85a70a740f88a7484cb0cdc238406780ce0ce41824007876a119c16984f70706134c2238007000a09942c785310b1a16dc2dc841d08ea138217cc757066e283c004800b0d620be2223c4d308ce111c1da84f706d616842cf85330b8e1d821b6c59f06d9236619882f28e1b0f641bc4703831a083a37fc15f026d1bf62b2870c8a97152c38586ff068a1c0a2a5c6fd0a951abe0ec806512410e2e1c586ae91ab235c27c88d8919f10d421384b6918710bc213848891830f9412c48bd8892110c22689f8917710cc21284ae8d9f10a4367485f94ae07bc2744269847609a23adc75b0ab521764858395070a279a01cc0391479215e26584b4905b024c187401988420062245c3b509151fe6269836c8adf11742b74117822e02e23f8c1ef011e11c21fcc11302c60fe409b43a5874a11823e6c24b052d1eae22a8488860710ec18183e28f47116c25b43e5884e10e4276411b82360f923c5c4b30c77147425b459d80ba018c19d44d780a614fc2ce41b7836e00b21a5c09909ad0b0e0ad82c2868f18ec1a387fd06961fe23c3c35d02090ede1db85ec8ea30d6c043820f08e3013c2384741808e067a238c47105f11ce6009808b033a083a389c32b14d901263ba846d0092013c107459b88de06722c1c59b0b051bbe22984888d570d9c527468986ee284202cc3b7009a0bea02bc3a305e1000602c800100ad199624881c508de1222215c42b091108ce33286ef0466089c3d146658cca1a22350c6ab044e1eaa332c6a104521992377c787150e1fc22d9c78b13561fd21eac41f0e250cd6236848c83fb06cc0fe430f8086130421f81bf11a909fe0a2820e827f04fc19a427980461d02138c44307a9080622885b283ff009c52241fd88961ce20f7c47110ad07b63a881ed04f209fc3e141ed8f9a09c43f441eb917a07bc1908327061e22ea0f4c1e903da07aa0f7c1ef06220c8c4f141ef91860c3446741ed840207b40fe887c83d707bc44081eb112907be0ff81ee8afb15f437783950702244a415c45309651b0622880310d81020622f8080900f021c04f476b874214623a8c75d0ed609d43a847d3814229e43bc8aa68f63010c2ba41ef83de080448f47298ef228a237bc92b062e24ba372c0dd0d7906b648c885f03591abe47788ff070e23da2d9c44908862542271c445089611444f644b9804e138a0d7c1af09710e2e1c5839f071226921c5c99f0716265a26bc1a50b6506e600684d6834f06e44398853034e21720dcc1b9126e06bc48b41b9834a06e44ad468f948217fc05185ed00911a063b58767078a1d92335c76b0ece0f4435f4653889219aa2d9c0410aeb00945128a208abb0bd40138a3e8a1721d44e98939136a009c536855d0d5d11963d881f511a207cc3d842a5816e096a150c18508c90a7e14f872b0f0a0a943e9429f853e0aac1508780853f1c8c14f87288a0b05cc0c1801c89e30ae414c41e9916a25cc0f489388603003c00b807e84c71144329412189e2098a078c5b301e21bda084c50502120484285410f860215d4087440d94b2101a163c3ef058d))) (q (q (ReplayFast.packedGroup 6 0x1ac12081d7083a20cc06281f103ee297444384190596084426481c708e2221414184cd1111075e06281d70a3612d20ebc2411066031452e849b03ee106416581f104c2075c25942618f66085c3fa42418482148c28e82410a56031424d8a5d03ee106416581f10a86132444584f90f46223a120c0c5093629740fb81f10832162c2908527096206dc0ebc45308b6222c27c888e818b03140c9c4790ce10316169806103b2164c214841903e207e4541806b059611f406280911066071442c8193001200cc0cf88e304c203cc142856d0a7a00020c9c1f903e2251c16982cb024a02140c9804f00960cfc4a281d714c601fa0ebc09d02ca252c19987ef0f8a09ec3754125802e00740cf811504820a5a062c4a905a601840ec8593085207e40f88419002e071442c84a5018a1b4c07988e30bba00cc0928297008e075c3a040c5895601dc06e811101fe011c06244ab801200cc2ca819e894b0b4c03081d90b2610a40fc81f10282050c0a282970b4a238c07986d302ba23b400484a489530b4c03081d90b2610a40b082cf11da050400481c5052e129611c819e88fb148c23e85270b1511f6291847b90661d7a20cc41903e2078c0fc81f7123a24a452e887e88f320cc108443b883206c40dd8852883324940f081f503e6257c4c78a5d11390b5633d869b04ea1a120ebc24103ae0072077c5270a561242058c0b101dd025e2b286e10df900b6227802c80b707cc02d407183e601c202dc0710832016a038c097005213d4038405b812e016c16a8071805201c21e3c7650ece0f1c35f43c58f361e4c1e2879687d30fc41f4872c8873045400e443781e606ec2ae44358a660e12212c52109e20a7a1f3ca3b14cd0e8e0c284b687231c1405042fd82be021c212809e8383031c068815482ef0594043814c8273074c106401188ba004208fc33705f902ee4c7825513ae13e4124898109aa00f44da83930971015e220872080ab240c43a89bd00aa14dc29f85390a6216242aa81771272015c4e880bb136a122c3b589cc817721d4221827880af21d402a853f0b1202ec45a8057136a0e6c2e7405780aa14e42aa8177127200d429b85310382008c0798463091611e44e6805713ad02ee1f3887500aa14fc2c485370a62070401180f3017601bc08f8713027226d40808391091611e435a89cd0746275a02ac043038203cc01180548867275c1cf8446885f1cec25484aa885b027412b442b885603e407a88dc8857214407b8840884f133c21584ec82331af40b280d1023209a2212c07500e603740ae8087029a04340c7820e86ab0ccc02184d706a9106e145823910490b0e15782c2882314cc2a044018366111a1c0c53f07010fd653e81d0834b009402081a500a90fce3238645078a192a1f7c46f09190fb6218842309650fae22e84b287cb121c28081cd04aa04021efc5cd031a060c072830287af09443e643cd87de0b0a0eec5850b0216dc299841a809b0134525406b80d612740ee42c98592084411380870cb10f065178470877f010c04c85bd0e690ede22e846d0992122428d856e83fb07cc04980250eb607f21d4c033074f017c46d411b93ba046a055c3eb097602aa1c2c47d082e11ea1c0c0230bb50046008890486ff004448c43038022295217fc01106050b7e00886c4821b0044086429380221412074c01101d109a600888ea810700440414259802228b2062c0110189095e00887a4843f004451841e98022283206ec01101b9039e00880e6803b004400e41d1802210ea0dbc6750f7d0146224805082f30edc3ba4177888a06da06fc0df14510396072826882ab004410183450f3d04261398154802f0d1400b817302ea14840e285fc81ab17f41a24017868a035400b81d1021205dc46781e912e5005e0bc80d5002e0d14109860c83d305dc0b980d502120d140e881f5123d05e60f4817902ee0a4c088830083d3042416f80d48213189406a801702f205dc15682b105fe28842f940d58872109c21a842f0c05005e419817302f2096412b852707ca03541c0852d0a56087c2138017086a05dc00784b100ee0e140f482b106fe04221c2c6090bca0f44303421f8bc214ac31a821f068904260bc817705620a9c30881090bf10e060bc81730a4217bc460437f8bc60f442fd43458512182a17fc6010c2a0a9c30642e98c0a24e216fc17302ee0b6416ec88103ca247a16cc1e103e6225213ec27d07020e14477427d91ee0e544cb425382c6100409a424d80221b920a8c0890aad04fe40a83ed0e5d02fe01780bf05cd042e4d689c3136a0c4c4e84109856a288206cc0870e0502ae2cb8577068a0bfc09f83d680370adc528401192f6006c00885250c3d004630d801102a20424508401b8c36004408482d905be0efc1e2801b13f218b200dc61b077e0ba4008c109086e1094219842d021609f42f5862f002214944f18631079e18a2008c109021609f4317852d0c2610cc2168425086e17ac16c82dd05be17dc008837d074e0ea44d5863109d60954129824d050218cc1578983130a25fc4c5892501562622008c27d0bee10cc2168425086e17ac084801b05b2004416f862901b202f4487890906fe241a13ec10904fa26ac465427d8bce0f24311410b82120f3430d89ab021504264bd861b02120f7c13e410992f604241f9861b04fa0efc174c9df0c31) (ReplayFast.packedGroup 6 0x14a41a3415788a6126c2784021802229d416e849b0042114c26483970815008600882dd018a220453a849b0042055c49541a5899a12ca010c853012624dc0df8021034a24b2010c44305c200840218053150a14dc37b853111b216ea0d2c203034a24c422182e1012606fc0c4849b0b4e24bc37b82710aba16242c085630a66196c0c6867d03e212f425984b508b6141c0ee893a83e308d40848384834b110c04981bf098a0c8c358855d0b0214cc2cc838507a20d5a0abc45d0f1504ae2dd86f6818716ec23c4011818a069436f80c5034a030c0fa81f103c200444b981f3116a0a04048845110ea055c0ff82d308de021c3a8804f085a04ac27f87aa83ff055c04380a302be018414841a5818607d40f881e1002225cc0f988b5018a080c0ff8a5312ba068c3e489b5006221d402489bd08d601142b0853d0b0e06941e1849283ff081c237815703fe1f244da844706fa01f4012812b09fe1154213851d091107fe1038157139207fc25589b483ff1b04186831f00fa270c4e88025093a16bc48689a307fa04ac1fd829709fe115426d40c3818a030c36f801103ea07c4061895d018a274c0f0897303e622d410184ab136a21d40d7c161045606ba061c22303ea07c40f0801112e6031410389d3088a06d40f988b500c2005c0ff89b5006e099c04e807f023a286c176842106fa284c0888047085a007448180a70185099e01b8ab1014507fe10389d3036a07fc13342c980660b220ffc09d00c20a4403a81ff059310b41d38046852301fc01981fe84cf081c4e981b500c22724051815f05220c3418f807f13862744019849d0af2240c13389cc85230b8428542678712111a111c1f503e200440f988b503c225cc25589b5018a081c4e981b500fa00940ffc4e3120504ae2198902804b01842d2812b0096095a008c011099200920ebc1a705921d720d3c22104461a120bfc45b158d051e22d863a804b0094266801081831f841138694804b0b640a38061018a004425e849b03e2080c28e80250dbe12ec25b843d08b6069c06081d712ae157c43740c190e6256c1a589c6804b0044062851d05b2051c25e849b03e212dc21e845b08ba141406088731366271c4ea8025013205fc2d483d30d820c7c4e7857913960e1c26982e7145615fc002836c82ff21cc01289c7136627041e0830d06aa26ea060c51d093612dc22e820700c2141422d843d0a4605fc4d7886f136e02640ff80a302be01fc01980c083ff13dc34d417f8a3a126c25b845d040e0184282845b03ae028c0af817f00fd075e53d817f80660e4a0aec15d0b45051e00884c9002214740f881f3116600440f881f305b2126c0a388ab113a00c40da84bd096e116c45b84f902fe28741c2414788ba12da016c1ff09ee10d42c0401185b2126c06281d7010e083c27a80110e0a0b6419c80c503ae021c048849b03e213b404e84b30a0a107c22d8147031e10b4133886f136e2404016855b0a7a03d4000426783e20a4212ec80904521f820a3c25d028e1a34133829689db03140eb83ed839a20a2008c2d9093620ac008437f88de13b2008c0c503ae021c10781f103e622cc0da80c503ae021c00b8515032220f425a850707da00441bf88ab03ba22da28ac4b50a422062060c901005a156c2ba8549000a0302148c1a1072509760308a63029a01fc148803304b914160da81b310e5075e0eb840a89af135c1b244f588a613c623784b109db146c24443978a4212c21c9c397088d09fe13f82ce83bb13dc1c981dd03fd0b660f081f1018a292416c86cd12da13b42e8820b08e214ac4b584f114de132c2b983330d26089c3ef44f1897a1c144b4803108a206d43c144ed818a17440628a4906c615cc275c9ff09af14b420544d58ec212ca25dc03700f512e63e4892a895f114c3b782dc895700dc53d44a9833e1d040888a66894b078c0fc892288fb107c214858c88f324bc199892c88770ac43f5424388861aea09fc243027d0b7616e81e303ee21f21f4c93703ee222a0b0c04108d206fc013844302c10a063e489b484870fa43de41d78a562a3a0b0c55f08ee08542de40c5818a10ec0eb806b05020244121892f10a611f452e893902c211e40e287c912560c54252841d08e2194c49644a588f60a0223cc479050111f60eb824314ea296c00580c511020a04419806b142e1bdc20cc7dd04261ed2121c281106602440eb806b018a10ec0fa824314ba21d40b08211038a1f244da84510ebe107423882d38f6226f2121c1f303ea0a0441981d7018a22d405081610486132c0e28742850b0734108428388a61dba140c1d7018a19c40e681c508de090c141828114e90a0e121846f03ea07cc45a82818b2610843bd852b0a4e1222121c46f002e296c24d8453002601a40ed81d104860a5a120c4f9116d04962c98061085204940ec41d78482031448f81e71272214c0c981cd03ae20cc3af84cb1482121c20c8a2901f21d14130c7af0daa0a043dd41d78482031448f81e703ae24e2120c0c503c207d44b98161048220cc264875e848303140f081f512e6075e0b08193038a11bc3bd852b038f149c3774161839a064a062c1611066071c062875f090e0732062c1e303e203140fc892303ae132422987110911075e0e681c788f205860b0852b08320b2c559416183ee078c0f880c510fa162c0b0807c818b)) (q (ReplayFast.packedGroup 6 0x1544e9402b81da281c12c4025800200840fd88b31156227445784c1062a1c043f682730f9d008643a89d3131e26d445a89c301760c5c22184371205007e0a681e90e81004601a8087146e107c21083e10ba201fc0ef80c30096298a002c1d5002e06141fa4001818a001452980210056007c11a80010956004410184d70a56069c07181c9009200940fc89171256214c496846b0ac2161c28b85bb125d0096000802b018a001452984d70a56038c010801f046a07240248523034e12ac00882031236250442c802700822514022846b0ac214f43638053044e0f243f4400580ae007c0628021000208d41038025025600442558051125624e4224852b034e01f408e800510a504b634882270fb9015e00081570259014600f8011018a008411a8207000200ac255802502560144267805681c7069c4d2405783f214ac28e8279023a051a028c00103fe00aa000c0c5010e083c00f80c5004200ac0438235000202fc095835b0b761d44048801100ae214c49c892d125e008c021830f126e1f24495831501ea014202bc01f018a00840158087046a000405f812b0ea212f4048801103f221644a28023099e015a061c19d021a07a40a6405792a206fc4ca843d14360802000c0210056027406280870122007c11a801100ae1f2441988190342063c12b812b018624944298939125603cc0118449000210dc29f831506521624497893505ce12742bc83891265030e00f823500420314015809d010e20cc40c818f04ae04ac00881f910b2030c0218929128a0b2c07985d301c61ba2061c0210056007c00881f910b2015c3e48941004e11bc04e80c5010e024411a88190342063c0298257125214ec09582cb01e615ac143825f09e61eaa02bc0210056027406280870122007c11a80610022005c02b8853127224dc0df84c10ed2063c12b812b00460c3c49682650ba624bc16f807f0ffe00dc18a892a80af03140528021005602740628087003e08d400b88190322063c12b8057016200dc03a8279053e075415081d1047e1392058c087031e0634030801700fe0bf408682df029a174c058833f052e243202bc0210056007c00881f910b208d4062809d010e20640c782570256008c4a881bf012211c44a28aa506be015c03a851f04f1015e00f823500420314015809d010e01840088017003a02cc1da894e80570574010801f046a018400880c500ae294c0618163041e134429581d700921474532847f026e00ac429847901321a4a0b1c2230189057600f8011126207e44a540c3818a1b7c02bc01f0022031402b85230a56147406181a7026e214c49880990d361a1432c818d0cf609d4492413783f221644a5809903e1030e0628a7f003e024402b851d0a56134425e8021002209e442989391262030c25c84490642160c17a40c3803e08d4008833108e2030a02bc057026e055e23780c50042007c11a8207004a102c293882f091104de02b812d839a08c202bc01f046a031410389e50b9629fc133801f0022031440c818d00ae24e4498892509862a6a02bc819031a07e40d28279125208a4374837f090a1c9200fc0570992015c00f80c50506082a02bc01f018a072402b80a98a561b7c0eb820e80af007c06286df0461007e062801f00ae132c0ab8a490ba20d8a02bc01f099a015c25a408f896a0d9c1b1807b00fa058c2018a49011e00cc09b8a630671015e2908270803f007c264801f018a055c52485730ba213aa00fc0210e0a004406284ed097a0f8400f8853125624c449b80270132110c0df83bf125a11c41988a4f145e29240ee81d50b520c7c3c581f307a624d422d80330af224ec46f8933073e29a405485350ff1007e00880210e0a13b406285290a460f8428e852b04f229fc0d381f308fa002400f8033025a297c1a38573127a21544a4894311c2126c22187c70f16015c22d894c825b0bec2388a4f145e023c08885a902ba04b40784281804e110c1df427984f210ec3954279855a0aac399426787da0312015c49d061600ac1ee849d121a00ac26e8296846b004425282e8828f08044a0814710b107ce03d8a7f00fd06f6013804103e5051e4a881bf000902fe04e82c8800b0e5407a8279017e162400283808257004447181f911bd046e34f82290d0d009603080250bb900ae030849d121a046c18540218022099c53a828109960fa406282dd093600840a3802b111e11043a8888508ce220425e8091040604ac0d0847710fe16fc1658563046904ae0088267050200ac53a84cb07d22204295887f037a0b2c3ae402b8022099c53a828109960fa406282dd093600840a38751097a02440fb892d127611040158a17003e214c0df8994805700441338a750502132c1f480c500421d440fb892d08ce0d6c29584bd05ba24ac095802b0fba08841214281818a0084043801114ea0b741078157027609c60e6881884cf028401041a58e620aac3f34021802229d401084c90349088e52984ea83e7014c5428537082e1d4a0d2c01114ea12bc010c01114ea0b7401081f703e6126c111888308ba0692111c011004207dc4458a7505ba07cc41b81bf093607fc25e8147005a223a0ffc913081507ce008802103ee222c44484c5106e026434c851d0a5607c634e82ad0d0907762c18a6c8043004401080c514a629d40ee84cd09ad0776529893109d6) (ReplayFast.packedGroup 6 0x1b402480518002006c0e181831531012e000801b0386012c028852b08fe1dec0c180170416083c1818065026d0146025801b0522197c29083d5038d012e02580010036070c050883309961b7c3af404b8002006c0e1804b00a214ac23f808f0ef5012e02587050002006c0e180170dbe29740248487099611fc52085ff07ce02c420e8001003617fc52083e71066070c0c1841904e202ec03f805d140e172c0b68261042604641a18958817720cc000801b038601cc4fd829301ca0082058c183030a018c24c85a90b920a4c0e88689096d012e000801b0386012c028847f025a023e0c180170412082c09b830280a3000400d81c303060144036c13f0cbd0146104808f03e5012e000801b0386060c4198049090e132c2ff8a410dbe29740f18705002e045420c815f13f6028c0a880830d9a039401082648093000400d81c30dbe11ea012c26709fa13ec4ea402184c2084c156401b804a01243bd80250036012c2d5806b00920004167852b00ae072c02a85270282050c0ab81b7028e07ec01e80208097012400d80250002060c0c280170ef614b43d3814f0a420b3c29580570962149c0a0814501fa0a6424c81b7034e014403680e9046a07fc04981a48093006c0128001030620cc02580490b5601ac000875f0a3a09e401e80530831012600d80a10002060c50b804b1066024401281a10ebe012425e835b0162069c064810b02c204cc0ee84710175042e45581e512d1032645981e512e102ee45681e512d502c60c28138809729e400b8a7304e629da024c01b106600943af8a790002061413c8139084900fe03082408037006c012815c803720cc04880b1019200940008183030a068400b875f09a2147448583411436026c04e835d0092017c1d3812900fe006c519810d02260764085803f0ff6088c10087dd0fae1ff44018a090a05012600081850162286c06480250306005c0e584710096011c09282230402207c05d804903ce1124095843711d102ee00081850162286c064811d0176148c095880081630094058815d8ef604fe3d3807c816302c44198025099a1d7a08dc7e104261eda08cc213040a0d0c4b740b1906600940008183002e17fc3af81cb016220cc012870501921d7c00081cb02360cf436680170a46147429485ff1482068409f83e7080e046435c86f2827f0f8c09f8871139e27144d882811371032606481ca823717142e98471009e15642ce823b05250326012812d023600040fc81e3004a06140d08091106603243af8a1b013a0d6c25e851d08e209e4039815d0b2607642148abd09510576432897712fa25e4099c0270886265208dc025023604b63bd80578f4e14842958056823720cc012875f099a032208ac42504f103260008833004a1d7c0c180170bfe147413c80b180e6057c074847d0e8100960b1802514a61b7c49f8001007a000401280b10dbe09fc529816306c6046c35081ea8163005c36f81830e9e0c0a012c163000206840c8818f016216ac1038115121a0324012852b007a134425e81f100a600840fd88b31156009c1218467115a1d440964025800200f40b180b1000203242d582070322063c08a890d00aa0634012840b029e149c01081fb1166130440b86f904f61f2a010c001004222d2012c1630162000406485ab040e06440c78115121a063404880a50bbe0092064c00102c602c42d582070322063c08a8055031a0b2c06485230a3a14ac0ae8255039204cc14f40c98002058c05885ab040e06440c78115121a07e40fb80c903fe0cec27588d08193029404f815f053d02c60c7800102c6060c1f080b10a4614a400b807b09a21d4404e82690de902c600083e1030602c42e8807a816300041f0818300f600040c1818f07c20a4c27080c9031e005c086820714fe057c37f80b1082a2a420b1c163002e00040c2820f0416052423a8183060608f424d81d682c70a4400081630306005c0c6818f054e0aac1068145011609a4028852b0a460ac62bd8227055b1c9437442ab8002061424d8291099a1632153c16305431334050429180020a4429082cf01fa1982148c2910ba2195a148c001030a1dba0b1c18307c2058c143c6df00f5058e1f08191031e058c14985d10e9d0a0e3ac874b0e3a1dc4083877684e70324041427193062614186898684cf264427b898c84cb258c4b0830d12c908d611a82170c7209ec3364241852627dc0ec42358ca21a0c35386ad020e19ca02bc057046a08543e082b10e4d08d632882b10d59088e43a81e710c508064b481e7136907c643a81fb107906be01a85b082c306bc10b81608237046c113822b0fd907764a981e51121075e3d084b6834f218c0f2883c8043069c01041c983ae1bc437d82a70db905760ae81c883af07e40fb887b01e620fa0e4c7d5054e1fda07ec45f01f9069e0fd809310e9069604c88b08273126c31d4115827204541494163826e0a4a0aec1f903ee23520abc24b07ae09b42e1405580aa07e40fb88a6828f0904459405180a2078c0fb8892826f1f6c08ac115000904ae0f38969062a25b208ec81f0002095405d81e712e213e44ba40bb90ea02ec4e940c5818a08a43e840c58c7e08ac3764097812e08ac2bd40578456085c32782b10ced015644e81fb131d014e48881fb1501014644e81e512bd012e031830700fe10a4519801e8093)))) (q (q (q (ReplayFast.packedGroup 6 0x9b4010409780020ae409e81cd0746126c14d405d800204f453381b9039a00d414989bf00c20a6a02cc52b058100ae02c802b00ba004400082bd096a14b404b8225027a149c3aa85590161025e00082b302d61de4357884d059901f6551807c80b300ac02e801100020af415984b5012e08940d081cd00d6072c12885c50b86016401e802309fa171c0db409780ba00ac0b580a10ef229e42f6852d06bd020e54a822b042e18e203ec67f042a1eb202cc0591062235a02cc1e503f625f2015c05d0002201402e80590a4e05ac00082bb0a5a2aec53381b900fa00d412282590056020c13580630146174c3ec407d80b200440e6885f012d016602c803d00f9025e02e852d00020aec15982bd002207344138283042e1d343a3874880b3000402c880500b90166000807d006a01740b5825102e6004415d8527049e299c0dc807f0a5a020c0318a0701460d7c19f85c5039628dc20f805905f60eb450580f080fb073400887b880db057c09a405d80221d7a028c0370842283a01fc86103ce1b2200dca0503ea213a00bc09d01360532008c0110036005c2e88050802f006c11880a5012d004600880170276006c2958230802f004400b807d0576000200bc0a50023006c0718011012e005c294852309a2006c043890b0ea2177c2dd8a9304ee153437188a300b9004604b851d000203f4008803f01c205dc4fd807c807f00040308017012e147407e801100da01bc28e85290a4613441a0801b00020a7404386df013a00fc0c485a303da1a0411087e30fca1f0c3f4872b0fd613bc1f881228023006c04b801701c6006c291852909a2080c1a286df013a0044413866a807f080c1a2812700ea00fa04bc01b1031005e0008511096a14ac00b806d8036038a00bc7170002005c00d86df00da0c140bb406d893612dc22f8827096a1e1c291801b0cd501ae12781cc8037000400d806b041a01b40e6818304a214a40358a49041611c4106808b04060d1428086f480d7006c295801b0a3a01aa03bc129000101ae00d8001039a148c094807680470454035866f073e008a03bc01b012e073410183450002093c0c1825107be01dc53d82b1024901de0e58207031e0944127852909a21d4405d82c100ee03c205dc18304060d140e986f480d7045408c866f004607ec226806a812f07340c2877280ef080c1a28a7302be01d41f0813114260074210810a8037073400d80770002093c0c187a704a2174410681490116176428080c50b6603ec1e7823300f6094a03bc01b0176073410183450002093c0c1825107be1744106808b0bb201dc04b8527024a04340fd81e710ee226c41c85d5112d025e10685d90ba2025a035c9a1133a21b403589a88037006c00081cd0253093c0804119822a19bc44f839f02310436280880d0df6032607c80f7109102a646680f71069006e0648001039a0944280852d014a006a011c867132626744cd889f004620b200dc01b01520f445268810819300040648203068a07341ef8183049e02ec086810100020afc4768251049e025e2808097024903ee06280fb0b65043600081cd0396081c10183450306093c08685df07c20932086c001039a03240c28183021a283c128824f0a260ec2092c88d0df6047608e81fb0d910476466883a8233227c452883b114222f4035411590f207ec47e410d8192146c28f80f0819300040e681cb0322063c10380c908160614122824f04060d140868a79013e1de4539816d058207540e981d1052602e41b98377080904360c183e1144503262058001039a072c10382510192027c0b685010a5d032600081cd0396063c1018345030a060c12783e10526093406485c7000103f614780fc81930004128824f0a9e0322085c0b3075d0326103800104a2093c28c80f102da02cc06440fd824e0b0207dc3d1009102be05780e981d20e6c1ce899e81d326641cf89a6815f02bc47780e5873223e205dc0bb153a000205dc0bb0ba2102a064c57d04b902ee0e6845f0edd02c6384822b0d460fca054c64104561be2047c36513fe1192035c04305a21c642c0822b082101a60c5889880cb0f2c11940498fe608a4024405393d60f443f282291021012e20d825a809308ac345401b8d3608ac40b4017851e01a43ed40018002006c0c940018002006c00b8049009602a2028c52b01c5012e22c8523091d005e00d80170152012200bc0510096000400d86e3009214ac00b85ab01c6242c2dd805300bb1d8c11087dc802f000400d80490096134400b803507c201ec04e801080a3012c0288a530092134436f892080a3012428e852b00a1015601a858e80a3006c000801701c609e40438a7302be0042025c01b0326000400d845f009214ac07187610c75012600d8a9f046100fe06e817680370124295803f0ef6012c02885ab0002006c02a803f0092121c29581c30306005c1078303028a019404680e504d20ac2028c03f009214ac3bd8051007f012400d803f00af133c050403f8036012c01f881f0092133c02480010036070c36f84870a56060c00b8a4104de00842e586bd018e020a01fc0490002006c0e186df099e29042ff83e7007d0126025800100360614024805d0b56023c32f806b0a5a0b3c02b8527028a1224236833f13fe0d94538408f8002006c0e1804904fe102a036c1450296070407d405d8092) (ReplayFast.packedGroup 6 0x660d0805302ca00642e880870bbe28dc1f0803500f900660cc8019032d01f602f807e80d3148c0298165034200040d6806900570d740154077834606cc0d8885a80eb000401540738dbe0004295821880d701cc03a801c80d313444f480a080cb295c01f40538a46014a02fc41f08421ce43468a6303bd0176000866880b300040114057819e040202ac79d055e1c8a029c001009314a4334403f8d9621ac3cb402b93e20f12011c6cb15921e5a010c0ad01660eb200fc4e708c1006e14584ff04b5006620f8714802f076c00c81d88023118c50d40018022006c00b801f0042000200fc01b003d008629380588037004426480178022008400d80170826149c24840218a56005c071801b8036149c010801e8037006c010852d003f005c205401b803e00ac00080230042005c00d82b30d56023a015c001002e2014011c023002e008402485b30042005c55a806480470084029401f8002005c00d80110386008c015820f0a42022c10581cf049e1764046814b152e294c01082bb048a0acc14980b9003e005c01f822b01a100fe32686370c8e190c31e86490692043a015c2bb035d008e0088001049e006c0e1820f0bb2008400b80c5003e005c0088001038606bc15f852e8037008400b865f0a4e005c010865f0022006c01181c502ce0bbc41180be804701dc00dc01b002e0084041805d0042005c041801b0002093c00f401b802e00840db80170042197c00880010036020c0b3810105de208c127806e8037005c00880010046070c058892700c2006c07c802a8047005c010865f0002071401f8035004500fe00b8021000207141278245007e09ac13d807c804314a429580550002004401080570202093c243854d038a063455a801705aa030411387e907961f9202bc0550002015c00f824f00bb01ac50c40558042005c00083e1124e040401080550002005c1f089270162015e00b86e9044e190202ac01700aa008200fc01f02390086295877b002f008402e813b00ae005c40c40578042015a02ec017002203bc10840218022008400b80ee80430084043801701aa0044000805d02be01cc0938075041e11bc02380c280bb008400b80110002206436f846f14ce06742678a410a3a02ba010c211002f0084295852700ba04ec00b801100021b3c02c8001049e01a202ec01700420044000824f00ba071423780a501010176010852d02d6005c00080a5048e004412785270de6156402e805f00df02fc0e2405d80220084293852b118600042968017014a093c0e28001048e00cc37985590b8a278200bc0210a5a005a00fc0a903f6032200bc01f0042005c02e406990420b3202ec16b0fa5007e2958020802f040401080a5004214b4290816b0a5600440008ac1002e0714237805d00e6049c15a8075096a131c00f8069013602242a5855080bb005c010852d0a4214ac0378001096a02c4159805d0196085c36b86db0da2054c1f884a70551005e00080210022116415d80350a5a14ac293801701360044244846d00fe0d7c031833e802f000401082bb006a05ac520801681a31c1c1b887088197017410b86b280430084394802102ca0004065824f038a03440c7808704ae1742068c02100020044065824f038a11bc04040cb8202008205fc46f0e8102ee068826881032a340b288230e82071202cc6ef0a220f52010c0590022114c01084d50101016602c80110042020405d8a190a9a03e44f540bb810e070c529873e80b3016429280110102021c01080cb06be292452980bf038602ea065c0110102008453f81b914ce032c4f58a7f016200cc27040cb8386082414940bb816227aa02cc0810dbe17440438059017e00440c881c300420004367848914261154550405980b20202058c42b03ea032436440af84da025e11c82c0810300843af4069803600ac079806880b30414010805380a61642010c5290022015c010847f090e000456081c500b2057c03a8073024e054402387750de6057c52b821f010e067a02cc00100b2015c01080010a520044243848308fe071437982b714ce0c04555819f010e174427081d5083600cc0e8825b09b2133c52083ba808b032c00e40218a5202c400884cb00ae1f2424381c30dbe1cdc000824f006a09440d080af01020ecc2748021012e04c403f806110c2079c40e89551342084c02240b18022121c02b8a4108fe02c455440978002093c14e83b1012d02c62ff8a4107ce00d4347815f0eea167403f40af8f920d6c3ba8a670eae03c2040c011090e1bca02bc057002101ae07c854c80bb1adc37386d90e16041c387402b8056259c0f08928805707d4454402391da018415a81d8802f281c03f4011805614ac00b80110ef5005e015805d02be054400880010a560adc04080170ef21abc166824f007a03fc1088001059a0944122824f005600440d081cb0a4611c4011401780560204268805d000214ac008829d00e601d40938131025e005c035817304a200f40f480dd0a4600843ab8097815e046a040c02b0542000402e82bf02be00440398075024e1c5c4678097048a02040e5801f029602145214097805614ac035c01105090176015852b00ba0044108405d800200ac02e80598a3a016202ec001039601ac09e801100560684159805d01421de453c835b08e2025c0e68251007a148c2eb80238046)) (q (ReplayFast.packedGroup 6 0xe422803111de03bc01b88fb006223bc0bd81b30006113c22580c711fa03ac479805b06620ccc4788471038a13240474003836600dc47d8001006223bc021807111e223cc1db800311f900de01888ef068211cc0454031806200dc26288fa806f2114170806111ba00dc43c8323017d00de03088dd006e23f442282e10002017a030c03711fa211403f80cf00f20184472802914ba026433c81bc80ff00044228879012a0d040508662806f130c018c03111fa0c8403b4031800200c4473803710f22974422806100fe237405382628063000401840a791ba0b84186831f11e623e424c857902fe0e2c0c04031814e237401b887905c200c447e884500bf01fc13182c5061a0c7c47988f9093215e413e4031814e23740188321092e017a053c03710f201dc03cc03506420c3447e88f308be02ba01bc32300ed004626f88fd108a23dc06380c111e2004446e8079002223740b782f911e61254176837d11ee134c16b8037087e167c2da846911ca174c1d9836b014e03b2060c0c10a62122a060c5b90d49001e00380c6811701dc04588fd11ea23ec192832711f221e42b880c1018d03be01e88dc811723ec47a8099037e00f41c881cd0cb1010602084490116019438c40bf800202fc47740e181c223ca039c44905ca0194173400d86ce01cc47a400780ee0c741968327065e23cc47788f511f2003417c88f7000e23c2060c47309be019e280847309ee23d425f84a109a2205a032c06506fa0304477832d062a0ca4190887911e623e447a806704f9030623080c680cb0df426f8065070623dc1c788f9001a23cc18e82ed10f101961be88ef071601941968315064221e4479806711e9024e04981fd018223cc47882f900ee0c9c47a40d585460f3203fc1b303762372014c0d5108a06ac4724003812a112c01487890ab6000c03f40d38092006200ac03d002901ee03d85d0819b00dc3e480cd0a0101be24f84dc8093000424380490202121c069806f0a5203c2037c00100de034e000848701a60122037c48700de05a456240af893202bc32a40ed812e0f8400e40eb899214342b740e9865e01da072c32900ed038e266850f0969038618a807681bf0cb403b408d863201da021c04301190376217885c816b02d403b40d785e6010c25140d5837606a442140d187e20b0a045c0410115033e0e18a38811706ac50440158076097a006c01507420bc4005800d011502b61d082ec80f7004c03d405f8892017a026c04d0159026e04d8013043901ee03d876e80f3154c35440678af20f64218806706f201e405940c388b2030a063c0c71095032e22181bf05e628542a040c9866e1b32063c10111fe03e400086ca818b12641f540c383860fba060c043000206cc3c440bf8366098a023c491091e011a046c00101321e2203fc545143d01ee22f8453039a0062030c45f051227a401a807b00fe0ce424d806105720a1c0c78191011a074203dc03507c212d4009807a80ff00d42e8874f00fd00e601c835e80b3009402c406f890e01ba014c02902f902ee3be83668173009437940b181621e32051c16d01120d6405140b785fe02da058c799069a1e5a02bc79b0efe1e1408486ca809f0004334802580ae0092019c0010f210096394816502060064080803301c2208c01284e1009d00963948019158204040b280df0176009400981c3049e08240a7821c80df000455c40258032208c08081cd0492093c12a814f0a02004c05880250fd205c43cd404f80de073200ec175009e0072058c297053d02be00984b2815b05e42074005800a0a62046c23f011902a607b80f9108d01ce0398a0106a20d3434b40978ba6151c2e2407f82aa0832039c3530ffd017e02f84ac808f006404b80470a56004c0c1807f018e01cc04dc0010435025e0e2801880ff0404023405584f2015203bc0010f19011e294804680d329ac365406581d223bc07288fe80bf170417240478032072c243805c807f0ffc1fb402f805e0f1a00cc019007e14b4117403f8a520062011c86901ea23d200cc023003100e600983608047008c080803f0152008c0808039005e11bc4118047007e149c1168523007f008c080800101a62b12011c03f0002017428084e7004500fe01f80010cd2148c03f403f800200fc33485270a461cf402f802f14721164246846d077a1de4116405f800219a401f85230106146c2378097013612340328069155603b422b87f11492293c509890d06ce29cc3c6840d016900be02f80770cb9009e013802f108902a62808255104d011606b804481370dec34683bc812f217c0cb81ef01d60ef2047c4570669023614a829703a610e2036c11307f601b2045ca6108621c32042c3bd007d015602a8784810710a4210848c8103097c04b825a80ff114c24684291055016e188805a80e30c44038407d813610b2039c289060500561ec83a108420c2400a842306f1001e220800680a7102420383db075900ae3cd878504ea1dfa009c05302ca0004009802b1026014a009c05307ca004a034c47108da13a417b401380260066000873c802706840298165003201cc23780130b2a011c1d48a78808f0c140b2804702ee066a02fc07710a206ac48a40138032148c02981650342166c5238009002602142e885df00fe017c247401980a605940348827003203842ca824904d9) (ReplayFast.packedGroup 5 0xc00680190dbe063c14480a107c20114004400d8002004c05840038032021c2e886df031e000c006816d00b1003612b809e800700cc00c852701b20094000800d0e4602f40348002801b00640438a73019a057c04386df031e0a24539806b016600cc03d801301b9002e000801901b21dfa004c0a90045001e06980110a4a115c507800b06ce00e4003808f01060fbc16d830905d60d9c012803d101600ba003c01106ce149c24080390112115c3e4800d0dbe29cc27f8a0f001200f401d851b000e0052006c01109020d9c01c84570f92003400b84ff0a4e146c175803d00760eac007806d0549003e175803b0756283c007803d002a0b0412d823f051a02da00bc01106ce149c24080390112115c5078009007a00ec3e483a5038a29cc0cf851b01010036008836708ae0bac240801b007a00ec3e4801f04b600741d084dd001a0be43bc83bc801b115c00f801505d600f401d800d002e127a00ec03d0772025c0e2401b90ae132c28d8011807a115c332400d84b6006c03783aa800f012c1604003801a00744778003074a031a001c02711fa00a446e844b003a23bc42280030f92024c43c4003804e23f4006800311ea007447788fb000e21e405680108053007401e88ee804f009c006400791f6003400e88ef074a001a00ec00d003a23f4013c00301c623d200ec0190052037c43c81cd003a018c070401d81c2037c43c803500521ea40d08027108a23ec03985810a66000c47a81cb09821a944788337023e007451a80e7005a0dd408b824b018d00a6422807700ca100446e84590052030c0e18523008d00a64228077062a23cc06f887900ca100446e803500c62394014871f00810036018803d001a21e447c88ef065601da018c00d10f223e446e8001006223ec0da803711de0cac1c682e2806f003443c88f9008623740068879006223ec40785530a6223e450b807700160c6c01b88f28063003443c88f9000623d402888fd099600c403b831b018a23ca018c84511ba003443c803111f10146006887901d223e2021c0e911f900de422800311ea0be43b688d911e100c605f832b11dd003600688ef11f2000c47a803100ee0c4c47980c90d9a12644788331006e1c6c47d4037908a000c47a8027037e032c06b84bd012202ea018c8f9001a23bc07288fc801b23e400688f30e0a023447e400d801a01442d7400d800623d43e488fb11f20bb40ca8705018e23f4284801106de140427b881b0a3a147c05c800c800700c4477803700061f2443c4037806223bc021845d006d010e47d800310f200c4477834111fa01dc19288f90ae2019c0634037800621e40188a1b11dd))) (q (q (ReplayFast.packedGroup 3 0x1e0038722801705640ad86668013062409040038006026a003c79d0f2e03443c24003800e000400186df0312006406c807b004a148400486cb0f36015c14e803f079e00ca004c04f000f146c001c0a50006013c00380030016006436f818f0312174406c8025002600040b681050146201c3cd87990f3a015c03e878f01b60a7402a80770ad20fe40558794800f000400340038002000c003c0250d95000e292800300321b7c0c785d1010e0a240038187100e27f412b801309fe1f2401083b1075a01ac2d08053009a0da2003c009013a000c0af81430dbe174403d89fd000e009400080850ba6169c20680b48013) (ReplayFast.packedGroup 2 0x1dc1a782c70b5a159c0048717000a0732004c0010efe026c02484d10a46280c01c802b0f3608dc0048a52801f01dc0078049001a026c55b80010a461e1401587970f3a03543c0400f801a026c0008341149e2aba003c049001a026c2918ab7000200ac003400d8a5a0034293805c801b14b40b3852700e9)) (q (ReplayFast.packedGroup 1 0xa000c00500020062002c00d0815000628e852900020014331879700ee0d3c0034005801e044415b8049001a026c55b80010f0a198c3cb879d0016) (ReplayFast.packedGroup 0 0x1001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15847 : (runProg 6 (evenMask 217) (s15847,get4 s15847 0) p15847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h68 h86 h88 h90 h92 h100 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s15847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5759 u36 36) u100 100) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1096,Z2387,(R Z4270 u86 86)⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z6906,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,Z1413,Z2682,Z4836⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z7118,(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,Z1894,(R (R (R Z3121 u92 92) u108 108) u123 123),(R Z5026 u102 102)⟩,⟨⟨(R Z889 u26 26),Z7586,(R Z889 u26 26),(R Z889 u26 26)⟩,(R u44 Z2138 44),Z3633,(R (R (R Z5353 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5812 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u24 Z1193 24),(R u113 Z2526 113),(R (R Z4580 u36 36) u100 100)⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z6973 u92 92),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,Z1503,Z2753,Z4886⟩,⟨⟨Z694,Z7195,Z694,Z694⟩,Z1936,(R u128 (R u127 Z3294 127) 128),Z5072⟩,⟨⟨Z970,(R Z7658 u92 92),Z970,Z970⟩,Z2167,Z3699,(R (R Z5388 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6731 u68 68),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1273,(R u49 Z2543 49),(R (R Z4741 u36 36) u100 100)⟩,⟨⟨(R Z483 u26 26),Z6997,(R Z483 u26 26),(R Z483 u26 26)⟩,(R Z1550 u86 86),(R u24 Z2872 24),Z4933⟩,⟨⟨(R u79 Z742 79),Z7255,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2030,Z3372,(R Z5206 u86 86)⟩,⟨⟨Z990,Z7709,Z990,Z990⟩,(R u44 Z2245 44),Z3813,Z5507⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6781 u68 68) u92 92),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1341,(R u113 Z2575 113),(R Z4788 u86 86)⟩,⟨⟨(R u79 Z544 79),Z7046,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1712,Z2986,Z4988⟩,⟨⟨(R u79 Z787 79),(R Z7424 u92 92),(R u79 Z787 79),(R u79 Z787 79)⟩,(R (R Z2078 u100 100) u102 102),Z3505,Z5266⟩,⟨⟨(R u24 Z1077 24),Z7744,(R u24 Z1077 24),(R u24 Z1077 24)⟩,(R (R Z2344 u111 111) u125 125),Z4046,(R (R Z5710 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5771 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1176 u88 88) u95 95),(R Z2400 u102 102),(R Z4306 u86 86)⟩,⟨⟨(R u79 Z335 79),Z6910,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1471,(R Z2694 u100 100),Z4852⟩,⟨⟨(R u15 Z621 15),Z7133,(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z1922 u102 102),Z3194,Z5044⟩,⟨⟨Z917,(R Z7637 u92 92),Z917,Z917⟩,Z2145,Z3641,(R Z5370 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5850,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u24 Z1197 24),(R u113 Z2530 113),Z4652⟩,⟨⟨(R u1 Z415 1),(R Z6981 u92 92),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1510,Z2769,Z4899⟩,⟨⟨Z706,(R Z7236 u92 92),Z706,Z706⟩,Z1941,(R u128 (R u127 Z3298 127) 128),(R (R Z5128 u36 36) u100 100)⟩,⟨⟨(R u24 Z975 24),(R Z7685 u92 92),(R u24 Z975 24),(R u24 Z975 24)⟩,(R Z2184 u108 108),Z3758,(R Z5414 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6746 u68 68),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u90 Z1322 90),(R u49 Z2547 49),Z4748⟩,⟨⟨(R u90 Z491 90),Z7009,(R u90 Z491 90),(R u90 Z491 90)⟩,Z1606,(R u128 Z2896 128),(R Z4940 u86 86)⟩,⟨⟨(R u79 Z748 79),Z7275,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2038,Z3418,Z5218⟩,⟨⟨(R (R Z1019 u68 68) u88 88),Z7716,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,(R u44 Z2252 44),Z3847,Z5606⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6822 u68 68) u92 92),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1388 u92 92) u95 95),(R u49 Z2598 49),(R Z4796 u86 86)⟩,⟨⟨(R u79 Z555 79),Z7071,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1737,(R u90 Z3009 90),(R (R Z5002 u36 36) u100 100)⟩,⟨⟨(R u79 Z791 79),Z7434,(R u79 Z791 79),(R u79 Z791 79)⟩,Z2084,Z3578,(R (R Z5274 u36 36) u100 100)⟩,⟨⟨Z1082,Z7758,Z1082,Z1082⟩,Z2351,Z4096,(R (R Z5715 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5783 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u24 Z1183 24),Z2454,Z4498⟩,⟨⟨Z353,Z6921,Z353,Z353⟩,Z1490,(R Z2698 u100 100),(R (R (R Z4859 u36 36) u100 100) u102 102)⟩,⟨⟨(R u79 Z647 79),Z7161,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1928,(R u128 Z3218 128),(R Z5057 u86 86)⟩,⟨⟨Z950,(R Z7642 u92 92),Z950,Z950⟩,(R u44 Z2149 44),Z3649,(R (R (R Z5375 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5870,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u24 Z1201 24),(R u113 Z2534 113),Z4688⟩,⟨⟨(R u65 Z446 65),Z6985,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1520,(R Z2801 u86 86),(R Z4905 u86 86)⟩,⟨⟨Z717,Z7241,Z717,Z717⟩,Z1977,Z3318,(R (R Z5154 u36 36) u100 100)⟩,⟨⟨(R u24 Z981 24),Z7693,(R u24 Z981 24),(R u24 Z981 24)⟩,(R Z2188 u108 108),Z3763,Z5461⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z6752 u68 68) u92 92),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u90 Z1332 90),(R u49 Z2551 49),Z4765⟩,⟨⟨(R u90 Z499 90),Z7020,(R u90 Z499 90),(R u90 Z499 90)⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z2908 u88 88) u119 119),Z4954⟩,⟨⟨(R u15 Z761 15),Z7290,(R u15 Z761 15),(R u15 Z761 15)⟩,Z2046,Z3458,(R (R Z5237 u36 36) u100 100)⟩,⟨⟨Z1025,Z7728,Z1025,Z1025⟩,(R u44 Z2261 44),Z3866,Z5650⟩⟩,⟨⟨⟨Z270,(R Z6835 u68 68),Z270,Z270⟩,Z1399,(R u113 Z2636 113),(R (R Z4803 u36 36) u100 100)⟩,⟨⟨Z565,(R Z7109 u92 92),Z565,Z565⟩,(R Z1763 u102 102),(R u63 Z3025 63),Z5011⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7441,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2113,Z3591,Z5307⟩,⟨⟨(R u24 Z1087 24),Z7801,(R u24 Z1087 24),(R u24 Z1087 24)⟩,Z2364,Z4116,Z5735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5787 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u24 Z1187 24),(R u49 Z2510 49),(R (R Z4564 u36 36) u100 100)⟩,⟨⟨(R u24 Z372 24),Z6944,(R u24 Z372 24),(R u24 Z372 24)⟩,(R (R Z1497 u95 95) u125 125),(R u113 Z2732 113),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R u79 Z659 79),Z7185,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1932,(R (R u63 Z3247 63) u64 64),Z5068⟩,⟨⟨Z965,(R Z7648 u92 92),Z965,Z965⟩,Z2153,Z3690,(R (R (R Z5379 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6716 u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u90 Z1262 90),(R u113 Z2538 113),Z4736⟩,⟨⟨Z455,Z6992,Z455,Z455⟩,(R u90 Z1533 90),(R (R Z2805 u86 86) u102 102),Z4924⟩,⟨⟨Z722,Z7246,Z722,Z722⟩,Z2007,Z3352,Z5190⟩,⟨⟨Z986,Z7701,Z986,Z986⟩,(R (R (R Z2236 u108 108) u111 111) u123 123),Z3793,(R (R Z5470 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z6762 u68 68),(R Z167 u36 36),(R Z167 u36 36)⟩,(R (R u90 Z1336 90) u92 92),(R u113 Z2571 113),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨Z507,Z7036,Z507,Z507⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2946 113),Z4963⟩,⟨⟨(R u15 Z766 15),Z7346,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2065,Z3493,Z5255⟩,⟨⟨(R Z1070 u86 86),Z7733,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2326,Z3875,Z5703⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z6889 u92 92),(R Z295 u102 102),(R Z295 u102 102)⟩,Z1403,(R Z2671 u36 36),Z4827⟩,⟨⟨(R u44 Z585 44),(R Z7114 u92 92),(R u44 Z585 44),(R u44 Z585 44)⟩,(R Z1814 u100 100),Z3086,(R (R Z5018 u36 36) u100 100)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7459,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2134,Z3614,(R Z5316 u86 86)⟩,⟨⟨(R u24 Z1091 24),Z7852,(R u24 Z1091 24),(R u24 Z1091 24)⟩,Z2378,Z4174,(R (R (R Z5753 u36 36) u100 100) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5760 u36 36) u100 100) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1129,Z2390,(R (R (R Z4274 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z328 79),Z6907,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1414,Z2686,Z4846⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z7126,(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,Z1911,(R u63 Z3127 63),Z5032⟩,⟨⟨(R u90 Z904 90),(R Z7633 u92 92),(R u90 Z904 90),(R u90 Z904 90)⟩,(R u44 Z2139 44),Z3635,(R Z5361 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5813 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u24 Z1194 24),(R u113 Z2527 113),(R (R Z4584 u36 36) u100 100)⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z6974 u92 92),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,Z1504,Z2755,Z4890⟩,⟨⟨Z695,Z7200,Z695,Z695⟩,Z1937,(R u128 (R u127 Z3295 127) 128),(R (R (R Z5078 u36 36) u86 86) u100 100)⟩,⟨⟨(R u24 Z971 24),(R Z7665 u92 92),(R u24 Z971 24),(R u24 Z971 24)⟩,Z2170,Z3703,(R Z5400 u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6732 u68 68),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1274,(R u49 Z2544 49),Z4743⟩,⟨⟨(R Z484 u26 26),Z6999,(R Z484 u26 26),(R Z484 u26 26)⟩,(R u63 (R u15 Z1563 15) 63),(R u24 Z2875 24),Z4934⟩,⟨⟨(R u79 Z743 79),Z7258,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2032,Z3375,Z5211⟩,⟨⟨Z1000,Z7710,Z1000,Z1000⟩,(R u44 Z2246 44),Z3823,(R (R Z5598 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6782 u68 68),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1363,(R u113 Z2577 113),(R (R (R Z4789 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z545 79),Z7051,(R u79 Z545 79),(R u79 Z545 79)⟩,(R Z1733 u36 36),(R Z2989 u26 26),Z4989⟩,⟨⟨(R u79 Z788 79),(R Z7426 u92 92),(R u79 Z788 79),(R u79 Z788 79)⟩,(R (R Z2079 u100 100) u102 102),Z3551,(R (R (R Z5268 u36 36) u100 100) u102 102)⟩,⟨⟨(R u24 Z1078 24),Z7746,(R u24 Z1078 24),(R u24 Z1078 24)⟩,(R (R Z2345 u111 111) u125 125),Z4050,(R (R Z5711 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5772 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u63 (R u15 Z2411 15) 63),(R (R Z4330 u36 36) u100 100)⟩,⟨⟨(R u79 Z340 79),Z6914,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1478,Z2695,Z4855⟩,⟨⟨(R u15 Z622 15),Z7135,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1923,(R Z3201 u64 64),Z5051⟩,⟨⟨Z940,(R Z7639 u92 92),Z940,Z940⟩,Z2146,Z3642,(R Z5371 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5857,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u24 Z1198 24),(R u113 Z2531 113),Z4660⟩,⟨⟨(R u1 Z426 1),Z6982,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1514,Z2773,Z4901⟩,⟨⟨Z708,Z7238,Z708,Z708⟩,Z1942,(R u128 (R u127 Z3299 127) 128),(R (R Z5138 u36 36) u100 100)⟩,⟨⟨(R u24 Z976 24),(R Z7687 u92 92),(R u24 Z976 24),(R u24 Z976 24)⟩,(R Z2185 u108 108),Z3759,(R Z5415 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6747 u68 68),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u90 Z1323 90),(R u49 Z2548 49),Z4749⟩,⟨⟨(R u90 Z495 90),Z7010,(R u90 Z495 90),(R u90 Z495 90)⟩,(R u24 Z1617 24),Z2897,(R (R (R Z4942 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z751 79),Z7276,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2039,Z3420,Z5219⟩,⟨⟨(R (R (R Z1021 u68 68) u88 88) u92 92),Z7720,(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,(R u44 Z2254 44),Z3848,(R (R Z5614 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6826 u68 68) u92 92),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u49 Z2610 49),(R Z4797 u86 86)⟩,⟨⟨(R u79 Z556 79),Z7080,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1759 u100 100) u102 102),(R u90 Z3010 90),Z5004⟩,⟨⟨(R u79 Z792 79),Z7435,(R u79 Z792 79),(R u79 Z792 79)⟩,Z2107,Z3585,(R (R Z5275 u36 36) u100 100)⟩,⟨⟨Z1083,Z7764,Z1083,Z1083⟩,Z2356,Z4098,(R (R Z5716 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5784 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u24 Z1184 24),(R Z2478 u64 64),(R (R Z4516 u36 36) u100 100)⟩,⟨⟨(R u24 Z365 24),(R Z6934 u92 92),(R u24 Z365 24),(R u24 Z365 24)⟩,(R Z1494 u95 95),(R Z2699 u100 100),(R (R Z4860 u36 36) u100 100)⟩,⟨⟨(R u79 Z648 79),Z7162,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1929,(R u128 Z3219 128),Z5061⟩,⟨⟨Z951,(R Z7643 u92 92),Z951,Z951⟩,(R u44 Z2150 44),Z3651,(R (R (R Z5376 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5871,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u24 Z1202 24),(R u113 Z2535 113),Z4692⟩,⟨⟨(R u65 Z447 65),Z6989,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u90 Z1527 90),(R (R Z2802 u86 86) u102 102),Z4906⟩,⟨⟨Z718,Z7242,Z718,Z718⟩,Z1978,Z3320,(R (R Z5156 u36 36) u100 100)⟩,⟨⟨(R u24 Z982 24),Z7694,(R u24 Z982 24),(R u24 Z982 24)⟩,Z2189,Z3764,Z5462⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z6753 u68 68),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u90 Z1333 90),(R u113 Z2568 113),(R Z4768 u86 86)⟩,⟨⟨(R u90 Z501 90),Z7025,(R u90 Z501 90),(R u90 Z501 90)⟩,(R u49 (R u1 Z1675 1) 49),(R u49 Z2920 49),Z4955⟩,⟨⟨(R u15 Z762 15),Z7296,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2050,Z3488,Z5243⟩,⟨⟨Z1063,Z7730,Z1063,Z1063⟩,Z2295,Z3868,(R (R Z5653 u36 36) u100 100)⟩⟩,⟨⟨⟨Z275,(R Z6836 u68 68),Z275,Z275⟩,Z1400,Z2647,Z4810⟩,⟨⟨Z579,(R Z7110 u92 92),Z579,Z579⟩,(R Z1788 u36 36),Z3071,(R (R Z5014 u36 36) u100 100)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7442,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2119,Z3595,Z5309⟩,⟨⟨(R u24 Z1088 24),Z7806,(R u24 Z1088 24),(R u24 Z1088 24)⟩,Z2368,Z4146,Z5747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5788 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u24 Z1190 24),(R u49 Z2515 49),(R (R Z4568 u36 36) u100 100)⟩,⟨⟨Z383,Z6945,Z383,Z383⟩,(R (R Z1499 u95 95) u125 125),(R u113 Z2733 113),(R (R Z4866 u36 36) u100 100)⟩,⟨⟨(R u79 Z660 79),Z7186,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1933,(R u128 (R u127 Z3291 127) 128),Z5069⟩,⟨⟨Z966,(R Z7649 u92 92),Z966,Z966⟩,Z2154,Z3691,(R (R (R Z5380 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6719 u68 68) u92 92),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u90 Z1264 90),(R u113 Z2540 113),Z4738⟩,⟨⟨Z459,Z6993,Z459,Z459⟩,(R u90 Z1538 90),(R u63 Z2814 63),Z4925⟩,⟨⟨Z723,Z7247,Z723,Z723⟩,(R (R Z2027 u111 111) u119 119),Z3355,(R Z5197 u86 86)⟩,⟨⟨(R u24 Z987 24),Z7702,(R u24 Z987 24),(R u24 Z987 24)⟩,(R (R (R Z2238 u108 108) u111 111) u123 123),Z3794,(R (R Z5471 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6767 u68 68) u92 92),(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R u90 Z1338 90) u92 92),(R u113 Z2572 113),(R Z4775 u102 102)⟩,⟨⟨(R u15 Z518 15),Z7038,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2947 113),Z4965⟩,⟨⟨(R u15 Z768 15),Z7350,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2066,Z3495,Z5256⟩,⟨⟨(R Z1071 u86 86),Z7739,(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2328,Z3879,Z5705⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),Z6899,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,Z1404,(R Z2672 u36 36),(R (R Z4828 u36 36) u100 100)⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z7115 u92 92),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,(R Z1815 u100 100),(R u44 Z3087 44),(R (R Z5019 u36 36) u100 100)⟩,⟨⟨Z864,Z7472,Z864,Z864⟩,Z2135,Z3618,(R (R (R Z5317 u36 36) u86 86) u100 100)⟩,⟨(R u24 Z1092 24),Z2381,Z4182,(R (R (R Z5756 u36 36) u100 100) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5764 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u24 Z1130 24),Z2397,(R (R (R Z4276 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z331 79),Z6908,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1415 u26 26),Z2688,(R (R Z4849 u36 36) u100 100)⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z7127,(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,(R Z1919 u102 102),(R u63 Z3128 63),Z5033⟩,⟨⟨(R u90 Z905 90),(R Z7635 u92 92),(R u90 Z905 90),(R u90 Z905 90)⟩,(R u44 Z2140 44),Z3637,(R (R (R Z5363 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5814 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u24 Z1195 24),(R u113 Z2528 113),(R (R Z4586 u36 36) u100 100)⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R Z6979 u92 92),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,Z1508,Z2767,Z4892⟩,⟨⟨Z702,(R Z7227 u92 92),Z702,Z702⟩,Z1938,(R u128 (R u127 Z3296 127) 128),(R Z5086 u86 86)⟩,⟨⟨Z973,(R Z7677 u92 92),Z973,Z973⟩,Z2179,Z3739,(R Z5412 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6736 u68 68) u92 92),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u90 Z1319 90),(R u49 Z2545 49),Z4745⟩,⟨⟨Z486,Z7001,Z486,Z486⟩,(R u63 (R u15 Z1569 15) 63),(R u24 Z2878 24),Z4935⟩,⟨⟨(R u79 Z744 79),Z7263,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2033,Z3378,(R (R Z5212 u36 36) u100 100)⟩,⟨⟨(R (R (R Z1017 u68 68) u88 88) u92 92),Z7714,(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,(R u44 Z2248 44),Z3827,Z5600⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6791 u68 68),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1366,Z2593,(R Z4792 u86 86)⟩,⟨⟨(R u79 Z550 79),(R Z7056 u92 92),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1735 u36 36),(R u90 Z2998 90),Z4991⟩,⟨⟨(R u79 Z789 79),(R Z7427 u92 92),(R u79 Z789 79),(R u79 Z789 79)⟩,(R Z2081 u100 100),Z3572,(R (R Z5271 u36 36) u100 100)⟩,⟨⟨(R u24 Z1079 24),Z7752,(R u24 Z1079 24),(R u24 Z1079 24)⟩,(R (R Z2347 u111 111) u125 125),(R Z4058 u86 86),(R (R Z5713 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5775 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R u63 (R u15 Z2417 15) 63),Z4470⟩,⟨⟨(R u79 Z343 79),Z6915,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1479,(R Z2696 u100 100),Z4856⟩,⟨⟨(R u79 Z645 79),Z7136,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1925,(R u128 Z3214 128),Z5054⟩,⟨⟨Z948,(R Z7640 u92 92),Z948,Z948⟩,(R u44 Z2147 44),Z3644,(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5860,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u24 Z1199 24),(R u113 Z2532 113),Z4668⟩,⟨⟨(R u65 Z434 65),Z6983,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1515,Z2776,Z4902⟩,⟨⟨Z712,Z7239,Z712,Z712⟩,Z1943,(R u128 (R u127 Z3300 127) 128),(R (R Z5152 u36 36) u100 100)⟩,⟨⟨(R u24 Z977 24),Z7689,(R u24 Z977 24),(R u24 Z977 24)⟩,(R Z2186 u108 108),Z3760,Z5440⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6748 u68 68),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u90 Z1324 90),(R u49 Z2549 49),Z4750⟩,⟨⟨Z496,Z7012,Z496,Z496⟩,(R Z1629 u64 64),(R u128 Z2899 128),(R Z4948 u86 86)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z7277,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,Z2044,Z3452,Z5220⟩,⟨⟨(R (R (R Z1022 u68 68) u88 88) u92 92),Z7721,(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R (R Z1022 u68 68) u88 88) u92 92)⟩,(R u44 Z2255 44),Z3854,(R (R Z5615 u36 36) u100 100)⟩⟩,⟨⟨⟨Z244,(R (R Z6827 u68 68) u92 92),Z244,Z244⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u113 Z2623 113),Z4800⟩,⟨⟨(R u79 Z557 79),(R Z7107 u92 92),(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1760 u100 100) u102 102),Z3012,Z5009⟩,⟨⟨(R u79 Z793 79),Z7436,(R u79 Z793 79),(R u79 Z793 79)⟩,Z2108,Z3586,(R Z5281 u102 102)⟩,⟨⟨Z1085,Z7766,Z1085,Z1085⟩,Z2358,Z4100,(R Z5722 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5785 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u24 Z1185 24),(R u128 Z2494 128),Z4550⟩,⟨⟨Z366,Z6935,Z366,Z366⟩,(R (R Z1495 u95 95) u125 125),(R u49 Z2706 49),(R (R Z4861 u36 36) u100 100)⟩,⟨⟨(R u79 Z656 79),(R Z7176 u92 92),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1930,Z3220,(R (R Z5063 u36 36) u100 100)⟩,⟨⟨Z960,(R Z7644 u92 92),Z960,Z960⟩,(R u44 Z2151 44),Z3661,(R (R (R Z5377 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6713 u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u24 Z1207 24),(R u113 Z2536 113),Z4726⟩,⟨⟨(R u65 Z450 65),Z6990,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1529,(R (R Z2803 u86 86) u102 102),Z4914⟩,⟨⟨Z719,Z7244,Z719,Z719⟩,Z2001,Z3324,(R Z5163 u102 102)⟩,⟨⟨(R u24 Z983 24),Z7695,(R u24 Z983 24),(R u24 Z983 24)⟩,(R u44 Z2191 44),Z3765,(R (R (R Z5464 u36 36) u100 100) u102 102)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z6757 u68 68),(R Z165 u36 36),(R Z165 u36 36)⟩,(R u90 Z1334 90),(R u113 Z2569 113),Z4769⟩,⟨⟨(R u90 Z504 90),Z7032,(R u90 Z504 90),(R u90 Z504 90)⟩,(R u49 (R u1 Z1678 1) 49),(R u49 Z2921 49),(R (R Z4956 u36 36) u100 100)⟩,⟨⟨(R u15 Z764 15),(R Z7341 u92 92),(R u15 Z764 15),(R u15 Z764 15)⟩,(R Z2053 u36 36),Z3489,Z5245⟩,⟨⟨Z1064,Z7731,Z1064,Z1064⟩,Z2300,Z3873,Z5661⟩⟩,⟨⟨⟨Z284,(R Z6837 u68 68),Z284,Z284⟩,Z1401,(R Z2668 u36 36),Z4811⟩,⟨⟨(R u44 Z580 44),(R Z7111 u92 92),(R u44 Z580 44),(R u44 Z580 44)⟩,(R Z1789 u36 36),Z3080,(R (R Z5015 u36 36) u100 100)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7443,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2122,Z3596,Z5310⟩,⟨⟨(R u24 Z1089 24),Z7807,(R u24 Z1089 24),(R u24 Z1089 24)⟩,Z2375,(R (R Z4152 u36 36) u100 100),Z5750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5807 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u24 Z1191 24),(R u49 Z2524 49),(R (R Z4572 u36 36) u100 100)⟩,⟨⟨Z394,(R Z6971 u92 92),Z394,Z394⟩,Z1500,(R u113 Z2745 113),(R (R Z4867 u36 36) u100 100)⟩,⟨⟨Z671,(R Z7190 u92 92),Z671,Z671⟩,Z1934,(R u128 (R u127 Z3292 127) 128),Z5070⟩,⟨⟨Z967,(R Z7650 u92 92),Z967,Z967⟩,Z2155,Z3696,(R (R (R Z5381 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6720 u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u90 Z1267 90),Z2541,Z4739⟩,⟨⟨Z472,Z6994,Z472,Z472⟩,(R u90 Z1539 90),Z2859,Z4926⟩,⟨⟨(R u15 Z731 15),Z7250,(R u15 Z731 15),(R u15 Z731 15)⟩,(R (R Z2028 u111 111) u119 119),Z3357,(R (R (R Z5198 u36 36) u86 86) u100 100)⟩,⟨⟨(R u24 Z988 24),Z7703,(R u24 Z988 24),(R u24 Z988 24)⟩,(R (R (R Z2240 u108 108) u111 111) u123 123),Z3799,(R (R Z5472 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6768 u68 68),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u90 Z1339 90),(R u113 Z2573 113),Z4781⟩,⟨⟨(R u79 Z539 79),(R Z7041 u92 92),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2958 113),Z4979⟩,⟨⟨(R u79 Z785 79),Z7351,(R u79 Z785 79),(R u79 Z785 79)⟩,Z2076,Z3496,(R (R Z5258 u36 36) u100 100)⟩,⟨⟨(R Z1072 u86 86),Z7741,(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2339,Z3881,(R (R (R Z5708 u36 36) u100 100) u102 102)⟩⟩,⟨⟨⟨(R (R Z297 u86 86) u102 102),Z6902,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,Z1411,(R Z2673 u36 36),(R Z4829 u102 102)⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z7116 u92 92),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,Z1817,(R u44 Z3091 44),(R Z5021 u102 102)⟩,⟨⟨Z887,Z7486,Z887,Z887⟩,Z2136,Z3620,(R Z5324 u86 86)⟩,⟨Z1094,Z2384,(R Z4190 u86 86),(R (R (R Z5757 u36 36) u100 100) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5770 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1167,(R Z2398 u102 102),(R Z4298 u86 86)⟩,⟨⟨(R u79 Z334 79),Z6909,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1420 u26 26),Z2691,(R Z4850 u102 102)⟩,⟨⟨Z618,Z7131,Z618,Z618⟩,(R Z1920 u102 102),Z3177,Z5039⟩,⟨⟨(R Z913 u86 86),(R Z7636 u92 92),(R Z913 u86 86),(R Z913 u86 86)⟩,Z2144,Z3639,(R Z5366 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5847,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u24 Z1196 24),(R u113 Z2529 113),(R (R Z4588 u36 36) u100 100)⟩,⟨⟨Z406,(R Z6980 u92 92),Z406,Z406⟩,Z1509,Z2768,Z4898⟩,⟨⟨Z705,(R Z7235 u92 92),Z705,Z705⟩,Z1940,(R u128 (R u127 Z3297 127) 128),Z5099⟩,⟨⟨Z974,(R Z7684 u92 92),Z974,Z974⟩,(R Z2183 u108 108),Z3756,(R Z5413 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6741 u68 68),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u90 Z1320 90),(R u49 Z2546 49),Z4747⟩,⟨⟨(R u90 Z488 90),Z7007,(R u90 Z488 90),(R u90 Z488 90)⟩,(R u63 (R u15 Z1572 15) 63),(R Z2880 u64 64),Z4936⟩,⟨⟨(R u79 Z747 79),Z7270,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2034,Z3417,Z5216⟩,⟨⟨(R (R Z1018 u88 88) u92 92),Z7715,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,(R u44 Z2249 44),Z3842,Z5605⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6819 u68 68) u92 92),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1381,(R u49 Z2597 49),(R Z4795 u86 86)⟩,⟨⟨(R u79 Z551 79),(R Z7070 u92 92),(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1736 u36 36),(R u90 Z3007 90),Z4999⟩,⟨⟨(R u79 Z790 79),(R Z7432 u92 92),(R u79 Z790 79),(R u79 Z790 79)⟩,(R (R Z2082 u100 100) u102 102),Z3575,(R (R Z5273 u36 36) u100 100)⟩,⟨⟨(R u24 Z1080 24),Z7757,(R u24 Z1080 24),(R u24 Z1080 24)⟩,Z2348,(R (R Z4084 u36 36) u100 100),(R (R Z5714 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5777 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u63 (R u15 Z2421 15) 63),(R (R Z4476 u36 36) u100 100)⟩,⟨⟨(R u79 Z346 79),Z6916,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1481,(R Z2697 u100 100),Z4857⟩,⟨⟨(R u79 Z646 79),Z7159,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1927,(R u128 Z3217 128),Z5055⟩,⟨⟨Z949,(R Z7641 u92 92),Z949,Z949⟩,(R u44 Z2148 44),Z3647,(R (R (R Z5374 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5869,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u24 Z1200 24),(R u113 Z2533 113),Z4680⟩,⟨⟨(R u65 Z437 65),Z6984,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1516,(R Z2800 u102 102),Z4904⟩,⟨⟨Z714,Z7240,Z714,Z714⟩,Z1944,(R u128 Z3316 128),(R (R Z5153 u36 36) u100 100)⟩,⟨⟨Z980,Z7690,Z980,Z980⟩,Z2187,Z3762,(R (R Z5454 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6749 u68 68),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u90 Z1331 90),(R u49 Z2550 49),Z4753⟩,⟨⟨(R u90 Z497 90),Z7014,(R u90 Z497 90),(R u90 Z497 90)⟩,(R (R (R Z1653 u88 88) u92 92) u95 95),(R u128 Z2902 128),(R Z4951 u86 86)⟩,⟨⟨(R u15 Z759 15),Z7281,(R u15 Z759 15),(R u15 Z759 15)⟩,Z2045,Z3456,Z5236⟩,⟨⟨Z1023,Z7727,Z1023,Z1023⟩,(R u44 Z2258 44),Z3861,(R Z5622 u102 102)⟩⟩,⟨⟨⟨Z247,(R Z6829 u68 68),Z247,Z247⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u113 Z2624 113),Z4802⟩,⟨⟨Z562,(R Z7108 u92 92),Z562,Z562⟩,(R (R Z1761 u100 100) u102 102),(R u63 Z3024 63),Z5010⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7437,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2110,Z3589,Z5288⟩,⟨⟨Z1086,Z7774,Z1086,Z1086⟩,Z2362,Z4108,Z5730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5786 u36 36) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u24 Z1186 24),(R u49 Z2509 49),(R (R (R Z4556 u36 36) u100 100) u102 102)⟩,⟨⟨(R u24 Z369 24),Z6943,(R u24 Z369 24),(R u24 Z369 24)⟩,(R (R Z1496 u95 95) u125 125),(R u49 Z2707 49),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨(R u79 Z657 79),Z7177,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1931,(R Z3228 u125 125),Z5065⟩,⟨⟨Z964,(R Z7646 u92 92),Z964,Z964⟩,(R u44 Z2152 44),Z3686,(R (R (R Z5378 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6714 u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1235,(R u113 Z2537 113),Z4733⟩,⟨⟨(R u65 Z452 65),Z6991,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u90 Z1532 90),(R (R Z2804 u86 86) u102 102),Z4918⟩,⟨⟨Z720,Z7245,Z720,Z720⟩,Z2004,Z3351,Z5188⟩,⟨⟨Z985,Z7696,Z985,Z985⟩,Z2230,Z3767,(R (R Z5466 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z6761 u68 68),(R Z166 u36 36),(R Z166 u36 36)⟩,(R (R u90 Z1335 90) u92 92),(R u113 Z2570 113),Z4773⟩,⟨⟨(R u90 Z505 90),Z7034,(R u90 Z505 90),(R u90 Z505 90)⟩,(R u49 (R u1 Z1679 1) 49),(R u49 Z2932 49),Z4962⟩,⟨⟨(R u15 Z765 15),Z7343,(R u15 Z765 15),(R u15 Z765 15)⟩,(R Z2056 u36 36),Z3491,Z5254⟩,⟨⟨Z1069,Z7732,Z1069,Z1069⟩,Z2319,Z3874,(R (R (R Z5663 u36 36) u100 100) u102 102)⟩⟩,⟨⟨⟨(R Z294 u86 86),Z6886,(R Z294 u86 86),(R Z294 u86 86)⟩,Z1402,(R Z2670 u36 36),Z4812⟩,⟨⟨(R u44 Z581 44),(R Z7112 u92 92),(R u44 Z581 44),(R u44 Z581 44)⟩,(R Z1812 u100 100),(R u44 Z3085 44),(R (R Z5017 u36 36) u100 100)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7451,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2128,Z3613,Z5311⟩,⟨⟨(R u24 Z1090 24),Z7813,(R u24 Z1090 24),(R u24 Z1090 24)⟩,Z2377,Z4168,Z5752⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5811 u102 102),Z35,Z35⟩,(R u24 Z1192 24),(R u113 Z2525 113),(R (R Z4576 u36 36) u100 100)⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z6972 u92 92),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,Z1502,(R (R Z2750 u119 119) u125 125),(R Z4873 u102 102)⟩,⟨⟨Z689,Z7191,Z689,Z689⟩,Z1935,(R u128 (R u127 Z3293 127) 128),Z5071⟩,⟨⟨Z969,(R Z7651 u92 92),Z969,Z969⟩,Z2156,Z3697,(R (R Z5386 u86 86) u102 102)⟩⟩,⟨⟨⟨Z88,(R Z6729 u68 68),Z88,Z88⟩,(R u90 Z1268 90),(R u49 Z2542 49),Z4740⟩,⟨⟨Z481,Z6995,Z481,Z481⟩,(R u90 Z1545 90),Z2871,(R (R Z4927 u36 36) u100 100)⟩,⟨⟨(R u15 Z732 15),Z7254,(R u15 Z732 15),(R u15 Z732 15)⟩,(R (R Z2029 u111 111) u119 119),Z3359,(R Z5205 u86 86)⟩,⟨⟨(R u24 Z989 24),Z7708,(R u24 Z989 24),(R u24 Z989 24)⟩,(R u44 Z2243 44),Z3800,Z5506⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6776 u68 68),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R u90 Z1340 90) u92 92),(R u113 Z2574 113),(R Z4784 u86 86)⟩,⟨⟨(R u79 Z543 79),Z7042,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u113 (R u65 Z1705 65) 113),Z2965,Z4980⟩,⟨⟨(R u79 Z786 79),(R Z7423 u92 92),(R u79 Z786 79),(R u79 Z786 79)⟩,(R (R Z2077 u100 100) u102 102),Z3498,Z5265⟩,⟨⟨(R Z1074 u86 86),Z7742,(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R (R Z2342 u111 111) u125 125),Z3882,(R (R Z5709 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z298 u86 86) u102 102),(R Z6905 u92 92),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,Z1412,Z2680,Z4835⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z7117 u92 92),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1873,(R u128 Z3108 128),(R Z5025 u102 102)⟩,⟨⟨(R Z888 u26 26),(R Z7567 u92 92),(R Z888 u26 26),(R Z888 u26 26)⟩,(R u44 Z2137 44),Z3632,(R (R (R Z5342 u36 36) u86 86) u100 100)⟩,⟨Z1095,Z2386,Z4210,(R (R (R Z5758 u36 36) u100 100) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15847 ok15847)
