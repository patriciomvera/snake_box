import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s22955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1004406080392364044) (lf 57349) (lf 57349)) (node (lf 33538930286613) (lf 7231925398996240449556) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709890977997) (lf 1062964968028962898) (lf 123709890977997) (lf 123709890977997)) (lf 3342661)) (node (node (lf 702640716170477700) (lf 1099000917779185732) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 516143) (lf 945863679390810150) (lf 516143) (lf 516143)) (lf 13282196222757368004680) (lf 7527172381168909221904)) (node (node (lf 10537361555) (lf 103358120001544) (lf 10537361555) (lf 10537361555)) (node (lf 1053962173398221003) (lf 12616958008) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 8121131061) (lf 136353804124246)) (node (node (lf 12953329809) (lf 6936777489418304241676) (lf 12953329809) (lf 12953329809)) (node (lf 6241853461) (lf 7969885260326791331908) (lf 6241853461) (lf 6241853461)) (lf 8658034753) (lf 105565599039546))) (node (node (node (lf 1409392645) (lf 12819005460) (lf 1409392645) (lf 1409392645)) (node (lf 135801968418967) (lf 107762072190996) (lf 135801968418967) (lf 135801968418967)) (lf 1827023) (lf 3375457)) (node (node (lf 11745222791) (lf 14764728412) (lf 11745222791) (lf 11745222791)) (node (lf 125357748953220) (lf 1099008059235991590) (lf 125357748953220) (lf 125357748953220)) (lf 9224444023324234301610) (lf 117658213859356)) (node (node (lf 85837127663781805736280076) (lf 990899676335603720) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 121509793849541) (lf 1062958370958917688) (lf 121509793849541) (lf 121509793849541)) (lf 16577880279) (lf 7084387479601361141788)) (node (node (lf 129205167055019) (lf 7231970430594467725324) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211661586583) (lf 945863680867319876) (lf 118211661586583) (lf 118211661586583)) (lf 3318163) (lf 123158187999296))) (node (node (node (lf 1188959098322862084) (lf 14966669354) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103916399648939) (lf 129752305074196) (lf 103916399648939) (lf 103916399648939)) (lf 1594336947366314084) (lf 3482023)) (node (node (lf 10403094675) (lf 76968364179464) (lf 10403094675) (lf 10403094675)) (node (lf 1035941177416278150) (lf 108863060230186) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16175194347) (lf 1474612)) (node (node (lf 121508719730829) (lf 1098993765584617480) (lf 121508719730829) (lf 121508719730829)) (node (lf 12322848423038629232654) (lf 129749620686904) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 1153058410315284696) (lf 8265069172313467502620)) (node (node (lf 16040452267) (lf 9002893890470824935436) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769417) (lf 134153707094086) (lf 66526963769417) (lf 66526963769417)) (lf 3490077) (lf 119860592590926))) (node (node (node (lf 13624369291) (lf 129755190755384) (lf 13624369291) (lf 13624369291)) (node (lf 33539064504349) (lf 1098971775351734310) (lf 33539064504349) (lf 33539064504349)) (lf 15906676933) (lf 100065222246416)) (node (node (lf 85771907383428) (lf 81370839941128) (lf 85771907383428) (lf 85771907383428)) (node (lf 118760746303684) (lf 103366038880306) (lf 118760746303684) (lf 118760746303684)) (lf 17248952557) (lf 119859653066816)) (node (node (lf 1564827) (lf 9002677717688710758412) (lf 1564827) (lf 1564827)) (node (lf 119861130453138) (lf 120958896275516) (lf 119861130453138) (lf 119861130453138)) (lf 2105583) (lf 102266661453876)) (node (node (lf 133602810945683) (lf 9002956940865608237068) (lf 133602810945683) (lf 133602810945683)) (node (lf 121510733373595) (lf 14093713490) (lf 121510733373595) (lf 121510733373595)) (lf 3178809) (lf 122608700391432)))) (node (node (node (node (lf 1161938600137375748) (lf 14966423564) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12685058227) (lf 882786895388934164) (lf 12685058227) (lf 12685058227)) (node (lf 123160135155916) (lf 9003074076237361938520) (lf 123160135155916) (lf 123160135155916)) (lf 3293511)) (node (node (lf 918820095555379332) (lf 13556768842) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1564847) (lf 1062958370958917670) (lf 1564847) (lf 1564847)) (lf 7315742795) (lf 113259361976336)) (node (node (lf 12550627475) (lf 882808885621522440) (lf 12550627475) (lf 12550627475)) (node (lf 1053962173398212746) (lf 103361072824376) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 136355885498596) (lf 136354475212896)) (node (node (lf 1482885) (lf 801717706465624076) (lf 1482885) (lf 1482885)) (node (lf 7852499013) (lf 111063828348996) (lf 7852499013) (lf 7852499013)) (lf 17249018097) (lf 8855446063959214129210))) (node (node (node (lf 1155205) (lf 1004421474092253204) (lf 1155205) (lf 1155205)) (node (lf 135252682399894) (lf 882786897804951572) (lf 135252682399894) (lf 135252682399894)) (lf 106390194929471084095537184) (lf 3514795)) (node (node (lf 1187857) (lf 1826920) (lf 1187857) (lf 1187857)) (node (lf 12027664488512367419398) (lf 882798990016839722) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 132507057873101) (lf 98967723868206)) (node (node (lf 103914386186381) (lf 972886377069330440) (lf 103914386186381) (lf 103914386186381)) (node (lf 121509793849485) (lf 14093533240) (lf 121509793849485) (lf 121509793849485)) (lf 16577650871) (lf 7379562406379015110684)) (node (node (lf 128654538793098) (lf 8117414146134136815628) (lf 128654538793098) (lf 128654538793098)) (node (lf 9076798002144061472918) (lf 8707836088069808390212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260681) (lf 113263120072776))) (node (node (node (lf 1188989885118226436) (lf 860290894866645042) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 138001394393259) (lf 945837292588253204) (lf 138001394393259) (lf 138001394393259)) (lf 1925351) (lf 3195253)) (node (node (lf 14161207443) (lf 891789696731021320) (lf 14161207443) (lf 14161207443)) (node (lf 48933166964805) (lf 120957688315946) (lf 48933166964805) (lf 48933166964805)) (lf 16040943823) (lf 112162400469046)) (node (node (lf 8117414157133615939724) (lf 134148204068872) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113813078204559) (lf 7969876248729490063420) (lf 113813078204559) (lf 113813078204559)) (lf 8255135803) (lf 119857237147676)) (node (node (lf 1974447) (lf 9002902897670079692812) (lf 1974447) (lf 1974447)) (node (lf 136904298930377) (lf 1098987168515031110) (lf 136904298930377) (lf 136904298930377)) (lf 3309863) (lf 123159664394326))) (node (node (node (lf 1140957195) (lf 12617244732) (lf 1140957195) (lf 1140957195)) (node (lf 4362575901) (lf 103358120001574) (lf 4362575901) (lf 4362575901)) (lf 1876165) (lf 136349106503696)) (node (node (lf 98966516703364) (lf 311304) (lf 98966516703364) (lf 98966516703364)) (node (lf 50033081294923) (lf 7305793456577180106802) (lf 50033081294923) (lf 50033081294923)) (lf 7852679219) (lf 1572928)) (node (node (lf 1826967) (lf 882782497342275596) (lf 1826967) (lf 1826967)) (node (lf 6241853523) (lf 945859282820808764) (lf 6241853523) (lf 6241853523)) (lf 2056431) (lf 109963242962996)) (node (node (lf 837769598330101906) (lf 9003001976861882023948) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 9224371956933029675162) (lf 14496366680) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3359035) (lf 122609640030216)))) (node (node (node (node (lf 1138823) (lf 105012756545548) (lf 1138823) (lf 1138823)) (node (lf 16443154611) (lf 1098959680723943444) (lf 16443154611) (lf 16443154611)) (lf 123160135041180) (lf 3244363)) (node (node (lf 3154255887) (lf 1099000918181838922) (lf 3154255887) (lf 3154255887)) (node (lf 12953559201) (lf 14764703782) (lf 12953559201) (lf 12953559201)) (lf 16846266603) (lf 131951059927056)) (node (node (lf 14698373275) (lf 972880879511109640) (lf 14698373275) (lf 14698373275)) (node (lf 42336231399437) (lf 13153894456) (lf 42336231399437) (lf 42336231399437)) (lf 134706416615604) (lf 2031736)) (node (node (lf 1324087980348203014) (lf 891789696731381772) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1761367) (lf 115461874925636) (lf 1761367) (lf 1761367)) (lf 17248952513) (lf 109964048269376))) (node (node (node (lf 1613957) (lf 1564710) (lf 1613957) (lf 1613957)) (node (lf 66524816023605) (lf 891794097059708948) (lf 66524816023605) (lf 66524816023605)) (lf 123709890961569) (lf 3178857)) (node (node (lf 9731956877) (lf 16375513151) (lf 9731956877) (lf 9731956877)) (node (lf 113812943986823) (lf 1098971775351849002) (lf 113812943986823) (lf 113812943986823)) (lf 131957302051020) (lf 1425454)) (node (node (lf 103914654638229) (lf 13556596744) (lf 103914654638229) (lf 103914654638229)) (node (lf 130305886822541) (lf 15838576696) (lf 130305886822541) (lf 130305886822541)) (lf 66528306077785) (lf 7600959364060951412764)) (node (node (lf 7315365931) (lf 7305793435686459179020) (lf 7315365931) (lf 7315365931)) (node (lf 5973401673) (lf 9003002007648207601732) (lf 5973401673) (lf 5973401673)) (lf 3457297) (lf 131954818023496))) (node (node (node (lf 5033517067) (lf 1062954527366152242) (lf 5033517067) (lf 5033517067)) (node (lf 9224227824150620029098) (lf 990873288862040084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1876069) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 76972793364488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 48933166964745) (lf 9002956957358282653738) (lf 48933166964745) (lf 48933166964745)) (lf 16040714415) (lf 136351656640566)) (node (node (lf 221199) (lf 7231790286609372577804) (lf 221199) (lf 221199)) (node (lf 1071978770998018190) (lf 108864268189756) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16846250171) (lf 98967723868206)) (node (node (lf 131954281660560) (lf 9002920912068589207564) (lf 131954281660560) (lf 131954281660560)) (node (lf 136354006221000) (lf 13556842570) (lf 136354006221000) (lf 136354006221000)) (lf 3457325) (lf 105012755791880))) (node (node (node (lf 5167620109) (lf 1004413780731969604) (lf 5167620109) (lf 5167620109)) (node (lf 103916399665309) (lf 882808885621522470) (lf 103916399665309) (lf 103916399665309)) (lf 6912794663) (lf 85771570872336)) (node (node (lf 12282159239) (lf 11408850952) (lf 12282159239) (lf 12282159239)) (node (lf 120410416455883) (lf 8707755013380910923826) (lf 120410416455883) (lf 120410416455883)) (lf 16443662547) (lf 136352864600136)) (node (node (lf 4362346525) (lf 972854491231862796) (lf 4362346525) (lf 4362346525)) (node (lf 6241804357) (lf 8707836083671761879100) (lf 6241804357) (lf 6241804357)) (lf 2023647) (lf 123157382692916)) (node (node (lf 1089973376620322962) (lf 882786895388786708) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6510321755) (lf 129757136912476) (lf 6510321755) (lf 6510321755)) (lf 3408193) (lf 134155384815624)))) (node (node (node (node (lf 1089541) (lf 1099000914021089292) (lf 1089541) (lf 1089541)) (node (lf 16443154581) (lf 8707709960891962720276) (lf 16443154581) (lf 16443154581)) (lf 778319) (lf 3195219)) (node (node (lf 9731956871) (lf 14497079384) (lf 9731956871) (lf 9731956871)) (node (lf 11953940561512800755716) (lf 1062964968028782630) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16040943787) (lf 100066027552796)) (node (node (lf 51129237020685) (lf 891820483057057800) (lf 51129237020685) (lf 51129237020685)) (node (lf 59929625468997) (lf 107759119401016) (lf 59929625468997) (lf 59929625468997)) (lf 16712130803) (lf 7379508363183486566428)) (node (node (lf 3959808043) (lf 990868890009927692) (lf 3959808043) (lf 3959808043)) (node (lf 119311441748119) (lf 129755526299716) (lf 119311441748119) (lf 119311441748119)) (lf 3187075) (lf 8265105220901695832128))) (node (node (node (lf 13355835527) (lf 122610042732582) (lf 13355835527) (lf 13355835527)) (node (lf 1405189058732695606) (lf 115458653700116) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 1153045214564941984) (lf 3342697)) (node (node (lf 3422724115) (lf 1004421478253002834) (lf 3422724115) (lf 3422724115)) (node (lf 127008023109831) (lf 9002857878166480322602) (lf 127008023109831) (lf 127008023109831)) (lf 7584211051) (lf 112162266251316)) (node (node (lf 121508719763613) (lf 851976) (lf 121508719763613) (lf 121508719763613)) (node (lf 1062962225558880396) (lf 118754235842616) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 136905775554777) (lf 109961632350236)) (node (node (lf 164933992415244) (lf 7969876222341210996748) (lf 164933992415244) (lf 164933992415244)) (node (lf 66526426882121) (lf 118760544075846) (lf 66526426882121) (lf 66526426882121)) (lf 3195157) (lf 119860458373196))) (node (node (node (lf 13624254603) (lf 1564728) (lf 13624254603) (lf 13624254603)) (node (lf 1548349) (lf 93462246801446) (lf 1548349) (lf 1548349)) (lf 7852630117) (lf 3383707)) (node (node (lf 10182836931262867980292) (lf 882786895388639240) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 57729259970569) (lf 11945836594) (lf 57729259970569) (lf 57729259970569)) (lf 1657395039200723052) (lf 1523770)) (node (node (lf 1564833) (lf 7748299120674179547148) (lf 1564833) (lf 1564833)) (node (lf 133605361377491) (lf 111063291478076) (lf 133605361377491) (lf 133605361377491)) (lf 1007727) (lf 8265060175009817395246)) (node (node (lf 100617462112403) (lf 9396092940) (lf 100617462112403) (lf 100617462112403)) (node (lf 104576584825608357357961242) (lf 1062960569982451786) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162419) (lf 122607492284424))) (node (node (node (lf 86321394720901) (lf 945863686705791044) (lf 86321394720901) (lf 86321394720901)) (node (lf 103916332548252) (lf 990895278289027110) (lf 103916332548252) (lf 103916332548252)) (lf 66528037642341) (lf 98965710602256)) (node (node (lf 1269787) (lf 945853783786012680) (lf 1269787) (lf 1269787)) (node (lf 120410282221707) (lf 134152364916786) (lf 120410282221707) (lf 120410282221707)) (lf 16846315731) (lf 119860592590926)) (node (node (lf 6510092321) (lf 765688906225369100) (lf 6510092321) (lf 6510092321)) (node (lf 5570600981) (lf 1062952873401057340) (lf 5570600981) (lf 5570600981)) (lf 9445859000902036996286) (lf 105565330604086)) (node (node (lf 64325255864371) (lf 1098959680723795988) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241869853) (lf 134156257230956) (lf 6241869853) (lf 6241869853)) (lf 3547567) (lf 1004400582834143244))))) (node (node (node (node (node (lf 90117) (lf 1004410478438940684) (lf 90117) (lf 90117)) (node (lf 64325524332597) (lf 97866467393556) (lf 64325524332597) (lf 64325524332597)) (node (lf 123709890977949) (lf 1098993765584797778) (lf 123709890977949) (lf 123709890977949)) (lf 3162439)) (node (node (lf 918813498284261508) (lf 13288333382) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1581247) (lf 107759119400998) (lf 1581247) (lf 1581247)) (lf 13282196226605860044872) (lf 8265042144118633463824)) (node (node (lf 10537361547) (lf 458760) (lf 10537361547) (lf 10537361547)) (node (lf 981897982156300426) (lf 945859281344233528) (lf 981897982156300426) (lf 981897982156300426)) (lf 13724918087124272316468) (lf 1753174)) (node (node (lf 15100813457) (lf 7231925394598193938444) (lf 15100813457) (lf 15100813457)) (node (lf 7852466245) (lf 8117459212916736180292) (lf 7852466245) (lf 7852466245)) (lf 8657969249) (lf 109963645616186))) (node (node (node (lf 4630618117) (lf 9932890132) (lf 4630618117) (lf 4630618117)) (node (lf 104465887019158) (lf 7748515297854340235284) (lf 104465887019158) (lf 104465887019158)) (lf 1843297) (lf 3408225)) (node (node (lf 13892706439) (lf 14967079004) (lf 13892706439) (lf 13892706439)) (node (lf 125358017388676) (lf 6936777505910978658346) (lf 125358017388676) (lf 125358017388676)) (lf 1941613) (lf 123155772080156)) (node (node (lf 86322065875085) (lf 1062957271447273480) (lf 86322065875085) (lf 86322065875085)) (node (lf 130305886871749) (lf 13556596792) (lf 130305886871749) (lf 130305886871749)) (lf 16577880247) (lf 7379535384781250838556)) (node (node (lf 129204361715851) (lf 7305757406889440149516) (lf 129204361715851) (lf 129204361715851)) (node (lf 135804116066455) (lf 9002956971651933814852) (lf 135804116066455) (lf 135804116066455)) (lf 3350935) (lf 131954281152576))) (node (node (node (lf 9740205138888510980100) (lf 105014769811498) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103916399648923) (lf 134150351650836) (lf 103916399648923) (lf 103916399648923)) (lf 1892581) (lf 3506545)) (node (node (lf 12013707411) (lf 801717702841434120) (lf 12013707411) (lf 12013707411)) (node (lf 1035945575462789254) (lf 8117477213021594533930) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16175194343) (lf 102266795671606)) (node (node (lf 6936696433977169445004) (lf 118754235842568) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12322920488879339945998) (lf 1099008059235991608) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 136905708437720) (lf 8855364982673246896156)) (node (node (lf 1071961176664260750) (lf 108861046964236) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123709622509769) (lf 8707809067571555745862) (lf 123709622509769) (lf 123709622509769)) (lf 3162407) (lf 136353267253326))) (node (node (node (lf 13624500363) (lf 134153237332024) (lf 13624500363) (lf 13624500363)) (node (lf 4094124061) (lf 846774590507466790) (lf 4094124061) (lf 4094124061)) (lf 1941733) (lf 105562780467216)) (node (node (lf 98966516703378) (lf 1062930883167813640) (lf 98966516703378) (lf 98966516703378)) (node (lf 14497161414) (lf 7748479285549995622450) (lf 14497161414) (lf 14497161414)) (lf 140753663541484) (lf 123158187999296)) (node (node (lf 1826971) (lf 801717702841647116) (lf 1826971) (lf 1826971)) (node (lf 133055269986450) (lf 12617318460) (lf 133055269986450) (lf 133055269986450)) (lf 2105567) (lf 105565196386356)) (node (node (lf 102816619585683) (lf 972854492306014220) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855819) (lf 129756465823826) (lf 138003407855819) (lf 138003407855819)) (lf 3277113) (lf 1564680)))) (node (node (node (node (lf 1106053) (lf 1004418175020449804) (lf 1106053) (lf 1106053)) (node (lf 103915996995733) (lf 9932570644) (lf 103915996995733) (lf 103915996995733)) (node (lf 1008927827197264028) (lf 1098999263142936668) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3342663)) (node (node (lf 1171471) (lf 14966931530) (lf 1171471) (lf 1171471)) (node (lf 1581121) (lf 13556596774) (lf 1581121) (lf 1581121)) (lf 7449960523) (lf 117657408552976)) (node (node (lf 14698111123) (lf 891816085010481160) (lf 14698111123) (lf 14698111123)) (node (lf 1679437) (lf 1062952873400696888) (lf 1679437) (lf 1679437)) (lf 1117027414004498612) (lf 1835104)) (node (node (lf 1876149) (lf 8707664920497642422284) (lf 1876149) (lf 1876149)) (node (lf 6241689621) (lf 8117477227315245695044) (lf 6241689621) (lf 6241689621)) (lf 17249018081) (lf 9150593969139103825978))) (node (node (node (lf 13221601413) (lf 1099000914557960212) (lf 13221601413) (lf 13221601413)) (node (lf 35737953558581) (lf 8707745989688981749780) (lf 35737953558581) (lf 35737953558581)) (lf 12987084341976450695200) (lf 3162467)) (node (node (lf 1224988445433233416) (lf 15839256684) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12027736550504451858438) (lf 11408965674) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 132507057823949) (lf 100067235512366)) (node (node (lf 121506572230797) (lf 108858631045128) (lf 121506572230797) (lf 121506572230797)) (node (lf 130305886871693) (lf 14496235576) (lf 130305886871693) (lf 130305886871693)) (lf 9150697582724241866934) (lf 7600923335263932383260)) (node (node (lf 128655344099466) (lf 846753702739410956) (lf 128655344099466) (lf 128655344099466)) (node (lf 9076798001593970114710) (lf 9002983993249698086980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449) (lf 8265123239698251857992))) (node (node (node (lf 1138699) (lf 1004410480989077554) (lf 1138699) (lf 1138699)) (node (lf 138001260109995) (lf 9002956945263654748180) (lf 138001260109995) (lf 138001260109995)) (lf 1990887) (lf 3277173)) (node (node (lf 12013756563) (lf 9395339272) (lf 12013756563) (lf 12013756563)) (node (lf 57729259987013) (lf 11409358890) (lf 57729259987013) (lf 57729259987013)) (lf 16040943791) (lf 119858981978166)) (node (node (lf 8117414155484147122316) (lf 666609713215078412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1071978770998051014) (lf 882808888037507132) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16846315739) (lf 123155772080156)) (node (node (lf 1581201) (lf 111060070252556) (lf 1581201) (lf 1581201)) (node (lf 1117015867454570696) (lf 9003074066341757288518) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3326247) (lf 123159932829786))) (node (node (node (lf 42332338626571) (lf 14966816828) (lf 42332338626571) (lf 42332338626571)) (node (lf 4094074909) (lf 458790) (lf 4094074909) (lf 4094074909)) (lf 1892455) (lf 1179664)) (node (node (lf 5838921751) (lf 129749620146184) (lf 5838921751) (lf 5838921751)) (node (lf 12175328519692063703115) (lf 107764085456946) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 7718199347) (lf 112163608428616)) (node (node (lf 1564815) (lf 891789696731234316) (lf 1564815) (lf 1564815)) (node (lf 5973368901) (lf 9002956967253887303740) (lf 5973368901) (lf 5973368901)) (lf 2056415) (lf 112162266251316)) (node (node (lf 1089973376620331187) (lf 1062926485121990668) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 9224371956933029609626) (lf 129756868477016) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391803) (lf 122610042732552)))) (node (node (node (node (lf 1204359) (lf 1062954524816015372) (lf 1204359) (lf 1204359)) (node (lf 134702322573461) (lf 7231970434992514236436) (lf 134702322573461) (lf 134702322573461)) (lf 794719) (lf 3293515)) (node (node (lf 5301739535) (lf 14094426194) (lf 5301739535) (lf 5301739535)) (node (lf 17248559293) (lf 852006) (lf 17248559293) (lf 17248559293)) (lf 15906726091) (lf 136349106503696)) (node (node (lf 8043618171440365453450) (lf 990895278289027080) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 59929625469003) (lf 945863679390810168) (lf 59929625469003) (lf 59929625469003)) (lf 136355885383860) (lf 7600842270470639566876)) (node (node (lf 1324114368627269638) (lf 909804095509299212) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 103367511432038939215151126) (lf 118760409858116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248821441) (lf 112163071557696))) (node (node (node (lf 2617319431) (lf 778278) (lf 2617319431) (lf 2617319431)) (node (lf 1405158271937331252) (lf 8707754996888236507156) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 1153045214564942040) (lf 3211625)) (node (node (lf 10805715085) (lf 16376127604) (lf 10805715085) (lf 10805715085)) (node (lf 127008023060679) (lf 103365502009386) (lf 127008023060679) (lf 127008023060679)) (lf 130307833233612) (lf 100067638165556)) (node (node (lf 121506840682645) (lf 14093533192) (lf 121506840682645) (lf 121506840682645)) (node (lf 130306960629901) (lf 16375513144) (lf 130306960629901) (lf 130306960629901)) (lf 66528306077753) (lf 8043681221830785957916)) (node (node (lf 7315218445) (lf 7453367388276404027404) (lf 7315218445) (lf 7315218445)) (node (lf 8120901719) (lf 1062957271447568452) (lf 8120901719) (lf 8120901719)) (lf 3490065) (lf 136352864600136))) (node (node (node (lf 9597722763) (lf 1099000916571226162) (lf 9597722763) (lf 9597722763)) (node (lf 9224227824150620029082) (lf 9003001981259928535060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315726437) (lf 3219847)) (node (node (lf 1220629) (lf 1062926485121237000) (lf 1220629) (lf 1220629)) (node (lf 57729259986953) (lf 1098971775352242218) (lf 57729259986953) (lf 57729259986953)) (lf 8855513644349823500462) (lf 1490998)) (node (node (lf 1319067) (lf 7305577262904345001996) (lf 1319067) (lf 1319067)) (node (lf 6107619411) (lf 7748524327043827548220) (lf 6107619411) (lf 6107619411)) (lf 16846119099) (lf 102266258800686)) (node (node (lf 11289920813158069854226) (lf 115458116829196) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1117015867454570696) (lf 129755928952906) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3506477) (lf 105013292728328))) (node (node (node (lf 86321394720907) (lf 13154902084) (lf 86321394720907) (lf 86321394720907)) (node (lf 106115557138589) (lf 891816085010481190) (lf 106115557138589) (lf 106115557138589)) (lf 16040911047) (lf 95667175669776)) (node (node (lf 14429642887) (lf 882803388063301640) (lf 14429642887) (lf 14429642887)) (node (lf 129206509478091) (lf 120958225186866) (lf 129206509478091) (lf 129206509478091)) (lf 16443662515) (lf 1638472)) (node (node (lf 6509830173) (lf 76972793577484) (lf 6509830173) (lf 6509830173)) (node (lf 7852499027) (lf 9002983988851651575868) (lf 7852499027) (lf 7852499027)) (lf 2023615) (lf 131953475846196)) (node (node (lf 1482805) (lf 9932423188) (lf 1482805) (lf 1482805)) (node (lf 53332555817037) (lf 134155183489116) (lf 53332555817037) (lf 53332555817037)) (lf 3473729) (lf 1004384090159480844)))) (node (node (node (node (lf 872488965) (lf 122605478920212) (lf 872488965) (lf 872488965)) (node (lf 1098981675319574676) (lf 9002857866071852417044) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1843423) (lf 3408215)) (node (node (lf 13892722831) (lf 14496292952) (lf 13892722831) (lf 13892722831)) (node (lf 112713432342661) (lf 1098993765584617510) (lf 112713432342661) (lf 112713432342661)) (lf 16846250187) (lf 105563585773596)) (node (node (lf 51131384569877) (lf 13153894408) (lf 51131384569877) (lf 51131384569877)) (node (lf 51132458639373) (lf 1062957271447273528) (lf 51132458639373) (lf 51132458639373)) (lf 16712130791) (lf 8855247889082935050268)) (node (node (lf 3154468875) (lf 76972793724940) (lf 3154468875) (lf 3154468875)) (node (lf 135804250415303) (lf 134153572876356) (lf 135804250415303) (lf 135804250415303)) (lf 3195139) (lf 117660629778496))) (node (node (node (lf 13355901063) (lf 134155384815654) (lf 13355901063) (lf 13355901063)) (node (lf 1531963) (lf 118757188632596) (lf 1531963) (lf 1531963)) (lf 1153045214564909216) (lf 3285391)) (node (node (lf 5570207763) (lf 1099000918718709842) (lf 5570207763) (lf 5570207763)) (node (lf 118211393151111) (lf 107763548586026) (lf 118211393151111) (lf 118211393151111)) (lf 7584211023) (lf 123157382692916)) (node (node (lf 103914386137229) (lf 15838576648) (lf 103914386137229) (lf 103914386137229)) (node (lf 1062970472097464460) (lf 1062968266563715128) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 141303956283609) (lf 8043699236229295472668)) (node (node (lf 1433647) (lf 8117450174931155845132) (lf 1433647) (lf 1433647)) (node (lf 6510288969) (lf 120959567364166) (lf 6510288969) (lf 6510288969)) (lf 3277077) (lf 123158993305676))) (node (node (node (lf 11476787339) (lf 778296) (lf 11476787339) (lf 11476787339)) (node (lf 35738222026805) (lf 846770192460890150) (lf 35738222026805) (lf 35738222026805)) (lf 7315693637) (lf 3408255)) (node (node (lf 99516339626131) (lf 891794094777597960) (lf 99516339626131) (lf 99516339626131)) (node (lf 57730333745161) (lf 1062947375842525234) (lf 57730333745161) (lf 57730333745161)) (lf 1657395039200723048) (lf 109964048269376)) (node (node (lf 1826977) (lf 8117234002149041668108) (lf 1826977) (lf 1826977)) (node (lf 120410953375891) (lf 8117477222917199183932) (lf 120410953375891) (lf 120410953375891)) (lf 115457138689183988937637950) (lf 9150512897748741242926)) (node (node (lf 133602945179827) (lf 129751768203276) (lf 133602945179827) (lf 133602945179827)) (node (lf 121510733439179) (lf 9003074068540780544074) (lf 121510733439179) (lf 121510733439179)) (lf 3195187) (lf 12818251784))) (node (node (node (lf 112709673787525) (lf 1004418178778546244) (lf 112709673787525) (lf 112709673787525)) (node (lf 105565801316508) (lf 1062952873400696870) (lf 105565801316508) (lf 105565801316508)) (lf 66528037642313) (lf 9150422809263519252496)) (node (node (lf 3959660571) (lf 97863514603528) (lf 3959660571) (lf 3959660571)) (node (lf 129206375243915) (lf 1062947375842918450) (lf 129206375243915) (lf 129206375243915)) (lf 16846315699) (lf 1687630)) (node (node (lf 10805813393) (lf 93467883945996) (lf 10805813393) (lf 10805813393)) (node (lf 7852417045) (lf 1098981670956892220) (lf 7852417045) (lf 7852417045)) (lf 2105473) (lf 113261912113206)) (node (node (lf 33538661834773) (lf 6567806583544469602324) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510321693) (lf 8117540285406610391122) (lf 6510321693) (lf 6510321693)) (lf 3178821) (lf 105012756152332))))) (node (node (node (node (node (lf 155653) (lf 12818939916) (lf 155653) (lf 155653)) (node (lf 64325255864341) (lf 8707664924895688933396) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733389981) (lf 9003002018643323879512) (lf 121510733389981) (lf 121510733389981)) (lf 3211591)) (node (node (lf 918820095555379338) (lf 14966898758) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1564859) (lf 1098986069003108390) (lf 1564859) (lf 1564859)) (lf 13282196226605860028488) (lf 9150485859658302554128)) (node (node (lf 12550643867) (lf 118753161838600) (lf 12550643867) (lf 12550643867)) (node (lf 1053955576194228362) (lf 972880879511109688) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 136905641320629) (lf 136354072559706)) (node (node (lf 15101075617) (lf 7305712370893166362636) (lf 15101075617) (lf 15101075617)) (node (lf 5973254165) (lf 8707755023276515573828) (lf 5973254165) (lf 5973254165)) (lf 8657969217) (lf 112162668904506))) (node (node (node (lf 4630683653) (lf 14966489108) (lf 4630683653) (lf 4630683653)) (node (lf 135252682399922) (lf 7969876226739257507860) (lf 135252682399922) (lf 135252682399922)) (lf 12987084341976450695256) (lf 3473761)) (node (node (lf 13892968591) (lf 1564776) (lf 13892968591) (lf 13892968591)) (node (lf 1630279) (lf 97867943788586) (lf 1630279) (lf 1630279)) (lf 7584194661) (lf 136349911810076)) (node (node (lf 103914386186389) (lf 1098986069003108360) (lf 103914386186389) (lf 103914386186389)) (node (lf 112713566560397) (lf 990902974870536248) (lf 112713566560397) (lf 112713566560397)) (lf 16577781975) (lf 8855274910680699322396)) (node (node (lf 102266259726474) (lf 103363488743436) (lf 102266259726474) (lf 102266259726474)) (node (lf 9076798002144061571270) (lf 8117540277710028996676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178761) (lf 136352327729216))) (node (node (node (lf 1188989884648439812) (lf 1062954526829281322) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 138001394393267) (lf 7969939277134040809492) (lf 138001394393267) (lf 138001394393267)) (lf 1925349) (lf 3539313)) (node (node (lf 14161191059) (lf 846753699786227720) (lf 14161191059) (lf 14161191059)) (node (lf 1035945575865442438) (lf 115460130095146) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16175194319) (lf 105565330604086)) (node (node (lf 8117288054694580748428) (lf 1062968266563715080) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12322920488879339913230) (lf 7305793462074738245692) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 140754200477912) (lf 8265105201110486532124)) (node (node (lf 1581231) (lf 7748524300655548481548) (lf 1581231) (lf 1581231)) (node (lf 136904298930391) (lf 972886378143219782) (lf 136904298930391) (lf 136904298930391)) (lf 3211559) (lf 8265123247394833252438))) (node (node (node (lf 7453250302387237781643) (lf 134155384815672) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362575925) (lf 11945787430) (lf 4362575925) (lf 4362575925)) (lf 16443547845) (lf 109960827043856)) (node (node (lf 98966046916740) (lf 1098959680723648520) (lf 98966046916740) (lf 98966046916740)) (node (lf 14497161412) (lf 8117414167024857743410) (lf 14497161412) (lf 14497161412)) (lf 1990771) (lf 131954281152576)) (node (node (lf 1237135) (lf 76969572352012) (lf 1237135) (lf 1237135)) (node (lf 133055538421906) (lf 129754989428796) (lf 133055538421906) (lf 133055538421906)) (lf 2105535) (lf 7600959377255090946100)) (node (node (lf 133603213631667) (lf 9002983962463372509196) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855771) (lf 134154512400466) (lf 138003407855771) (lf 138003407855771)) (lf 3309881) (lf 778248)))) (node (node (node (node (lf 1138821) (lf 1004421473555382284) (lf 1138821) (lf 1138821)) (node (lf 134702859460787) (lf 945837291111645204) (lf 134702859460787) (lf 134702859460787)) (node (lf 123160135155868) (lf 1099008059235991656) (lf 123160135155868) (lf 123160135155868)) (lf 3162443)) (node (node (lf 1140973579) (lf 1004418179181199434) (lf 1140973579) (lf 1140973579)) (node (lf 11806492703664705601568) (lf 14093533222) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 8255266891) (lf 119856431841296)) (node (node (lf 12550627467) (lf 12616957960) (lf 12550627467) (lf 12550627467)) (node (lf 51132458688581) (lf 1098981670956531768) (lf 51132458688581) (lf 51132458688581)) (lf 136355885498548) (lf 136355548954736)) (node (node (lf 1876101) (lf 846753699786588172) (lf 1876101) (lf 1876101)) (node (lf 7852498965) (lf 8707773037675025088580) (lf 7852498965) (lf 7852498965)) (lf 17249018049) (lf 123157785346106))) (node (node (node (lf 1220741) (lf 14965735462) (lf 1220741) (lf 1220741)) (node (lf 66524279136309) (lf 9002893894868871446548) (lf 66524279136309) (lf 66524279136309)) (lf 12987084341976450662432) (lf 3195235)) (node (node (lf 1224996691971784716) (lf 15838576735) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 118211393167559) (lf 93465468141610) (lf 118211393167559) (lf 118211393167559)) (lf 131957302051044) (lf 105564793733166)) (node (node (lf 121508719730843) (lf 1062958370958917640) (lf 121508719730843) (lf 121508719730843)) (node (lf 130306960629957) (lf 14764703800) (lf 130306960629957) (lf 130306960629957)) (lf 2039929) (lf 105563585773596)) (node (node (lf 1053944579064422538) (lf 8707709956493916209164) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1777753) (lf 990899677141106756) (lf 1777753) (lf 1777753)) (lf 3326217) (lf 119860189937736))) (node (node (node (lf 2885787659) (lf 11946156082) (lf 2885787659) (lf 2885787659)) (node (lf 138001260044443) (lf 8117540251321749930004) (lf 138001260044443) (lf 138001260044443)) (lf 1990891) (lf 3309941)) (node (node (lf 14161240211) (lf 945832893064773640) (lf 14161240211) (lf 14161240211)) (node (lf 40136939708425) (lf 129753781469226) (lf 40136939708425) (lf 40136939708425)) (lf 16040911055) (lf 123157516910646)) (node (node (lf 8117414157133615890572) (lf 6567707499954620760076) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 999912930287337614) (lf 9002893916859104002108) (lf 999912930287337614) (lf 999912930287337614)) (lf 16846315707) (lf 131951865233436)) (node (node (lf 1974465) (lf 8117477196528920117260) (lf 1974465) (lf 1974465)) (node (lf 123159866687688) (lf 118760812511306) (lf 123159866687688) (lf 123159866687688)) (lf 3162411) (lf 136354072559706))) (node (node (node (lf 1946296333) (lf 105015977771068) (lf 1946296333) (lf 1946296333)) (node (lf 106115557187765) (lf 118753161838630) (lf 106115557187765) (lf 106115557187765)) (lf 7047274567) (lf 6641530507245635469328)) (node (node (lf 12282159251) (lf 134148203528200) (lf 12282159251) (lf 12282159251)) (node (lf 12175256455500821782538) (lf 882803390479368242) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 16577896691) (lf 117661166649416)) (node (node (lf 8191210140627507527822) (lf 9395552268) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7852466259) (lf 8117540273311982485564) (lf 7852466259) (lf 7852466259)) (lf 2056383) (lf 8265069185507607035956)) (node (node (lf 1089971177462849682) (lf 1098955282677825548) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9224371956382669815962) (lf 134154915053656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3350935) (lf 129755190755336)))) (node (node (node (node (lf 1204363) (lf 1062972117002059788) (lf 1204363) (lf 1204363)) (node (lf 12685058197) (lf 103364025614356) (lf 12685058197) (lf 12685058197)) (lf 778331) (lf 3359055)) (node (node (lf 5301985295) (lf 14093639762) (lf 5301985295) (lf 5301985295)) (node (lf 1153027620231151776) (lf 15838576678) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 15906726059) (lf 95667980976156)) (node (node (lf 1286173) (lf 103361072824328) (lf 1286173) (lf 1286173)) (node (lf 51132458688525) (lf 972885277557686328) (lf 51132458688525) (lf 51132458688525)) (lf 8121147479) (lf 8855220867485170778140)) (node (node (lf 1324114369164140550) (lf 9395699724) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 119311441748167) (lf 120959433146436) (lf 119311441748167) (lf 119311441748167)) (lf 1157561459784024256) (lf 9150512907644345892928))) (node (node (node (lf 4764803079) (lf 1826854) (lf 4764803079) (lf 4764803079)) (node (lf 11511308769138242404404) (lf 111060607123476) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 1013431976714764448) (lf 3260777)) (node (node (lf 87970662170764) (lf 16375513183) (lf 87970662170764) (lf 87970662170764)) (node (lf 118210990497927) (lf 7748479281151949111338) (lf 118210990497927) (lf 118210990497927)) (lf 131957302001868) (lf 105565196386356)) (node (node (lf 103914654638221) (lf 14496235528) (lf 103914654638221) (lf 103914654638221)) (node (lf 1062970472097464516) (lf 1062964968028782648) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 66528305946681) (lf 8265042150715703230492)) (node (node (lf 7315365901) (lf 107761535320076) (lf 7315365901) (lf 7315365901)) (node (lf 53332287348809) (lf 1098986069003403332) (lf 53332287348809) (lf 53332287348809)) (lf 3522833) (lf 8265069198701746569292))) (node (node (node (lf 10403029131) (lf 105015977410616) (lf 10403029131) (lf 10403029131)) (node (lf 9224227824150619963546) (lf 1062930883168501780) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7852597349) (lf 3416479)) (node (node (lf 1946329107) (lf 1098955282677071880) (lf 1946329107) (lf 1946329107)) (node (lf 57730333745221) (lf 9003074050948594499626) (lf 57730333745221) (lf 57730333745221)) (lf 1974385) (lf 105565599039546)) (node (node (lf 1319063) (lf 7453151215494289850380) (lf 1319063) (lf 1319063)) (node (lf 7718232147) (lf 891816087292264508) (lf 7718232147) (lf 7718232147)) (lf 1130536563082215610) (lf 7600923345159537033262)) (node (node (lf 11289920815357093109778) (lf 118756651761676) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 136354476007624) (lf 134153975529546) (lf 136354476007624) (lf 136354476007624)) (lf 3359023) (lf 105014769303560))) (node (node (node (lf 112709673787531) (lf 13154115652) (lf 112709673787531) (lf 112709673787531)) (node (lf 105565801365684) (lf 12616957990) (lf 105565801365684) (lf 105565801365684)) (lf 16577781959) (lf 7379508356586416799760)) (node (node (lf 14429905047) (lf 891810587452260360) (lf 14429905047) (lf 14429905047)) (node (lf 113813212455051) (lf 11946229810) (lf 113813212455051) (lf 113813212455051)) (lf 16577880275) (lf 136353133035596)) (node (node (lf 4362346513) (lf 1062926485121449996) (lf 4362346513) (lf 4362346513)) (node (lf 6241804309) (lf 990895279094595644) (lf 6241804309) (lf 6241804309)) (lf 1958111) (lf 136351522422836)) (node (node (lf 33538930286643) (lf 945837291111497748) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332555816989) (lf 15838576744) (lf 53332555816989) (lf 53332555816989)) (lf 3506497) (lf 122604942049292)))) (node (node (node (node (lf 1409359877) (lf 105013293023252) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 7305793440084505690132) (lf 1499191) (lf 1499191)) (lf 1827035) (lf 3391835)) (node (node (lf 11745222795) (lf 14967046232) (lf 11745222795) (lf 11745222795)) (node (lf 125358017413317) (lf 129749620686886) (lf 125358017413317) (lf 125358017413317)) (lf 16846250155) (lf 109961632350236)) (node (node (lf 51131384569869) (lf 945863679390810120) (lf 51131384569869) (lf 51131384569869)) (node (lf 59928551661581) (lf 1098986069003108408) (lf 59928551661581) (lf 59928551661581)) (lf 16712130775) (lf 98966515908636)) (node (node (lf 10994736881380318601226) (lf 1062926485121597452) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 119311441649815) (lf 7969939303522319876164) (lf 119311441649815) (lf 119311441649815)) (lf 3219847) (lf 8265123235300205346880))) (node (node (node (lf 108861718642823) (lf 105014769418282) (lf 108861718642823) (lf 108861718642823)) (node (lf 33539064487979) (lf 120956211920916) (lf 33539064487979) (lf 33539064487979)) (lf 843877) (lf 3375473)) (node (node (lf 5570453523) (lf 1099000919121363032) (lf 5570453523) (lf 5570453523)) (node (lf 1035945575865450695) (lf 882798992432857130) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 7584210991) (lf 131953475846196)) (node (node (lf 121506572181645) (lf 16375513096) (lf 121506572181645) (lf 121506572181645)) (node (lf 1062970472097415308) (lf 1062970465587003448) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1153058410315284696) (lf 8265060165114212745244)) (node (node (lf 11142328850567594852366) (lf 882782499758440460) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8120967257) (lf 13288407110) (lf 8120967257) (lf 8120967257)) (lf 3293461) (lf 136353133035596))) (node (node (node (lf 13624270987) (lf 1826872) (lf 13624270987) (lf 13624270987)) (node (lf 4362575931) (lf 891806189405683750) (lf 4362575931) (lf 4362575931)) (lf 7852564549) (lf 85771570872336)) (node (node (lf 99516339626117) (lf 9932275720) (lf 99516339626117) (lf 99516339626117)) (node (lf 119310502125765) (lf 7231970451485188653106) (lf 119310502125765) (lf 119310502125765)) (lf 1657395039200706664) (lf 112163071557696)) (node (node (lf 1269911) (lf 666609717644263436) (lf 1269911) (lf 1269911)) (node (lf 133605092909203) (lf 115461338054716) (lf 133605092909203) (lf 133605092909203)) (lf 2105595) (lf 7896026217641687826484)) (node (node (lf 102816485367955) (lf 134149814779916) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003542139091) (lf 118761349382226) (lf 138003542139091) (lf 138003542139091)) (lf 3309875) (lf 105015977410568))) (node (node (node (lf 112710479126669) (lf 1004421477313478724) (lf 112710479126669) (lf 112710479126669)) (node (lf 532543) (lf 1098981670956531750) (lf 532543) (lf 532543)) (lf 13282196226605860044900) (lf 102264245534736)) (node (node (lf 6107144219) (lf 1062947375842476040) (lf 6107144219) (lf 6107144219)) (node (lf 129207314800843) (lf 882808885621522488) (lf 129207314800843) (lf 129207314800843)) (lf 16309182643) (lf 119861129461846)) (node (node (lf 12953329821) (lf 9002776796880513089548) (lf 12953329821) (lf 12953329821)) (node (lf 6241853509) (lf 9003074060844199149628) (lf 6241853509) (lf 6241853509)) (lf 8658034801) (lf 7379562422871689527354)) (node (node (lf 64325524299827) (lf 93468420816916) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332555702301) (lf 9002984000946279481426) (lf 53332555702301) (lf 53332555702301)) (lf 3195205) (lf 122604942196748))))) (node (node (node (node (node (lf 155655) (lf 9396019212) (lf 155655) (lf 155655)) (node (lf 64325524299797) (lf 846758097833099284) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709890863261) (lf 1062968266563846232) (lf 123709890863261) (lf 123709890863261)) (lf 3227975)) (node (node (lf 918820095354028164) (lf 1004421477447696454) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1564855) (lf 13288128550) (lf 1564855) (lf 1564855)) (lf 1925227) (lf 8265060158517142978576)) (node (node (lf 14698127515) (lf 129749620293640) (lf 14698127515) (lf 14698127515)) (node (lf 1053962173263995018) (lf 990895278289027128) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 136905641205941) (lf 1785946)) (node (node (lf 1008911880453062800) (lf 97865930522636) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7852466197) (lf 9002902928456405270596) (lf 7852466197) (lf 7852466197)) (lf 8657838145) (lf 119859250413626))) (node (node (node (lf 10000375941) (lf 945860935041040404) (lf 10000375941) (lf 10000375941)) (node (lf 1107989974220161174) (lf 8117450179329202356244) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 12986944728738600517664) (lf 3490145)) (node (node (lf 7600842263877932630150) (lf 852063) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12027736550504854519879) (lf 846770192461004842) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 7584194637) (lf 1277980)) (node (node (lf 121506572230805) (lf 13288128520) (lf 121506572230805) (lf 121506572230805)) (node (lf 130306960629963) (lf 1062960569982206008) (lf 130306960629963) (lf 130306960629963)) (lf 16577781943) (lf 102265050841116)) (node (node (lf 128655344124075) (lf 7748479264659274694668) (lf 128655344124075) (lf 128655344124075)) (node (lf 9076798002144061571222) (lf 972885278631592004) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211529) (lf 112163608428616))) (node (node (node (lf 1188989885118226438) (lf 105015306289202) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 103916399583387) (lf 8117513229723985657876) (lf 103916399583387) (lf 103916399583387)) (lf 1990885) (lf 3178869)) (node (node (lf 12013723795) (lf 882782497342062600) (lf 12013723795) (lf 12013723795)) (node (lf 1646665) (lf 118758665027626) (lf 1646665) (lf 1646665)) (lf 16175194287) (lf 109963377180726)) (node (node (lf 8117414157133615939732) (lf 129749620686856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 131405532717255) (lf 107764756545596) (lf 131405532717255) (lf 131405532717255)) (lf 140754200461528) (lf 8265123215508996046876)) (node (node (lf 1433745) (lf 891789699013197836) (lf 1433745) (lf 1433745)) (node (lf 136903762043081) (lf 1062958370959196230) (lf 136903762043081) (lf 136903762043081)) (lf 3260711) (lf 119861129461846))) (node (node (node (lf 1155085) (lf 12819333180) (lf 1155085) (lf 1155085)) (node (lf 35738221977629) (lf 1062947375842476070) (lf 35738221977629) (lf 35738221977629)) (lf 2007269) (lf 123154966773776)) (node (node (lf 810733704834072708) (lf 93461307244552) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1663051) (lf 8707709977384637136946) (lf 1663051) (lf 1663051)) (lf 7852679251) (lf 136352327729216)) (node (node (lf 1564823) (lf 846753699786440716) (lf 1564823) (lf 1564823)) (node (lf 1089990970954113170) (lf 134153036005436) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 2056439) (lf 8265042163909842763828)) (node (node (lf 133603213598867) (lf 8707854071681992327180) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675210) (lf 120960775323736) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326265) (lf 1826824)))) (node (node (node (node (lf 1204357) (lf 990896930777956364) (lf 1204357) (lf 1204357)) (node (lf 12148170901) (lf 990873288056438804) (lf 12148170901) (lf 12148170901)) (lf 121510666272924) (lf 3195211)) (node (node (lf 1140973575) (lf 1062960575552520266) (lf 1140973575) (lf 1140973575)) (node (lf 11806492703664705568800) (lf 14496235558) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16040960235) (lf 123154966773776)) (node (node (lf 14698111115) (lf 945859281344233480) (lf 14698111115) (lf 14698111115)) (node (lf 59928551710789) (lf 909834881834975288) (lf 59928551710789) (lf 59928551710789)) (lf 1117027414004498612) (lf 1966192)) (node (node (lf 15302295684) (lf 882782497342423052) (lf 15302295684) (lf 15302295684)) (node (lf 7852302357) (lf 9002920942854914785348) (lf 7852302357) (lf 7852302357)) (lf 17248952545) (lf 9150666026733141884986))) (node (node (node (lf 13221666949) (lf 122608700391462) (lf 13221666949) (lf 13221666949)) (node (lf 66524816023607) (lf 108861583835156) (lf 66524816023607) (lf 66524816023607)) (lf 141302345474265) (lf 3309923)) (node (node (lf 1224996691971768328) (lf 15839518828) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 127007486189767) (lf 1062942977796014122) (lf 127007486189767) (lf 127007486189767)) (lf 1080994218402152652) (lf 136351119769646)) (node (node (lf 88521223348365) (lf 1098987168514752520) (lf 88521223348365) (lf 88521223348365)) (node (lf 121509793800333) (lf 852024) (lf 121509793800333) (lf 121509793800333)) (lf 66528440295481) (lf 7527172387765978988572)) (node (node (lf 4093992973) (lf 9002857861673805905932) (lf 4093992973) (lf 4093992973)) (node (lf 6510288983) (lf 8707854102468317904964) (lf 6510288983) (lf 6510288983)) (lf 3375377) (lf 123158724870216))) (node (node (node (lf 5033271307) (lf 105015306682418) (lf 5033271307) (lf 5033271307)) (node (lf 7010609527555859234970) (lf 9002983966861419020308) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 133056612319460) (lf 3252619)) (node (node (lf 14161436819) (lf 972854491231649800) (lf 14161436819) (lf 14161436819)) (node (lf 57730333745223) (lf 134151828045866) (lf 57730333745223) (lf 57730333745223)) (lf 16040911023) (lf 131953610063926)) (node (node (lf 270351) (lf 6936642381429482881036) (lf 270351) (lf 270351)) (node (lf 1071978770998050958) (lf 7453376421863937851452) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16846250203) (lf 136349911810076)) (node (node (lf 1974417) (lf 8707773006888699510796) (lf 1974417) (lf 1974417)) (node (lf 136354476007638) (lf 120959835799626) (lf 136354476007638) (lf 136354476007638)) (lf 3391789) (lf 131956428636256))) (node (node (node (lf 5167521805) (lf 1062954528037240892) (lf 5167521805) (lf 5167521805)) (node (lf 106115557187741) (lf 129749620293670) (lf 106115557187741) (lf 106115557187741)) (lf 7047274535) (lf 7379400270195359711248)) (node (node (lf 14429642899) (lf 93462246801416) (lf 14429642899) (lf 14429642899)) (node (lf 12175328513094859710474) (lf 891810589734125618) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 16846332147) (lf 123158724870216)) (node (node (lf 2214830097) (lf 945832893064986636) (lf 2214830097) (lf 2214830097)) (node (lf 5973368853) (lf 972880880585080892) (lf 5973368853) (lf 5973368853)) (lf 2023663) (lf 119858847760436)) (node (node (lf 1089973376486105234) (lf 9003074034455920082956) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1810525) (lf 14764802140) (lf 1810525) (lf 1810525)) (lf 3375425) (lf 134153237331976)))) (node (node (node (node (lf 80273610948740) (lf 1098983321835044876) (lf 80273610948740) (lf 80273610948740)) (node (lf 16443220149) (lf 7969840197942238478356) (lf 16443220149) (lf 16443220149)) (lf 778327) (lf 3457359)) (node (node (lf 9731956875) (lf 14966997074) (lf 9731956875) (lf 9731956875)) (node (lf 1613893) (lf 16375513126) (lf 1613893) (lf 1613893)) (lf 16040943819) (lf 98966515908636)) (node (node (lf 33537050976269) (lf 1062952873400696840) (lf 33537050976269) (lf 33537050976269)) (node (lf 59928551710733) (lf 990899676335603768) (lf 59928551710733) (lf 59928551710733)) (lf 7986667575) (lf 95667980976156)) (node (node (lf 1400875) (lf 972854491232010252) (lf 1400875) (lf 1400875)) (node (lf 135804250415315) (lf 13154189380) (lf 135804250415315) (lf 135804250415315)) (lf 3162371) (lf 113262583201856))) (node (node (node (lf 4765048839) (lf 122609640030246) (lf 4765048839) (lf 4765048839)) (node (lf 1405189058262908980) (lf 8707773011286746021908) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 9445746397716005191840) (lf 3309929)) (node (node (lf 1204243) (lf 16376389748) (lf 1204243) (lf 1204243)) (node (lf 127007083520135) (lf 8117414162626811232298) (lf 127007083520135) (lf 127007083520135)) (lf 1957999) (lf 109963242962996)) (node (node (lf 121506840682637) (lf 14764703752) (lf 121506840682637) (lf 121506840682637)) (node (lf 990904631520952460) (lf 1098993765584617528) (lf 990904631520952460) (lf 990904631520952460)) (lf 66527500640313) (lf 9150485866255372320796)) (node (node (lf 164933992267788) (lf 7748515293456293724172) (lf 164933992267788) (lf 164933992267788)) (node (lf 66526963769431) (lf 9003074065242245660740) (lf 66526963769431) (lf 66526963769431)) (lf 3178773) (lf 8265105227498765598796))) (node (node (node (lf 11476770955) (lf 122608700391480) (lf 11476770955) (lf 11476770955)) (node (lf 9224227823600260169882) (lf 1098959680724336660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7047258181) (lf 3359103)) (node (node (lf 3557007381) (lf 81367618715656) (lf 3557007381) (lf 3557007381)) (node (lf 48933166948361) (lf 846774590507515954) (lf 48933166948361) (lf 48933166948361)) (lf 1657386792662171752) (lf 136351925076026)) (node (node (lf 1319055) (lf 81373255860236) (lf 1319055) (lf 1319055)) (node (lf 12470512453668972421138) (lf 9002902924058358759484) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 1056879) (lf 109962840309806)) (node (node (lf 102816619602099) (lf 120955675049996) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133398278219) (lf 8707854105766852788298) (lf 51133398278219) (lf 51133398278219)) (lf 3408175) (lf 122606955347976))) (node (node (node (lf 112710479093899) (lf 14966882372) (lf 112710479093899) (lf 112710479093899)) (node (lf 105565801365660) (lf 945859281344233510) (lf 105565801365660) (lf 105565801365660)) (lf 135255904018630) (lf 8855247882485865283600)) (node (node (lf 963870385950048390) (lf 11945787400) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 129207314784459) (lf 129754318340146) (lf 129207314784459) (lf 129207314784459)) (lf 16577880243) (lf 1671244)) (node (node (lf 6509830161) (lf 1098955282677284876) (lf 6509830161) (lf 6509830161)) (node (lf 7852417093) (lf 9003002003250161090620) (lf 7852417093) (lf 7852417093)) (lf 1958079) (lf 8265006136212335362102)) (node (node (lf 31339638579221) (lf 1062930883167961108) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241869901) (lf 16375513192) (lf 6241869901) (lf 6241869901)) (lf 3522881) (lf 860285394758287372)))) (node (node (node (node (lf 4630585349) (lf 882810540257738772) (lf 4630585349) (lf 4630585349)) (node (lf 31339772796967) (lf 7453367392674450538516) (lf 31339772796967) (lf 31339772796967)) (lf 1827031) (lf 3318163)) (node (node (lf 13892706443) (lf 14765514844) (lf 13892706443) (lf 13892706443)) (node (lf 1026932878649892996) (lf 134148204068902) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15772246187) (lf 112160655638556)) (node (node (lf 85837127537679366701088780) (lf 972885277557686280) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 59929625468941) (lf 13288128568) (lf 59929625468941) (lf 59929625468941)) (lf 16712130743) (lf 100066027552796)) (node (node (lf 102816082649227) (lf 1098955282677432332) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804116164807) (lf 8117513256112264724548) (lf 135804116164807) (lf 135804116164807)) (lf 3293443) (lf 119859653066816))) (node (node (node (lf 40133315338245) (lf 12819185706) (lf 40133315338245) (lf 40133315338245)) (node (lf 94905178124558541550600218) (lf 9932963860) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 942183) (lf 3457393)) (node (node (lf 10134659219) (lf 1062970471157170268) (lf 10134659219) (lf 10134659219)) (node (lf 963883583378350214) (lf 9002893906963499352106) (lf 963883583378350214) (lf 963883583378350214)) (lf 7449731119) (lf 136351522422836)) (node (node (lf 121508719730837) (lf 1062964968028782600) (lf 121508719730837) (lf 121508719730837)) (node (lf 1695823) (lf 1098999263142838328) (lf 1695823) (lf 1695823)) (lf 140754200477940) (lf 112160655638556)) (node (node (lf 11745452175) (lf 8707745985290935238668) (lf 11745452175) (lf 11745452175)) (node (lf 8120901705) (lf 129755660517446) (lf 8120901705) (lf 8120901705)) (lf 3391773) (lf 8265123242996786741326))) (node (node (node (lf 11476885643) (lf 12818645048) (lf 11476885643) (lf 11476885643)) (node (lf 4094124085) (lf 11408850982) (lf 4094124085) (lf 4094124085)) (lf 16443613413) (lf 98965710602256)) (node (node (lf 810733704834072708) (lf 945837291111350280) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 13490503876) (lf 7305757427780161077298) (lf 13490503876) (lf 13490503876)) (lf 16175194349) (lf 113262583201856)) (node (node (lf 1269903) (lf 8707529812508821061644) (lf 1269903) (lf 1269903)) (node (lf 133055538446547) (lf 118759872987196) (lf 133055538446547) (lf 133055538446547)) (lf 2105591) (lf 8043600170231632674868)) (node (node (lf 133603213615283) (lf 8117513225325939146764) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003542139083) (lf 120960372670546) (lf 138003542139083) (lf 138003542139083)) (lf 3326259) (lf 122608163454984))) (node (node (node (lf 112710479093893) (lf 1062972120760156228) (lf 112710479093893) (lf 112710479093893)) (node (lf 516155) (lf 13153894438) (lf 516155) (lf 516155)) (lf 13282160193960349040712) (lf 105562780467216)) (node (node (lf 6107389979) (lf 1098976173398310920) (lf 6107389979) (lf 6107389979)) (node (lf 129206509461643) (lf 891816085010481208) (lf 129206509461643) (lf 129206509461643)) (lf 9224480056519836713138) (lf 123159664394326)) (node (node (lf 15100813469) (lf 801717703244398604) (lf 15100813469) (lf 15100813469)) (node (lf 7852499033) (lf 108864805060676) (lf 7852499033) (lf 7852499033)) (lf 8658034785) (lf 8265006138411358617658)) (node (node (lf 64324987412501) (lf 765693307493105684) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241755165) (lf 9003002015344788996178) (lf 6241755165) (lf 6241755165)) (lf 3293509) (lf 860290892316508172))))))
set_option maxRecDepth 524288 in
private def p22955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6a2624c4611891325e050809d002d3256209858708512a06540836d070e0e0c5114a8195020dec1bb8a24950329141c78b9c93eb32544fa838f150132561bd837713e1324e1bd8b9e97430e3c1bd8ba0990f05e464343d981fe15241a983d899230684128442d882610b2647c3bd07661bfa646c4c30982113a645c41302e60fec21449d1861e0c744e84c89945a2eac1b78ba29537294c5d8837917fd2a1627e8c8893f3107c29282b3075122ee4fc8a9b06f22a12415c82b11760de44404c89819e0d8a4a7c9a7129e0de44d04c878826161c2148c370519184e015861284a70a141294c8586420a8a641c03105453206062836498ff107c20d83ce98c707c400b819f021a09525e2c41d083e0d7a5d3c0c506c52e0623680350902279e02289cf8c6e16ae30f85aa8bab318c2ea4255850a09524e6c49f00c606aa4dfc4670422063a4ddc45709011cbe26784cb089d1a06340806d0e5d26ce4d98ba705a62e024d9c2d9059a2f1235fc6bf136626ec18789e693671afc4d9830d137d26ce18986bf939e273418c89b28d671b1435f86b3045e1ad206fc02d01bd31f62b3855d0a8931ee14284ef09e6095a5d7c31506222eba2ffc61f0bfd142e233850a8b7b187c2de4c798052063a63bc45f0a1531d6224844b0aa931ce1418593030a0a52638c593087131be25e8281012206f2636c4130b0610aa635c421083e0b1221dc5930875176632885d88877106c0c2843a98d3026c05a4c6798ce2e6422e8bf898cf116422d8b9a98cb033c1b34c618b4e17f262fc01f003626d2616c27d1859316600f829898af00e405282c498ab2e4c18e89d498a701641814c4d8cb21752623c15902d602d208fc4130856047c2dfc6230caa16fa044c49709a50216042800d0111311602c830497a72f4c5cc8c4517112f4e5e98311061e276a5e9cbd3063a272a498c91b12760c3c4984c45862e0c3c4da434f884202941a74c43923624ec18e88ca987f30fc5cc831b13b530fe18c831f136930ee4eb8bf1063a2e52257c493095d30de2fa86278c52189a616c179051d2a0e0138005002d29961428551098215e20a6c4fd019e07b20a5c14b02a60532329c471006e0aaa2d3c6530b4d151e013813b01bd150e2a3855f0a8528d630185fa940f0204091812f02d9193629480f5044d183630686510bf5184e19782a28b7718ec2dd40e9892a113a071c0e9001e038a2e5c0570101171620d843a8b87281c10b8a108b331544128403f81be005400280b30101001606080bf02d9000e01f80910006166400e8019000a11a462283311482063c5fa8b3103e6083c10c8af717f2170c54a4005803e007400c800514422e642318b11031e07cc10c820f17362bac53f85c38a6630da2d0c4810b3b311c2e14005803e30fc00f801d003228a40028a828b3330ec61684690036007400c818f12ae08644ee896d08aa3162001c091007e024c054800318ad0d3e268834e800700742e58c4d0b3216741858325146a000c63089f28b3b0064041805913e628d42448c5e8b3311a400c8c53031e0c2c19281f3041e08642cc8453152e29ac5458a650a66000c27486130a061684326459988a611bc62a85c30b8a16642ce86310c1e12040018bd50a662c8a001c0031885313600f801d189a288262fc453000611bc62a85c30b8a16642ce86310c1e11fc25382ee989b007c00c8c4d031e08645cd8c5f14fd3136233801f1736007c6268c5f88a611bc62a85c30b3218c4240853316213176210834e95072a0c0c7821917692a0e2338bb48b97007451f8c5d08d2311418583250032063c107800300022a4c5e88b2f15062bd22d1c5a30b95311600c8c528c13187c3044005831e083c0028b189507087c24482ef18be0642002c019031e07cc002800115da31145414c5d803e2e5a62bc091007e317462b4c638cb218f262ec4690036007400c8c2d031e31744ee821912ad318662a8c5f8b8a194c3074c5d8036114c62c896c98b719443064c5988de31542e185990c621204299899498af00fc61dc01f003630ec61646038b32180a62ac00108de064a629c469054531463018c478ca218c261dcc3b12d130b66168c468b9b19442e64c4f802a039a626c01f14fd179e2d185e69897178411b4c49865a0a8a319c59d0c65311e00d89728c0b16743024c4389120bba61dc00108de064c2e185990c62007c00d801d003225444c78c47031e07cc6218219187630da623c45108ce120461dc533138130b600d801f003a00640028001187630b40f9895d0432266c4f68c45843e13a40c881d30b8a194c2ed4c4392a2083c4c14c418ca6171261fc46908c62eca61ec465054530ee6168989041e257261cc0c301cd30de000821f046e30c40c84c358ca2170a619c01b13b130c62e186510bc130be2378480985b063c23489bc985702bc614c6250b6319042d844b581de03cc00b44b1896a111425846d181e203b400b4513883a0bc41a7428d84fa0a32286c513088e1432362c6d1185208b43624c298dce1b46118822b0da1309e1de8c25875e1c02611c319126d30860618c1f89e607b260ec15502ba052260dcc1b164e0c745874c1b862e0c4458d4c1982ae057c0a4492985960b6416a8928982f15942ae810504a530560618016981f00ac6074c13804e039a608c36b06fa291a607c3250545) (ReplayFast.packedGroup 6 0x2f5a6c7c2e50579337e0b88cde90c3087c4304d8d88be14426c5c4930965362616c80449b0f009c6c2c0c501c1360e2228d81889a142211ec23d0d8510fe21f81d29aa307a40f58879801e209e223818e8c8f191c281481f9b0231bc6a8882710f20dec40f4827871e0ddc4134d8191660a141438d8098df0a14143820f18dd3606279821103d535fe0078015010535f600880829af700cc0204d79845e1aaa6b4c4471ad135de02189cf08fd35d629b84809a6f15dc2b28d369ae711b423f4d7189e20d8a6b7c0b91039167e304859e8c03007c30085ad008935b62338219031d35ae22484b29ad311342594d6788be14226b2c3db06bd358e35988589ac314cc3ba4d5f8016004c0724d5d8a5a14326adc035008906b624f80630359110622084809ab318142cd4d578cc208bc33142a788da0a9a309c4650c25355619882a29aa713c42844d51850a0a1c6a7c0cf09fa07c26a6c02b05450a7e198829e9a970a1414482830daa06643564d49850a0a2469c4d478aca15cc29f4d45850a0a246614d4388d231e26a0c46318f134fe09e8c129a7b13c42884d3b850a0a0c13a4d3980ae069214ec461065a0a72155c2d308da00d41554d3789c634d6144828303a134ce1ca8ba69a6303140724d2f98523472696c4bd09b132b62c2817519590d761ae83aa99ab13ec66a4d2b8abe0ea2694c05d00a60ce21a1c17701260d0c2164d2780fa05ec0a44d25854a0b7a691c1110aa60fa2615c0970132005a1f9cc2b04f90a060c2828085d30fcc1748bce9a43060c2e24d1f8b0e347266ec17719b934760bb842c9a371b4400b81d9044d2a0e02b8a829a3334645a0853518193466298853716850ee638486ef07721bfa1dbc3bd07761bc21dac3b5076d2f5e07a83aa876f1bb41db86f0876b0f041da870097171afc1478b8b063a2f5a064c0cd019205b21fec3fd07e61d2268bc4a70e1d345608282710285344e142810502d9344620184389a1f041412a4d0d82f601f404c80b485ef041c17b83ea99d706a42648cea9a17134405283509a13083c6674d0782620012682c0571a0533ce67982989a0712540d44baf82f22eba31ec4f30a1d08fe2a4823e8c5b18b431e4d01985202b22dac58302ee16d267fc033032933f624e81aa8c2f03b411143438686185c3124cfb88c612b2637c0c303d1175e04980910eb508fe0cc8c6f0bae08fa67cc19918dd0be617c810f07d517ae178855d0ac20fac0af8c5c8baf17ac2eb4655806611bc32a4cf7804e020267ac15f07d51106319844099e71204678c6330bf933be0bf8cc499db2dcc50b838f169133ae24f8c5c99d311d41614ce7888a11342874b5986222d62672c1cf0961338e231818e8c4718743114ce182fe101c6624cdf851a04842e085f499bb024c05645b58976024c2da4cdb8202040c00b4cd9820e052231ec63d09b1334625e80910c42189462685b10c7631bc66880ac99af14842bc4cd589ee15e2669c4bf037933460d984d8999f00b40c74ccd8bea189c2164ccb8aa20952664c091097a16d232cc6590159331e04880ac998b163c21c4cc3892a069a660c465054132fe0ba806f195932f60cc823e97032e0426c4cbb80da32da65ccc29085932de0488199015a31bc62685ae996b1b441144cb3812a0d12658c55307d916fe0b9806d18da16fc31281510b6202b2657c44703d932b61468c2b0159079e2a6810903ce095a655c1e3044532a626384e2994f118414e4ca582fe101c21c4ca3820e0faa648c15f01693226149859498e3060c21c45bf82e616fa61fc1110aa60faa26ec2ad0699135e26e855709ad30ee2c2828c985716cc2fa45d1851a06e42e885f2975f161c14645bf98da16fc090464580b2021a2f6c5ed0c892e0632d842c940f10ac32dc6270c85196630a85ae8caf016c0318c5c8cab00242cf4651985631b22dac0ad09b216d4322464f898a138a325c2ad075119060cb823e807f009c01f463f804e281a314c2d31701047e0b9811e8c3f2a0464445f9987e30ea1ecc41507b117de1448c90851f0c5c5d74281883631c213ec27d051d06f614081bc8857104c215434388320d0a2f6c5f90bed16d62fc85b48b8318a42e045b38c5216ca2d6c5ed0b59177e2f685de8013187c004463b8c8218fa30bc6410c2d174632085d08c3b195430e45eb8caa17aa2e7c6550b9d18b632c862c8c2b196430a45e98cb217a2317c63b0c95178e31d85e28c23193c308462b8ca218aa2cbc6510b2d156e32d855a8c5b195c2ad44418c5a1102315c62b0881167e31784408013167c004459b8b3600222cbc5970011328619e8306993f00bc151423f84fe08fa1c9c41707250d0620c8340868b10641a24429882610a2212c4130849109e209842698230e146084c9582f23252636c17718d930b62c38c2c98cb13f46324599850a16620e1c28903850f9e20e83e6869b10841a6434b88420d2a1a8c42106a10896143822484530a1c1144257850a095a128c28504a1093e142824e8757107c1d543a9883e0ea21d3c41f074d088e1438222844f0a1c11343a5883e0e9214ac283052910de20d843687db10741f643e9883a0fa21f5c41d07d510d620d84348867106c2194439883610e2326c2870c99327609f80e293eb259453781b314b122ee4fa88ba94b729ec52d81b312cd326e0df8c9980b6)) (q (ReplayFast.packedGroup 6 0xe4a3aec03505561d740214e2993b214cc4ee4e279196276416c89b49c4b15842b7853e8c1318246d745a781de0d922cdc5a70b3526ce1f583e702160d8a212c5830849247e4d9891e9ae700d47038d729837001407b4993983626744c7830f1325388e088810906c938861b283a681eb03d41144e1f878a1512562c377158938764a38bb3059a2f1a6d7c4711b5d386e0aa83a897b32aec56082cd11e10b461688bbc93d72f644f58311176538560658e148cc319a432f822d0cc13866386822d0d9d36761068d9c920f2d0448382d91635383e02a8e0e98c3050419a49498222095a4a1cc61009124a60198e008b3b167423f491f928624a448f492f925e252416589249c2f00ec1ce82c29c2b090c0f74e139452294452b4e118b3a06526edc00b1bb5383e09480808c13172430486529c1b15842b785070a7d382e06181ec9c1305040424b8585a60b645c24e07939e010a604c5331811381600a80809c0703241b34e01803e010c6308c589bff04141294c45865231125edc05701052ede5db8bdb062227ba6fec2551a1e04340434df9803e0b640198d9f1bef1fe40214df382f6050a6d9cdb3053137c602f81a89943125c650462387e2188a610cc8f1841378e22f84ac9bc303c4114435d8a420d72688c17f1a210bde20282f68bef15442fb4dcb84ea09ec08282568fbf115c3ef4dc587b60c1a073c02d027e08540734d6d880633ba1f4c10707d133c60bf843486b3152c1ac4caf80760afa641c15d02aa05121acc10706b210141f44c7f892e0c2263bc40506c931ae01c816c8683024c1a043bb8e160eec3794a5187120e3c5284919923231ac63b82d3172d31ae635891a923331fc635891898ff2dfc63bc2d9059a2ef2635c9390596249a613ccd503dd30960b881750cb91ad606b86b49843309c38448b78992113a2f5c40105e217ac21c815302ae0fac2b48c5c911b024c25d8344910b01841f083069103015c0d5487b82f601f4634487182fa0a52311c3af07b2188c2134865845e1c2241cc469190520de27481d2905b11240d3481b88be37ba40cc45f18ee1134256480d803a356a2eec46900621772405c2c7054116e62d385b8900320042378839105a15c42b185450a6e106c384841f18492006004881b100211b4442480188de11ac20f841d08420af463582dd002637e41bc8361106d002606980088ffb158c20d841f0ae214fc1e747f9986a16923fac02701c91fce01984810b3a064a3afc05703511d762d6860a853f1184015829e881700ac15041f5904a00266f88009027a106c20e840b1b9e00246f881f5116e372c1bb889683eb0cbc43b40099be200243f981690ae21ff411487f503ea20322eec2dd054107d66e5880b083e107410c85dd184220043fc81f5043e1d7c1a9875c901b158c2b8853f1032372c405836d18fe2032328c1770ca1215e061820f195e3422420c0330c03180462c47f1838e172a004c0091bc21fc441288411b8206bc435483b802a003407047f1915e1fc4004482799e226ea3f8cde1036621023efc2d918b103a641381ec8013002407488ae8faf0b6430040e9836a2094074886b0bfb08542348cce81d320946f88009036a019c20d841d10d60ce46f14009904a37c46f38df31152379c4408dcb0ad6058c2b88009005a37042318d6d1a12223427f82530bf617f461a863301d22194429883b0fe215d610f8d9a81d3158c2b8853f1152379c4408dcb01d231fc44e40e9915203a42ba82d9137611bc1bb88368aeb1f7c0d787d681d322a42ba841f0ae2108424a80e9035611ac23b801109020b1c15f482f88de11fa2eec41b083a3712004cde71b9621c4027887b08c634244258857105e1f8405e85dd00660022440c45708aa373c4404df38046006c3f04891822a103242bc87b109602f42758dc303e6215c0e9821f105d22366f9888d06ee22426f9c8a90ac6106c20f8571062237cc14c853d058e0f326f9c3111bfa0a646f98df69bfb0c4416a8298992b05e42c3827d186e32526fbc87d117a0ddc45c4df19be2209240dc46f103537c66e588971be2228c1b988b6913b22746fb88bc9bf7372c44b4df988de20ba44ec531113937de29b88649beb030c0f74df38836107c16383d29be3373c4124def892a12b26f6c65b09b137ae2338de9842e063a6aac02b08c235525e2c41f083a0d845e28013089631aa1ebc48906260f5c1754d6b888635aa6f3c32d1bcb118464f4de3827e102a6f0c41d0842377e031849f0611377627981ee9bb700440404303883a10841818301001a11141514dd988ce31e26ebc24104e9375606180e49ba71a9c1fac70707ea1c2a6e8c4f30a21025604a8cd29b9f00b46b647c7883e10741f887c69b9b196c26d46358c5e18d26e5c41f083a371a06fc0c301bd37262788bc49b8f03141b04dc5827e10326e1c463199d37062318dbf842a333a6dec41d0842124c1804dbb896236e62568493066d36de2a9811104a936d62c485449b6733c423f4db185aa115c6ba4c9182a632426d7c037032536b62b784e29b5712542594da989260c126d3c409020e10426d2c4090822368e08383ec9b430f5428e83cc9b3f11bc01981929b3b09040f74d95809e12246ca4d9b88de33fa6ccc46d05a612026cbcc410b35365618b82ee9b270c7414c4d9180c2018c12a4bd78a52) (q (ReplayFast.packedGroup 6 0x3902636c4430896144232dc65b18d92ac60d98ab095732df40d98ab89e0b16344384e51834a016c7284f038a3e15126e6c4bd0b0637340244cd18b0633440244cbb82de32ea48ec3dd06bd23e647c891c9e031bd411886b89d9302f476445df8bbe18e277fcb97063a2fd260dcc1b02d91afe4ca86bf16213a8619b8ea106791e1612e878483b307641114d9799b6050a0c9cd970325199e0ba866683a711bc10f84810c6230d42ec8195000e074a77ec04d0b2d3a660188e98895f1184257461d8a3a0e9230dc61d0c35042e087810a9df708441294ef98a9e3bac1f546e1830610d2365c6e1045e1b2a779c34b1de6317277ac11119622a1477a4ef782223bd62a982529dd7117c7754eb18ac2157c758410b8216005a779c15f06920fb2266c2af099a0d421a6c34b069a15bc0b283aa99eb0d2c1a6856919e932c60888cb08a9f152c2a7844e9de300bc1504eef8412063a776c02901013bae249844e9dd31814153460d80460bb430682989dcf137c2bc4ee5841e3752771c419082a105c20987c5055a1efa770c58909c53b7e28e853c9dbb004c0704edb8692394a3d5c4150826101420387aa9db30cac76bc05901053b561ca835e85db106420a82ec9da7014c02c8c5c85d7106420a848905d50a9e20c8417054d0bb602782ec9da30cc40424ecf8b1e10ca766c03505513b2e017846106460a8a764c4eb03a53b1e00d80428faf00cc3eb4ec5806211a40c74657898a195c6814ec3850e147c2bc4ec18a3a14fa67ec24919f93afe27c84f50af11486290857909f20eaa75ec4ef09da15e275dc4670a213ae606d80dd192d30b62c3817918593ade28d8519089d36866d0853e9d6b12544404eb38b1a3ab2758c2ad0c9605941a84eaf83a23a5e05284d11d2d3ab613988708093160c68e40478a3a0ea2000c0490002011a755c2171bb13aa61388d0e9d4f162c1e484329d4711242268ea29d4b037403f814a9d470d9400982c09d43124c1844e9f857a0ee474ec4750af13a6e23082a09d3311a41504e97869e27340e14e9580720afa26dc4bd09b50a360ba828c89b715f426d43f387e602b26c0c45f1b0212b2749c4f106bd281e5038bb49d07101c6784cad812632b2723c443089212b271ec2bd058600e462e4ded892212b26bdc01d1af5361e09e8d868b0315fc2c04d218422142a06fc20f01bd32ce2918e3c897f12fc6594c3b8b163482294c54d1c8d03d629480f486bb03bc1ae42f78a9e0bda601cb31132a0c745884bc983662aaa5dec31b132919161948644966f125c18042c985922dfc1678b9685930b541648bbc9627187c540838506d6292a52bc9cd066d272e18689ca934f269c1bb89ae940f300c1bc8a56884b160c6f684248e03160c50384d88ddb1c0437645ed8bda30ea464c8c905962342523c2d9059a2f222f6c5ed1d0528361b7838117fd250e1c3837f06da291a492c0331bed24765048a1106ee283247cc8f9071e0de459b48f9963a0dec58948e589ce13a447c48df923a236446f837711c9247648e838f06f2250248ec92506f624723becb1112060b645974393872623c2394c90d16c60b645a34089868e022227ecc59003e250a067c4fd019d1c8e01a8033150d0ece391872904c61df21d8c3b107653a061ca83cc9a373a0468d472384d209743914e918312005a34cc6990d492e062c18b809a37346c3714acd93b62d940d78acc9d1f0d4c5f14e8d81920d825c0c4a7170102560cc809489b711ec26d4e8b830602d2432c8650d990efe5238377144d0ede1db86ef077e1c22666c58504f91b2611786c88cb7196c26b4c2d999a30b2744c2cd138d30de2c18b80975f05e42c3842d186e2eba743c07500f61b42742c15502ca02d2741c58509b13a0668d81710d452e360b886a49717117c31e46bf86222c8a147c6bf17160a3c18f831b171939fe1d8891e9cfb00dc0ca426184c21cb22c0c5810f4139ee5978531166539e65958e7797da14cc5f44e758c4a10b2739c179085919a609a8186819f033c1b2465f8cbe198c11886689c37386c2e24d579aae19a2738c153087139be0bf85c48dab2e4c5f5830f17991a6634d822f0d311b0e36a822f0d8539b61ea8b2a9cd70e5416f4e6988e60b12733c2ad079d39961888a2a8133026401e4e638d9e08bc3724e61926a2ee41698be89a3705e40b9869a9223378468d47018e020b5416d89088e032d2c16b89148ddb2dbc5a482d912210ece37683b30de10ec61df83b10e01397e49a8b9305b22fa272ec01503dd0ee623982bc876b004400586d10079099e1da83b884b7096c13387269cb708c435b4e5988b6380272bc4970609142e279850a9cab0154029816c9ca700e41604499893206a2728c05f02d9393e10482569c9b0b644674087804e021c00a80e09c9712640d34e498052172a723c27103be37fa69fc0c31a7d39161bd8b2889a7112c22684d29be309446f882529a430f246904e43891e12b22adc61d0ab522de26688b69c83077c1294b3b96762c5418e89969c7f009c0704e3d83b6089271dc5610ade141429f4e39874e0e9407982c09c6f13f42274e35878e1512719c4b5075138c6053816c8b4f0ea42d383a48f7b0d8c1f647698f6614043b4476b8f7a14043b54e2f965e2c7c1658b109c5b15fc2164e2b802a004c053439395960b6455d40eb81d6) (ReplayFast.packedGroup 6 0x24784480980123942400c0091e191ff60048e8c8a43002429047eb8012309a3f4c0091ca91f9e0048ebe8fc3002475e47d980123a7a3e6c0091d851f060048cd48c7f002468345798012344a2b8c0091505032600480c88ac7002431f441f80122992002c009000900fe004803e883b00242bc416d801205b220dc0091d7e380a1fec00918d60b0218fc3fd063d0fd62c583c51dbd07d678b8c3e82d313cc6ce415b88e218aa004c15b0836107c0b48009079e308441488bd0fd600744548455113a18a4443837b178a22e20b4c15b0ae2158c29f415b915200240fa87c102d21f9c6e4889702b607d20b4c41b083e0b1c74c83cd07e9056e05d8815003a05a40ad88a30836107402285a90b76224406c47c19b921f041bc87e88f83115c01288010836107c40a82d90f821f341e7852d13ce26ea3e6c37911711f2e720844e8f931d7c2228c788f8f00c462447c191520b6c40a88010836107c4128e9d191e3c6a3ddc015035505a642e81f503ee081400481f3083e10740b4885318ca3b14415416983ea07dc0f988a902b6228c20d841d0a1a14b40b4840906162004762884b104e1f620b4c4670ae205a411484f30f0f07b42b5c00f031d108610f8ec887eb21f416d87e086070afc47f415b82b6106c20e83f506060fc43a54303883a106c1fa874882c711140c7415b87de058c0ad8009028a0c0c75587fd0012158c20d841f0ae2150461088bd071a20a21a9c00d002a0392181c16307de056c0a48147060601fc1a987c710d6019c693841d08420fc41d787c10d1a05dc049856b0ede1eec216476f8afe161c3e68eb30f3d15ae2b58163083a1dbc12f87871baa094a3ddc6250b623d4a1a9c35307de056c0b18dfb028d0d4e20d841f083a1f241a987ca8e773c0436e43038606106c20e87bb07e21ee218fc3fb07e21cea181c30311160c3443b831f0606222c18a8d5510110c0e6de8302902b00cc41a4803801635f218fc303115e0c4c4454303883a10846298303102a21fc18f8802902b0c6418d881499a7024c6694ee789c23b9a7c4c4a90956113a77dc2171df532f62838505089d314662882aa837b06f42ac8cbc9f0f0b0c48c4f858b6602b2513ca4d1822289a7c1c58b18ba0d2c0ab85c507920f141614f818b263292635c03b18d5348e08885531a462a141294cb18146005a622cd23188a32c27bfc3af175d3df603a80b4890b00bc6984483890a10f42414e9d803a01121ecc4731d3903ae1ec80ea847f08fc19c4f7b8a3a0f1c6da4f5982c23d62785c3cf05c52e7e1bf8b9e8c1b0c443064e738b0e39ca48ec4751e15199e27c891c82f305e433341d981da0762257c323095d13261998e0885ff132417f4f7985161a623aec2d30eb928361c38a0c847f0cf4202830881ff03fc11f409b8136317228bc5830a2d3dde2c58438860b3dbc1824f75844a088c2af8155052933660be8cd89ee710041404f718c9a0f3a666c17519993dbe20083088c3705940e143d98c360f627b6c21f13153dae26581c296270b3400f821f1cfa17242d58d5a9503094c1278a4f893a1d7a4a0c5390a7615e247fc51b08ed187e540861f1626293a164c2c9123d239647288ff09d625025cfc38306da2e7a5a5c37f06fa0da45d14915934a2d8408c8a149213245448482d31695245616682cb1229332664881428a2f05dc66440eb8a2e03aa7b4cec1079a150a7b3c3fb0b7d3d962c6858903a13d8e2c583c90a89373628f8228976f09bc4384b8f8a3e14fa0c0c1810529274623d8dcc8b372edc4e88b8f062e27022adc59b0089145628a855b07b103ae1a980ea98a331446cc4cd182ee33422c8c5911d593d86127825102a6157414a4f5f86de2e7a7aec36914453d6e0368cde9eb3058c2bc4c418a3e08922edc21f1d92176c6208e7c9eaf04141274357882e10541ab4f0783ae089411185671e0d1f7e3eb87de9cfb11c473e4a4f949e0de45fe4f55842e373c0a54b13875a2c4a7a9c177015934062c4853e885705dc680842a8e0305dc3804f51897630da7a7c1b519b93d360ae8155028d3d2e5fd8ba506ee30125c1c2d317053d26262834a8203040406d81469e8f05f413981469e8b14ec2ca4f438af20f8c78a4f418a0e150a51dcb9317da0e3c51d4f3f94860de45f2488f863a0c444474f3d80c20c22247c48f092215e2718ce551c613c0e2ae84fe99db0f6c20646cf861e2c8a35ec6bd0d9d30262b785610a890bfe04f82fe9437302460346e58b1a3c0a35ec6bd04561b92509cced1e7a284c1c18a1a9e7b0e141c38b4c9e7728b41bf8a269e7313c479bc2171d753cd60d481a51e6712741294f31842e143277fceff13b13cbe22483089e5b14741d34f2b804a0a62794c4b309261afa793c05318b93c960118db388ae11bc6d94bcd979a0c444ea42ff85fe3172791c4c51cd138b60bb8e2c968713a40fc81d2904f0b6441387de95632d0c558899e9e43154412b4f1f842219326bac46f1ae93c7601980449e37273c2404f1989360f7c1834f1780c6127c0d44f159d7e0d92789c30b10713c46278872187b60d92130c445089a144212dc71d04b6098439047618ec209743b14f0f865e327a66bc41f19ad3c3666a81f09e170e8c1624f09800a03926f4c2530a9a14420a7c17b028d02be22f8de8815702ac0a780ae9e0f05741294e418a9a)))) (q (q (ReplayFast.packedGroup 6 0x22fe065816c9027077c128480f901e0c6418d8812901f22fc18e880e9f371f9c5164ec3896a0e9a649cc8d1f352a6e54d8ec319260efa7fac4b5072a00f27f9c0c91051335e66b841c9ef3041c7bc4ff181b6037400b4f7982c23d640828f78816b05ec03e80b49a4f349c03e8c90984f123c6134fb199b63ec27f7c4c1098632f47124fed88921134295841e9fd704a45414fe987b23b9a6c5c3231b153f9e2ae856909c53f9615982b51c39288e0b08a229fc7092c6614fe199c20f3a7efc15d00ca1b4238ec26b0e393f7666d88249fb73b4c1624fd9950a187a7ebc5530f793f560d78b009fa7117c7e44fd180fa3b7e6488ede9f9f09843374f0d83da372a634cc91188e31a47864fcd800a0382743ce871d09195e32b8d031f9700441624fc98fc214227e3cd77079d3f1615983ce9f870f3c17245258a4a11da7e0c44f1d1b14947464bbd977a2cb27dfc40d1d413ef6142816c9f771ca40d883929f7315942bb84e29f6f11bc2ce8d9a9b5b157c6d64fb584ee09ec0eb82569f67001471f4fb1915e09da4bcc979036226327d7c443089614227d6c30907c20cf27d5c0b31506002448e4fa781ea0f427d2c49d034d2ace7d28fa70e5925ee55981b5036225ea559c9a503662aca4c7cb1b131e06cc5544c1b955626540d98b3097b3127420e4aaf8012306c0b64aa798d63b043ec492d925a06d40d78aae925b2c2c0d98aa6919323245ec81b312593ea6104894884b73e9412d4fa784ba1c9a3c2c7850f253e9613482630f013e8e01e8cda8f231e4412e87828deb1bc4363822f0db509ae132826b0e591b7624884b28d931bd436486dc9f433e840fc820514053e865218f9f83ee2be274dc49318b9393e0178e9a924309dc727827a8d570e3449046a98d521aac3574f9d873e10727cdc4a1089d3e6602f81aa8f9f15fc3e74f9784ae15342a84a5391c2294a2a0c56f0ac2150274fc285083a107c74f4f8b8ace3e2a123c24710113e56588853317353e4e75b853c9f23124c0324f8f94162ccc1c78b109f1b117c5b646ab845a1aaa784c49d1e113e2e25085269293154c4a44f79891e15525c2c13517093d0e1048257021a04247484f1b88ee113a78ac58d10b92dee0088b7a9e1b00241624f098492069a780c7e706c50bd617a8c5c82c706940d3800d02c527964f1853313c91c6e036871a971f16345c74ee780120b0a76fc17b02893a264d9835e9363149c20e48c99362232416c8e88980f35dc0b64ba99dbe0b7a4a2c94517520b646034edf85ca0f1c73449b1936226f416988c69d930e2c1df4ec3877e0e3c54d4ebf81a2005a75ec4911d3f15342274cd799ae14942274da19b420f52746c2b308ed39963fc80449cc700a45ed4e5587e21e7a728c3f10d19393622a8c518a66314271cc1e704ae15462a8844e94572fe42998bf49437346450d48e394aa28ac16c88e29c6b270429989bc9c630de41c789e09c531f9c4b0c0c906c525464a8896106ee2562676c9970a62266a51bce65146d25564a8895f061e255259fc1390862061a58ec1410b9528c62088ced0671170e2e18a1d943a0e2c1c68b1c943b2c5c1c78b3e8b87170c5048a0f8712283a470c385070e0e045d848db87b20b0246cc8d9145223841668a3091b3236416c82cb11b5236646c82d31439149e2938523089d38762a78e0382160faa5c2cd7f010603dc3f4449b893610725bdc01501ed091e123816c96e70e6c2954b6f89961cbc29481aa874700ec1d14b6d891e12b2582cb0516da2dec29a8b6e96db14cc29b8b72968b21cc3ee82d910d9285e6088b6d0716285a496ce1d170a248c165892c9217162465e866f9d6e14fa038c07100de19ba484c90912162d126fdce29132937264f18e4d137136f606d8c2a960b2c3458485311609367603b8e90968714cc22a8b429afb123c2594d7785be0e741724d7384aa15443e54d3d80ae2a040d24d2b80aa0202689c39d01ed341e2318dee96e307c410d45e78bce2dc2674c1a10f97062c3e54cd582be055c0a34c6b8ace157429f4c658f2209a439c4c5386b61032622c057093e2734622830898930b4c6b94c2f830e05b2613c45f09652d562378a7292172d5416c890a98370e7415f4bc5806611bc6bb4b7d8fd2020a5bccdb50a86117c75b4a83816602c40b64a7b88ca34f2532c15f02ca0342395cf790e55292e0328016945b153c1f3470d9cc61c32511c56d07d528662b985650a81250628e8e38922f1f040f648bd89360c221f2c3e51eb122e62a783ea915f0434454c109002d0e8e1d18ce8914710d421981551a5522760c584b2912f30ac05a48919b6e033a445c72f110f325c0e1487f806a0b4c74e487d83e63b1231bc455185d179e31b85e716f118de5bc82db122d179e762887d03e611a443f86370c7216ac2f38b0b122e08dc53d8033043e3a745738d09143121fe7628b0b10fa21fc5be8455090211bc53d487f90fa07cc6e7821114322b9c43f85e50b56245c00e8f1d14f521fe11b821f14f521f629b8b0a90ef03d454243bf877e21dc5258389144521de1b8837314590efe1df8a52863f0c7c64a486b80be05b2130c45f1b1a098427684ef10a612b242ec51d1c6900260048c6a87b300241ec485380123b9a425c009128120d60048e30891f0024247482b80123d0a414c0091e2920960048c1a902b) (q (ReplayFast.packedGroup 6 0x245d2876e8683346c07c815d0452355c43284290c4218541a0872b1a521e5a442c1cf030e36b47dc84e3098224b44168b270bf22f4c4428f1916733c8c02e8c06964f1cec364818b044a076c646482d89c6130419c831b00c23eb218dc2df1f72073c79180091aee2e940b64197867236447d6825481d307240e682df1b5a0b941748f1717a60ce418d80e904fa399c0cb427d8d921cec6f08225045206241079004832f15ec78b833917a6065c16384d514d21e1460b827d0f2700b4772427d8776073c0a583ef04fa1e4a074c1c91fce3ee427183d90982384c725800d0022005402f8c950f96094c07a80e886370b7c1728e6705d2072478b833917a6073416f8dad058e0eec18d86c90e7603d46f08f07105a0b1218dc1c91e2e13545348785082230fc18d87928edf3f1c0b642e9839e00a41748e0f039a19a40e48fb91fce0b7c3b78b2500121fa40b6883501060d2419a4b259f8e0b9258ecd3904e21f223e1c0291c1e3924490476f839e19a40148e0f05be00240a08b1d1dda2c5c00a8d771f6a03da3adcd5710ca0c4c2d886e90c4a39ca12ec67f04ba19f23aacd5710ca05dc1898c29084d0c4e0bb8cc719ba1d546bc875a85d30c4c0e682e50f860f3c01481cf010601647f3808505be3ee41728067077603d46bb8395055a1acc3648d5710ca1fa46d18177026e1dec66e82e90b621dbc73a47c385ca0c4c59283ce8ef71ba43bd822f0f852c9616f8fb905ca00a40e681c9039e03d46bb82b5072a0ab43598fbd162e336c03b8835002e04dc06889bf077d0c665b1890d168e2ce453a4313964e3f0a186c30d06260c645924b1b8012005a52ccaad1552235c52c4a6f96822c6c53788d791ae36ca593c1cd0392407a186cb1b167a0c34593501f858e073c26a82e51f723f9c16f8d77056a0e541568b17203e398c7c58d0f0f0a29a6584890115fa29a4810c01f1b65407e0e780291f722c5c66d8ba500ee005c2b180d1137e3e3a58bc187162d3c8e27182df00123c8a32ece9f0ace343a0b9c17702e6197280ecb3120372c040da8994961f1c2c1e0871087772c3c1dd4f8b98061b3c0148ed6962f1fa47764b0f875a0b924f3cf8b0dd111fe4f3847e86272c5c1898b0ea0331f9c1af500d9d462502367c6cf162140160aa8d968aab12742aa4ca98b1e32a27f9c333010932be15a803c8347068c0e14b89971205b262cc5270451278e07a82bd195e11d411448cf919e278c4dc89711677115c59cc7d718b12c562688ff294db14741614997844a0e8c1114905920a2ce458a82d9167629b459c89971e4a2c52563c1b3158d3fce05281c29f7b009c06080db00ee005a3ccc1a10f313e2e12e86d89ef30e9c6104edd883a0f642954cf780163b724bcc5270449235e00f802511ad21de43b8d4e925b24b44bc899c818338fc41d80c1017e2a0c67b4f5f82be070a7aec0c703e13d6e08980089cd33f946404ced84120892446cced133d00fe058803e8cb311bc4134093911a024c32c4e579f123b8271ccbcf1b19384e0e08498813722dc04d4c11897a30da065c0cb04a92ef606381ee96932ef45884a27916e0d2a454c25104a6067c4544a179822285c1c08f5c942f30447af8a2691c3285c5a4437d86fa2382669c8ff19790f7e19e833907be22f25e7c44d20092e8e5d182c28f5b36dc206473d87e21eb211fc23f20190c7e271864f1cad09f60bc827c86370c7c134873c862b2f3c18d83148f3b1cbc0e14799992e3daa3bfc3af0e051dde20383ce81d71ddc3ce879901d61dfa389c4bd09761c4a34fc0d70d3d325679184e2975b3de40a14ba398ea0f624e5c4d11cd10c6e18d89ca953713842558fc88f6b0abc179844e8eb312a42aa88528d0f05747ad427d84fa32542f78c4d0d0e1d6466987b4827304e4096816c8213042471c48bf894232f2094c135025205b23f5c56f1f15134e0f784d30fd5031e06388be946f3e2450fc4c308ed25562b985650a890efe54d83bf071a2e8a18bc955146e0c5c18e8a1e8603125c18047219b8a11343904b8987ca3fca528c0cb018e3ef40f547639c2629445d6449b8a22134c3f04497892e126a18ac9b5062a2e22188cb9706222f42135c26b04d21d8a605c2870a3e123a528ce1314a20e2c60549b1850e26c2525ccdb1495405e5b089d7022e28f2188c31113b12a2e53f896d06222a2a80ac3630c3d3c6672b8f190839404e10482228a8332f42a0501187f61ce2807cc3f04ed14f62b3855d0a794036518833c9edf3dbc19e500b86e22ff2804c40118e9401e0ac8142a00b111c25650039a9e086a800c8b706a13ffe2b3856908ed3ff61f183dd066d2eb65da838d17593df62938cb49eb705540a14f3b812e3df2182c49f0609204e2a688128f9f15f43e74cab81da32aa48ec03b12390c1e1ed8321088a0c1c00a844706c939761048241088e111472e81aa9bd304146f44d2984d23d6a62ac15f02ae05147da4ba59a52029a529c1370669289662a8bea8d9f1b3c598437d86fa294a470ca2511c23cea512cba517560e345124f6f9ede0ce2529c38314a50c1603183049ff72d9c5a3838f14293eb67d683388f4b16043d24bcf979e275c1888b949d9300b460a4ba386ea3b245d14ff9974e0fb27fbc22f0da5219643286e28d9b1b8c115c6bb04561b32363c6b704561b1a592c30f1649) (ReplayFast.packedGroup 6 0x31ac7608fef0dee0c5420884091b4e19747fc90031b45236e24986bf05d1233e5d7870a8c2b11b45aa459d810a35fc7318d0f100200a410d8083025e167225fc79500be16241dd84bf184e14e472f82e50de512fe1dd805f1fde0734282879509523e245bc88ff054a18541e682b9097d185602f8fef11fe0a941dd82af097f072438586e91ce6188430a86b1097e1bea3cac05f0eb73fbc77046d58daa1cac53781b114b11cae5848afd12020b6453446f18b123e9424e8e9f049a06a464d88ff00220054689816c8dab1cac483459d96f61fa21a2c6db1cb61bc2189ca1d1412283c50840e99a922f64440405f839a0d1423184e101d2017c1dd81cf062616742eb828701ea0f4c72f86eb0cca01bc4dc8bcd1afa124c29345d79aae1bd4364806f1c4d167602f80e9068a073423183bb0952175c07a852707a608946848d211fb10c4e02f80e9068a07340e484df0776073c26a806700521b540418ed306261bd410e80f513c60f4c5dc8be917262a3c2368e7d08ae1672189c31312311b5601483451a82017c07481cd08c60eec25485d701ea149c7be83d3044a08443ad45d78dea0f5472f434580be0f541a2455780da1a621a2c3450aae03a402f83bb039a1bd407a83d30bae289437545d780be03a42ab81cd0dea03d41e981c907760c2c46783391e2e2b1c5f5455780be0f5436a83458776397a189c2a513c6355c43283130b5e16c430a86251a3e347471685570bae0d143ca46d581d2017c1dd81cd0dea03d41e980291b5a089465a89bf00b21d6c36a86ea8eb701dc06f8fd88e571cac57e81b115511cae39581b10eb6240246bc1370fd11d6e16c8b088e572ab416c88ee87c33f9c48c864f11b50ba63be872a81d3017c1dd8e6c80bf0eec07482e505be0ba402f81cd07c2118c18584e109be073c6b484b30922124c18a83ef03921dbc6ab8c9500de0ab44028edc8af7269c5ac8b4687c30c2c26f81cf00ce00a40e4808300223b4c1858d6b058a03d43ad405f80be0ba417281cd0ede1aca02fc0e905d2118c02f820907c207340c481c904b20b7c17283bb0af609c466188d7044a088c293816509263f7a46bc8650eab2ebc374457b88c608240c482150eaa22743648dab0af61b74249822318aa3f7a3aac277050a138426f84a911ad19a60b28fde80bf073417482e5167a19a40c481cd039203a423183e105d20b7c17284e109be0b1c1dd81cf00be0f3c07a82b5055a336c3aa8dcf200e3f223aac3190eaa06bc4788acb15762cec52f47558eaa27741c489b486332d8c5a384570631269e4d389a08cd31bdc0e680e907c2138426f8669050a2acc433466988c60b9433483ce905b09a4374466985be0acc41686691f11017e2318d4500bd0f8617283cf039e03a41f082e905be0b9427084df01ea35dc15a82b3072a0e6c23180290412085474f81cd1c1e034413b8d9d0d910f8617480e905ca138426f81cd07c20f3a592c08300223f6a58bcb3b0fb90f860e7846305be0b9416384d501ea35dc159839b0d923a7c1f08b17156620c4439886d20421f72174c0e905be0b9417484631672063c0068b2506161afc7338da8967303a41748b2506161afc249889c964b0ba4603491d89c23c241ec8656906b22746b48d6b0f0a123c7838b72905b20ec416405f8952138426f81cf034e06a464d8f07106a017c5bd8fe1185d235e1e7883585663af466b482d89520b7c15682b319ae3efc2a58f888cd31f043f0821a85d303a416f84df039e0ba4334830b010a00a40418d6b0022014c76982c51aee21640944669839e0734174866901d20b7c27084df058e13540e48d0508c635040148215105a09dc46b88350dba020c4298ed3123a1fa246bc83110e6235c42f483580ee073c0148e0f1a82085410482df00122c94748883501a20abc3f38f88905b00a47078209050a09c412b8b171dda159c6bb822516f50ba607484e109be0ba418581cf0052020c76980111a820b7c1728d6b113a0b141cd8859091d0ba60e680e909c2137c16384d505d207245348d0508c60f843c28d6b0cb90f866a082df05ca01dc19983e101b60f3c15a8e9087c30f840b08159028d0f8623182df05ca0f847e4821a87c31f047e28f8885d30b7c16381cf09aa02142548a691a822acc0c48d2b1dda00546ed82850f963c1c58b82b301ed03a617480e90bf20f840e680e907760b9416f81c9039e399c66e43e181d20ba46014301861636b42fc8bd30c9e0c0478c83e116711dde10a8c9c8af709dc20783419f5209ea074c1cd01d20ba41728fe71b5a0b7c6948d1b19da0cf40e4834105620ab43bb8d9086830ce417382e5039e0cf459f83ef05be0a946d68fe71f720eec416857b174a0d044904d9184ee3d0c13d4ba59fc235dc15a8ba5027134a66d681cd01d20ba468d8ced0672072478b4ced8e7633b43644d1b85d2301e16384d50e572cbc5888a6b1e4a265213ec4771d3d03a617483bb039e0b946d682df039a0724074872b180e399c496827d0bf233761f7876f192b355c0378754980f0b7c17283bb039e0cf41e783ef01ea0ab44968865180e1d540da8acc980f321c374472b85be0b94733872a910b086c0638e908e570b94442857b0e5624b459e84110bf12cf6364876f81ea0f3a395c1cf030e0b7c1528dad1f720b941dd833d06720fbc173892d0682))) (q (ReplayFast.packedGroup 6 0x9dc6e08209042e0a1448e8949203225e4090cd570d3201b40dc85d30b8203f41f783be81fb05bc09080fd0d961c1218dc0610952017c670830b05ca0f0c16384df08c607240e682e90b1e073c18d82871362149c54d82250452378454280df1fc605740aa816508720ccc1938065110a197c134806d0e3a0c62134c9a70e3a09a435a89508637338418582e507860b1c26f858f039e355c34c806d105a19fc54d831b063e26844b389ab1676231218fc67f039e3bb406080151e020efa18dc30b0cfe0ccc2008197a032269a030c05f0b1e01840cb831f078a0c6a18fc58f1812138a18dc2c71fce193c7dc87d91231065e03082e900be07342c784e31b5a3fbc7128f6307763aec2798c4080c3065c030430580de355a180cdc90602234416a88c686030b5c16d89bc832f017c20f8497058e0734174858f09c636b47dc83e1164e004418f8bd280c3018402f81cd083e0ba42c784e30c9e36b459385f917a60c7c59b800d002a34441ed80e1032e1bd41a286c7044a084430f41978bf23ee42c782e508620c02030c1c900be073420f82e90b1e338419c8fe709c6193c6d6833d060a13047b7801100c220ec6c8819706361bd41a286c7076608941088a128637163c32782e508620c6a24bc2c70b1e0ce43278dad1f720f8424b80111edd107e20f82c700be163c0e78fb907c2002c0088eed19c2020a20fc2e900be163c0e784e30c9e36b4261841f06161afc0e680851cde1b1c7f78dd90a7d1b1e1e880f50de91afe02f81cf05ca0f0c16f88030589107e02f858f09c6130c6d6864f083e1bac02f858f09c6193c6d684c3083e07347f381cf19c21f0c6328318883f0ba402f81cf05ca0f241e182df058a002c0088cb5039a1b246708eec85d31df4174830b083e1b1c35f84930d9f118c25946c7883e0ba4185805f0b1e073c0428cef1cde35ac264812b18e62c043638d411cc635cc3c846c79ad60f0c16f8463005212cc04184bf85fe3f2a174c4bf09aa0ba225fc41f00be163c0e784d50efa12fc0428cef1ad613245348c730f0a118c73184df0cb912fe3be841f00be163c26a8ce1095612a41998433050212fc33783c918ca1cac2e1c21704f512fe02f858f083e0ccc219843902b21df414081cf19c23bb400a84bf09be350419980c1153631942e144bf89be33842c783c301822a6c78088f8883f1df420f84bf039e13547c582e8897f017c20f81cf010a00a40bf808300aa016425f86cf0f4d12fe2c782e507863ee4791441f861613540e682e900be163c27184c11f723f9c6548ce10616073c26a875f01821f0c36a431597c60de4520427582fe03b61e885c480d70e5c415405f80d609d418a805f0b1231046e6851f01ea03c407685450a7e107c6ee431584ea01ac02f8589039a072425f84df1a76118c0c7800d001e340c48b8dcb04c231aa115cbaf04550c3600980a7018d09d602f82750a3e1624620853f00d60c3213ac06b097e118c0c7800f001607346e18d4109be09d402f85890d8e3b0429f8d4718d619bc28d84a909260c547c383ba862b0b7c78082c50dee3bcc20483148d8f017c29684d5183e141c13044bf84ea01ac02f81cd097d141e0b08159050a120c0a1825a898b146c53644bf8b12138c3278fb91c4a119c0c7800b17520f841ddc6c70db509d6035805f077609d220fc2450f9a13145d483cc8777147c62085890a7e0c362798eba84eb01ac02f8589061a0eec26f8d3b08c6063c0e481cd04f609d4006800f020a340c48b8f211f9d0eee0e783bb06163e2a1ddc30d00d607240e683bb09aa073c02f85890a5a12fc2838779120a107c6d6853e8ef33aac0148ec111dd141e02f83bb09aa1de44828507083f09ec13a81050b12119c29c8deb083e00340d48c7b0a211de663c8eab0886111c7128e568cb3162429c8c268a0f3894770430d8a0e0c2c035830d08c63504794430d8a0e01ac02f8589039e072418689931e2e24b2186c30b010a35fc0148dd901063b046a3801100b203dc46b830c8a0f135403585071a820ba2283c4d500d6017c2838e251bb20ba2283cee100bd12fe32c887280d7017c2c4806b1882147c108853e80d712fc3bc805f1a8e15cc296887300d61e54282850712aa15b4142815902c20a0c7f784d50312085c10882190906203c44e84930b12073c5598bad028e35fc20487bd1b463dec1ca89190f21203e0e78849010a104440748498ada05640b081cf028e050c2048d49010635fc02c87bd1926368c1ca88fe890720c43ee8b4510da2124019848308de087c7084795850a0a0c3c282170cfd01ae41881cf09aa1f6c42f86590066007c237845705b226ec5e2863104220864423881d0172165c025806b0ff600a4041477980be14b425f88730616351c2828fb91f1222943f1846b104d19fe439883110da2d1458b465990621f6c32c885e897f073c25f805f0b12236c0e682171d82062429f851b0a321e547c488ef031619bc249820904b20eec37b8a8b119e19fc3bc806f043e261a15cc9ef12ea2d0c4c542af855e0ae41e648db897e017c0e7858909aa1e5410b8ec10a7e146428d8f890312227447788da920f3fbc27148ef810a020c0088b84897f017c0e78fef0b1212fc760853f18d6146428d87951f1216740c5889d092a124c477490198ba289c05182c291df162429f851b0a32) (q (ReplayFast.packedGroup 6 0x39e473d87ff8a6a14dc5fb47f988c20b923fbcebd04a91f667ca8b968f87231c466837711a91eee33482228f732d845b3837316b91e9e62b81c28767055c1d947958896288c7cd472b8e560e341b98a388f0722dc62e47799c2a051208ec11d12291d663958bdf06f628f2395ca4317ca0dd45f9471d87f21ee2382ca4d180a0dec5fd46f19b8e041c10346eb9ca21a3a36ecbe717da0dcc5ee46db87320e5c5c446d5813e0d42365c28503d1042e08583e085eb005c04f82f48b8b055c2e246c7859623d235fca21147e0b6446e40398072029a08ec11b023a255a35ac0dd096a0ffa340ceb90cb907ee0fd8a1516ce07fc570467f81ba3f721eec7e707b9197e2c58f92840f2e9c6e3844b117107f61ca8a8483f707ec501820715f107ee0fd81fd148519760af81570285089e1a980e50da2030c11346599cbe196416a82db123519665cb82d71271195e1a382de8c9f1c4c61b409f813e32c22ebcbf717360b6449e45d382ee3d422e1c56108ed170650b88e08b3b371c27f43ff8266049c0b643dd99020f747ce83fe8af7019425a44fb972e2f841bb8bf6896713ec68743c5872a406215fc3c9078a0afa1ffc7e7174d0dae259836a87ef0ffc1fb874889672d2c2bd8389096515ee5a5900b175513262af84c88aa736dc067855286d73d2c5cf8bb106d62ffa2a9c251049e13e4711454f9026093c3978f5e8a0f077444544c98ace15bc66b44c38ace15bc2b98cd6898329440f644b386e62e7224bc8911a9d123e131878289070814207441f940e2e8452483771451103e4978a47170e0b4c5da424b893a092c3dd880087c3153c1f643db80ee2c6a1d9c15f02d63fa21acc1a71e2e069422680150f790c7e019846f08fd0c6e5d1801100263d6a18cc7f91b3509ae135871c860b14d429b89ec85d3085413d427585ee0d64227419795762b14567412d80b621aa076cc1300e3003c7024061836625da02fc05f0b1e03b40dc819701fa01846b5807104ea05fc677812d05d2351c773830392321bca174cd69042e363213ac061032e017c038858f039a09dc13d889d041212547908949076501c6030846300be163c07681b9039e0ba403080fd032e31cc6b484df00e234441af8e6f1ad612cc24884950926302c6878901057a24641dd879104ea351c2ce857b0dd509d629684d50422120c32c407188c602146b48d6b0966124c48082bd123231944d280710d0106e628e8e1e832f017c07680610b1e338425584a91d6e19bc0cb85c301da0184255805f0b1e12a433781b9050e31046e684f302aa3e246468d8d087223fc1ec8f07201106e602f806101da12ac2548eb70b1e19bc0cb8b79078a338407e852d05d213546e784df037209d4288826109e6141a13ac06101da017c07e8ce1095612a45bc83c51d6e163c337819709be06e46e781c91216084413a830508720cdc0a98f17049e2acc181430581fa33840e484ab09523adc218830309be319455981af050a0e4c378885286071ca4379427599c207242c7830308720cdc0a981591e2e214c1278c751ffa09d2181c4011d2609d64a78269905a1a9a0dcc1cf1a823bb46ed890b1da60c0a0cbc28318e60a044298261080213bc136875881fb0f2417240ed80c20ba402f858f039e0734231819701da12cc07e8491092a06e47378cef07a2132407a85d6837302146c8827b0bae0486078901281fb03b40cb806109be118c02f81cd05d2163c0e78d6b1ad212cc24980fd12020af448c83450dea3c1c13a826881fb018423180ed096612546b5819709be017c0e682e90b1e03d437a83050e5219744f340ed832e018426f84630392017c0e684a305d2163c0e78ce1095203b43598d570dea1a64182821704122464036882d1b8209dc0dc82850ba61704090891d129203f41f783d10865048634c882d1aae01b40dc85d30b820a1466b855301fa0fbc2198395024103b607a85270452055407643058dea1a644168728832f018426f846300be073417481cf05ca0f0c16f831b063e05fc6b68cef1ad635a42598d6706be124c182828707b6065c6e0812d00120b1462e81650446082439d865f00de09764a88e31136e0dec4e04197839e018426f805f05ca0f0c16f831b063e35ac1ed84630966124c6b68d6906be072432b8d67039a163c32e8197063215ec037825c8633073c02f858f039a018426f82e507860b7c18d831f1ad6118c2598305050e0f6c249817f07c23174162800b031e0b1c41a8318832f279c0cb43e182be05940a18d0904450f6e0148b24860b0184231831b00be12cc24984911ad20b946b38d6b05be0f0c16384df039a0ba42c781cf0d923b74182816b1062207c62e86bf1022205c5a187f6863f0c6c03082df00be0b941e184630392073418f86dd07b60a1c48e827b1b22082401d822287b7118c2c784b31fda09da18fc05f0b1e0ba403081cd05ca0f0c16f831b063e137c23181c9039e35ac2598657092209a46db82550767103c738426988c60a1c7e4808504d20ecc39d806f0cbd0ece0c481d901c22acc7fd426988c60a1c7e483b31b86063c134800f1e010ece14381d91e022acc4d3431f839e02143648699060a0c7a0cbc7ff032d0c7e3598d6b1ad22274416852b0ffe123a18dc06105be017c17283c309be118c0e481cd09460ba42c781cf19c212a418d825904f6) (ReplayFast.packedGroup 6 0x59c01380531029224e6e780ed027a3b140138d3106d51d862a188010f650c261f483090669059e6e788b30ec2059c43983771b0e224a3b0c16710e6373c44f83891165021e09e832f010d059e3b0856518de35242348d351e1e31c46e7856d0aee15cc0138d551d32327c60784a100fa36140b384ff05ba3c6a3b0cfb90b43355402f425f8b42366a127c25f0ec107a608281e9049d28f602f81d094773a6402f454998c20ce2123c15d02c2091a105cb0116c614cc5b340c38416030a28ac44f0e5e068a096cb7b025909fe13f83f90a92105428a44c98646329a1d2c4c90749030e0618897026230e2514c015001a067c4434a2788ca102a512c31d1cb1288e1978838807f00fc076447f806611bc74c82c708fd287641c805e94330ccc67244dd865a12c204fc09f09b9285e0bc80ac929f30841e78b2a8ef31de46bf81ee8ef31de40a5490587363fa23cec79d03a122664a7816c82cf15cc0b3889914323de2448c15f020a24121a8c89106a1284e1e48f631e823ada508c4c71c85283e1e48542941314fc27185190a363e222e2c51f1ec50d461e182ad1d6217141a84891855a15842b783c31c351cde67e88908d0b1a140368736940f0e7401d49e98086273c6cc49df8abe3c0a4dcc07d0181242e0d481a5093a37fa06ec17b0292036c06e890a936f23dc57a82d915d526c625e85ec935734f40828d38934f01f44c1498b9c8e37bc3fb498382f633224bdc2c107860b12239ce4708c237bc7cb408988e602224b4c93d17ee0b4c5e0472b8e561d6201dc03b01ed07d60fa894892b7073c68b86f692ab391c45c4951879e39ac1ea494f87322582497cddf049d24766fb8d9a922f11bc0ca49159c0e1202422c1af036a2112485cc2b07fd1d0e225874286d30da41bf8be4920b3e640e1490199323ccc40448e194162c441bc8b28849b3d6412680e891b72c1c5728a7916ee2d0c5ba48d796062c341bb8afc91172d1c5b1890d0fbe29d2442c4651de121ae46088c31686235241ac9691686260a415ca71169a2b745a18afc8dc708347cb44c389860eaa2ccc5990dc5123e2478738902708146b043b983862c541dc47ff807a3ec23c7c5670aba3e32371c813089d11d623a82c482f305e43c786e28f7b25ec56647b9855a289a3c7c1770cc51dc651e8b95071e2fca365c6cb122d1d0e2048da71b4a0e543de472580da1d3a38ac0711c7d1c4e612869a8b87157c2e140e599b63afa05fc0e51a6202fa378c1c314ca221a375c14b1832036c525404d809a013c56146d58ffe39da0dcc58b0371068e04e81a286fb0df451d468f80163fd2344cd47154d12665b784988cf333a46b9464f88be3be2310c5731f55186e0888fd68ac72d8c293cae114ea2d0c5b34095812a10b6400871085eb1344086c10d05e90ac63788447174d076e4168698832f076c29382290e5e186a04ac095078612c433c8c7308c6341c0c48e43095a07447238bcf11ae221c415849302be055c050832d1c3a35cc080835f15661ee2086c2b10da9025623184ad09262f3c7238d070d121dc42b181970cf20eb425884a3038a062438887cf0d1e0cc416e83cf1bf615ec0868095023a01b46c28a2d0dd62d840b9c1af159102563a58173085a1884626864f0e861c5404a8724821b0a0c6b98f6102a6057c08680df007a2212347c18905be0cdc6ed80711a560b146b980f51c7e2dc2344c4b106661dc42b1819709460eb40e287111bf61c4c036868f02e61a247a886908e270fbc1d6874b0e9a1c4c21247718962065c3b8846306563bb47218f268ee3118c25887711c8621ac19b82dd06951dc62b184b1064e1dc41e7442d82e610b22bdc15d02ca15ea2b1c197030e158c3c78eed079e0e7441a87e88f1f12c42b1833105bd158e0cb867909620b1c1e781890f1e0cb416e83230ac636141e7821b019e30fc07a8d4e8ac72f5c1c881d10376158c482478f88c612c43c78db890d7124c256478f896219e40cb83270312118c1e782df056a0acc1ca878b82161032283c95b13d20dec4ef41df83be141a3c3c497092a38da2b1c69910ca0fec2b1467b85ea0b122b1c6991aae2194386882d0b7d065e33c84b1079e158c0be819706660cc403b81010f0e3a420cbc4630ac605f433c84b1031212b424981971832307419b88db05ba00f20cbc4630ac619e41e784b11bda341c75481c5075a0cb416f83950cf637ec0cb8fd51555065e27d81970a6606bc5b3467b832e1abc0cc878f0f16334433d45638cf212c448083cf11c23a9403b84b5066207442b1888b02ae21aa2b1c2891d72158a482cb1f0c1229aa480c4b10666238633c88e103a23ae446b48e18cba235e43581d08cf319e46398ec511ad236e66d814891af19e41e184631c86341c723882a8cf3370c33c48c78c3608a244ec00d189d2246709841c84bf099412f87808cf33b1433c40cb83da032c0f5488b829601fc0a38cdb0f0f0ad416f475188c61e1a08ec11d202d19e63a8888b075a071433c477189ba0ab40ab834b0ac20a523a8c463031e003c1e780f5179e07b40fd46798ea21dcc33c8cd10ee1222e1e780f50d663e3a435c4630967341c72181c2817f02fc1d541e98186382c25981e89093092c20e483585120742415c2df0f4e074240bce451665204660c8c1d1f460522407c5330c6d130e2af84c29003))))) (q (q (q (ReplayFast.packedGroup 6 0x2d944868453003a0c220d4c0570a1a3ebc6c188810352062475587cb020a1fc2269c21505290a0e1c58282861b0564269801506191506265854089c705646af80a71029126e08a80e309361dac2868a428937045434f86b887d7056424d40d181a20fac74943078f6a1e0a158c21d02990a8e371827685130b1c7c34287864a3b5a141c3891485097e44f8ad5035e27ba0cdc46f04bd05ae16c8bf482cf14cc521415982b23a640cd4161809e122432a415982b205ac14382830512352442c886502c205640b388310fc622ac4528821107e007422981b11a960c245d742898512066c0ac85770aca15cc2a28d471aaa0b742328477181e351c2b685771a9222fa144c1591a86066a0b0c1591aaa066a0acc805188e34d46238d371a8a20fc0cd846102b20584143828310b200c40c782891aae01bc0d7806d0d92219c34c832d1b820512144c19b08c215cc6da8d4705ba0a8c2828a3682d7066c2b2815902d61f1c21c416b8aca15dc27181590aca10e40cd816b1a6a288c745417182e21c4a11ec321060d06b622b8cf2833706b40cd88730fb608f43e98d3b042e0e3c3f7423d850e0a0c10a8dcf1a8e1aca0d6c19b00be34d4439881f114a02a44188033003e0a1c14182d9050a010c29685a5186a366c6b18831042e08540d682b110c506b61c785331039066e3f18873035a017c69a80a91a8a20c400f8033047a217c41e885505b237e40d7819b0086207c3fd85a5108e059c6b78596847b21cc0d68d4500be20c411e87df061612c211ec81f04790a16019801f08ae11bc16c8914847b20c4142828710da210c427821f047906b6452805f1a6a02a44398831035a207c14487ed10a2007c01982d912390a2622b8831050a0a2438c87d10fba34e40d887d4835b115c41881ad036a1c643ee41ad850a0a244378861108a06b4447486190621f7c3f648519062218442849598172036248fc3951ae124262998d98916700cc46b85311165235e16d8e9c9167273c31b489f836206d44be489385ba220a1dac3b5141a0e341ba8bfc8ec300f4748472185a600d44f447198066007c16c8bc5094e380238ac01d1891048e03981230da22a0a347c03118790c1e18382a3001a003c390467f841a3772187cbd1061e3c4c5cb46638616256a30bc0110d1d091e0af82468497157412541a38996068a300c1cf1a0d00fe0b3803e847f3dbc11f406b80d63c021accfa506b10c5618e83148b8739543d0424b8ad2092a060c167018115c62be87b28ac701c4750417182de05c433145078a0e158c521837513c1158e1b9838d12b1131e74683ce89673ad452b44999e820a8221bc4611b150fc60bb8cb9142d0fa66978f5287b719d4036871887733354199865c876b283438243a18066116c16c860086130b6c6ba89cf1e390ac610f8af884eb00d46ac82aa840f00f4457413d82be055c0a2412f962a3a541dc40ed8ad20fa463f40bf85b224ca013c715017e083c10a8dcf02ce009c091812f01b603b4103818b027a34f413a805f03a221c47ba855f0aba158415880590fd22dec25083b50742277c2278e8d0cb21d82158c543002e002471982e11cfe1d8213ace9910720f6c171413d817e062c0e480bf1b9e03b4097816702463ae40b6813d01b6083c01381c504ea0c242b785610ad21cbc112843709fe0ac400b867f00ee0e8441c83b585c224643b042b19b9e03b42a1813d025e048c0b38803001203cc1588c21064a247c1708760861302fc6e780ed0a8604bc0b381231d7205b409e80270386015c44086d1096a1124226849d0a561074678859484eb04bc091820f042a059c7ab8679033e094c24c85710ace002423b4207817e118c1038eb9039212ca103c0271db202fc6aa80ed024604f410a8dcf00be158c438855d179e0fac640836a81db02fc06d812f024604f410782151b9e059c01380ed1a7a081c041801700120ed47598c7310e20c241ea83cf0b86355423482c704ea131c639870b0e0e0fc45488af317de2d0c5f945639aaa28f21dac0bf041e048c10a80ed150234f46e781d10b42017c74c82c7076a131e5988b0103622aaa078c0f104450c260048eb318e60b7c1ea4207817e04bc10a816700ee1fa441c82071d6631cc7e383d4840f03b40e88077143903b609180bf041e08546e7802701da020c09781671d7205b425a830904a6036c00b8009027a07cc2638eb31c4a070c0c589cd040e279c2b182c711b62c0444983730c2e2da2449caf90feb2dac53e85db16ad185e1b98a7716862b8a2b1ce9912121bca263c0bf02ce048c097802701da083c10a8dcf01063ae40b684b50612094c1e883cf058e31cc1da89e716010ed64f385628613157463581e9994a0f3a076c0bf1d72015c0768569038503b602b80bf1d72070c02b8011025e059c09180bf1d7205b41078dcf0ade15842638ead044a19fc0c5839909fe1e7205fcccf088a02fc724812f02ce1fd464d8004817f224c076813b03d207140978c731e0a21c42af8167004e0d4c40a8d5f079e0f5405382ad017d07a66e78ec501da017c0e8813d027604bc0918167004e34c418480130012028444383b51c4a07a4359824f11650c260138d311b9e3b146a08ccf01da017c0e8889f01062c5409e813b088a005c60a86171eae093c46b86b318d60c22459cb0716060dc457e489f825e) (q (ReplayFast.packedGroup 6 0xb1c307860501cd084e1098874853b021c04f86131142119420c8d55181e22b41eb888884270dc41bc821305520a72109c823013e021c42688a1042634fa154c6190c0a20a204fc09f019b0bac411409f813e0d4404f80cd070a226a066c34d115a229c1548883010e0c8c44a8807013e0c7422d84f1052e105c209891f072a03346b2866711120ce430687b7058e10bc21887908553201c04f802305960aa21a6c8a70646225404f834d06a30e2c450434d813e115c0438807069a222430682d90fc90d3619384931b8a0054788432386f2027e04f82c71d3221d2178ce430d723602176c39b05a1041e201810702fe0512153c3a50c3a360a08cc2171d89027e175880710ea208c04f82a7100e228408c82ed0d1e021a176c08708ca106420a841708260bb414d83230e821d1c3a282f11fca33d2191c8a1010e11947538d5306ea2252176c419082a104c39887350bd61cca153c8391d32021c411841908260a9c176874101ae045c3b6821710d10bb6190808708ca0bb4156834b069a13c445b42ed882e104c37f42a7882a105c20082a706a21bf2153c419082a1be204fc2a71072021c2328419082a105c20987ab06421014203829b0f7e1f14771809f06ba1ee2153c2a7010e085c0a542a790460bb444d83231142021c1ba82a68647021c41c87ab0642101416e8a7b080e106420a841708261efc1a687c485db208c043836f054d0bae6e78086854f29ec44a429d89d602f41ab423d8c220baa073c419082e3b32043c0e7116a201c11e8087112a0a7443a838f10490a760738807144608f2043c37706f621d40438822847b228445a80e7100e0dcc1c4838d112a21d411e8822827704ec060423d8056009c41c80b1016a3612073c29d116a105c456845901ce22841c4887506fe226c2ee88a711061f94628885a81cf22d414e88ad054e2254176889b0832039c1c78875047a3a642ee8889058e220c6ca88a71dd2183a073c8b5053a22b415388951046039c0da886885db0a9c44a81b510d2039c1c3882281cf031407342a786ee21d4153888906e622841908838854f0ddc43a84191b2a183c302836d11363a6445382c705ba0a9c44142a990620aa214ec8b510420a741768875100e0b1c22e860d0d9e2222176c29d058e20841c182dd100e229c44182a70c0e184441c830b06460bb44444383916a226c1c1832d06fe22821c1c89b116a0e1c6f28822853b0a7443a88b50712228441e8823099220fc45a845d06ee18341c1889507ba210c5e78d3287bb138426f83dd1087229c1658882907f20844034383853a22d443a8383113513262648888907b0a7445a838f10e90a7645a8461107a0a74450483d9de20e3441144c9916a1b3c26488748d9f124c1c488a1064e1b3a418ca35054d20a601a87e4904322d42d08820904b361c411482189620ccc19888750712228240fc2cb054d0aa622d8d92806b106420b8035059a0aa2382cabd03662eca187c30f13d50fce49f88cd036a243a0a3c10504de051a170c17507e506a60d482e0893b127435c43b58e0a0ed44a18a428aaf155c6ab481d899e070a40ac8c703a11c161da870514860dcc5224159917a0cea091c159024520260ac8f5c900b05647e6412d82b204b23fec15912090e960ac83a48ff705644dc473782b21cda06ec15901b91fc60ac8fb28fdf056448047ed82b23f4a3f4c15911dd1f9e0ac88488db7056436d46b582b21ad21eec15907b90ffe0ac83fe80d7056403547e382b2406218dc15906351f860ac8b7c8497056412547dd82b23b723edc1591e011f560ac8bbc818f0564063413982b204e23e9c15916d91e3e0ac878e8fa305644b0412982b204a23e0c15919ad1ed60ac8fc88f2305647f4478382b22aba38cc1591fd51c4e0ac8a8284c30564130441b82b2106a1fec15907f900260ac800887b305641ec46e382b2214a35cc15910951a7e0ac88288cab0564412463f82b220522cbc159101115de0ac87fc8a430564290457382b21fa22b2c1590fcd10760ac87e0878b05643e043a182b218fa064c159019100160ac800485a3056420e416d82b205b215ec1591c51093616d82d0840f056444c41a985c6102a074c56501d20b946ec821100523aac12681a900ae071c05881a51e6a057410341a981d2159432c81a918fa37647558e491cc63acc2b682af86161e44445424d835203a463e856500be376410885051d56015c1268e491d6615b40d58eaf08920af473182f72019093602b81c701621d7c0d28f3519d611247118941057903a60ac84670aca017c6f780571c2637641088eab0352212c29d8539093a293c074824d197a326c0e38ef708ee392473183c50742056465282af188a294c55743a182b2015c70981a91096293c0e38e63061614ec6ec82111d5614e40748ef708ce127465e8477078a159402f8def1b9e14b416388e10ae60e845cb8b9915d6246c53f8453043e066a1d0c3791482237451f83a113e515ce5468b9117c21f7c499456582b2119c02b8e131bb206a4205856510960b7424e8cd28acb119c0148c0f0816184c0d48dd90a0a31f417185651fca26ca2b2c1a90c26119c20580291d4e015c6ec82111d56159448585cb1ba6072c1348b608acb06a463e8d551b9e376475581c5038e39242b289e70adb041477d4565942a2d7c53a8b631602) (ReplayFast.packedGroup 6 0x6241708deb03a90b8649c801b03e6062c0c482e103aa082417c8a3f0412062c0c482a115ea02e450e835d071a2fba1aec2c700360c845498bd10066013c2ad42f9953e2be45218033043e02e41c185a510160112170c18b1b7e07560da8b6282b7029c03c818902b60b846f581d512750b8649e88e908de1354299845508fa18c4003893b11ee08240eac1b51219056e03c815b05c2075410b8a9685d7279c294850885c3056c00d80a700be14cc22a82e10c522a1c1c385dd151d0b860ad807903aa08544f941d5952a06d453a415b80f2062c0c4805f09aa056c22a801b10160c7a0adc05f00f206240c580a70036056c1508033058e01142d28c351b36087c5fc89bf15ed056e02f84d502b506f60da8a148333062c0c482a082b7114c00d847e819302e410f8388814f01e40c580a7019236fc58081b51661032602f81c900f2029c74c875b058e07cc0c484d51416032459881b5160208245998459120629ac5978ad90332119441784e904762cac0d986310bba2aac58f81a7090e056a0cccb3314d62cbc56c8459105e02e427485df03a903267f3809f1bd626fc6c18df1034e24b2053c995013f287403c809f0b121684483409f8392027c0cc807719c201e42c88029039e009c033805f03160a1c198832f1b5a3f9c66a8f4d194603241d68c211d86354c05340c99222062c0de8b2b0bba1d841ea8f0b06ba14241d580a7819e086a04fc19900ee338403c85910052073c0338eab026a09c402f8469066207246d68d011222032404f8c21037a2caa04fce0f096a38cc04f8009014e192c15040c9833205040e7805f050e0cc47f38ca300ee00a403c8dad12223aac680859119c2009c0e48b1d08d2082409a8e0f00ce13541d680c9002e002450f8c9309fe0d8430b808b037a282c59882eb07ae1c242c08b3312062cbc58f82e105f10f5e2e18b2c85d7282c0e784d505d62ccc4818b2f163e0fc417cc4590e290bae2c387a4837b06f44328d5706de0baa064c0791d56017c198819903922c740e7828708d2082409a85dd1fce36b40e78f49143e38ac64980c909fd06660e68029039e34ac2e581991242017c7688fe6833300a40e7808100b201c40428d2b0b9601e4013805f08d23b4419781c91b5a3f9c17c825515662854333840b05ba1d6c5b08a1f1ba6324c2c78439078611340aa836118b22c040de83d706ea066455a440b88d2102a333cecf0cbf374c5b0436b86d6393c1da46359e7a24ba30cc9c1106a26f2003c1f9000d03ce0798cae8b3b159c30c4319801a167202dc05b0631091e0a982468c5b085410b8a428c3b1fbc0b646198abe1ff206ec0dd1be5184636d82bc8c1f111c3ca41d783ae088a306c6b90a11033627680cc8c0f09dc4888809043518161368c728c071c7439f45ff9bea1de22f5c3c907d116de1e183e88a7b052c29e459d802a015c44342318e2208c436045999c8e37bc2cc458b892a37c40d3457f881a0cda1f1c589141103ee62685e901f50b461f182d08acb14e429d87d28a7b047439f450f85820f1c162450b8a3e32d227ac4f50dc513ae231878f06e6390c35c44c985b2007c22d85c9186a17fc3188299094e20ba246c53b1aa5001e2ec8c35043e20dc003891688cb0b6c459443f85b618da0b0c01b08a6058201ac48d006908f622a85331212080c11e443598e60f52219cb151ca510be684859c882b1c3420a84bb0ef5035e07180d7141510661018201148504c6092813102d9105e7f88144882b1b244328b810e1909fe2be827e88271c6409a87e087d30b8c3fc82e507d23b3c1968a1c87eb008400e88c487d310ec1f481d114220fa4257843b03a2104c1fa84dd086610d46788d550abe15740a98157096237bc72382771172019414d87a704ae033c761441387d210ec0e88def1c8e36040dc87a687eb0fa404a858b0cbe0fd429e83d9092a1e9a1f4c2e50dc20cb467243e58ace26ca1eec7e30aca3f021ebc6c30dad0db66c28a8504350da61b48bdf06da2fca1d2c7eb04490a1e0158286872f01c42e5888687170e0c2db43898b4a0e0e61a85d9087e33fa1bfc0330ab50dce10b8818828f05f40a340d781ae1a721b8c4670f690dbe2c386e880f33b1402f4073825601e403986d10e2506f63578d790d5903ee07d81990379028e62e80a31f05035e06b86b686af0a4c3f643518afe0fa216ac35105ae0b544a3435197660b6c491406b80d61f6c34f88b9072e0f921a6c39514590836106850a864713cc106850e863b1a9434d82310d2d0c660df81a4809330a402442eb81220fc201ac0350c590b2e1b0887906bd0aa604a83d4853b0eb42a183b6847b18d4281421383662b9a073d0110f5d033627786e2813f04a413b408785ba330201ac087019a00d443a4087810e027c01487e5003e26fc453885b1066213416c8033043e0c640224035810e027c014803511263302066c89b019a0e1443a80cd013e021c3098381114100d645380e7006a11b440f86030c6236c442d4035806a226a073c0e710e900d604384670fca229c0738875006a180c31882cd047a021c109889509e2027c23689bb0a5a143c1e883d51d563c7c63986f510b508f669280e781ce021c232840b013d039e163809f0056021c23287e501ce355461e8c0f0c0e22b4185823d1111084e04f82130056021c660829d0fca))) (q (ReplayFast.packedGroup 6 0x3602062c0c51cd20d8a106ce99000d06be1fb8602829b17f40034113983200f47f840d39b0a33dc3c540c398ea1832020c0510129001e58880d3000e2bac0208a211b9e36fc5cb8b9b0fb2114453f81f90af101060038aeb035e26d45888b97123629fc2378041043e172467f400781a608245cb81af000e030c510820d1236317c74280a9136a29fc0198d7b0b4a37340a68d511722090405d8efd1575030e01680c2800f06bc4da80d31622044c5108dcf1b7e37045cb8b9b0fb22e6453f800715d639740d98aba800f087c0fc80071895044e0d789b51622017c48d8a7f046e06ec0e8828b02262bac0fb821f00821794119411385162e5c0698b1104120e2c10681131bd613cc00781ed043a366c618823882272e6c5c7837b022508de48d8a7f00662c445cb81af136a034c20585c90b8e16ac2f188d717260104575820907160d345cd820506f608dc1588b90869b06bc4da80d300be0d342758abb03662e62106c0d304122c44409820d17350e2e069852d041a1f62020c033004216ac02085bd03ee01b44ac41af81a63aac5cd8b110276288410286c112362c440698eab173604ec51087d9040a082457580b9068629fa069cb11168e15ac0d789b5172e034c5108dcf17361f6422a8a7f03fa15e457541fd804e00a442b812301bd034e48d81af136a00a45888b470ad600740698b9908ca29fc1c58b9708a60074588830917262e6c3ec837b0af218a45c881fd15d511960698b9908ca2d1c0d789b5005204542e581b11575119608a8b47039609a2069c1af136a2d1c069811502362e5450c8ff281a706bc4da8a7f1a822c4400e8029168e15ac069838b937e2bac05c821f07162562069cb97003a034c5cd87d9043611541bd84650c522e445c981fd83fa2dfa0d7c5811732118c5a3805f1bde06bc55d4581836a2d1a2bcc4e9000e191a2b5c20304022e6c6e78a208a63107475d42f18f1e117c17844ff921a24ec0da88ca89db07043f3449f893e3daa26ac15d02be1ffa25fcd530a1213b41d3449b971a1b9a23fc63d19ce11fa24bc0591dd911fe4bc86b288fb1c8c0224473984624ea21fce0d0e5d10e61958084884314c421f440b972e29fc6cf891a86eb28545b0837516b90fe63b1840f11b20e3c1c68b83081e1aac46c43f188de06b21f1c3e9079202521ebc7030e163dfc374438988e609da1b8c49b0e7d0da67a6857884bf0da412f89ae86830d0413b436984be2ae2166c2cd0d8e23ea166c2cd05b22bba1a6c21108ce15ac0b44343843e0e0c625419583ee087c0ca8c31046d0cde23382111ba107c625d85830685044e0a68b90818f0f541be40998ad215741b8407b8b1a3b0203ac1b512ed01460e581cf179e33940288d810132355417282df07e20cac03a8c3f1daa01ec03e8e470c02118c6718ded018e054c0af87f1077d031e4908d7280eb33940e780511b0202646aa82df05ca01ec1958bcf1c8e118c6718ded01360d3403e827700ea01ec05880b30ff6086c30380c70226188204cc3f1039e339404c83370307124c67d409999ca072c64883f1039e18042308ded01320f5c6868920813333940e783f106d2118476283890536072c7238d27156602640f8865e81330fc46728d27039e37b4028809916c2060c6388f3b0abe32d4580869907f21c1a1b4cce5039632441f881cf0c020f8c230829b08e637b44c5820906d10f8e0e581cf00a2391c17282df03e20f8a1f8c1cf00a2391c672832d06660b9416f81f103960f8e1e7859507360be21a6c2df07c60d344d943e399ca0ccc2008c9112a20f820f8c5b7030631a2028c46319ca07c416f829b00a2338a1b4c27b1b9637547e8405199ca07c416f805118d60e240e585eb0133339416f833119223a14196860101320f5c06e83691ba62acc5b043d79b2236fc7e841f1839e2f3c2568493013601442a183ab039617ac7238ce50c02143c15c800b0026343467b850b19c60d8c0f882770c360f5a0f8c21b03e236dc1ebc40d1ba61d62028c1cb0bd6073c5e78e4719ca0b1c300845f0f1e3bac71c8e430d720b9419683310536324432782171b9e3d544df8d731ba62acc55b891316b62b9453c8a15003a014405c837e87570f1c2a14389839e11846aa84af065a32444aa436984aa3ffc3fb435d892e361410d434b83961aca183c30720010c7e18584b10bf10c3e18782de862f15bc2b082f8861f11842578e4306950be623187d285d7166c18b899310260c3a170c83905bd0ae622484be85430da436e421398b203d40aa8cc5079d075671283e28117022c0a886410385066610181f91546084c4c0415b968623f2053cec505c9027e68c8a1b165501e604f84d5039a017c03c8189014e056c0ea82a1042a085c1048199058e21ac1c4845306ba0eac2998b43129600741c3862912e217744b542a183aa062c0c482a103e6062c0c4809f09aa0b1c3ad82b911a62304229882f0c62176417582e111a90bae4df8d531186108446642b9858e062c0c482b90712114c17582f908a60c7c00e82e114850be6170897685d70b1c0c58189137e0eac17c896705d609a21d5c963129a007418f438992be25d400e8033008a0c7c2d28455186a27bc48b89bf1ed90ae610c8d090572114c170835d92ee2be417cc21f1f6d0b86299871083ab027c4ec415b814e01e402f815b17ea) (q (ReplayFast.packedGroup 6 0x3740a7811916663b141048ad909d201cc59881c7141602e40b08b231e2e0a8a0a7c0731662240c0218a6b006600bc05480070efa289206ec0731662010c80d40af836a2c02039c043165e072c6488e8512060144039820d1b86370416c80dd18ca2c02039c07300a23a647c740738c022aac0e581cf0f1e01cc1b980af042e378c167800f089a3c32039c0431faa00ba021c04300e62cc42298b2e80e7010c14f800708ae2cba021c0b1165e240c0548a6b0086001c3be8929061601cc1a9404383220a7c598814f064a2c8c244807d14d611bc4818033016602a474c85dd01820b1c58f8a0b008600742d2875d0c560e4427287d106aa2ca20c8c14f065e2cb403e8b2b01820e04505414f88d23532039c4a719ca2cc2021c0250152010c763801f003a00bc0038a0b007f1fec41c4025804a0a5c01f8051041900fe4818025127200fc039893d029e23741c68a23126d053e0fe88e9168623da039c025038e00fc49d8613126e240c76282171b9e0844474890d11ba23dc08d821f00e6269c41c4073921a06c44788d391e0e1c7a01fc025007e3b1410b84fe807f24e44818025127a3b144748b4311ee082427f4025839600fc0038353029e240c1dd834b00a214b449d8939094e23a41f8801900460094039802f027623720a7c353039e053c01f8903000e045c486818900e61b240bd81da80e723a449c846f121a071c003852d035a008c012802f11ba02c40598dcf03fa1fc43fd8c6b135637f43c2403f807e001c08b803f00e6072c48681911e0e1e120c8c18902f63c1c559417b934e36f405a4073807e06241858007039e12c44988473188601cc322414f8616129c258893a822f085c10a893d071e237201fc00706a600fc0a780511276129c0e581c7120605ec08b873a82f724ec7438229044613dc70a8713005e0ce40d98f1711e1053e0e5814f12060b3c1a2414f83960d4c49d84a712060d1408bc52d06da24e4474845b11b900fe0e5814f007e05ec4818dcf1bb2045c46e417b829e00fc003821d0152007c0bd8a930066010c2d28c3519fe0644235843d037624a46e784671bb232444c183111dfe3c5c3fb825a82f7007c10e80a9024629ac6e78dd913e6045e0178e851306045c6e6831c829f001c10e80a90e5224345b1801f14ea048e4928d9a807f066c0bd8029007e09ac03982b1029d00fe091803e82f7093c1358cab02f6260c0168896833708740038b6708ba2d8c486872914ea082c0cd436d9b9a31040fe8e8486a7073c38742cf839e12c47438dcc85472f24598429f80a20a7a150c9ff12ba06cc52a406180c2298211ecf3f06ee0e3c51c42339c06328c6ed40cd819a3982101c13904ed06562648d9e805f26544ec802f052e232c713896d003e11bc0198d890b4a16b461a863919fe203c4dd821f13ba14b46908986805f06544ee823313aa00bc1c38956832b08cc4ea89d9132a14dc0178957136a232c018896d08de00cc0ca89bf130d00be6e789b5041a053401789db134a08cc4ea89dd08b2265429a8203119608f428186490c662764210896c847b13a4273898713a6083c2424233936a0a84234823313ba083416e89c3119627640a689a5132a08f468484508543373c119c9b512ae08cc2ee89c30062232c4ec899510fe169461a89bf12da15d44c34233936a08cc4658e9905ba270c4ee89d908aa37ec314429d80be12c2126c05f08c636ea119c01d119505de0bb866481e33a4410780f08427062c107897882430484748407980be01e20eac45f00be206c72382a2839b00542b141c986a6138a066c24d124e0b3c49c40c58412375a02fca3b00be287204ac3d5053a2caa02fc05f012a12a45bc82dd03aa12ac75b858909be107451b4095819a072414d832d039a031467785b71d8a0db410980950e55084e1198374839b0fa406241c9853602bc0ea8f31018a07341968cef086e09dc61f85b70b1e0a5c0a684df0fc61caa062c0c5039a0722062c32d086e137c270860f1f12031416e852507ca11da0e4c2130392138426f80c505ba0a6c198832d086e12a42558f0b0f820a84784857b07ba130a150c14b183a130c2908c808427374c0628331065a12a425581cf0426275c2ab8b2c818b031425484ab09be13841ee8b79019a0a82062c0c505c60a6c196843709560f9c7f284f51d11031617184a916f20fa414d832d086e12ac2ae85690f6a073467184f91fca152c27580c5150a086c12c83d68a4f2acc46d44f9895612a42b4855d07ba13ae2b484ab09522de42ae87b505430cb415044658e3619da22dc02507e111462748986881731047b843f785b2001a1c5c5d7071e1afa1a6c45b08ae2fd20b5c16b12750ac61358105049d09f63aa870a847304b439b41738efe1c2a089c453003a1c82017cd5508c2327c21b82371b9e01446f3802f1d8a08e413e85eb075631ac0ea8bcf1bde044c4d98f051ba605cc4eb427d9bce025211cc2e3054203145e784f909e908de1198b6516c6114c2348b0116c6373c7628d0914ea2d9c10581f30af22b82119cb63058e11845808dcf1a12149a089cd090b3237bc5e781d10f3a1a04559409588d234246e188391b9e3b2c6aa805105ba00bc04a84a909c2137c0e681c90226159c13e8ab31f4a306460e803d0dd5044e6f8858b15661bac60e8011022503362308509019a) (ReplayFast.packedGroup 6 0x1ce2011c05f0f6215c414e830b00620cfc1968333064e001c01782c30ed2008c2518b3311622fdc5ea84790a5e013c14c85fb18b60bbc24580348147389405140b188be159428640318162066c0188ce30016118c762809500be390c7238ded07b625ec07a87cd05be0f42018c0b108c6338c0cd800b1d8a025402f8e431bda0be41ed803101ea1f3416f83d28337338c007846300be157c2b08d07179e0f6c46381ef045208840d640d79c5e035a083c05f1a0d02c60588e991b86066c04a820b19c6002c15f891902a2041a105c50d1b86001c1c581079a8200bc0cd80b119c600341058107053a101c750420b81ae3e8418841ff84d609ec105419b84c202c47628dc3000e0e2c0cd8fa116662b640ff8a0a833702541d6805f09461ec40cd87670ba61d92058c261016105de4de838f13d902c6762809500be0b7c671800b00620be4723850f12f632240204095814e09841f18ec519c6370c00780950c9a08942919014812b025402f81ad04c210ec7628543076e196402f87b1012a06b421d82610a86128c59586a90dde05dc608409588c63b14671800b012a02941cb4095853a029c1308543038a0b041648345165609842a18095076202c445142c180be391c16043e380be118c671800f07c613cc60f83e5035a1cbc6f18495118e147c5c543e599c6003c1f18c1f0dca14321f1cce3001e370c762805f07b62f3c07a901487b7017c5e7875087af0a4c020422180be37bc723815d04421fdc14987d28777017c5e743058b1a1f4a17fca85174e086a178c88d060a279215dcc5d05fe0aec7f8865c82a3017c178411f823e0544215439780be12b47218e9a8713133c2a0438589de31aa1bac4ef0a210dce15a8ec318a6005a1b6c4ef0aa10da611e800686ab2f041c78a2e86a72a5c1c789f2864b2be41c78a02819f20e443b80cf064a30fa0b3ca3f02ce282a094c129050901f65e98d650bf10006000807c8697000421c41cd800207320bbc00102ed0c8e00084648467000411941c98002072218fc001092d00e60008038863b00041f1431180020f6a143c001050d0c3600083968613000440a42a980020aa2169c001061905c60008170804f000401342cf800217fa166c0010f390b0e000868482f300040bc42b380021fa2038c00100e10ac600087e0853f000440142858002376a12dc001167d09460008eec845f000472442278002398a10ec0011a5508360008bda840300047b241fd800235fa0e8c0011d5d073e0008d568397000433041c780023822041c001010502060008080810b000404241ad800207420c3c001030d066e00086748323000433e4181800219ca0bdc0010cd505ae0008682829f0004336413b80021a4a091c0010d21044e000867081f3000434540dd80021a3205ac51f044d02ce1378c17176d02c620380d68153112422682c32001026e10f8037122d025e1668aed15d20b4c479407d80ee061c2b9407391a206d44a340518e7a1eba021c2931b4100fe1918dcd183d00c61cd8474803f27dc0da894a800300040188007039e007c4ad84b102d5007e00f828b000200c40038051008621ec01880070002007c145804300fa0cf420280b5012e2464163803f1e5e3b6a021c2690e520ba4021827a807f00c4003800102d6196448c8353003e161414582c7066a0ce41f78067016202cc01f878304d203e466f86a680a3246416381cf08c6391c5e784ad0926026c72982c1016a002c1348ce30e520ba4021c217071500961c785d6803f072c37440018062001c000834d00a21bca000c0250062001c05480010b5216ec039830b003e010c0e78663096203740898a411b9e2fd451582851529044e5b28031000e010c1008385071e0de45f58bf917c6119c19b848d15ee0604416895881bb0c2c0e784b1000e037418f8bf102763aac14140dd8eee29041c7837917f23ce45f14073815213f4012403f80fa256a018c0311d8a037401f817b107100fe01f81cb029e2aca01fce99058e009403982dd00a20374018803f008602a45b18a1514ea044c00e81230416087c4df8ae0829f3a64163802500e60b74028814f01ba072c762803f008602a47838699105a2d8c50a8a7502260074091822f0dd1053e74c80dd007e20e44d3852d00e6072c163805105ba0094134811381522d8c50a8b6502262d4206ece990396037412c8073075a30ec13e40dd9d8a082408c825900e60eb40e581c703e600fc02180dd029e06444ad8fd1080e09f20c8c93b14822a5457b8a2b01720d0a0a7c1cf053e137476f40dd84b2053c374804301ba1c444ad822f0da63a1c11140dd86a628ac06e414f839e0a7c648838881bb1abc24d89b080e7010c06e811900e5037601f81cb008603746488df3032209a40a74191807e03746488df3005e072c0188ec500861264134805116be2d944868b6314ea114c00d830881bb072c01884691d8a0a7c06e89bf0c261b840c88c0918fa126441c8c0f035203a4250825100fa32f455982b302e62d7a0c8c1cb007e037430980b30162010c0a7826906d2279a0a7cb5f16c614dc38840dd808601ce36a80dc807f01cc01f802e80e7373c0398297041a01445fa82c7004a006c02180a914562fe422a8721177e0b7406ec5430e2101ce14b820d029a06d411b404381ba053c14b814d00862cbc4818a6b005e)))) (q (q (ReplayFast.packedGroup 6 0x3cb402f8d811b820102028c051008e017c3fc84ad0926004c7968d8100ee0ad44fc804d00620624085840d0769014603b805f008e2f3c026803100260e7c3fc87d300fe16541d5808100a20752040c05f008e004c03b839f0ff21f4c2ca852d1bde00c47218309035a2f3c4fc804d03e61e1c2a98ab30312045c4868515016e0d6c1b98dd315ca29e41a18b0680ff017c03f8f1507ad01fe02f8bcf08be0c14284407785c6011e0098077008e0ea42af856f0fda033203bc01300ee01fc22f84be80ff004c07a80770062017c683846303123a6403f80810c3d019603281ac8103017c25684931c8e0134069836a80ff0134018801300be0e7c3e9859505260d7203bc54300261474018845f0a0a15142c6805f1bde391c100806588660b32028ce2304ed0136018805f009a09c4082846313150136018805f009a06b413988710aba157c759817d179e004c14e8d6700a20cac199807f00ee08cc08084b506ca0aa41d3405180be2f3c018804d035a3acc6b3827310e2157c0be8013055201440808c1d19b23882028c03100be01340d68273179e3acc6b382a9008221c42b0855f1986004c14e8327080a169c2318189095a15ec15d8ea3074d01360e2829d009a0ccc02f8bcf006201443408d0708c60b32028c29d009a0c9c1a78405065a04fc02f81bb0062004c1c88d0708c6062410482171c8612b437880511d46246400383550c120d4a028c2df072a0b92026c05f179e00c4009829d00a201342318e43038a0b3408b818902ae3ae409e810106623aac10482e507562544378404d853a0134028c05f1bde1184259404d80be0c5c018829d0386057c0ab80a1013a3ae420b83b9066201fc104888700be391c58a81c31ca6059400986f106b6118c0038013009a011c0a8838b00a21dc2026c05f179e14240634031802600c402f8035055a0c3a009c05f009a118c7218ded0026025402f86b91031004e026803500be2f3c14e8031061e025416e8dc300260c2c671800f06ce02c2026c29d00be01342318e43095a391c2498065010209cc759810f06620cb471e8f550081043e026808104e63acc02f84631c86391c256849300ca066c71e81510081020602f84631c86391c256849300ca020408782170432060c14e8331065a0474353410f8102017c68384631c86391c256849300ca06245e78ded009a0a742a1810f03520cc471e87bb00820a4c3ee41a98102066e02f84631c86391c256849300ca060e1728e3c821f017c2318e431c8e12b424980650102150c0c48eef008238f2068c26d05260a4418d408180be118c7218e47095a124c032818900260a7471e82b905ba02042bf4065821e084402f8463042e166410c84ad09262f3c6f68d07009a004c0a88d8306be16347598295081a054c0aa815701a21d840328d550352246424785c0821f017c026829d0616060c1398eb302fa0624087819b10220104133832d17262a3c49a87df17d1066e026818304e63acc14e810f0026355419982e31232099c0288be68307060c163805f08c612b42498bcf1bda004c16f87c71ba62a447448bf3165a2fbc5a1875901be2bca0c1c3cd019b200406685430f6501260248f52809b017c0d68013053a017c0c18d0708c604bc5e78e471c8612b468582cd022e062424980b702123a6448c804d192e3ae406981cc8307066c02f81ef179e10fc72382c70026341c23181890306042416681170a2a028405b804d1b823b2475c80d31ba6149a026c05f1c8e118c6838bcf059a1454009835f053a1bc477783b904a210346e98ab3122626a453c801b009a0dfa0f7c05f179e004c0cd835f087e117c6f7821904220624378419b80be16545e78e471a0e0be408b81d90a55045e02f84630312325c166410980be391c68384630312077c25681090f31043e02f8041079502a602f8bcf1bda043c25640138026017c5e780a90922043e24989b28153017c67d40a389260bdc807404380be341c231834105ee12b2009c29d080a0cb402f8bcf1c8e02a400780b70026028c5428ba71a0e338c4a48289021e0bfc12c82770516010c08b414f948628045a189f0822f07cc00383531f1e0c9408b821f0706178411a410f80be2f3c14e832d06163cdc0a882e5091e222a054c0a9053a017c5e783631c8e0c9c23183e0815302a414e832d02ba057c087809500be391c2318761072e363a054c0a9053a017c5e78363065a0c2c0a880b1883e237c45d87df000d02a614e8405005a0382051c29d00be391c1938013001e118c085404f80da00ba021c29d080a0fbc2968c8f0e160f3c02f870f02f62cac29684a30cb614cc251870116be2fb425b835704ed00d604a802380be02c402f8e470062008c01a8183014500d602f8095004600c42318ce31a0e12b40058b15035a080403d80a902ae010c14a4023804600d402780071b860e2a027c29d00621184198832d1de204f41cb4035804600d40278ec50bad013e6e18ec50efa081435f403580460a7402f877503fe00d4140832d0666001c017832308f62fdc1c78dc302cd00d602f877300be1f3c04a83ad094611ec26b86430c4e1aec68e8c8b029d008e02f80310046013c01a81ac809f0a747c083d50129008e0188023006b029423183968047008c02f87b10ae202541d684a3035a0a043ab84bd09b2190c31387af1916) (q (ReplayFast.packedGroup 6 0x32d200bc01704de0a140458029115d022e00b826f04da022c038822f012a16345c78c6b1c4a1b2c12b40959d56005a045c01704da022c13780710a8d022e00b826d0052063c223826f04a2014c10e8291012a00ac04580850616081c0584095812a005c13680a6812b005c13680951d8a043a04ac01704da09bc148808b0d8200ac1e8802904a2063c029857301ea110c2238e1709823e8406b408b802e09b428640578e2208b4369401781163c14082817d18e62edc05981c50aba09543af8057089a089c01380291a421f240a381dd065e31dc00b800905be0f5430f408b80e208bc0148f61043a26fc12a8ccb0ace15742b4854d18d60a540aa822903da1f2c2168c73098e368203ecfbb0de501be3a58cd103a901160e6817b01ce05ec03784a70152025404586e9047603bc0dd857d0a5a05ec03e85f30c76136426b84b908f6011203ec28d199a096402e8f07046101160ba85f50be216cc2e780ab015a000c046808f008a16942e6807c8117025407780a913ce15f4253817b0dd21b640ba8cbf051a17b42f78559096e17a40454095815215f4253817b012a1b640438d2d0baa33e204ac09501461c2a054c0a302f602a405f8259094e01bc37481750b0a174205fc71100be1c2a054c0a91e0a1c42054c0a90d82129c185829d0dd209945b240a9894e028c18587110e160a740dc87030152279c294810b06be3a3c38340a9853a2d92051c17b00de05ec25385170d62028c253817b0b6a1bea051c30b09a200bc769809d8052020a04ac26f18e5021e0e286b080fb06740db4077866e310202fc023087601dc29c8519050231cc3bb83c91d3206e402f840106be237c20f83f70de5017e21d80770a7214641408c730eee0f2474c81b9038e1bdc03e805e80ef31cc21d83c91d32164c0dc853f042e37ac636800b05121bca032c2170a6100ce6cf80331cc9017e12e8315000d01763748ff70e2100d6104818b03b2048417d8978804700d4011805d0181008e009803518e6008c04a8e990cb2019407740239d32004c01a8c7300be03bc011891900cb004c639829d02120aba02fc0bf002600d46398463020e0eec0324035802601dc051829305021f1c14e8f810802021c01a830301a20e6c02f4087802601dc140829d01460eec200809d06be05443e380071b8208f203bc07700ba01dc04e8087052e11843e3814d077602a41af872a810f01dc04e82df020e021a05cc28513960c32043c46301de0eec05f8c57043101de08e8151023a041c0778e990de6246403b812e805700ac41c80cf144e021c163832f005635540138ec5023226fc0f980c914822fc449d8bbf16ca02e457b40c99d8a07cc01589bf0232009c0b38261142a2d8c5a88b0115c229d4064887e8173046c05c80d884c309840d880e9155509860b38ec503e600ac4df802701d209840d88aa484c306c456089fd14be03244064167823224340d880e911e1033e0138167148624f400e8b331d8a07cc54b8839065e1cac2ee80cf12d211f40648af882cf20e4197802b004e3b1423481f304c23bbc74c82c704ee099c274845505160e340b38a0b03a627ca145cb2d16862a4213bcaf3071a280a133cbef071a28fa130c02710720cbc762821b019e1caa126c0f3079d036600e80d90b72356a11ac17b00da1a9a08ec031023901e60dd80ee80cb01e4032423380f23d12060c0790181020603c8080844301e41f5421f80f20b4a10cc0790599022603c8088841701e4386420180f21af20e8c07903a107fe03c8e1883df01e42ca412380f2048a0f2c0790f11075603c874c839b01e438741ad80f21e8a0d4cdd11bd104ee392813a833701e40bd870f0e221c2c4e886b0832f1b441114183910a3da20b5cad3036630320abc27b04d6243208ece99021d045e72981c2821f1964379405d82a200c201cc05d0071042e2018d2282030cbc01740fb889e07944bc40ef80f206b2073c06f0616021401740e18bf214f2069c6a3075e1a82066cef70c69017e02f82f8818f104c04240c1863a004a05fc05f1c8d028e21d8012814317ac009409d8b6e004a040c179082901fe223842e80d7004c5184051832e25e2026c26301f5011e1e0835080873bfc00382d91885010624e8cbc80630fa4009c0510062004c026829d008e01ac206815100be0f1c020846300860b7c7218ded05260bb2035c04700a200c4009815100be0f1c723804d00d6374c231824d12a20d2c516406b80be0f1c02082df072a37043ac404780a200c4009815100be0f1c020804d07220a7419682dd00d6374c5f78937165a011c5f9406b80be11842568ded1c860cb42578e4707ce028c1ad829300d5014674c803102a2004c028891900ef0e5400385d709f60ddc05f4051809a039c02f87b100620eb414e84a300a20c9c199802f00ee109425e84bb0eae0d3c3d440778e6a01b40b54051800e0134073829d06162fbc49b87df1521011e7268bba80630144009804701de05940aa815d009a00c414e805f179e391c2318def095a124c0c480e10af60ccc45c83971ba60d941fe82a70eb10146231829d00a20cc40268013008e0304199805f02ca37bc72181c3035a3c546c0837c80a3004c023803100a2062425a4051808e118c0b2815d00be37bc7c884ac808f011c026829d00a201dc6c2829b05c901de02380510026) (ReplayFast.packedGroup 6 0x3d9c396407b8316082405f405180a20204042807d0102021404f803f0b8a01ec5b180331429027e0ec8213034603c2019c90d000200fc16381bb0065021601f80810b8a014416381bb0d8209ec667847f0039020601f80811d8a03f43594081807e020410b8a0f00b902060c48001007e0b1c0dd805d141e284c6e789bf0bee2acc5b1890d142a00ce1fa8033046a259a028c03f058e06ec233818d0316283c360827b003a1acc06f889d032d006604081c109960214397801900a2024e71d805c80331cbc040803f058e06ec360818f02ae09ec1358ccf00322d8c50a801d03ee13cc0198a62810b02040e08001007e0b1c0dd802308ce06340c586c104f6007412f8c39033102060e0800100cf008c60d40598376027a000c02900ce0214128803f00860164015802305be0cd406280b91aee0714000406780b20d3c0e2803f00860204049813702560024014814101a200ac013810700ce0b144e5840508960d7c1b4844318f2112c0218029137e03a42a780c2810301640688043005203b40404107878e03d402e408180560eb401f802305be0cd40fe820d053e019c64b881d0a1e03d404040ed80b2010c0158029007e008c1e182df066a019a00ec41916c6243450a801d040a00cc53e405981a2010c014803f00b20c7c04e8329020e03b429681c502131dbc02e410787920a04652855f196a0172076c02900b203b4285871081db0714021802b007e034402e83c70212062c01f8043005600a41e38107013a0ca418f8059004e045c1df8c4501da26fc3784117822e14ec2788e930a721cbc1684117800e0a0c3b84109804e1b046ec8fa1150a0da2083c04300560274194803f05be0c7c013834706920ab41798b15099a144c44889cd01ce3764165872a81cf09c433c40d1808606ec015809f813e240a062c03f078602e42038066813f008c0038b3114d60654597409380560b7a033c1fd041a0a7c4e58886808700fc172802700862cac5058045065e0e045964043804e00a4021809f1d8a031403385430712184c074830d19aa070a033c28700ce07140e7820b007e0b8c1a782a50ef6024c0bc81711d060112062c09f1d8a11a4013802901ea32cc0ec872f110e0c641138197065e0844542872a813f0b9401f4043807e010c172407d8412025a021ceab04b20714014806708d20a1c7628eef012e150c0e7820b069e1dec65688010dcd00fe012803f00fa010c7558800808700fc379804312062cac16b82db1d322c62021c1c500fa027c1048ec5018a010a04fc1c500fa00fc012852d0de6027c0c580bf812e017204fc0250a5a1b0476282c9132e1b1203ec6f3007e1964379803f013e289c74c807c813f00fc379809f12062cac16d8b2e813f00fc0128b050046027c0da82f1004e071420c86c10a5a041c4f3409783b204840d18978807f1bcc0e280250a5a00fc7d3805c80f72acc78381da807f3a643be40259d3200fc01280ef0e2201ec0148eab1c4a0c3409a81411eee1bcc01f807b004e009475587110a8603bc0148e25061a05041fc8e81077d01ee37986590de6246405f803f01de010c0e0807b004a1c4437981d104921ae404b40bf808601ec01286f313c6039c06886c1042e025e1c580068087010c379407b807e009407787110de6008c6df8dcf0886389403d8109119101ee6df8445042a1b046e78e5d1936310413d83a10262281c717840f03f2025a01fc0250e221bcc2c68291007e02fc2698dcf005a31ac03d8919076618fa05fc03f0e22163402f8182807f3a6405f80250e22163437980231d56119c10b8deb001e045c0b4867f183e00fc46482450dca0f6470b4117817e009410b86c10de6034635f89b703ee1df2021c0230726010c06481b3005d02fe38880250b1a14fc28c807b18d6150c14886f3038a034436080bf0b3a13141d983a3048e3854094877d0046043c52188e303f225340d989fa821f08147cf40d1838a1c442c6853f0a3601ec379818b0cde0a243888eb3004a09b403d8c6b1c4a1634379802300220a140d288c90942034417e8688817f02fc717410b80461ef2012c6f3004a3a6439480230216043c5fa4073804601ca085c72907ee042c087c1b5005d042e011893a80fb008c18086ed036a0b544a240258e221bcc01480250a86376424c8658804b1bcc01580270d7e001c085807d01d20092085c02312760fdc5fa40a383f6028a084cb15022d041e783805c81cf08241208d5081af181436040cf802e00ba065c0ef037611bc3f940c9804624ec0038bf50fbe2a52060c0c90a660a841c780c0819318b406480cb1c6a184471840cb83662fe2064cabf06f2184456840c782d627b202ac083010a01547a340c18e0a05da051c21b0d81027602c809c808b011437b408b8116050401580271d560c4c00b8029031e111c0458eab01462e3c0f586c1004e3e8205fc48311b102c62a482df00730d2401c40ab996e1e32054c6c10d5207fc0e58cd10e15028e360808b00523aac00b817d028207140c784470526025405180a9075a02ac35481ff039633447c0870a815700ac01383128153050401580270566031c1cc83be814705f401580270c9a065c112805300b2159c2b78ca308360efa04acd51059e32943b7408b82fa1b04013801710e2157c2ae8029031e37640e2844703f61f243ea80cb00a6))) (q (ReplayFast.packedGroup 6 0x3ec16f80890d960154029404181c61434175833906e10026011870b00be005c639826d0a1a3b1463382c700a6000c385801718e609b400386c100be14340718ec50b2606140e2805504860914011804500ae0ce40f182df00120f6404480390cf625ec0c68306806b103401a87ac806f05bc0bd40359e2e3bd2015c291038a008c1428071002e34e4128831f04f215cc104818b074a03da001c3ad000e0f0c00181c5004d000e1e183ad0e1605ec03681cd0b060fec024811f0ca2023c046800301aa0b1c2ad40278d2a07540bd8cd10d45008600380450016042200fc08d00d205e41f780ad0b621894213870a8023001c0c58045001e1014077803f078e00441af801b11fe1a040e18041089e0684010852d003e001c0c58045001e1014077803f078e00441af801b11fe1a040e18041089e068401084870a5a0c2c1638d09004e2d8c4868615104e08dc4154027801e07cc02280070046009c0418072804f03bc01f82c7004611b4013802b17c6176c54a402b861606d422981010882186441388e4804f11b4077803f058e06ec0118af908aa12043188c351b5e299c0da8962804314b400380ef007e0b1c011803516ca24345b18b5714e611640654011800e03bc01f83c70a5a011400784050046112c272844d0a52141428c838500fe009c6ef81ab0096004400a812d058a0d8412d801f004200ac05d803516ca2d3c4868b63134605845394035800e279a015cbc316a606d44e24021804628cc0de8952803f001c077803f058e06ec0118021003e36bc2e48c350b5618c40158a43142a18dc52a81b512b900ae05d880d07e5007e011801f017629dc54c81b512dd00860f9800701de00fc16381150046008400f80d907e60dec476401f8046007c50a402181de00fc0dd84711b5e00dc61a81930c620b1c015880f148600844ee402b96c630cc0394027801e141428c800701de00fc1e38045080a0e1403f84e50896006c296818903e60b1c0dd8115110e1e9c05b81e1004e00ac22c803500c236bc2e3862f0a050186077803f058e01844958b4311e90186077803f058e032c1a18aee806b018401a896b03662972030c8e70366230201ac0d913e500ae077803f058e008c01589f711d60364544402b80462fd4077803f058e008c22a80cb02b5009e01180c715f22fe422981d300c1006e71d843e801f001c0c5804501de00fc011833b00f6003c6df8d09013e3ae424f80cd139a24b410c80930385003e0c580ef029604f401a8271139a08640e18e3b00ba019a005c00701de00fc011817f080e0cf416e829b1d8a204426a82150289001e005800f1d6631cc1ea800f1d5a15740058c73000e3acc0f9817d00460b1c013802b00ee05240a1816d079e373c10783910d6a0e741cc80b30096018c6d281c5034e121c04080751206021400d81b516822b6c59a807d164102160118965133625fc4ce8991133e11bc32984e908a6167a03ac2c7004601d449d81b502021f0a03ac02300ea0214041c083131206d457d408580462f1c0da89c68107020c0da810112e62c4c4de4083804630042ed8a9c80eb008c04180850556393430585a3013601d45504085804602145a189c9036a2f2a042c023151206d44b5408380462be47268af1036a2612040c90d16c602040418af91c9a2b7a041cb63121a1fd45a18e4d14e5020656b898d15fe2c0c00d807d817a09d203bc17d02ba04140e285968057009c007800b18e63acc0c4802b049a336a015c00f004e06240c5800b18e6001c759817d029205b41e7857b190a35da013c00f0016001c0be802302be059432e8681041e18743de400f838a003c005800702fa0eb4782887118e6157c0138143005a00ac0e4402780460574081810504520694054892c801f002c012852d0869002e139826f001607140b1400b838a002c13986c1000e008c00780250de6073423d8501018d003e00582730d82001c013813f001e019c02ac023021e290c0fc894d13f606cc5024053804627d4481898f18062102015cec51cce0b7a007c00f04e609bc1498d5101ea07a40224027801e09cc762826f0526001c0be80270056087c029856f0cae08a4334802d1905014e1e280948057009c003827302fa088c0b28c83005a18fa013c007001e002c1d682731d8a008c14080a915622d2419e876a801f0b1c1398ec5001609bc149800702fa008c78a8e25171e35440078027024a357c32a80b10089009e09e8611077d003e3608c9d008a0c2c20287e3083e237c45d88f90fbe043c0a7400b84e60a4c0038023038a3b146f584670016003c013850d1e2a0f2403b8d7101ee088403283750cae368c014813901621022014c023067a0a3c37b40279aba0092003c1c5000e0b1c012852d01163ab42c983d4800f009c015817d000e07f414f8029013a022c7568083056201542ae85610b26014c37982e118ba35dc3a182c4800f0c2c00b8d39004e00ac011808b04e6001c064888b069a06c44fe88f114be2b2c3eb8f2a80f7342c16e833c80a307341fd85bf02f500ce00081bb004600cc762815704f609ac5b18235135a259c0ca89a0806709a403d8b630066014404f8a1480a301ec4868b6303120144000803f058e008c0c3805d006614b450a8dcf100a06fc12f84550196296a03dc05104b2085c03d8543075a0734467817b0e16) (q (ReplayFast.packedGroup 6 0x1a9c321803700da3e12002c001010e00140e6800101ae1b64639800f0d4e32ec0bd400582f60004043800500220002002c005076e00040028087001233440e6400980461bba002c001002a021c296858d001a009442e80d300dd0006000887d002e0b940054001800a002c03c8013001200c400d8001003200aa009c013000a002c00d807900024072002c0050016006c010801f1b9e01e400080270d0e088c02e4021800a005c216400580160014050801b00f2005c2a18c7d000200ac4f3802104d1001600580a1003601e429682c7000a009c2a18c7d004200b401789e7039a2d8c4868a75094a032a017c9e70bcd00b600282e480472c3c011402b931a02bc5854029807e1ac2013c0330d61000600086b0802306ec008400980121ac2011c1bb033500862b686c0803f0844360401b800a006c00ec1f3014d006e00286c1042a085c2a180ef0412062c04b805d16562ccc1c38a0a803301147418268802f00140054015802a00140278043002203ba00ac03f0d620244005806d02de331c00b85af009a033c00a401780da00fc3588091004a011c379401581560792008c011002a07340bd86b10e1633441de8710802b3c5400881cd0e1605ec358817319a10046002843a801f09cc360400d9d661b02005c03f01dd002601f8005800603bc0008005046a00ba002c0050006002450580ef00020114005800d001e06240c5801103de253c03381bf038203cc74687b519b6039c40b88770732080c0514011801e000c0778001008a0034202800900460f1c008835f06c2113429480151d2e08fc0d582a30201004600880050012205c5054011800603bc007801b078e062c0c48001008a00342028005066e085c2828e930d721bc4343855506da067c00c400f9d8a000c077800900b1003600180ef00020114011801e8013000c0778001008a002c0bd800500460eb4004800f190601ec19d800d00420b9c6e6822b00521b32004c00301de0004022800b000a06ec16383ad00121b04008801d08ce06a4127827c802303bc000804500160eb412c827c8013000c0778001008a10141f7800b02f20eb40c4818b001209641388eef081600841e3801101d61e7c3cd86230f010046643870a8013000c0778001008a001401186870cba002419b80171d2e00847128dcd038600444e682dd0671005e0c58189020a075c72080e703be0774125819f18c60adc3b04009800a000c07780010cba1a1c0c58189008a101400580a3046600240a980170ada17dc2a7819f01ce15a404c83dd0033039415b88fe802f000c07780010042006c35c85050aaa070a004c005000603bc000865d0d0e06240228023028634546cb81031d2e00f401082dd00360f7c35c4005800603bc0008dcf005a0024022800b0032005c0938133027e00143c9840b00420f1c6358253004e036c75c801100760ffa013c0230d8218fc02d819904bd005e00c8027002e000c0778001001201140bd802d00460eb4007807b067600841738baf016a00a636f81f10401009e00180ef00020024022800b005a1e4c20580190d9a003c10a80db1d720bd41ff8a070021006600b800301de000400480450046006400fc00f1d8a0cf200cc13f1601005e00180ef00020024022800b005a00340998005002e1c2a002c0a509a200140864017801200341f7800306de0eb40778001008a002c0bc84290c4a16c43c9840b026609640bd802d002e06fc1ff863f000a281c0088c2d0dbe07347a78f508023000c0778001008a002c0bd83ad0022008200bc00301de000412c810a8023007c008400d800603bc0008045001605ec01183ad001e01ec19d86c105ce09943d0879703e206b2004c02d000603bc000801901be0ba400b8033156628a400680091dee000c077802319ee06bc454807b02b1003607782e90002008c019892d037e037c00b8ab31dee00b440284310019005e11a80ef000200cc4c6400d881a374c004c2351331000e001800908460f3c01380170012108c00180070b1a00ac148826d006a0cdc013802b04da001c00180090846005c2c68291006a14e4011840b0472252420681191bd601940068ca1005100d607186c100723b1429f8c6b1c4a1464020840d022201ac01a4041877e0c4c3e887e300aa06fc0fa403981c62a141218245006a3b141df4035882210341f6832106d100ae01380090846000c003802b038a00d2015c0270006348c015858d002e008c14a8c6b1c4a054c12a82530fc6071478b833b0f2620e41df402b804e163400484230006001c29c829502aa3734015840d066e3d840e28027002e008c78b8dcf067620e4070402b9b6e3bdc77a84ed1e2d009e0048007075a108c0e28027039a0144131819119a21d4a004c70b0006001c639802b0e1631cc004800704f2085c12c818500be07140018039034a016c1238359107615dc020850704ba040441c404182760104091811301f206040c880dd097a09fa020c06d00821d2201cc70b18e600240038259038a00e441c8f7302f61c1c02780418e2e075407f8726807301143858c730012001c13c8215042e164c0c2805f038a000c011833905be022401c817b057a0104036825c80830854011874f01822382004c70b0b26017c0e2800700460b1c00b8c7304da1b0428680e31d8a319c0208f170012112c226844703ce) (ReplayFast.packedGroup 1 0x17b0002001c001801d0009001e0008009000e10ea004c0250a5a00a401186f2800f000400381cd0de600a4048802509b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22955 : (runProg 6 (evenMask 217) (s22955,get4 s22955 0) p22955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h40 h62 h76 h82 h84 h86 h88 h92 h104 h106 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4117 u12 12) u62 62) u76 76) u126 126)
  have u81 := (R (R (R (R Z4118 u12 12) u62 62) u76 76) u126 126)
  have u33 := (R (R (R (R Z4119 u12 12) u62 62) u76 76) u126 126)
  have u97 := (R (R (R (R Z4120 u12 12) u62 62) u76 76) u126 126)
  have u22 := (R (R (R (R (R Z4951 u12 12) u62 62) u76 76) u86 86) u126 126)
  have u42 := (R (R (R (R (R Z5041 u12 12) u62 62) u76 76) u106 106) u126 126)
  have good : Claims4 f s22955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6060,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1300,Z7097,Z1300,Z1300⟩,⟨Z2376,(R Z7840 u116 116),Z2376,Z2376⟩,Z3641⟩,⟨⟨(R Z294 u86 86),Z6568,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7356 u83 83),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2671 u20 20),Z4859⟩,⟨⟨(R u79 Z645 79),(R (R Z6818 u68 68) u92 92),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1918 u97 97),(R (R (R Z7636 u40 40) u92 92) u104 104),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u42 Z2981 42),(R (R Z5045 u12 12) u76 76)⟩,⟨⟨(R u79 Z792 79),Z6960,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u42 Z2149 42),Z7736,(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R u63 Z3271 63),(R (R Z5662 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6142 u40 40) u104 104),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1383,(R (R Z7130 u40 40) u104 104),Z1383,Z1383⟩,(R u127 (R u79 Z2447 79) 127),Z3758⟩,⟨⟨(R u79 Z343 79),(R (R Z6639 u40 40) u104 104),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z7397 u83 83),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,Z2750,(R (R Z4915 u12 12) u76 76)⟩,⟨⟨Z695,(R Z6844 u68 68),Z695,Z695⟩,⟨Z1955,(R Z7658 u92 92),Z1955,Z1955⟩,(R u127 Z3056 127),Z5127⟩,⟨⟨Z1064,Z6982,Z1064,Z1064⟩,⟨Z2230,(R Z7756 u116 116),Z2230,Z2230⟩,Z3326,(R (R Z5749 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z6324 u40 40) u104 104),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1478,(R (R Z7156 u40 40) u104 104),Z1478,Z1478⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3830⟩,⟨⟨(R u65 Z437 65),(R (R Z6715 u68 68) u83 83),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1814 u97 97),(R (R Z7454 u40 40) u104 104),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u127 Z2834 127),(R (R (R (R Z4978 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨Z717,(R Z6873 u68 68),Z717,Z717⟩,⟨(R Z1999 u40 40),(R (R Z7685 u92 92) u116 116),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R Z3120 u92 92),Z5168⟩,⟨⟨(R u88 Z1159 88),Z7000,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2259,(R (R Z7781 u40 40) u104 104),Z2259,Z2259⟩,Z3456,(R (R Z5831 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6486 u92 92),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1506,(R Z7306 u83 83),Z1506,Z1506⟩,(R u113 Z2573 113),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z6745 u68 68) u116 116),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z7581 u40 40) u104 104),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,(R u88 Z2900 88),(R (R Z5007 u12 12) u76 76)⟩,⟨⟨(R u79 Z749 79),Z6900,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R Z7714 u40 40) u104 104),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u127 Z3250 127),(R (R Z5531 u62 62) u126 126)⟩,⟨⟨Z1271,Z7026,Z1271,Z1271⟩,⟨Z2330,(R (R (R Z7820 u40 40) u104 104) u116 116),Z2330,Z2330⟩,Z3581,(R Z5992 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z6076 u40 40) u104 104),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u82 Z1319 82),(R Z7108 u92 92),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R Z2395 u106 106) u126 126),Z7848,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3649⟩,⟨⟨(R Z299 u86 86),(R (R Z6603 u40 40) u104 104),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7368 u83 83),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2706 49),(R (R Z4882 u62 62) u126 126)⟩,⟨⟨(R u79 Z656 79),(R Z6829 u68 68),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1923 u97 97),(R (R Z7640 u92 92) u116 116),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R (R Z3012 u106 106) u126 126),(R (R Z5052 u12 12) u76 76)⟩,⟨⟨(R u84 (R u82 Z904 82) 84),(R Z6968 u116 116),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R u42 Z2153 42),(R (R Z7741 u40 40) u104 104),(R u42 Z2153 42),(R u42 Z2153 42)⟩,(R u127 Z3295 127),Z5702⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z6152,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z7134 u116 116),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,Z2477,Z3763⟩,⟨⟨Z353,(R (R (R Z6644 u40 40) u104 104) u116 116),Z353,Z353⟩,⟨(R Z1787 u33 33),(R Z7424 u92 92),(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z2782,(R (R Z4952 u12 12) u76 76)⟩,⟨⟨Z705,(R Z6851 u68 68),Z705,Z705⟩,⟨Z1959,(R (R (R Z7667 u40 40) u92 92) u104 104),Z1959,Z1959⟩,(R u127 Z3063 127),Z5138⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z6988,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2240,Z7761,Z2240,Z2240⟩,Z3355,(R (R Z5767 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z6406,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1482,(R Z7160 u116 116),Z1482,Z1482⟩,(R u113 Z2530 113),Z3843⟩,⟨⟨(R u65 Z447 65),(R Z6722 u68 68),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1820,(R (R Z7470 u40 40) u104 104),Z1820,Z1820⟩,(R u127 Z2846 127),(R (R Z4982 u12 12) u76 76)⟩,⟨⟨Z721,(R (R Z6882 u68 68) u116 116),Z721,Z721⟩,⟨Z2016,Z7692,Z2016,Z2016⟩,(R u63 Z3140 63),(R (R Z5186 u62 62) u126 126)⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),Z7008,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2285,(R Z7795 u116 116),Z2285,Z2285⟩,Z3505,(R (R Z5859 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u22 Z250 22),(R (R Z6507 u40 40) u104 104),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u22 Z1514 22),(R (R Z7332 u83 83) u92 92),(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R u113 (R u82 Z2577 82) 113),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1873,Z7588,Z1873,Z1873⟩,(R u49 Z2921 49),(R (R (R (R Z5011 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R u79 Z753 79),(R Z6922 u83 83),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u42 Z2137 42),(R Z7720 u116 116),(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R u127 Z3254 127),(R (R Z5550 u62 62) u126 126)⟩,⟨⟨(R Z1282 u81 81),Z7033,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2344,(R (R (R Z7824 u40 40) u104 104) u116 116),Z2344,Z2344⟩,Z3589,(R Z6008 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6090 u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z1323 82),(R Z7117 u92 92),(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R (R Z2400 u106 106) u126 126),Z3665⟩,⟨⟨(R u15 Z308 15),Z6628,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1646 88),(R (R (R Z7379 u40 40) u83 83) u104 104),(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R u113 Z2731 113),(R (R Z4902 u62 62) u126 126)⟩,⟨⟨(R u79 Z660 79),(R Z6834 u68 68),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1931,(R (R (R Z7645 u40 40) u92 92) u104 104),Z1931,Z1931⟩,(R (R Z3016 u106 106) u126 126),(R (R (R (R Z5056 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R (R Z938 u17 17) u20 20),(R Z6973 u92 92),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z2189,(R (R Z7748 u40 40) u104 104),Z2189,Z2189⟩,(R u127 Z3299 127),(R (R Z5716 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1407,(R Z7142 u116 116),Z1407,Z1407⟩,Z2493,Z3793⟩,⟨⟨(R u88 Z382 88),(R (R Z6649 u40 40) u104 104),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1798,(R Z7433 u92 92),Z1798,Z1798⟩,(R (R Z2803 u86 86) u126 126),(R (R (R (R Z4965 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨Z709,(R (R (R Z6856 u40 40) u68 68) u104 104),Z709,Z709⟩,⟨Z1969,(R (R (R Z7671 u40 40) u92 92) u104 104),Z1969,Z1969⟩,Z3085,Z5149⟩,⟨⟨(R u22 Z1085 22),Z6992,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u42 Z2244 42),Z7765,(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3395,(R (R Z5787 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6442,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1495,(R Z7167 u116 116),Z1495,Z1495⟩,Z2541,Z3866⟩,⟨⟨Z455,(R (R Z6728 u68 68) u116 116),Z455,Z455⟩,⟨Z1827,Z7478,Z1827,Z1827⟩,(R u127 Z2852 127),(R (R Z4989 u12 12) u76 76)⟩,⟨⟨(R u15 Z732 15),Z6891,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2028 u104 104),(R (R Z7698 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3165 127),(R (R Z5430 u62 62) u126 126)⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),Z7015,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R (R Z7800 u40 40) u104 104) u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3531,(R Z5954 u68 68)⟩⟩,⟨⟨⟨(R u22 Z267 22),Z6540,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1532,(R Z7343 u83 83),Z1532,Z1532⟩,(R u49 Z2610 49),(R (R Z4767 u62 62) u126 126)⟩,⟨⟨(R u79 Z555 79),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1899,Z7603,Z1899,Z1899⟩,(R u113 Z2946 113),(R (R Z5019 u12 12) u76 76)⟩,⟨⟨(R u15 Z761 15),(R Z6927 u83 83),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u42 Z2141 42),Z7725,(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u127 Z3258 127),(R (R Z5583 u62 62) u126 126)⟩,⟨⟨(R Z1287 u81 81),(R Z7058 u83 83),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u42 Z2349 42),(R (R Z7828 u40 40) u104 104),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3615,(R Z6028 u68 68)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6100,Z35,Z35⟩,⟨(R u82 Z1334 82),Z7126,(R u82 Z1334 82),(R u82 Z1334 82)⟩,(R u63 (R u15 Z2421 15) 63),Z3699⟩,⟨⟨(R u79 Z331 79),(R (R Z6634 u40 40) u104 104),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1735 u33 33),(R Z7386 u83 83),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2739 113),(R (R Z4908 u12 12) u76 76)⟩,⟨⟨Z689,(R Z6839 u68 68),Z689,Z689⟩,⟨Z1941,(R (R Z7649 u92 92) u116 116),Z1941,Z1941⟩,(R u127 Z3045 127),Z5105⟩,⟨⟨(R u22 Z1025 22),(R Z6978 u92 92),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2219,(R (R Z7752 u40 40) u104 104),Z2219,Z2219⟩,Z3318,Z5739⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6276 u83 83),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1419 u12 12) u20 20),(R (R Z7152 u40 40) u104 104),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,(R Z2504 u104 104),Z3800⟩,⟨⟨(R u1 Z414 1),Z6656,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1808,Z7443,Z1808,Z1808⟩,(R u63 Z2808 63),(R (R Z4970 u12 12) u76 76)⟩,⟨⟨Z713,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z713,Z713⟩,⟨(R Z1973 u104 104),(R (R Z7679 u92 92) u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3100,(R (R Z5156 u62 62) u126 126)⟩,⟨⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),Z6996,(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨Z2250,(R (R Z7777 u40 40) u104 104),Z2250,Z2250⟩,Z3413,(R (R Z5810 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1500,(R (R Z7295 u83 83) u92 92),Z1500,Z1500⟩,(R u49 Z2546 49),Z3881⟩,⟨⟨(R Z480 u12 12),(R Z6738 u68 68),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1834,(R (R (R Z7571 u40 40) u92 92) u104 104),Z1834,Z1834⟩,(R (R Z2883 u24 24) u40 40),(R (R (R (R Z5001 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R u79 Z745 79),Z6895,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2121,(R (R Z7705 u40 40) u104 104),Z2121,Z2121⟩,(R u63 Z3238 63),Z5477⟩,⟨⟨Z1264,(R (R (R Z7019 u40 40) u104 104) u116 116),Z1264,Z1264⟩,⟨Z2318,(R Z7815 u116 116),Z2318,Z2318⟩,Z3553,(R Z5980 u68 68)⟩⟩,⟨⟨⟨Z284,Z6546,Z284,Z284⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z7349 u83 83),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,Z2658,(R (R Z4825 u62 62) u126 126)⟩,⟨⟨Z618,(R Z6812 u68 68),Z618,Z618⟩,⟨Z1906,(R (R Z7617 u40 40) u104 104),Z1906,Z1906⟩,(R u113 Z2955 113),(R (R Z5031 u12 12) u76 76)⟩,⟨⟨(R u15 Z768 15),(R Z6934 u92 92),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u42 Z2145 42),(R Z7730 u116 116),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u127 Z3263 127),(R (R Z5607 u62 62) u126 126)⟩,⟨⟨Z1292,(R Z7067 u83 83),Z1292,Z1292⟩,⟨(R u42 Z2355 42),(R (R Z7832 u40 40) u104 104),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3620,Z6052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6064,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1301,(R (R Z7100 u40 40) u104 104),Z1301,Z1301⟩,⟨Z2378,(R Z7841 u116 116),Z2378,Z2378⟩,Z3642⟩,⟨⟨(R Z296 u86 86),(R (R Z6575 u40 40) u104 104),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7359 u83 83) u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2672 u20 20),Z4864⟩,⟨⟨(R u79 Z646 79),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1919 u97 97),(R Z7637 u92 92),(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R Z2987 u62 62),(R (R (R (R Z5046 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R u79 Z793 79),Z6961,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u42 Z2150 42),Z7737,(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R u63 Z3272 63),(R (R Z5671 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6143 u40 40) u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1388 u83 83) u92 92),Z7131,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,Z2454,Z3759⟩,⟨⟨(R u79 Z344 79),(R (R Z6640 u40 40) u104 104),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1763 u97 97) u106 106),Z7412,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,Z2753,(R (R Z4917 u12 12) u76 76)⟩,⟨⟨Z702,(R Z6846 u68 68),Z702,Z702⟩,⟨Z1956,(R (R (R Z7660 u40 40) u92 92) u104 104),Z1956,Z1956⟩,(R u127 Z3057 127),Z5128⟩,⟨⟨Z1065,Z6983,Z1065,Z1065⟩,⟨Z2235,Z7758,Z2235,Z2235⟩,Z3328,(R (R Z5751 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z6338 u116 116),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1479,(R (R Z7157 u40 40) u104 104),Z1479,Z1479⟩,(R u113 Z2525 113),Z3831⟩,⟨⟨(R u65 Z440 65),(R Z6718 u68 68),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1815 u97 97),Z7464,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u127 Z2837 127),(R (R Z4979 u12 12) u76 76)⟩,⟨⟨Z718,(R (R Z6875 u68 68) u116 116),Z718,Z718⟩,⟨(R Z2001 u40 40),(R Z7687 u92 92),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R (R Z3121 u92 92) u116 116),Z5169⟩,⟨⟨(R Z1181 u83 83),(R (R Z7002 u40 40) u104 104),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2273,Z7785,Z2273,Z2273⟩,Z3498,(R (R Z5837 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6490 u92 92),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1508 22),(R Z7321 u83 83),(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u113 (R u82 Z2574 82) 113),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z6746 u68 68),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z7582,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,(R (R Z2906 u104 104) u116 116),(R (R Z5008 u12 12) u76 76)⟩,⟨⟨(R u79 Z750 79),(R Z6919 u83 83),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R (R Z7715 u40 40) u104 104) u116 116),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u127 Z3251 127),(R (R Z5541 u62 62) u126 126)⟩,⟨⟨Z1273,(R Z7028 u116 116),Z1273,Z1273⟩,⟨Z2338,(R (R Z7821 u40 40) u104 104),Z2338,Z2338⟩,Z3585,(R (R (R Z6002 u40 40) u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6080,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1320,(R (R (R Z7111 u40 40) u92 92) u104 104),Z1320,Z1320⟩,⟨(R Z2396 u106 106),(R Z7850 u116 116),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3651⟩,⟨⟨Z300,(R (R Z6604 u40 40) u104 104),Z300,Z300⟩,⟨Z1606,(R (R (R Z7370 u40 40) u83 83) u104 104),Z1606,Z1606⟩,(R u49 Z2712 49),(R (R Z4893 u62 62) u126 126)⟩,⟨⟨(R u79 Z657 79),(R Z6830 u68 68),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1924,(R Z7641 u92 92),Z1924,Z1924⟩,(R Z3013 u126 126),(R (R (R (R Z5053 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R u84 (R u82 Z905 82) 84),Z6969,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R u42 Z2154 42),Z7744,(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u127 Z3296 127),Z5703⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6168,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1395,Z7135,Z1395,Z1395⟩,(R Z2478 u40 40),Z3765⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z6646 u40 40) u104 104),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1789 u33 33),(R (R (R Z7427 u40 40) u92 92) u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2791,(R (R Z4953 u12 12) u76 76)⟩,⟨⟨Z706,(R (R Z6853 u68 68) u116 116),Z706,Z706⟩,⟨Z1960,(R (R (R Z7668 u40 40) u92 92) u104 104),Z1960,Z1960⟩,Z3068,Z5140⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z6989 u116 116),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2241,Z7762,Z2241,Z2241⟩,Z3357,Z5779⟩⟩,⟨⟨⟨Z194,Z6412,Z194,Z194⟩,⟨Z1491,Z7162,Z1491,Z1491⟩,(R u113 Z2531 113),Z3847⟩,⟨⟨(R u65 Z449 65),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1821,(R (R (R Z7471 u40 40) u104 104) u116 116),Z1821,Z1821⟩,(R u127 Z2847 127),(R (R Z4986 u12 12) u76 76)⟩,⟨⟨Z722,(R Z6885 u83 83),Z722,Z722⟩,⟨(R Z2024 u104 104),(R Z7694 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3162 127),(R (R Z5189 u62 62) u126 126)⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),(R (R Z7009 u40 40) u104 104),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2289 u106 106),Z7796,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3506,(R (R Z5865 u62 62) u126 126)⟩⟩,⟨⟨⟨Z251,(R (R Z6508 u40 40) u104 104),Z251,Z251⟩,⟨(R u22 Z1517 22),(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),(R u22 Z1517 22),(R u22 Z1517 22)⟩,Z2594,(R (R (R (R Z4750 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R u15 Z531 15),(R (R Z6777 u68 68) u83 83),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1892 u33 33),(R (R Z7590 u40 40) u104 104),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R u49 Z2932 49),(R (R Z5012 u12 12) u76 76)⟩,⟨⟨(R u79 Z754 79),(R Z6923 u83 83),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u42 Z2138 42),Z7722,(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u127 Z3255 127),(R (R Z5558 u62 62) u126 126)⟩,⟨⟨(R Z1283 u81 81),(R Z7034 u116 116),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2345,(R (R Z7825 u40 40) u104 104),Z2345,Z2345⟩,Z3591,(R Z6012 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6094,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1324,Z7118,Z1324,Z1324⟩,(R u63 (R u15 Z2411 15) 63),Z3668⟩,⟨⟨(R u15 Z309 15),(R (R Z6630 u40 40) u104 104),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 Z1647 88),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u113 Z2732 113),(R (R Z4903 u62 62) u126 126)⟩,⟨⟨Z669,(R Z6835 u68 68),Z669,Z669⟩,⟨Z1932,(R Z7646 u92 92),Z1932,Z1932⟩,(R (R Z3017 u106 106) u126 126),Z5094⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z6974 u92 92),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2212,(R (R Z7749 u40 40) u104 104),Z2212,Z2212⟩,(R u127 Z3300 127),(R (R Z5724 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z6267 u40 40) u83 83) u104 104),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1415 u12 12) u20 20),Z7143,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,(R Z2501 u104 104),Z3794⟩,⟨⟨(R u88 Z393 88),(R (R Z6650 u40 40) u104 104),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1799,(R (R Z7437 u40 40) u104 104),Z1799,Z1799⟩,(R (R Z2804 u86 86) u126 126),(R (R Z4966 u12 12) u76 76)⟩,⟨⟨Z710,(R (R (R Z6863 u40 40) u68 68) u104 104),Z710,Z710⟩,⟨Z1970,(R (R (R Z7672 u40 40) u92 92) u104 104),Z1970,Z1970⟩,Z3086,Z5152⟩,⟨⟨(R u22 Z1086 22),Z6993,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u42 Z2245 42),(R Z7766 u116 116),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3397,(R (R Z5788 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6448,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1496,Z7169,Z1496,Z1496⟩,(R u49 Z2542 49),Z3868⟩,⟨⟨Z459,(R Z6729 u68 68),Z459,Z459⟩,⟨Z1828,(R Z7487 u116 116),Z1828,Z1828⟩,Z2855,(R (R (R (R Z4990 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R u79 Z742 79),Z6892,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u42 Z2084 42),Z7699,(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u127 Z3166 127),(R (R Z5453 u62 62) u126 126)⟩,⟨⟨(R Z1259 u17 17),(R (R Z7016 u40 40) u104 104),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2293 u76 76),(R (R Z7801 u40 40) u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3533,(R Z5958 u68 68)⟩⟩,⟨⟨⟨Z275,(R (R Z6542 u40 40) u104 104),Z275,Z275⟩,⟨Z1538,(R Z7344 u83 83),Z1538,Z1538⟩,(R u113 Z2632 113),(R (R Z4812 u62 62) u126 126)⟩,⟨⟨(R u79 Z556 79),(R Z6808 u68 68),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1900,(R (R Z7614 u40 40) u104 104),Z1900,Z1900⟩,(R u113 Z2947 113),(R (R (R (R Z5020 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R u15 Z762 15),(R (R Z6929 u83 83) u116 116),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u42 Z2142 42),Z7726,(R u42 Z2142 42),(R u42 Z2142 42)⟩,(R u127 Z3259 127),(R (R Z5585 u62 62) u126 126)⟩,⟨⟨Z1288,(R (R (R Z7061 u40 40) u83 83) u104 104),Z1288,Z1288⟩,⟨Z2350,(R (R Z7829 u40 40) u104 104),Z2350,Z2350⟩,Z3617,Z6032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6108 u83 83),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1337 u92 92),Z7127,(R Z1337 u92 92),(R Z1337 u92 92)⟩,(R u127 (R u79 Z2437 79) 127),Z3718⟩,⟨⟨(R u79 Z335 79),(R (R Z6635 u40 40) u104 104),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1751,(R Z7387 u83 83),Z1751,Z1751⟩,(R u113 Z2743 113),(R (R Z4910 u12 12) u76 76)⟩,⟨⟨Z690,(R (R (R Z6841 u40 40) u68 68) u104 104),Z690,Z690⟩,⟨Z1942,(R Z7650 u92 92),Z1942,Z1942⟩,(R u127 Z3049 127),Z5112⟩,⟨⟨(R u22 Z1026 22),(R (R Z6979 u92 92) u116 116),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2223,(R (R Z7753 u40 40) u104 104),Z2223,Z2223⟩,Z3319,(R (R Z5742 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6292 u83 83),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1447,(R (R Z7153 u40 40) u104 104),Z1447,Z1447⟩,(R Z2505 u104 104),Z3823⟩,⟨⟨(R u1 Z415 1),Z6672,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1809,(R (R Z7446 u40 40) u104 104),Z1809,Z1809⟩,(R u63 Z2814 63),(R (R Z4975 u12 12) u76 76)⟩,⟨⟨Z714,(R (R (R Z6867 u40 40) u68 68) u104 104),Z714,Z714⟩,⟨(R Z1974 u104 104),(R Z7680 u92 92),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3109,Z5160⟩,⟨⟨Z1129,Z6997,Z1129,Z1129⟩,⟨(R u42 Z2253 42),(R (R Z7778 u40 40) u104 104),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3417,(R (R Z5813 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1501,(R Z7296 u83 83),Z1501,Z1501⟩,(R u49 Z2547 49),Z3882⟩,⟨⟨Z491,(R Z6739 u68 68),Z491,Z491⟩,⟨Z1838,(R Z7576 u92 92),Z1838,Z1838⟩,(R (R Z2884 u24 24) u40 40),(R (R Z5002 u12 12) u76 76)⟩,⟨⟨(R u79 Z746 79),Z6897,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2122,Z7708,Z2122,Z2122⟩,(R u63 Z3247 63),Z5486⟩,⟨⟨Z1265,(R (R Z7020 u40 40) u104 104),Z1265,Z1265⟩,⟨Z2326,Z7817,Z2326,Z2326⟩,Z3555,(R (R Z5982 u68 68) u92 92)⟩⟩,⟨⟨⟨Z286,Z6548,Z286,Z286⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z7351 u83 83),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,Z2664,Z4847⟩,⟨⟨(R u15 Z621 15),(R (R Z6815 u68 68) u116 116),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1907,(R Z7630 u116 116),Z1907,Z1907⟩,(R u113 Z2956 113),(R (R (R (R Z5035 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R u79 Z786 79),(R (R Z6939 u40 40) u104 104),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u42 Z2146 42),(R Z7731 u116 116),(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3264,(R (R Z5631 u62 62) u126 126)⟩,⟨⟨Z1294,Z7069,Z1294,Z1294⟩,⟨(R u42 Z2361 42),Z7833,(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3632,(R Z6054 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6074 u40 40) u104 104),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1304,Z7105,Z1304,Z1304⟩,⟨Z2383,Z7845,Z2383,Z2383⟩,Z3644⟩,⟨⟨(R Z297 u86 86),(R (R Z6576 u40 40) u104 104),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7361 u83 83),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2673 u20 20),Z4866⟩,⟨⟨(R u79 Z647 79),(R (R Z6824 u68 68) u92 92),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1920 u97 97),(R Z7638 u92 92),(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2995,(R (R Z5049 u12 12) u76 76)⟩,⟨⟨(R u79 Z794 79),Z6962,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u42 Z2151 42),Z7739,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u63 Z3273 63),(R (R Z5679 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6144 u40 40) u104 104),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1389 u83 83) u92 92),Z7132,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,(R Z2475 u40 40),Z3761⟩,⟨⟨(R u79 Z346 79),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1765,(R (R Z7416 u40 40) u104 104),Z1765,Z1765⟩,(R u22 Z2766 22),(R (R Z4919 u12 12) u76 76)⟩,⟨⟨Z703,(R Z6847 u68 68),Z703,Z703⟩,⟨Z1957,(R Z7663 u92 92),Z1957,Z1957⟩,(R u127 Z3061 127),Z5135⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R Z6985 u40 40) u104 104),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2236,Z7759,Z2236,Z2236⟩,Z3351,(R (R Z5752 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z6342,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1480,Z7158,Z1480,Z1480⟩,(R u113 Z2526 113),Z3832⟩,⟨⟨(R u65 Z441 65),(R Z6720 u68 68),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1817 u97 97),(R (R Z7468 u40 40) u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u127 Z2840 127),(R (R Z4980 u12 12) u76 76)⟩,⟨⟨Z719,(R Z6876 u68 68),Z719,Z719⟩,⟨(R Z2002 u40 40),Z7688,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R (R Z3122 u92 92) u116 116),Z5179⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),Z7003,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2274,(R Z7788 u116 116),Z2274,Z2274⟩,Z3500,Z5853⟩⟩,⟨⟨⟨Z244,(R Z6492 u92 92),Z244,Z244⟩,⟨(R u22 Z1511 22),(R (R (R Z7325 u40 40) u83 83) u104 104),(R u22 Z1511 22),(R u22 Z1511 22)⟩,(R u113 Z2575 113),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z6747 u68 68),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z7584,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,Z2912,(R (R Z5009 u12 12) u76 76)⟩,⟨⟨(R u79 Z751 79),(R (R Z6920 u83 83) u92 92),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2134 u97 97) u106 106),(R (R Z7716 u40 40) u104 104),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u127 Z3252 127),Z5543⟩,⟨⟨Z1274,Z7030,Z1274,Z1274⟩,⟨Z2340,(R (R Z7822 u40 40) u104 104),Z2340,Z2340⟩,Z3586,(R (R (R Z6003 u40 40) u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6084,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1321,(R Z7112 u92 92),Z1321,Z1321⟩,⟨(R (R Z2397 u106 106) u126 126),(R Z7852 u116 116),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,Z3661⟩,⟨⟨(R u15 Z302 15),Z6608,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z7377 u40 40) u83 83) u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u49 Z2717 49),(R (R Z4897 u62 62) u126 126)⟩,⟨⟨(R u79 Z658 79),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1929,(R Z7642 u92 92),Z1929,Z1929⟩,(R (R Z3014 u106 106) u126 126),(R (R Z5054 u12 12) u76 76)⟩,⟨⟨(R u84 (R u82 Z906 82) 84),(R Z6971 u92 92),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u42 Z2155 42),Z7746,(R u42 Z2155 42),(R u42 Z2155 42)⟩,(R u127 Z3297 127),(R (R Z5704 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z6248 u83 83) u92 92),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1398,Z7136,Z1398,Z1398⟩,(R Z2479 u40 40),Z3767⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z6647 u40 40) u104 104),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1796,(R (R Z7431 u92 92) u116 116),Z1796,Z1796⟩,(R (R Z2801 u86 86) u126 126),(R (R Z4955 u12 12) u76 76)⟩,⟨⟨Z707,(R Z6854 u68 68),Z707,Z707⟩,⟨Z1967,(R (R (R Z7669 u40 40) u92 92) u104 104),Z1967,Z1967⟩,Z3071,(R (R Z5147 u62 62) u126 126)⟩,⟨⟨(R Z1075 u81 81),Z6990,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2242,(R Z7763 u116 116),Z2242,Z2242⟩,Z3359,(R (R Z5782 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6423 u40 40) u104 104),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1493,Z7163,Z1493,Z1493⟩,(R u113 Z2534 113),Z3848⟩,⟨⟨(R u65 Z450 65),(R Z6725 u68 68),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1822,(R (R Z7472 u40 40) u104 104),Z1822,Z1822⟩,(R u127 Z2849 127),(R (R Z4987 u12 12) u76 76)⟩,⟨⟨Z723,Z6888,Z723,Z723⟩,⟨(R Z2025 u104 104),Z7696,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3163 127),(R (R Z5191 u62 62) u126 126)⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),Z7012,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z7798 u40 40) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3517,(R (R Z5868 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z6522 u116 116),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1527,(R (R Z7338 u83 83) u92 92),Z1527,Z1527⟩,(R u49 Z2597 49),Z4754⟩,⟨⟨(R u79 Z550 79),(R (R Z6778 u68 68) u83 83),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1893 u33 33),(R Z7594 u116 116),(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R u113 Z2940 113),(R (R Z5015 u12 12) u76 76)⟩,⟨⟨(R u79 Z757 79),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u42 Z2139 42),Z7723,(R u42 Z2139 42),(R u42 Z2139 42)⟩,(R u127 Z3256 127),Z5562⟩,⟨⟨(R Z1285 u81 81),(R Z7035 u116 116),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2347,(R (R Z7826 u40 40) u104 104),Z2347,Z2347⟩,Z3613,(R Z6022 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6096,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1331 82),(R (R Z7121 u40 40) u104 104),(R u82 Z1331 82),(R u82 Z1331 82)⟩,(R u63 (R u15 Z2417 15) 63),Z3680⟩,⟨⟨(R u15 Z320 15),(R (R Z6631 u40 40) u104 104),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1655 u92 92),(R (R (R Z7381 u40 40) u83 83) u104 104),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u113 Z2733 113),(R (R Z4906 u12 12) u76 76)⟩,⟨⟨Z671,(R (R Z6836 u68 68) u116 116),Z671,Z671⟩,⟨Z1933,(R Z7647 u92 92),Z1933,Z1933⟩,(R u63 Z3024 63),Z5099⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R (R Z6975 u40 40) u92 92) u104 104),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2217,(R (R Z7750 u40 40) u104 104),Z2217,Z2217⟩,(R Z3316 u126 126),Z5730⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z6268 u40 40) u83 83) u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1416 u20 20),(R (R Z7145 u40 40) u104 104),(R Z1416 u20 20),(R Z1416 u20 20)⟩,(R Z2502 u104 104),Z3797⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z6651 u40 40) u104 104),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1800,Z7438,Z1800,Z1800⟩,(R (R Z2805 u86 86) u126 126),(R (R Z4968 u12 12) u76 76)⟩,⟨⟨Z711,(R (R (R Z6864 u40 40) u68 68) u104 104),Z711,Z711⟩,⟨(R Z1971 u104 104),(R Z7676 u92 92),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3087,Z5153⟩,⟨⟨(R u22 Z1096 22),(R (R Z6994 u40 40) u104 104),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2247,(R Z7767 u116 116),Z2247,Z2247⟩,Z3399,Z5792⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6450 u92 92),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1497,(R Z7170 u116 116),Z1497,Z1497⟩,(R u49 Z2543 49),Z3875⟩,⟨⟨(R u42 Z466 42),(R Z6730 u68 68),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1832,Z7488,Z1832,Z1832⟩,Z2859,(R (R Z4991 u12 12) u76 76)⟩,⟨⟨(R u79 Z743 79),Z6893,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u42 Z2086 42),(R Z7702 u116 116),(R u42 Z2086 42),(R u42 Z2086 42)⟩,(R Z3175 u126 126),Z5456⟩,⟨⟨(R Z1260 u17 17),(R (R Z7017 u40 40) u104 104),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z7802 u40 40) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3536,(R Z5970 u68 68)⟩⟩,⟨⟨⟨Z277,(R (R Z6543 u40 40) u104 104),Z277,Z277⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R (R Z7346 u40 40) u83 83) u104 104),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,(R u113 Z2634 113),Z4816⟩,⟨⟨(R u79 Z557 79),(R Z6809 u68 68),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1901,(R (R (R Z7615 u40 40) u104 104) u116 116),Z1901,Z1901⟩,(R u113 Z2952 113),(R (R Z5027 u12 12) u76 76)⟩,⟨⟨(R u15 Z766 15),(R Z6930 u83 83),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u42 Z2143 42),(R Z7727 u116 116),(R u42 Z2143 42),(R u42 Z2143 42)⟩,(R u127 Z3260 127),(R (R Z5586 u62 62) u126 126)⟩,⟨⟨Z1289,(R Z7062 u83 83),Z1289,Z1289⟩,⟨Z2352,(R (R (R Z7830 u40 40) u104 104) u116 116),Z2352,Z2352⟩,Z3618,(R Z6040 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6122 u92 92),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1341,Z7128,Z1341,Z1341⟩,(R u127 (R u79 Z2443 79) 127),Z3735⟩,⟨⟨(R u79 Z340 79),(R (R Z6636 u40 40) u104 104),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1759 u97 97) u106 106),(R (R Z7395 u83 83) u116 116),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,(R u113 Z2744 113),(R (R Z4911 u12 12) u76 76)⟩,⟨⟨Z691,(R Z6842 u68 68),Z691,Z691⟩,⟨Z1943,(R Z7651 u92 92),Z1943,Z1943⟩,(R u127 Z3050 127),(R (R Z5114 u62 62) u126 126)⟩,⟨⟨(R Z1049 u17 17),(R Z6980 u92 92),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2224,Z7754,Z2224,Z2224⟩,Z3320,Z5743⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z6302 u92 92),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1452,(R (R Z7154 u40 40) u104 104),Z1452,Z1452⟩,(R u49 Z2509 49),Z3826⟩,⟨⟨(R u1 Z426 1),Z6688,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1812 u97 97),(R Z7450 u116 116),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u63 Z2815 63),(R (R Z4976 u12 12) u76 76)⟩,⟨⟨Z715,(R (R (R Z6868 u40 40) u68 68) u104 104),Z715,Z715⟩,⟨(R Z1976 u104 104),(R Z7683 u92 92),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z3118 u116 116),Z5161⟩,⟨⟨(R Z1153 u24 24),(R Z6998 u116 116),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2254 42),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3418,(R (R Z5816 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1502 22),(R Z7298 u83 83),(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u49 Z2549 49),(R (R Z4733 u12 12) u76 76)⟩,⟨⟨Z502,(R (R (R Z6741 u40 40) u68 68) u104 104),Z502,Z502⟩,⟨Z1846,Z7578,Z1846,Z1846⟩,(R (R Z2885 u24 24) u40 40),(R (R Z5003 u12 12) u76 76)⟩,⟨⟨(R u79 Z747 79),(R Z6898 u116 116),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2125,(R (R Z7712 u40 40) u104 104),Z2125,Z2125⟩,(R u127 Z3248 127),Z5515⟩,⟨⟨Z1267,(R (R Z7021 u40 40) u104 104),Z1267,Z1267⟩,⟨Z2327,(R (R Z7818 u40 40) u104 104),Z2327,Z2327⟩,Z3560,(R Z5986 u68 68)⟩⟩,⟨⟨⟨Z288,Z6552,Z288,Z288⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7352 u83 83),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2669 u20 20),(R (R Z4848 u62 62) u126 126)⟩,⟨⟨(R u15 Z622 15),(R Z6816 u68 68),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1911,(R Z7633 u92 92),Z1911,Z1911⟩,(R u113 Z2958 113),(R (R Z5042 u12 12) u76 76)⟩,⟨⟨(R u79 Z787 79),Z6945,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u42 Z2147 42),Z7732,(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R u63 Z3269 63),Z5653⟩,⟨⟨Z1295,(R (R Z7075 u40 40) u104 104),Z1295,Z1295⟩,⟨Z2363,Z7836,Z2363,Z2363⟩,Z3633,(R Z6056 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6075 u40 40) u104 104),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1307,(R Z7107 u92 92),Z1307,Z1307⟩,⟨Z2389,(R Z7846 u116 116),Z2389,Z2389⟩,Z3645⟩,⟨⟨(R Z298 u86 86),Z6584,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2700,Z4872⟩,⟨⟨(R u79 Z648 79),(R (R Z6827 u68 68) u92 92),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1922 u97 97),(R Z7639 u92 92),(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z3006,(R (R (R (R Z5050 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R Z810 u76 76),(R (R Z6964 u40 40) u104 104),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u42 Z2152 42),Z7740,(R u42 Z2152 42),(R u42 Z2152 42)⟩,(R u63 Z3274 63),(R (R Z5701 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6146,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1390 u92 92),Z7133,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R Z2476 u40 40),Z3762⟩,⟨⟨Z349,(R (R (R Z6643 u40 40) u104 104) u116 116),Z349,Z349⟩,⟨(R Z1786 u33 33),(R Z7423 u92 92),(R Z1786 u33 33),(R Z1786 u33 33)⟩,(R u22 Z2769 22),(R (R (R (R Z4920 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨Z704,(R (R (R Z6849 u40 40) u68 68) u104 104),Z704,Z704⟩,⟨Z1958,(R Z7665 u92 92),Z1958,Z1958⟩,(R u127 Z3062 127),(R (R Z5137 u62 62) u126 126)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z6986,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2238,(R Z7760 u116 116),Z2238,Z2238⟩,Z3352,(R (R Z5760 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z6402 u92 92),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1481,Z7159,Z1481,Z1481⟩,(R u113 Z2527 113),Z3842⟩,⟨⟨(R u65 Z446 65),(R Z6721 u68 68),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1818,(R (R Z7469 u40 40) u104 104),Z1818,Z1818⟩,(R u127 Z2841 127),(R (R Z4981 u12 12) u76 76)⟩,⟨⟨Z720,(R (R Z6881 u68 68) u116 116),Z720,Z720⟩,⟨Z2015,(R (R Z7690 u40 40) u104 104),Z2015,Z2015⟩,(R (R Z3123 u92 92) u116 116),Z5183⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R Z7006 u116 116),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2276,(R Z7794 u116 116),Z2276,Z2276⟩,Z3503,(R (R Z5856 u62 62) u126 126)⟩⟩,⟨⟨⟨Z247,(R (R Z6506 u40 40) u104 104),Z247,Z247⟩,⟨Z1512,(R Z7330 u83 83),Z1512,Z1512⟩,(R u113 (R u82 Z2576 82) 113),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R Z510 u106 106),(R (R Z6764 u68 68) u83 83),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1871,Z7586,Z1871,Z1871⟩,(R u49 Z2920 49),(R (R Z5010 u12 12) u76 76)⟩,⟨⟨(R u79 Z752 79),(R Z6921 u83 83),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2135 u97 97),(R (R Z7717 u40 40) u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3253 127),Z5547⟩,⟨⟨Z1280,Z7032,Z1280,Z1280⟩,⟨Z2342,(R (R Z7823 u40 40) u104 104),Z2342,Z2342⟩,Z3587,(R (R (R Z6004 u40 40) u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6086,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1322 82),(R Z7114 u92 92),(R u82 Z1322 82),(R u82 Z1322 82)⟩,(R (R Z2399 u106 106) u126 126),Z3663⟩,⟨⟨(R u15 Z305 15),Z6622,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z7378 u40 40) u83 83) u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u113 Z2727 113),(R (R Z4900 u62 62) u126 126)⟩,⟨⟨(R u79 Z659 79),(R Z6833 u68 68),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1930,(R Z7644 u92 92),Z1930,Z1930⟩,(R Z3015 u106 106),(R (R (R (R Z5055 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z6972 u92 92),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R u42 Z2156 42),Z7747,(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u127 Z3298 127),Z5705⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6256 u83 83),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1401,(R (R Z7138 u40 40) u104 104),Z1401,Z1401⟩,Z2492,Z3773⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z6648 u40 40) u104 104),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1797,(R Z7432 u92 92),Z1797,Z1797⟩,(R Z2802 u86 86),(R (R Z4964 u12 12) u76 76)⟩,⟨⟨Z708,(R Z6855 u68 68),Z708,Z708⟩,⟨Z1968,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),Z1968,Z1968⟩,Z3080,Z5148⟩,⟨⟨(R u22 Z1084 22),Z6991,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u42 Z2243 42),Z7764,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3392,(R (R Z5785 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6438 u116 116),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1494,Z7166,Z1494,Z1494⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3854⟩,⟨⟨(R u65 Z452 65),(R Z6726 u68 68),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1826,(R (R Z7473 u40 40) u104 104),Z1826,Z1826⟩,(R u127 Z2850 127),(R (R Z4988 u12 12) u76 76)⟩,⟨⟨(R u15 Z728 15),Z6890,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2027 u104 104),Z7697,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3164 127),(R (R Z5192 u62 62) u126 126)⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),Z7014,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z7799 u40 40) u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3528,(R (R Z5870 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u22 Z263 22),Z6526,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1529,(R (R Z7341 u83 83) u92 92),Z1529,Z1529⟩,(R u49 Z2598 49),Z4758⟩,⟨⟨(R u79 Z551 79),(R (R Z6781 u68 68) u92 92),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1894 u33 33),(R Z7602 u116 116),(R Z1894 u33 33),(R Z1894 u33 33)⟩,(R u113 Z2943 113),(R (R Z5017 u12 12) u76 76)⟩,⟨⟨(R u15 Z760 15),(R Z6926 u83 83),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z2140 42),(R Z7724 u116 116),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u127 Z3257 127),(R (R Z5580 u62 62) u126 126)⟩,⟨⟨(R Z1286 u81 81),Z7036,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2348,(R (R (R Z7827 u40 40) u104 104) u116 116),Z2348,Z2348⟩,Z3614,(R Z6026 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6098,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u82 Z1332 82),Z7123,(R u82 Z1332 82),(R u82 Z1332 82)⟩,(R u63 (R u15 Z2420 15) 63),Z3684⟩,⟨⟨(R u79 Z328 79),(R (R Z6632 u40 40) u104 104),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1712,(R (R (R Z7382 u40 40) u83 83) u104 104),Z1712,Z1712⟩,(R u113 Z2738 113),(R (R Z4907 u12 12) u76 76)⟩,⟨⟨Z688,(R Z6837 u68 68),Z688,Z688⟩,⟨Z1934,(R Z7648 u92 92),Z1934,Z1934⟩,(R u63 Z3037 63),(R (R Z5101 u62 62) u126 126)⟩,⟨⟨Z1023,(R Z6977 u92 92),Z1023,Z1023⟩,⟨Z2218,(R (R (R Z7751 u40 40) u104 104) u116 116),Z2218,Z2218⟩,Z3317,(R (R Z5731 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6272 u83 83),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1418 u12 12) u20 20),Z7150,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,Z2503,Z3799⟩,⟨⟨Z406,(R (R Z6652 u40 40) u104 104),Z406,Z406⟩,⟨Z1801,Z7440,Z1801,Z1801⟩,Z2806,(R (R Z4969 u12 12) u76 76)⟩,⟨⟨Z712,(R (R (R Z6865 u40 40) u68 68) u104 104),Z712,Z712⟩,⟨(R Z1972 u104 104),(R Z7677 u92 92),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3091,Z5155⟩,⟨⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),Z6995,(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨Z2248,Z7768,Z2248,Z2248⟩,Z3412,Z5803⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6456 u92 92),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1499,(R Z7171 u116 116),Z1499,Z1499⟩,(R u49 Z2544 49),Z3880⟩,⟨⟨(R u42 Z478 42),(R (R Z6736 u68 68) u92 92),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1833,(R Z7567 u92 92),Z1833,Z1833⟩,(R (R Z2882 u24 24) u40 40),(R (R Z5000 u12 12) u76 76)⟩,⟨⟨(R u79 Z744 79),(R (R Z6894 u40 40) u104 104),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2109 u33 33),Z7704,(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u63 Z3234 63),(R (R Z5472 u62 62) u126 126)⟩,⟨⟨Z1262,(R (R Z7018 u40 40) u104 104),Z1262,Z1262⟩,⟨Z2300,Z7813,Z2300,Z2300⟩,Z3538,(R Z5972 u68 68)⟩⟩,⟨⟨⟨Z282,(R (R Z6544 u40 40) u104 104),Z282,Z282⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z7347 u83 83),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,(R (R Z2645 u83 83) u116 116),Z4823⟩,⟨⟨(R Z562 u76 76),(R (R (R Z6811 u40 40) u68 68) u104 104),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1905,(R (R Z7616 u40 40) u104 104),Z1905,Z1905⟩,(R u113 Z2953 113),(R (R (R (R Z5028 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R u15 Z767 15),(R Z6931 u83 83),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u42 Z2144 42),Z7729,(R u42 Z2144 42),(R u42 Z2144 42)⟩,(R u127 Z3261 127),Z5604⟩,⟨⟨Z1291,(R Z7066 u83 83),Z1291,Z1291⟩,⟨(R u42 Z2353 42),(R (R (R Z7831 u40 40) u104 104) u116 116),(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3619,Z6050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6130,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1343,Z7129,Z1343,Z1343⟩,(R u127 (R u79 Z2446 79) 127),Z3756⟩,⟨⟨(R u79 Z341 79),(R (R Z6638 u40 40) u104 104),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1761 u97 97),(R (R Z7396 u83 83) u116 116),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2745 113),(R (R Z4912 u12 12) u76 76)⟩,⟨⟨Z693,(R Z6843 u68 68),Z693,Z693⟩,⟨Z1944,(R (R (R Z7653 u40 40) u92 92) u104 104),Z1944,Z1944⟩,(R u127 Z3051 127),(R (R Z5126 u62 62) u126 126)⟩,⟨⟨Z1063,(R Z6981 u92 92),Z1063,Z1063⟩,⟨Z2229,Z7755,Z2229,Z2229⟩,Z3325,(R (R Z5746 u62 62) u126 126)⟩⟩,⟨⟨⟨Z154,(R (R Z6322 u40 40) u104 104),Z154,Z154⟩,⟨Z1471,(R (R (R Z7155 u40 40) u104 104) u116 116),Z1471,Z1471⟩,(R u49 Z2515 49),Z3829⟩,⟨⟨(R u65 Z434 65),Z6694,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1813 u97 97),Z7452,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u63 Z2826 63),(R (R Z4977 u12 12) u76 76)⟩,⟨⟨Z716,(R Z6872 u68 68),Z716,Z716⟩,⟨Z1977,(R Z7684 u92 92),Z1977,Z1977⟩,(R (R Z3119 u92 92) u116 116),(R (R Z5164 u62 62) u126 126)⟩,⟨⟨(R u88 Z1158 88),Z6999,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2256 42),(R (R Z7780 u40 40) u104 104),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3452,Z5828⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6482 u92 92) u116 116),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1505 22),(R (R (R Z7300 u40 40) u83 83) u104 104),(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R u113 Z2572 113),(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R Z506 u76 76),(R Z6742 u68 68),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z7579,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,(R u88 Z2889 88),(R (R Z5004 u12 12) u76 76)⟩,⟨⟨(R u79 Z748 79),Z6899,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z7713 u40 40) u104 104),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u127 Z3249 127),Z5516⟩,⟨⟨Z1268,Z7023,Z1268,Z1268⟩,⟨Z2329,(R (R Z7819 u40 40) u104 104),Z2329,Z2329⟩,Z3561,(R Z5988 u68 68)⟩⟩,⟨⟨⟨Z291,Z6564,Z291,Z291⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2670 u20 20),(R (R Z4858 u62 62) u126 126)⟩,⟨⟨(R u15 Z634 15),(R Z6817 u68 68),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1913,(R Z7634 u92 92),Z1913,Z1913⟩,Z2961,(R (R Z5043 u12 12) u76 76)⟩,⟨⟨(R u79 Z788 79),(R Z6959 u92 92),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u42 Z2148 42),(R (R Z7734 u40 40) u104 104),(R u42 Z2148 42),(R u42 Z2148 42)⟩,(R u63 Z3270 63),Z5659⟩,⟨⟨Z1298,(R Z7079 u116 116),Z1298,Z1298⟩,⟨(R u42 Z2366 42),Z7839,(R u42 Z2366 42),(R u42 Z2366 42)⟩,Z3639,Z6058⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22955 ok22955)
