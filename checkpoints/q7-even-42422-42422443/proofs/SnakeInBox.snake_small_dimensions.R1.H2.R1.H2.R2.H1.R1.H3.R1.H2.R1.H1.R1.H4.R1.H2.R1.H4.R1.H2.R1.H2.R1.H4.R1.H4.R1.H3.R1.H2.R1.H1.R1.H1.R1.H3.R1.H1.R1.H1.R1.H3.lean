import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s35172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 882808885621522452) (lf 57349)) (node (lf 56627600613383) (lf 927836092177694764) (lf 945863679793578052) (lf 56627600613383)) (node (lf 8486466157489772093634) (lf 11275305000) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990891) (lf 11946156082) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3350935) (lf 891810587452260388) (lf 11476770955)) (node (lf 130304812884109) (lf 13423370312) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125297862) (lf 864793387331960884) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726091) (lf 76971719622664) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161207443) (lf 3473761) (lf 7748515307749944885286) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 7600833256674315042832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 46734814781461) (lf 117660629778496) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 1044932977064558600) (lf 7852679219) (lf 7852679219))) (node (node (lf 121506840682637) (lf 837759150552727568) (lf 115462680232016) (lf 121506840682637)) (node (lf 106115557187741) (lf 900805695703154716) (lf 106115557187741) (lf 106115557187741)) (node (lf 9224371956382669815962) (lf 8855446079352376918102) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019293) (lf 103363488743436) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1204363) (lf 3522845) (lf 1098987168514752532) (lf 1204363)) (node (lf 31338833174537) (lf 113260637044788) (lf 1098987168514900038) (lf 31338833174537)) (node (lf 48933703852101) (lf 837764092583641132) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778560549) (lf 15838576735) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049483) (lf 3227975) (lf 1044938474622779428) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 14362894422) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396716473473078771784) (lf 1008916274136809524) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507057823917) (lf 120952453234696) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5838659591) (lf 3195245) (lf 8707709972986590625834) (lf 5838659591)) (node (lf 12953526441) (lf 864770301614358544) (lf 12953526441) (lf 12953526441)) (node (lf 1098999269653364932) (lf 13422788680) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 64329148440629) (lf 1062957271447273480) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1319067) (lf 107212853116956) (lf 129757136912476) (lf 1319067)) (node (lf 11806208975238779568160) (lf 7600833269868454576168) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 123709890978005) (lf 129749620613128) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007711) (lf 7748515293456293724172) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 1062977062656868372) (lf 4630814725)) (node (lf 32438747504683) (lf 963870386754863158) (lf 1099005860212703320) (lf 32438747504683)) (node (lf 127556839325892) (lf 7379562415175108132908) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638257831) (lf 945864779774967878) (lf 15638257831) (lf 15638257831))) (node (node (lf 5301723143) (lf 3211601) (lf 1098992666072973348) (lf 5301723143)) (node (lf 33538661834789) (lf 1008922875703066708) (lf 33538661834789) (lf 33538661834789)) (node (lf 8855446076609906933904) (lf 7084387493895012302902) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194319) (lf 120952453365768) (lf 16175194319) (lf 16175194319))) (node (node (lf 1269787) (lf 3342709) (lf 134152767569976) (lf 1269787)) (node (lf 138001394393259) (lf 7379454319987958022172) (lf 138001394393259) (lf 138001394393259)) (node (lf 118211661586583) (lf 116562057658446) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023655) (lf 129749620555784) (lf 2023655) (lf 2023655))) (node (node (lf 4362346525) (lf 1008913529384468508) (lf 1098976173398622258) (lf 4362346525)) (node (lf 1663171) (lf 927833887449972776) (lf 1663171) (lf 1663171)) (node (lf 1827035) (lf 778260) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 5905874964) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 22541129293831) (lf 3227955) (lf 936842186350477348) (lf 22541129293831)) (node (lf 8633913990596238000266) (lf 981886984287633466) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1053955576127045770) (lf 11543740460) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15638257865) (lf 115455096979538) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035389081661512728584) (lf 3227993) (lf 101166210285606) (lf 10035389081661512728584)) (node (lf 1499191) (lf 131952335093872) (lf 1499191) (lf 1499191)) (node (lf 133605361377491) (lf 109963645616186) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107241) (lf 12616957960) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8043618171440365453450) (lf 3506559) (lf 120959433146436) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 1008892084880834588) (lf 33539064504349) (lf 33539064504349)) (node (lf 1794139) (lf 131956025983066) (lf 1794139) (lf 1794139)) (node (lf 140753999036600) (lf 801717702841630732) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 303139) (lf 927848736896958504) (lf 7453376421863937851452) (lf 303139)) (node (lf 1630279) (lf 8855301938875533361192) (lf 1630279) (lf 1630279)) (node (lf 1153045214564843680) (lf 107758515421220) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3195139) (lf 720916) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155655) (lf 3457297) (lf 1062952873400696852) (lf 155655)) (node (lf 100617059377319) (lf 94568939749420) (lf 1044942872669519940) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 8855392010868080934952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990819) (lf 13153894463) (lf 1990819) (lf 1990819))) (node (node (lf 11476885643) (lf 3473729) (lf 97862440861732) (lf 11476885643)) (node (lf 1062952877763674252) (lf 963880284506996808) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8781650092016033906830) (lf 1008908577555300404) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250187) (lf 1098955282677071880) (lf 16846250187) (lf 16846250187))) (node (node (lf 945853788618670227) (lf 3162467) (lf 8560280133385698639910) (lf 945853788618670227)) (node (lf 1515577) (lf 900799095143563280) (lf 1515577) (lf 1515577)) (node (lf 51133264076821) (lf 12885917760) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577896691) (lf 1098979471933243400) (lf 16577896691) (lf 16577896691))) (node (node (lf 990879889489084556) (lf 13087408144) (lf 129756331606096) (lf 990879889489084556)) (node (lf 105565801365660) (lf 119857237147676) (lf 105565801365660) (lf 105565801365660)) (node (lf 53332555816989) (lf 12818087944) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 9395961868) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597587) (lf 3490079) (lf 114355115524116) (lf 1597587)) (node (lf 57728185999397) (lf 123156241842228) (lf 1098989367538155594) (lf 57728185999397)) (node (lf 48933166948361) (lf 954857684640104492) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 1044936275599810616) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 3162443) (lf 945863679390810148) (lf 95118293049477)) (node (lf 32439150206995) (lf 15033983072) (lf 32439150206995) (lf 32439150206995)) (node (lf 114912858284177) (lf 14227767348) (lf 114912858284177) (lf 114912858284177)) (node (lf 131957302050988) (lf 91262015537160) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1499287) (lf 3342701) (lf 103366038880306) (lf 1499287)) (node (lf 1531963) (lf 8265042144118633463824) (lf 1531963) (lf 1531963)) (node (lf 134155184283844) (lf 8265069196502723313736) (lf 134155184283844) (lf 134155184283844)) (node (lf 13724936101522781798452) (lf 1062958370958917640) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1826977) (lf 864780749122306076) (lf 134156257230956) (lf 1826977)) (node (lf 11806492703664705568800) (lf 8264916056523206393896) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 123160135155924) (lf 9396019212) (lf 123160135155924) (lf 123160135155924)) (node (lf 115457138689183988937637950) (lf 1044912086343942156) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 11140382756) (lf 1006706695)) (node (lf 90068884532266470469812234) (lf 1008906383028650038) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 58829979639883) (lf 864785694777147436) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781927) (lf 1062958370959122502) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892722831) (lf 3162451) (lf 120952453791780) (lf 13892722831)) (node (lf 64324987412517) (lf 1008923975214694486) (lf 64324987412517) (lf 64324987412517)) (node (lf 63227757748243) (lf 109963377180726) (lf 63227757748243) (lf 63227757748243)) (node (lf 16040911055) (lf 11140382728) (lf 16040911055) (lf 16040911055))) (node (node (lf 3959644179) (lf 3219847) (lf 114361826410556) (lf 3959644179)) (node (lf 138001260109979) (lf 774704901304713244) (lf 138001260109979) (lf 138001260109979)) (node (lf 1108007568553853078) (lf 131955220676686) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781975) (lf 1099005860212703240) (lf 16577781975) (lf 16577781975))) (node (node (lf 6510092321) (lf 92369915904040) (lf 882806687940509752) (lf 6510092321)) (node (lf 11953868501719538221060) (lf 1080956277062271016) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 53332555800657) (lf 111057050353684) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067521) (lf 11140382740) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9740205138888510980100) (lf 3424565) (lf 12616957988) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 102265521143866) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523139655) (lf 11677368366) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175145161) (lf 120952655151192) (lf 16175145161) (lf 16175145161))) (node (node (lf 87970662170764) (lf 3359067) (lf 115459861659686) (lf 87970662170764)) (node (lf 65424767508503) (lf 702640715028725776) (lf 65424767508503) (lf 65424767508503)) (node (lf 8929188018558074372242) (lf 119859250413626) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057856721) (lf 13959299080) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 18143888187405) (lf 94568939282476) (lf 114362497499206) (lf 18143888187405)) (node (lf 68723570860061) (lf 7379535384781250838556) (lf 68723570860061) (lf 68723570860061)) (node (lf 104576584825608357357961242) (lf 16107143280) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615723) (lf 936825693676011532) (lf 8389615723) (lf 8389615723))) (node (node (lf 1368227) (lf 1008898686447255592) (lf 8117459208518689669180) (lf 1368227)) (node (lf 56630687883271) (lf 7822320299542938452008) (lf 56630687883271) (lf 56630687883271)) (node (lf 942183) (lf 115455096930340) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 16375513108) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 107758045659156) (lf 1138821)) (node (lf 8486322024707362447522) (lf 11677491246) (lf 8707908145663846449220) (lf 8486322024707362447522)) (node (lf 57729259987013) (lf 8855419032465845207080) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 13959299135) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3178821) (lf 846777889042399268) (lf 1155085)) (node (lf 11142328850567594852366) (lf 109964250021960) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535523123217) (lf 954868679756480564) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727060930667) (lf 163848) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10182836931262867980292) (lf 3309923) (lf 108863060230186) (lf 10182836931262867980292)) (node (lf 35737953542185) (lf 1008885487811067920) (lf 35737953542185) (lf 35737953542185)) (node (lf 64327672045637) (lf 1008911877969543232) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 936852081955274760) (lf 16577880275) (lf 16577880275))) (node (node (lf 270363) (lf 963859940119330832) (lf 127557442535506) (lf 270363)) (node (lf 516155) (lf 8265069172313467502620) (lf 516155) (lf 516155)) (node (lf 68725987057749) (lf 107758515421192) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672121417788) (lf 134149814779916) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 115454627168276) (lf 1409359877)) (node (lf 10920940896786378440712) (lf 8322048052) (lf 1044950569250914386) (lf 10920940896786378440712)) (node (lf 57729796874249) (lf 7379517379178834346028) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 909834883244310596) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907479523466) (lf 3293515) (lf 1098986069003108388) (lf 774704907479523466)) (node (lf 92487031319405306755432466) (lf 1597564) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 132506252353737) (lf 1015860) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211051) (lf 101158828146696) (lf 7584211051) (lf 7584211051))) (node (node (lf 12282159239) (lf 3457393) (lf 11946098738) (lf 12282159239)) (node (lf 32439015923739) (lf 119856431841296) (lf 32439015923739) (lf 32439015923739)) (node (lf 48934106587159) (lf 954873080487510088) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443547861) (lf 1044949469739221000) (lf 16443547861) (lf 16443547861))) (node (node (lf 1826971) (lf 10469531676) (lf 9002857882564526833714) (lf 1826971)) (node (lf 1153027620231151776) (lf 7084333443002902364200) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 121510666338460) (lf 936825694683004940) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105535) (lf 9003074034455920082956) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4765048839) (lf 3326251) (lf 990883183660941348) (lf 4765048839)) (node (lf 129204361732267) (lf 107214598537270) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175328513094792527882) (lf 7896107278036934131756) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129454243913) (lf 990902975072010314) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13892706439) (lf 3293523) (lf 1044956066809085988) (lf 13892706439)) (node (lf 31339638464533) (lf 1008926174237950042) (lf 31339638464533) (lf 31339638464533)) (node (lf 102158438002440724053245970) (lf 116560447045686) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974385) (lf 11408850952) (lf 1974385) (lf 1974385))) (node (node (lf 10537361547) (lf 3441021) (lf 127555966140476) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 94568469331996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287348809) (lf 123159530176596) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577798329) (lf 891789696731086860) (lf 16577798329) (lf 16577798329))) (node (node (lf 15100813469) (lf 837761900606865448) (lf 8117513249515194957880) (lf 15100813469)) (node (lf 117111478853765) (lf 7084387486198430908456) (lf 117111478853765) (lf 117111478853765)) (node (lf 106390194929471084095471648) (lf 120952655151124) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105585) (lf 11945787412) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9740205152083120300036) (lf 3522871) (lf 13959299108) (lf 9740205152083120300036)) (node (lf 59926403964941) (lf 12885450816) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967755) (lf 113261375242286) (lf 131405666967755) (lf 131405666967755)) (node (lf 8855486620552901755048) (lf 1062970465587028060) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114359947894926) (lf 3244381) (lf 129753513033766) (lf 114359947894926)) (node (lf 65424633159703) (lf 7379454313390888255504) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133264076883) (lf 109964048269376) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153054011731837160) (lf 15570108424) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 51131384569877) (lf 1335363) (lf 127556637229126) (lf 51131384569877)) (node (lf 35738221912093) (lf 105563585773596) (lf 35738221912093) (lf 35738221912093)) (node (lf 121510733439131) (lf 8265105228598277226574) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332411) (lf 1062926485121433612) (lf 8255332411) (lf 8255332411))) (node (node (lf 88253503491431971867082756) (lf 92369916493864) (lf 9002956967253887303740) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 8855337967672552390696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925349) (lf 129749620613156) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 936846584397053972) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 945864778902454292) (lf 1138823)) (node (lf 1384489) (lf 105564055535668) (lf 8560235114981610897478) (lf 1384489)) (node (lf 44535120453641) (lf 7379481350381815316524) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693637) (lf 778328) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887652990688889487364) (lf 3293509) (lf 1098979471933243428) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 14228414548) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 13422362676) (lf 62128917192777) (lf 62128917192777)) (node (lf 68726792429613) (lf 107756703088648) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980840616371454885892) (lf 3260777) (lf 120957688315946) (lf 83418980840616371454885892)) (node (lf 12953526455) (lf 100065222246416) (lf 12953526455) (lf 12953526455)) (node (lf 121510330785989) (lf 117661166649416) (lf 121510330785989) (lf 121510330785989)) (node (lf 16309182643) (lf 1062952873400696840) (lf 16309182643) (lf 16309182643))) (node (node (lf 778267) (lf 89619862355984) (lf 15570108504) (lf 778267)) (node (lf 1564859) (lf 6715389554328785485864) (lf 1564859) (lf 1564859)) (node (lf 12839492374438441861204) (lf 115455096930312) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056879) (lf 7748479264659274694668) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 120952453791764) (lf 2483134469)) (node (lf 127555698237606) (lf 900819991971561526) (lf 1044956066809086040) (lf 127555698237606)) (node (lf 128107132035271) (lf 102266124582956) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 990899676537126980) (lf 6912794663) (lf 6912794663))) (node (node (lf 1140973575) (lf 3440975) (lf 1062958370958917668) (lf 1140973575)) (node (lf 1089973376620322978) (lf 1008919579315667022) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1080987069898670280) (lf 1080980466318344244) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7449927727) (lf 111055640756232) (lf 7449927727) (lf 7449927727))) (node (node (lf 12349341846) (lf 3178869) (lf 134152364916786) (lf 12349341846)) (node (lf 94905178124558541550600218) (lf 8043708236831480463376) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038939215151126) (lf 8265123239698251857992) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896951) (lf 1044950569250865160) (lf 7986896951) (lf 7986896951))) (node (node (lf 1564815) (lf 963877533110681628) (lf 9002947954557074407474) (lf 1564815)) (node (lf 614467) (lf 819747494782468136) (lf 614467) (lf 614467)) (node (lf 778331) (lf 1062926485121916940) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 108856349065236) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 828755793682972708) (lf 11208417415)) (node (lf 129205167055019) (lf 927843788759089210) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416439435) (lf 116559775957036) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282128667113555558440) (lf 114355585351760) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 18143082815497) (lf 3424599) (lf 93469628776486) (lf 18143082815497)) (node (lf 64325524299813) (lf 119859854671962) (lf 64325524299813) (lf 64325524299813)) (node (lf 133605092925651) (lf 105565599039546) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577312605488510992464) (lf 1062942977795899400) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14698111123) (lf 3383707) (lf 111063828348996) (lf 14698111123)) (node (lf 35738222026797) (lf 837755296490618908) (lf 35738222026797) (lf 35738222026797)) (node (lf 1549291054346977364) (lf 123159664394326) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 17248886969) (lf 1098955282677137420) (lf 17248886969) (lf 17248886969))) (node (node (lf 12953329809) (lf 11274616867) (lf 882808886963765308) (lf 12953329809)) (node (lf 954873085387358340) (lf 105564391079976) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1153045214564942032) (lf 516132) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17248952513) (lf 13288128532) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2885902347) (lf 3440955) (lf 15570108452) (lf 2885902347)) (node (lf 59927477723149) (lf 981890282822516800) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405532717255) (lf 131953073193006) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255266891) (lf 9395339272) (lf 8255266891) (lf 8255266891))) (node (node (lf 3422724115) (lf 3318163) (lf 6936804525309719674918) (lf 3422724115)) (node (lf 101717107957911) (lf 756683910557270032) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995625029) (lf 8265042170506912530496) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011597586640) (lf 882803388063301640) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 103914386186381) (lf 878294295977984016) (lf 13556711498) (lf 103914386186381)) (node (lf 68723570810925) (lf 7600959364060951412764) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956933029675210) (lf 8265105231896812109908) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 6936741460621285212172) (lf 16846250203) (lf 16846250203))) (node (node (lf 88255274414894044026257412) (lf 837764099630121004) (lf 9003074060844199149628) (lf 88255274414894044026257412)) (node (lf 113812943986823) (lf 117659019165736) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925351) (lf 11409285162) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 1062947375842476052) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3326221) (lf 891816085010481172) (lf 90117)) (node (lf 56628003266567) (lf 963864889196724268) (lf 8117513256112264724548) (lf 56628003266567)) (node (lf 7896134315035445444742) (lf 7896161319033439420456) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925315) (lf 12348809272) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3375425) (lf 909824986230177828) (lf 13624254603)) (node (lf 103365704237196) (lf 927851487487967304) (lf 103365704237196) (lf 103365704237196)) (node (lf 8191291231262545068174) (lf 900822184887795764) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726059) (lf 990868890009567240) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013756563) (lf 3490145) (lf 8707773021182350671910) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 8264916043329066860560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158293) (lf 119859653066816) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896979) (lf 1062947375842476040) (lf 7986896979) (lf 7986896979))) (node (node (lf 121508719763613) (lf 864780748316999696) (lf 13959364688) (lf 121508719763613)) (node (lf 103916399599773) (lf 113260167282716) (lf 103916399599773) (lf 103916399599773)) (node (lf 1810525) (lf 76972189384712) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 107761535320076) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1335435) (lf 3359007) (lf 111056580591636) (lf 1335435)) (node (lf 57728185999399) (lf 116559171977268) (lf 8707908146763358076998) (lf 57728185999399)) (node (lf 57729796874309) (lf 864785690750517292) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 16375513183) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321394720901) (lf 3260743) (lf 1062952873400696868) (lf 86321394720901)) (node (lf 8781505959233624260750) (lf 14631067738) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226540187664) (lf 1080973869248479284) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 131957302051044) (lf 127550328307720) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5838921751) (lf 3244397) (lf 7748542331546732412970) (lf 5838921751)) (node (lf 12953526441) (lf 109960827043856) (lf 12953526441) (lf 12953526441)) (node (lf 120960574963908) (lf 7822347338732888768584) (lf 120960574963908) (lf 120960574963908)) (node (lf 68727329300533) (lf 909835981346619400) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1319063) (lf 819744752848519196) (lf 134155183489116) (lf 1319063)) (node (lf 11806492703664705601592) (lf 7822194198753371848744) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123709890977949) (lf 76972189450252) (lf 123709890977949) (lf 123709890977949)) (node (lf 974959) (lf 8117459182130410602508) (lf 974959) (lf 974959)))) (node (node (node (lf 13221601413) (lf 3375401) (lf 1099005860212703252) (lf 13221601413)) (node (lf 58827831894059) (lf 963877534855512118) (lf 9003074085033454960744) (lf 58827831894059)) (node (lf 127557309112518) (lf 105564659515436) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040911047) (lf 108858027212870) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301985295) (lf 3244369) (lf 115454627168292) (lf 5301985295)) (node (lf 33538661834773) (lf 1008922877850550356) (lf 33538661834773) (lf 33538661834773)) (node (lf 1080987069898621072) (lf 7379562420672666271798) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175194287) (lf 127550328438792) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946378259) (lf 3252619) (lf 107764756545596) (lf 1946378259)) (node (lf 138001394393243) (lf 92369446043676) (lf 138001394393243) (lf 138001394393243)) (node (lf 1108007568553951430) (lf 117661569302606) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023639) (lf 134148203937800) (lf 2023639) (lf 2023639))) (node (node (lf 6509830173) (lf 89620667662364) (lf 9003056040948131495986) (lf 6509830173)) (node (lf 1728707) (lf 954855485616848936) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 97862910623764) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 127550328438804) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133315338247) (lf 3277107) (lf 1098971775351734308) (lf 40133315338247)) (node (lf 8633913991695749628042) (lf 1008908582051905594) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053962173196812426) (lf 8265069181109560524844) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175145189) (lf 990907373118521426) (lf 16175145189) (lf 16175145189))) (node (node (lf 10035389081661512712200) (lf 3277145) (lf 103365233573926) (lf 10035389081661512712200)) (node (lf 31339772796967) (lf 702640710196887568) (lf 31339772796967) (lf 31339772796967)) (node (lf 133605361344659) (lf 7822320309438543102010) (lf 133605361344659) (lf 133605361344659)) (node (lf 132507192107217) (lf 13153894408) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1286173) (lf 3539327) (lf 127556503011396) (lf 1286173)) (node (lf 68723570860085) (lf 85770228891676) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398278219) (lf 14630748250) (lf 51133398278219) (lf 51133398278219)) (node (lf 140753864818872) (lf 828739301008506892) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 319523) (lf 954855490918711336) (lf 7674737350748855124028) (lf 319523)) (node (lf 47834058006599) (lf 864783495753891880) (lf 47834058006599) (lf 47834058006599)) (node (lf 843877) (lf 108858027065380) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 14764703764) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3490065) (lf 1098981670956531732) (lf 155659)) (node (lf 127005338443943) (lf 900827139535339566) (lf 1062957271447437380) (lf 127005338443943)) (node (lf 1646665) (lf 954855488301465640) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 13154115652) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624369291) (lf 3506497) (lf 1044932977064558628) (lf 13624369291)) (node (lf 129754989961356) (lf 1008916278633300040) (lf 129754989961356) (lf 129754989961356)) (node (lf 1712209) (lf 102262903357492) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 2416082952) (lf 16846250155) (lf 16846250155))) (node (node (lf 29139004465171) (lf 3195235) (lf 9003074048749571244070) (lf 29139004465171)) (node (lf 35737953558581) (lf 9664102416) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327403610181) (lf 7896161332227578953792) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846332147) (lf 882808885621522440) (lf 16846332147) (lf 16846332147))) (node (node (lf 990895282853224602) (lf 927831143100301328) (lf 134154378182736) (lf 990895282853224602)) (node (lf 103916332482716) (lf 123155772080156) (lf 103916332482716) (lf 103916332482716)) (node (lf 68725718605909) (lf 6375637000) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419804) (lf 120955675049996) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 990906273405468692) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 123158389325876) (lf 1044949469739286608) (lf 57727112224777)) (node (lf 57729259970569) (lf 1008900880973856812) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 936852082962071612) (lf 15906676933) (lf 15906676933))) (node (node (lf 6346382602072256233604) (lf 3195211) (lf 107758045659172) (lf 6346382602072256233604)) (node (lf 63225878437907) (lf 16107462768) (lf 63225878437907) (lf 63225878437907)) (node (lf 132506252353743) (lf 14630469684) (lf 132506252353743) (lf 132506252353743)) (node (lf 130307833233580) (lf 93461307228168) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1761431) (lf 3285391) (lf 107764085456946) (lf 1761431)) (node (lf 33539064487979) (lf 113259361976336) (lf 33539064487979) (lf 33539064487979)) (node (lf 1761367) (lf 7896161336625625464904) (lf 1761367) (lf 1761367)) (node (lf 13724904574675183108148) (lf 1098987168514752520) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1269911) (lf 900827138327379996) (lf 7305739413381651562546) (lf 1269911)) (node (lf 106115557171361) (lf 8855211866882985787432) (lf 106115557171361) (lf 106115557171361)) (node (lf 1008927827197329564) (lf 882782499154460684) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105595) (lf 1098955282677694476) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1543577607) (lf 3244331) (lf 801731996492808228) (lf 1543577607)) (node (lf 90068884532267569981440010) (lf 1008913531129298998) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033081278475) (lf 109962706092076) (lf 50033081278475) (lf 50033081278475)) (node (lf 15503777959) (lf 936859779543466058) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222795) (lf 3195219) (lf 127550328864804) (lf 11745222795)) (node (lf 64324987412501) (lf 1008923977362178134) (lf 64324987412501) (lf 64324987412501)) (node (lf 63228026183699) (lf 7600959378354602573878) (lf 63228026183699) (lf 63228026183699)) (node (lf 16040911023) (lf 846767993437601800) (lf 16040911023) (lf 16040911023))) (node (node (lf 6107127827) (lf 3375485) (lf 115461338054716) (lf 6107127827)) (node (lf 7010609527555859234970) (lf 6862963500321660567580) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9076798001593970114710) (lf 13825441870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 1099008059235991560) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319069) (lf 107213658423336) (lf 8117450199120411656248) (lf 1319069)) (node (lf 11953940559313576148996) (lf 92367298658344) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 70925010313297) (lf 114355585286164) (lf 70925010313297) (lf 70925010313297)) (node (lf 8657969249) (lf 1062940778772611092) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 79791760605864921497911300) (lf 3359031) (lf 13153894436) (lf 79791760605864921497911300)) (node (lf 59926403964965) (lf 900827140743299136) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465358) (lf 954858784151732270) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175145129) (lf 127550328922200) (lf 16175145129) (lf 16175145129))) (node (node (lf 936836693155233932) (lf 3391835) (lf 11140792358) (lf 936836693155233932)) (node (lf 30239992635415) (lf 6346436645261274316816) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929206032956583854226) (lf 123157785346106) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303419347153) (lf 14093533192) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 51129505521685) (lf 10939293748) (lf 115462009143366) (lf 51129505521685)) (node (lf 35738221977645) (lf 102265050841116) (lf 35738221977645) (lf 35738221977645)) (node (lf 104576584825608357357895706) (lf 8265096221399022469198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 945832893064970252) (lf 8389615707) (lf 8389615707))) (node (node (lf 1400995) (lf 1008913530189774888) (lf 8560181066288524214332) (lf 1400995)) (node (lf 98531217821735768226848834) (lf 7896107275837910876200) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942187) (lf 6376063012) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 882803388063301652) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 990899676335603732) (lf 1204357)) (node (lf 8486285992611741450374) (lf 13087653934) (lf 9003074065242245660740) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 8855446054063609479208) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 13960208464) (lf 7047258181) (lf 7047258181))) (node (node (lf 15944059559947) (lf 3195205) (lf 891813885987192868) (lf 15944059559947)) (node (lf 11142328850567594819598) (lf 13825761358) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192783) (lf 1008911876090232884) (lf 62128917192783) (lf 62128917192783)) (node (lf 68726792478765) (lf 97859890479112) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10182981046450943836164) (lf 3342691) (lf 111062083518506) (lf 10182981046450943836164)) (node (lf 1405154423445291048) (lf 1080943082922737680) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 51132995510293) (lf 1080969472007602240) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 103359999082504) (lf 16577880243) (lf 16577880243))) (node (node (lf 270351) (lf 981874338628845584) (lf 129756465823826) (lf 270351)) (node (lf 516151) (lf 1008892086760243228) (lf 516151) (lf 516151)) (node (lf 53332555767837) (lf 108858027065352) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852565098911132447113276) (lf 9002812825677532119052) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 990907372917112852) (lf 2483101701)) (node (lf 128105521160359) (lf 13087244340) (lf 1098993765584666706) (lf 128105521160359)) (node (lf 57730333745161) (lf 8264961094718503436332) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 936856481008582724) (lf 7047274535) (lf 7047274535))) (node (node (lf 774704907278172292) (lf 3342667) (lf 909835981346619428) (lf 774704907278172292)) (node (lf 133603213631667) (lf 963883580894396494) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085524113) (lf 1008919572671742004) (lf 123709085524113) (lf 123709085524113)) (node (lf 7584211047) (lf 103358119837704) (lf 7584211047) (lf 7584211047))) (node (node (lf 14429642887) (lf 3482023) (lf 120958225186866) (lf 14429642887)) (node (lf 67623924949035) (lf 123154966773776) (lf 67623924949035) (lf 67623924949035)) (node (lf 65426915254343) (lf 8043744296414825070664) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706416615636) (lf 1098992666072973320) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1237135) (lf 13087506460) (lf 882803389405626418) (lf 1237135)) (node (lf 1153027620231119008) (lf 7379481348182792060968) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123160135106716) (lf 945832893937762316) (lf 123160135106716) (lf 123160135106716)) (node (lf 2056439) (lf 294932) (lf 2056439) (lf 2056439)))) (node (node (node (lf 79187223900077411688054791) (lf 3359023) (lf 1062940778772611108) (lf 79187223900077411688054791)) (node (lf 102815948431499) (lf 864793393975787578) (lf 102815948431499) (lf 102815948431499)) (node (lf 12175328519691862294538) (lf 8265042159511796252716) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129453998121) (lf 1044946171204460618) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892968591) (lf 3342675) (lf 1062977062656868388) (lf 13892968591)) (node (lf 64325255864357) (lf 1008926176385433690) (lf 64325255864357) (lf 64325255864357)) (node (lf 102158438020455122562727954) (lf 123157516910646) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129722695761) (lf 801734195516096520) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550643867) (lf 3506557) (lf 129754989428796) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 774704906136551452) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287332425) (lf 131955623329876) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248985321) (lf 945832893064839180) (lf 17248985321) (lf 17248985321))) (node (node (lf 1319057) (lf 864783498371137576) (lf 9003074058645175894072) (lf 1319057)) (node (lf 125907571875973) (lf 7379535391378320605224) (lf 125907571875973) (lf 125907571875973)) (node (lf 106390194929471083827036192) (lf 127550328922132) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105569) (lf 12348489748) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1138699) (lf 3178809) (lf 14093533220) (lf 1138699)) (node (lf 33538124849165) (lf 13087801408) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858300559) (lf 116559910174766) (lf 114912858300559) (lf 114912858300559)) (node (lf 1925227) (lf 1062977062656868447) (lf 1925227) (lf 1925227))) (node (node (lf 114359947894924) (lf 3277149) (lf 134151559610406) (lf 114359947894924)) (node (lf 93696104730989123407855638) (lf 92368640737296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972369477) (lf 7822320312737077985344) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085498367919587536) (lf 15838576648) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 51131384569869) (lf 113260637044803) (lf 129755660517446) (lf 51131384569869)) (node (lf 68723839311917) (lf 8265006121918684200988) (lf 68723839311917) (lf 68723839311917)) (node (lf 138003542139083) (lf 8265123242996786741326) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 1098955282677268492) (lf 8255135803) (lf 8255135803))) (node (node (lf 88255274414894044227608610) (lf 94568939159596) (lf 1044938474623008828) (lf 88255274414894044227608610)) (node (lf 98531217821735768159698950) (lf 900812292772921384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990885) (lf 11140849702) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 945853783786012692) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 108857557303316) (lf 1204359)) (node (lf 31338833174565) (lf 109964249595956) (lf 9002956972751445442630) (lf 31338833174565)) (node (lf 57730333745223) (lf 95669054717996) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693605) (lf 14764728412) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887652997285959254020) (lf 3342661) (lf 891816085010481188) (lf 9887652997285959254020)) (node (lf 855780147877691534) (lf 14228676692) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750363153) (lf 927851479636181044) (lf 53331750363153) (lf 53331750363153)) (node (lf 13429734148749317144620) (lf 108856348934152) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10182981059645553156100) (lf 3309929) (lf 127554758180906) (lf 10182981059645553156100)) (node (lf 12416639145) (lf 7379562399781945344016) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206611) (lf 119860189937736) (lf 134705007206611) (lf 134705007206611)) (node (lf 9224480056519836713138) (lf 1098981670956531720) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 188431) (lf 756694358065217564) (lf 15838576728) (lf 188431)) (node (lf 1564855) (lf 7084324435803647606824) (lf 1564855) (lf 1564855)) (node (lf 12839366271999406669852) (lf 6376062984) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056863) (lf 8707709956493916209164) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 127550328864788) (lf 4630618117)) (node (lf 127555698237606) (lf 900827140072210486) (lf 1062970465587003480) (lf 127555698237606)) (node (lf 128107132035269) (lf 7822257251347178405932) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 1044942872669577284) (lf 16040927463) (lf 16040927463))) (node (node (lf 3154255887) (lf 3457359) (lf 1098987168514752548) (lf 3154255887)) (node (lf 1089971177395601554) (lf 1080977171206242382) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1008921229322158224) (lf 1080987063388209204) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7449731119) (lf 114354578292744) (lf 7449731119) (lf 7449731119))) (node (node (lf 1507478) (lf 3195253) (lf 114361557975096) (lf 1507478)) (node (lf 103916399648939) (lf 8265123208911926280208) (lf 103916399648939) (lf 103916399648939)) (node (lf 103367511432038939215052822) (lf 8855419050058031251528) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798647) (lf 1098993765584617480) (lf 7986798647) (lf 7986798647))) (node (node (lf 8191210140627507527822) (lf 981874339434151964) (lf 945853784188928050) (lf 8191210140627507527822)) (node (lf 680003) (lf 864783491727261736) (lf 680003) (lf 680003)) (node (lf 778327) (lf 6375637012) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 111055640756244) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355901063) (lf 3506479) (lf 846770192460890148) (lf 13355901063)) (node (lf 6862972516324592599178) (lf 954870335869190202) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314768011) (lf 117659287601196) (lf 129207314768011) (lf 129207314768011)) (node (lf 13282160193960348811304) (lf 990906273606893648) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 44531361882121) (lf 3539287) (lf 6936741474914936373286) (lf 44531361882121)) (node (lf 64325524299797) (lf 1080987066810892384) (lf 64325524299797) (lf 64325524299797)) (node (lf 118211795902611) (lf 7822284280641524072506) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132323242064) (lf 1098971775351734280) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12550627467) (lf 3408255) (lf 114362363281476) (lf 12550627467)) (node (lf 35738222026781) (lf 864776894657495068) (lf 35738222026781) (lf 35738222026781)) (node (lf 1549287205854937160) (lf 131955757547606) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 140753999134952) (lf 747674506507878412) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 15100813457) (lf 11275624488) (lf 8560172059089269456956) (lf 15100813457)) (node (lf 1026930679425286276) (lf 7600923341861002149928) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013431976714698912) (lf 1564708) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17248821441) (lf 13556596756) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 5033517067) (lf 3473723) (lf 15838576676) (lf 5033517067)) (node (lf 103915460059277) (lf 1008911880586788928) (lf 103915460059277) (lf 103915460059277)) (node (lf 113813078204559) (lf 11677958190) (lf 113813078204559) (lf 113813078204559)) (node (lf 7181262891) (lf 846753699786227720) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570207763) (lf 3375457) (lf 8560136018197622521894) (lf 5570207763)) (node (lf 135802102669491) (lf 774698304234946576) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327672045651) (lf 900825486912454720) (lf 64327672045651) (lf 64327672045651)) (node (lf 1990771) (lf 909824986230177800) (lf 1990771) (lf 1990771))) (node (node (lf 121506572230797) (lf 774708755769425936) (lf 120959835799626) (lf 121506572230797)) (node (lf 68723570810909) (lf 7896107269240841109532) (lf 68723570810909) (lf 68723570810909)) (node (lf 8191345281055680184474) (lf 8855446078252865290324) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 7674611223571009454092) (lf 16846250171) (lf 16846250171))) (node (node (lf 1368103) (lf 864785697394393132) (lf 891820484265033796) (lf 1368103)) (node (lf 127008023060679) (lf 119858042454056) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 882798991828877354) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 1098976173398310932) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3375377) (lf 945859281344233492) (lf 155653)) (node (lf 56628540137479) (lf 981879287706239020) (lf 9002956971651933814852) (lf 56628540137479)) (node (lf 8486430125394151096454) (lf 8043735271623384268840) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925283) (lf 12819333180) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3408193) (lf 936846584397053988) (lf 11476787339)) (node (lf 129754989961386) (lf 954873083104755784) (lf 129754989961386) (lf 129754989961386)) (node (lf 8781650092566125297806) (lf 12482723892) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943819) (lf 1044912086343319560) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161240211) (lf 3514795) (lf 8117513239619590307878) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 95667175669776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133264076869) (lf 123158187999296) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986896947) (lf 1098976173398310920) (lf 7986896947) (lf 7986896947))) (node (node (lf 121508719730829) (lf 900827137522073616) (lf 120960238452816) (lf 121508719730829)) (node (lf 106115557073053) (lf 116558702215196) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332555817045) (lf 6375505928) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366077) (lf 108861046964236) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597579) (lf 3408159) (lf 1062960569982205972) (lf 1597579)) (node (lf 57727112241161) (lf 117660831105076) (lf 9003056051943247773766) (lf 57727112241161)) (node (lf 44535120437257) (lf 900814488306352172) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 936846585403932722) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743109) (lf 3293511) (lf 1098981670956531748) (lf 95117487743109)) (node (lf 1466419) (lf 14631329882) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 109959484866612) (lf 123709085573321) (lf 123709085573321)) (node (lf 1080994218402152620) (lf 129749619998728) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1237139) (lf 3260781) (lf 9003074050948594499626) (lf 1237139)) (node (lf 1581241) (lf 7822320286348798918672) (lf 1581241) (lf 1581241)) (node (lf 134155184283858) (lf 7896134315027861192776) (lf 134155184283858) (lf 134155184283858)) (node (lf 68727329169461) (lf 945864778902454280) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1319055) (lf 878301993364799516) (lf 129757942218856) (lf 1319055)) (node (lf 96718788228421268288241696) (lf 7895981175048344272936) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 121510733455517) (lf 76972189581324) (lf 121510733455517) (lf 121510733455517)) (node (lf 909407) (lf 8560181039900245147660) (lf 909407) (lf 909407)))) (node (node (node (lf 13154484357) (lf 3424553) (lf 1099008059235991572) (lf 13154484357)) (node (lf 90068884532267570048622626) (lf 981884785264377910) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 127557309112516) (lf 7822284272944942678060) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040911015) (lf 990900776048754758) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956871) (lf 3260753) (lf 990907372917112868) (lf 9731956871)) (node (lf 64325524299827) (lf 1080980471888609364) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728595) (lf 105565330604086) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 129749620129800) (lf 16040943823) (lf 16040943823))) (node (node (lf 3959660571) (lf 3449251) (lf 108864268189756) (lf 3959660571)) (node (lf 102816351084699) (lf 7822176177757792567324) (lf 102816351084699) (lf 102816351084699)) (node (lf 999917328870719638) (lf 119860592590926) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023607) (lf 1044956066809085960) (lf 2023607) (lf 2023607))) (node (node (lf 4362346513) (lf 107212853706780) (lf 9003074055346641010738) (lf 4362346513)) (node (lf 1613893) (lf 963862685005807656) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 107758515421204) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 129749620129812) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 40134926016521) (lf 3309875) (lf 11945787428) (lf 40134926016521)) (node (lf 1417261) (lf 1008913531397734458) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 8265105209906579554348) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638241481) (lf 1044950569250971730) (lf 15638241481) (lf 15638241481))) (node (node (lf 114908697059469) (lf 3293529) (lf 107763280150566) (lf 114908697059469)) (node (lf 31339772698647) (lf 7084252365015470014480) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929206034056162730178) (lf 900822188377571386) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507192074449) (lf 13288128520) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 51129237069845) (lf 89619861889040) (lf 129755526299716) (lf 51129237069845)) (node (lf 33539064438813) (lf 100066027552796) (lf 33539064438813) (lf 33539064438813)) (node (lf 67626206978123) (lf 131956428636256) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 846753699786424332) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 963877533915988008) (lf 7748524327043827548220) (lf 352291)) (node (lf 56630687899719) (lf 109962437656616) (lf 56630687899719) (lf 56630687899719)) (node (lf 942181) (lf 111057050353700) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 15570108436) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 891820483057057812) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 11677319203) (lf 1098986069003272260) (lf 127005875364007)) (node (lf 44535120453701) (lf 8265105207707556298792) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 13288333382) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3522881) (lf 1062947375842476068) (lf 13624500363)) (node (lf 1433647) (lf 1008916280780783688) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 900825483422728244) (lf 53331750412361) (lf 53331750412361)) (node (lf 15772246187) (lf 91262015406088) (lf 15772246187) (lf 15772246187))) (node (node (lf 29139004465157) (lf 3228003) (lf 103365502009386) (lf 29139004465157)) (node (lf 31339772813353) (lf 927820693310439440) (lf 31339772813353) (lf 31339772813353)) (node (lf 48933972254741) (lf 8043735284817523802176) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 891816085010481160) (lf 16443662547) (lf 16443662547))) (node (node (lf 990895282651873420) (lf 954852740864573456) (lf 14093582418) (lf 990895282651873420)) (node (lf 105565801250972) (lf 131951865233436) (lf 105565801250972) (lf 105565801250972)) (node (lf 51133398294557) (lf 14965571592) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419772) (lf 127552744914956) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1089541) (lf 3178789) (lf 1062963868517138452) (lf 1089541)) (node (lf 57728185999369) (lf 8321925155) (lf 1098992666073038928) (lf 57728185999369)) (node (lf 57730333810761) (lf 94566321913900) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547845) (lf 990896933999181884) (lf 16443547845) (lf 16443547845))) (node (node (lf 702640716170477700) (lf 3244363) (lf 1044942872669356068) (lf 702640716170477700)) (node (lf 92484965266054652776169490) (lf 16107724912) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085573265) (lf 15033172020) (lf 123709085573265) (lf 123709085573265)) (node (lf 131957302001836) (lf 294920) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 12282159251) (lf 3375473) (lf 108863597101106) (lf 12282159251)) (node (lf 33539064422427) (lf 116557896908816) (lf 33539064422427) (lf 33539064422427)) (node (lf 48934106587207) (lf 8043735289215570313288) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676543674628493180980) (lf 1098989367538040840) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1269903) (lf 10469269532) (lf 7748461271151486107698) (lf 1269903)) (node (lf 869299194305118368) (lf 774711503206318120) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1008927827197329564) (lf 891789698409218060) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105591) (lf 8560280119092047478796) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2617319431) (lf 3260715) (lf 846767993437601828) (lf 2617319431)) (node (lf 102816082665643) (lf 1080963977066709046) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175328519692063694914) (lf 7600959372857044434988) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9076870068535266164902) (lf 945866978798223434) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892706443) (lf 3227987) (lf 129749620555812) (lf 13892706443)) (node (lf 33538930286629) (lf 1080981569252753494) (lf 33538930286629) (lf 33538930286629)) (node (lf 102158438020456222141603906) (lf 7822320307239519846454) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040714415) (lf 990883183660941320) (lf 16040714415) (lf 16040714415))) (node (node (lf 6107389979) (lf 3391869) (lf 12617187388) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 7084324429206577840156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287348821) (lf 117661971955796) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577896681) (lf 76968230027276) (lf 16577896681) (lf 16577896681))) (node (node (lf 10805813393) (lf 819747502097350696) (lf 8560226100085774745656) (lf 10805813393)) (node (lf 97926681115941660810297348) (lf 7379517376979811090472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332555735073) (lf 115455096930324) (lf 53332555735073) (lf 53332555735073)) (node (lf 8657969217) (lf 11408850964) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9740205152082650513412) (lf 3408183) (lf 13288128548) (lf 9740205152082650513412)) (node (lf 33538124898317) (lf 12885426211) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929432590) (lf 105564793733166) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132506789159081) (lf 129749620613208) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114358941237388) (lf 3490139) (lf 120957419880486) (lf 114358941237388)) (node (lf 65424633258023) (lf 756683905725431824) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929206034056095482002) (lf 12483264570) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303419314385) (lf 720904) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 33537050976269) (lf 102265520676922) (lf 13288276038) (lf 33537050976269)) (node (lf 35738221977629) (lf 837755300919853084) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510733439179) (lf 954876379022393422) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 76971719819276) (lf 8389615675) (lf 8389615675))) (node (node (lf 1466531) (lf 1080956280485314600) (lf 7748542341442337062972) (lf 1466531)) (node (lf 98530627489893313900199942) (lf 8043681228427855724584) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 106994141370981130044981282) (lf 120952655151140) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 891810587452260372) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 1098986069003108372) (lf 1335429)) (node (lf 8486322021408760414342) (lf 927848737299611694) (lf 936857580050448454) (lf 8486322021408760414342)) (node (lf 48933703852103) (lf 1080956277868068904) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258149) (lf 13959422032) (lf 7047258149) (lf 7047258149))) (node (node (lf 15944059559941) (lf 3227973) (lf 936849882931986468) (lf 15944059559941)) (node (lf 96218744414351) (lf 13826023502) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412305) (lf 1080969471201902644) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727060930661) (lf 101158828015624) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10182981059645553156114) (lf 3178857) (lf 114360618450986) (lf 10182981059645553156114)) (node (lf 106115288719529) (lf 79173159125008) (lf 106115288719529) (lf 106115288719529)) (node (lf 64327672045589) (lf 113263120072776) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315731) (lf 990895278289027080) (lf 16846315731) (lf 16846315731))) (node (node (lf 778273) (lf 1008895936393117712) (lf 134154512400466) (lf 778273)) (node (lf 516143) (lf 6420241649148895789096) (lf 516143) (lf 516143)) (node (lf 68725987057693) (lf 111057050353672) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 9002839847275296391180) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 1044950569250865172) (lf 4630585349)) (node (lf 12349415590) (lf 837769597188259894) (lf 9003002015344788996178) (lf 12349415590)) (node (lf 114912455614661) (lf 7084387488397454164012) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 945863680263340100) (lf 7986798663) (lf 7986798663))) (node (node (lf 774704907479523460) (lf 3359055) (lf 108857557303332) (lf 774704907479523460)) (node (lf 133603213598867) (lf 981897979403911246) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178546321) (lf 1080977167783411764) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584211023) (lf 107756703219720) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429905047) (lf 3506545) (lf 127555295051826) (lf 14429905047)) (node (lf 94905178124558541550665770) (lf 131951059927056) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 48934106488855) (lf 8265105225299742343240) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 115454627168264) (lf 2023543) (lf 2023543))) (node (node (lf 1564823) (lf 927831143905607708) (lf 9002893911361545863218) (lf 1564823)) (node (lf 565315) (lf 95668786282536) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 76972190007308) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 97859890610196) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208351879) (lf 3408175) (lf 1098969576328445988) (lf 11208351879)) (node (lf 129205167038635) (lf 12483584058) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385788735498) (lf 900814491796176940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282160193960349040712) (lf 1062960569982378058) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7600842263877932630150) (lf 3359063) (lf 1099005860212703268) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 1080983768276009050) (lf 64325255864341) (lf 64325255864341)) (node (lf 102158438020456222074355730) (lf 8265105215404137693238) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279995991999184976) (lf 909820588183601160) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14698127515) (lf 3539325) (lf 134153036005436) (lf 14698127515)) (node (lf 1548349) (lf 783712100559470620) (lf 1548349) (lf 1548349)) (node (lf 12691792317210438565960) (lf 14228095060) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17248985273) (lf 76971719688204) (lf 17248985273) (lf 17248985273))) (node (node (lf 1581217) (lf 900812295390167080) (lf 7305793462074738245692) (lf 1581217)) (node (lf 125908377182341) (lf 102265856147496) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345474257) (lf 129749620613140) (lf 141302345474257) (lf 141302345474257)) (node (lf 2105537) (lf 12616957972) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2885787659) (lf 3359035) (lf 720932) (lf 2885787659)) (node (lf 59927477723173) (lf 927847087293972544) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405666967751) (lf 119858445107246) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315742795) (lf 76967156219912) (lf 7315742795) (lf 7315742795))) (node (node (lf 1204243) (lf 3293533) (lf 6936777503711955402790) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 7822176171160722800656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610195) (lf 7896107289032050409536) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153054011731837136) (lf 16375513096) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 85837127663781805736280084) (lf 734172510832263184) (lf 134153707094086) (lf 85837127663781805736280084)) (node (lf 68723839311901) (lf 864776898684125212) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733373595) (lf 8855446074954330406990) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 9002758782482003574796) (lf 16846315739) (lf 16846315739))) (node (node (lf 88255274378863047984037892) (lf 94562496708652) (lf 1098981670956761148) (lf 88255274378863047984037892)) (node (lf 118211393167559) (lf 113260972589096) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876163) (lf 1044926379995160614) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 97862440861716) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3473693) (lf 1044943972181000212) (lf 1335431)) (node (lf 22542605918217) (lf 1335348) (lf 1044943972181147718) (lf 22542605918217)) (node (lf 48933166964745) (lf 8264925065921484406828) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564549) (lf 15570108511) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321394720907) (lf 3162439) (lf 103359999082532) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 14362001443) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843385361) (lf 954873077803057204) (lf 62127843385361) (lf 62127843385361)) (node (lf 13429788191944845590572) (lf 111055640625160) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1237015) (lf 3342697) (lf 129753781469226) (lf 1237015)) (node (lf 12416639145) (lf 105562780467216) (lf 12416639145) (lf 12416639145)) (node (lf 134704470319301) (lf 123158724870216) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 945863679390810120) (lf 2007157) (lf 2007157))) (node (node (lf 778255) (lf 774708756574732316) (lf 16375513176) (lf 778255)) (node (lf 1564847) (lf 7379472340983537303592) (lf 1564847) (lf 1564847)) (node (lf 105181121531399715726983196) (lf 120952655151112) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1007735) (lf 9002857861673805905932) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 129749620555796) (lf 2483200005)) (node (lf 15570763945) (lf 13087719478) (lf 1098999263142838360) (lf 15570763945)) (node (lf 1044949476249747652) (lf 8264979109117012951084) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577798375) (lf 1062957271447494724) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301739535) (lf 3490127) (lf 1098989367538040868) (lf 5301739535)) (node (lf 1089973376418857106) (lf 113260637421646) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1080978823360086160) (lf 123153624596532) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16175194347) (lf 115454224138248) (lf 16175194347) (lf 16175194347))) (node (node (lf 12349341846) (lf 3277173) (lf 12348751928) (lf 12349341846)) (node (lf 138001394393267) (lf 756690502795198492) (lf 138001394393267) (lf 138001394393267)) (node (lf 103367511432038389123694614) (lf 8855446071655795523656) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986667575) (lf 120952453791752) (lf 7986667575) (lf 7986667575))) (node (node (lf 1318945) (lf 981891931620196380) (lf 9002956961756329164850) (lf 1318945)) (node (lf 1614019) (lf 900812289283096616) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 93464864047124) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 114354578292756) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13356032135) (lf 3522863) (lf 891806189405683748) (lf 13356032135)) (node (lf 8633913991695816810658) (lf 963872585778118714) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1053962173398212802) (lf 123156845821996) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13282160193960214593576) (lf 1044949469739343952) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10035389073414974177288) (lf 3178841) (lf 8707628905994274553894) (lf 10035389073414974177288)) (node (lf 64324987297813) (lf 123156242071648) (lf 64324987297813) (lf 64324987297813)) (node (lf 133605361361107) (lf 8265006138411358617658) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132323209296) (lf 11945787400) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14698111115) (lf 3441023) (lf 115461874925636) (lf 14698111115)) (node (lf 68723839311931) (lf 900805692213329948) (lf 68723839311931) (lf 68723839311931)) (node (lf 1549291054346977352) (lf 14362312790) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 140753999134904) (lf 765688905285795852) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 15101075617) (lf 11274838056) (lf 8707746011679214305340) (lf 15101075617)) (node (lf 8412670170696942895236) (lf 7822284270745919422504) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564941984) (lf 778276) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 13959299092) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597722763) (lf 3506491) (lf 16375513124) (lf 9597722763)) (node (lf 130304812884139) (lf 105564056027200) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405532717199) (lf 8265105211006091182126) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040960235) (lf 891789696731021320) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570453523) (lf 3408225) (lf 8707709970787567370278) (lf 5570453523)) (node (lf 101717107859607) (lf 7379472327789397770256) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995624981) (lf 113262583201856) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986913395) (lf 945853783786012680) (lf 7986913395) (lf 7986913395))) (node (node (lf 121508719730843) (lf 89619861766160) (lf 129755928952906) (lf 121508719730843)) (node (lf 68723570745373) (lf 8043681221830785957916) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224371956933029675162) (lf 1008922873085821012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 9002776796880513089548) (lf 16846119099) (lf 16846119099))) (node (node (lf 30239724216359) (lf 11544059948) (lf 8707755023276515573828) (lf 30239724216359)) (node (lf 118210990497927) (lf 123156577386536) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 891806191083634730) (lf 1892547) (lf 1892547)) (node (lf 3195149) (lf 891813885987192852) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90119) (lf 3408145) (lf 103359999082516) (lf 90119)) (node (lf 88859811120682653817520134) (lf 1008900885470511148) (lf 990899676335767620) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 8265096200508301541416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 12617244732) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3440961) (lf 945853783786012708) (lf 13624270987)) (node (lf 129753983303820) (lf 954873085252239432) (lf 129753983303820) (lf 129753983303820)) (node (lf 8781650092566125265038) (lf 954865381221548084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943787) (lf 1062926485121237000) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161436819) (lf 3539297) (lf 990883183661350950) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 864770297587728400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327672078421) (lf 131954281152576) (lf 64327672078421) (lf 64327672078421)) (node (lf 7718199347) (lf 936849882931986440) (lf 7718199347) (lf 7718199347))) (node (node (lf 846764701413228684) (lf 10939924496) (lf 127557308317776) (lf 846764701413228684)) (node (lf 105565801365676) (lf 117658213859356) (lf 105565801365676) (lf 105565801365676)) (node (lf 68725987057755) (lf 14965440520) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 114358605185036) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1335443) (lf 3473695) (lf 1098989367538040852) (lf 1335443)) (node (lf 31338833158153) (lf 119857706909748) (lf 990902974870650954) (lf 31338833158153)) (node (lf 57730333745221) (lf 11543150636) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 101161445818424) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293082253) (lf 3342663) (lf 891820483057057828) (lf 95118293082253)) (node (lf 32439284441139) (lf 15033720928) (lf 32439284441139) (lf 32439284441139)) (node (lf 132505178595529) (lf 13825065012) (lf 132505178595529) (lf 132505178595529)) (node (lf 1080994218402152620) (lf 134148203380744) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1237127) (lf 3309933) (lf 101167015591986) (lf 1237127)) (node (lf 1515689) (lf 8043681215233716191248) (lf 1515689) (lf 1515689)) (node (lf 134154714497220) (lf 8043708267617806041160) (lf 134154714497220) (lf 134154714497220)) (node (lf 13724936101522781798484) (lf 108857557303304) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1564833) (lf 837759151358033948) (lf 134155988795496) (lf 1564833)) (node (lf 11806492703664705601568) (lf 8043555127638289121320) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 123709890928797) (lf 765688908842614796) (lf 123709890928797) (lf 123709890928797)) (node (lf 909375) (lf 990868890010189836) (lf 909375) (lf 909375)))) (node (node (node (lf 1105927) (lf 3506473) (lf 765703198936973348) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 981891933365026870) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 8265006130714777223212) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 1044943972181205062) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745239183) (lf 3293521) (lf 1098993765584617508) (lf 11745239183)) (node (lf 29140480991253) (lf 981902379597906006) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033618231379) (lf 7822284278442500816950) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943791) (lf 134148203511816) (lf 16040943791) (lf 16040943791))) (node (node (lf 6107144219) (lf 3187075) (lf 111063291478076) (lf 6107144219)) (node (lf 138001260109995) (lf 756690507627036700) (lf 138001260109995) (lf 138001260109995)) (node (lf 1108007568553951382) (lf 123159127523406) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880279) (lf 1062977062656868360) (lf 16577880279) (lf 16577880279))) (node (node (lf 6509830161) (lf 774711505823563816) (lf 7748515317645549535288) (lf 6509830161)) (node (lf 11953940565910847266882) (lf 1008898681950601256) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1843297) (lf 108858027065364) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 134148203511828) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9740061023700435124228) (lf 3326259) (lf 12348489764) (lf 9740061023700435124228)) (node (lf 33538124898341) (lf 1080966176089964602) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 1008900882853265452) (lf 1695823) (lf 1695823)) (node (lf 15638241449) (lf 1062964968028889170) (lf 15638241449) (lf 15638241449))) (node (node (lf 114909770817677) (lf 3342681) (lf 114360350015526) (lf 114909770817677)) (node (lf 65424767508519) (lf 85771570872336) (lf 65424767508519) (lf 65424767508519)) (node (lf 8043744303020015894674) (lf 116560715481146) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419347177) (lf 13556596744) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 51129237069837) (lf 92369916026920) (lf 134153572876356) (lf 51129237069837)) (node (lf 68723570860077) (lf 7084387479601361141788) (lf 68723570860077) (lf 68723570860077)) (node (lf 51133398212635) (lf 15033401440) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615731) (lf 891789696731217932) (lf 8389615731) (lf 8389615731))) (node (node (lf 417827) (lf 981877088682983464) (lf 891816086218522684) (lf 417827)) (node (lf 47833655336967) (lf 7600959370658021179432) (lf 47833655336967) (lf 47833655336967)) (node (lf 876647) (lf 114355585286180) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 15838576660) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 945863679390810132) (lf 1106053)) (node (lf 6715398561535624495238) (lf 11678277678) (lf 9003002007648207601732) (lf 6715398561535624495238)) (node (lf 48933166964805) (lf 8855401018067335692328) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726437) (lf 13556768842) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 1098976173398310948) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 1080973874818842696) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62127843434569) (lf 12885426228) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941613) (lf 93461307097096) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 3260771) (lf 107763548586026) (lf 46732801187861)) (node (lf 35737953558569) (lf 954842291477315600) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327403610133) (lf 954868682440998976) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 909830483788398600) (lf 16443662515) (lf 16443662515))) (node (node (lf 990895282853224588) (lf 954870333050617872) (lf 120960372670546) (lf 990895282853224588)) (node (lf 532543) (lf 10469998620) (lf 532543) (lf 532543)) (node (lf 68725718605853) (lf 778248) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 129751768203276) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 872488965) (lf 3195173) (lf 1098992666072973332) (lf 872488965)) (node (lf 10920940896786378440740) (lf 10939760692) (lf 990907372917162066) (lf 10920940896786378440740)) (node (lf 48933703852041) (lf 7084369473998944649260) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 891820484734795844) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 3260747) (lf 1062957271447273508) (lf 774698310208405636)) (node (lf 92487031301390908245950482) (lf 1335420) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178595473) (lf 16107044916) (lf 132505178595473) (lf 132505178595473)) (node (lf 1957999) (lf 97859890610184) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 3408241) (lf 114361155321906) (lf 14429642899)) (node (lf 67624059232299) (lf 117657408552976) (lf 67624059232299) (lf 67624059232299)) (node (lf 65426915254355) (lf 8265096218100487585864) (lf 65426915254355) (lf 65426915254355)) (node (lf 16443662549) (lf 114355115524104) (lf 16443662549) (lf 16443662549))) (node (node (lf 1564827) (lf 10940022812) (lf 846774592386596914) (lf 1564827)) (node (lf 9445602264933595545760) (lf 783718697629237288) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123160135155868) (lf 909804096918732812) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105583) (lf 9003056020057410568204) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4764803079) (lf 3309867) (lf 891803990382395428) (lf 4764803079)) (node (lf 96218878664843) (lf 100066497888310) (lf 96218878664843) (lf 96218878664843)) (node (lf 12175256455500754599946) (lf 7822320301741961707564) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1908841) (lf 111057050468426) (lf 1908841) (lf 1908841))) (node (node (lf 11745222791) (lf 3277139) (lf 134148203937828) (lf 11745222791)) (node (lf 33538930286613) (lf 117660831416406) (lf 33538930286613) (lf 33538930286613)) (node (lf 102157552558725185994768402) (lf 8265042165009354391606) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8855513644349823500462) (lf 1098969576328445960) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537361555) (lf 3416479) (lf 120958896275516) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 7379472334386467536924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 48934106603593) (lf 119860995244116) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577896633) (lf 9395404812) (lf 16577896633) (lf 16577896633))) (node (node (lf 12953329821) (lf 878301994170105896) (lf 945857082723811384) (lf 12953329821)) (node (lf 11953940565910645915652) (lf 100066832859176) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 106390194929471084095537184) (lf 6376062996) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657838145) (lf 1062942977795899412) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9740205152083120300038) (lf 3424567) (lf 13556596772) (lf 9740205152083120300038)) (node (lf 59927477723179) (lf 12886237248) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912858300615) (lf 109962840309806) (lf 114912858300615) (lf 114912858300615)) (node (lf 15638012073) (lf 1044956066809110620) (lf 15638012073) (lf 15638012073))) (node (node (lf 936836693155233932) (lf 3178845) (lf 127554489745446) (lf 936836693155233932)) (node (lf 65424633258007) (lf 7084306408210998558736) (lf 65424633258007) (lf 65424633258007)) (node (lf 1744981) (lf 1008908579434659898) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014928) (lf 14764703752) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 51129237020685) (lf 105564055560256) (lf 120959567364166) (lf 51129237020685)) (node (lf 68723839311925) (lf 7379562406379015110684) (lf 68723839311925) (lf 68723839311925)) (node (lf 138003542139091) (lf 8043744299713359953998) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255332443) (lf 990868890009763852) (lf 8255332443) (lf 8255332443))) (node (node (lf 29140078370853) (lf 1080971124227833896) (lf 8560226102284798001212) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 8265042157312772997160) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892581) (lf 127550328922148) (lf 1892581) (lf 1892581)) (node (lf 3408135) (lf 909824986230177812) (lf 3408135) (lf 3408135))))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 909835981346619412) (lf 1597573)) (node (lf 8486322024707295297670) (lf 102265520603188) (lf 945864779305205830) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 783720896652492844) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852630117) (lf 14093639762) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957921293) (lf 3260741) (lf 1062950674377408548) (lf 24740957921293)) (node (lf 131403384971431) (lf 14227767331) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434513) (lf 105561438289972) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727060930605) (lf 103358119706632) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182981059645083369476) (lf 3211625) (lf 11409227818) (lf 10182981059645083369476)) (node (lf 12953526455) (lf 7379517363785671557136) (lf 12953526455) (lf 12953526455)) (node (lf 64327135043605) (lf 116561655005256) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 1044938474622779400) (lf 16846315699) (lf 16846315699))) (node (node (lf 221199) (lf 1080953530431176720) (lf 14764703832) (lf 221199)) (node (lf 1581247) (lf 774711498374479912) (lf 1581247) (lf 1581247)) (node (lf 68725718556701) (lf 114355585286152) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 7305757406889440149516) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 1098993765584617492) (lf 1409392645)) (node (lf 15570641062) (lf 864791194952532022) (lf 9003056058540317540434) (lf 15570641062)) (node (lf 128106595147973) (lf 7379535393577343860780) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 107758515585092) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3408207) (lf 1044943972181000228) (lf 1171471)) (node (lf 837769598262853778) (lf 1008919577168183374) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132506252353681) (lf 1008922871206674484) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584210991) (lf 108856349065224) (lf 7584210991) (lf 7584210991))) (node (node (lf 1310870) (lf 3539313) (lf 129754318340146) (lf 1310870)) (node (lf 94905178124558541550665754) (lf 9664692240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 65426915254295) (lf 8855401035659521736776) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986896983) (lf 990907372917112840) (lf 7986896983) (lf 7986896983))) (node (node (lf 1826967) (lf 954870333855924252) (lf 9002902918560800620594) (lf 1826967)) (node (lf 581699) (lf 783718702461075496) (lf 581699) (lf 581699)) (node (lf 794719) (lf 1044912086343999500) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 107756703219732) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355835527) (lf 3440943) (lf 11408850980) (lf 13355835527)) (node (lf 102816082649227) (lf 13087752250) (lf 102816082649227) (lf 102816082649227)) (node (lf 129207314800843) (lf 113261241024556) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807456308923179341512744) (lf 945870277333106768) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1187857) (lf 3408215) (lf 1099008059235991588) (lf 1187857)) (node (lf 33538661720085) (lf 119857707188314) (lf 33538661720085) (lf 33538661720085)) (node (lf 120410953392339) (lf 7379562422871689527354) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323242088) (lf 990885382684229640) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12550627475) (lf 3359103) (lf 108864805060676) (lf 12550627475)) (node (lf 35738222026805) (lf 95667980976156) (lf 35738222026805) (lf 35738222026805)) (node (lf 12691792317210438565960) (lf 119861129461846) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16443580601) (lf 1044912086343385100) (lf 16443580601) (lf 16443580601))) (node (node (lf 1843361) (lf 900827139132686376) (lf 7748515319844572790844) (lf 1843361)) (node (lf 1026937276696404162) (lf 7379562412976084877352) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 123709890896033) (lf 93464864047140) (lf 123709890896033) (lf 123709890896033)) (node (lf 17248952545) (lf 13153894420) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 5033271307) (lf 3391803) (lf 14764703780) (lf 5033271307)) (node (lf 59926403915789) (lf 954868685058244672) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858267791) (lf 123156980039726) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315742763) (lf 76968229961736) (lf 7315742763) (lf 7315742763))) (node (node (lf 1543675923) (lf 3342685) (lf 8707664934791293583398) (lf 1543675923)) (node (lf 101717107957927) (lf 8855193839290336739344) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972369429) (lf 8043681241621995257920) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153054011731804368) (lf 846774590507466760) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 85837127663781805736280076) (lf 756694357259911184) (lf 114362765934666) (lf 85837127663781805736280076)) (node (lf 33538661785629) (lf 109961632350236) (lf 33538661785629) (lf 33538661785629)) (node (lf 138003407855819) (lf 1008919574550937678) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 93467883945996) (lf 16846315707) (lf 16846315707))) (node (node (lf 88255274414891845003001860) (lf 819749701120606252) (lf 8560280145480326545468) (lf 88255274414891845003001860)) (node (lf 127007486189767) (lf 116559507521576) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876131) (lf 12819185706) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 1044932977064558612) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 1062958370958917652) (lf 1597575)) (node (lf 57727112241189) (lf 1597492) (lf 1062958370959065158) (lf 57727112241189)) (node (lf 57729259986953) (lf 819749693805723692) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 15839256684) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743115) (lf 3211591) (lf 990895278289027108) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 14362632278) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192721) (lf 963880277192015924) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057873069) (lf 5905743880) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3691175955) (lf 3178861) (lf 134151828045866) (lf 3691175955)) (node (lf 1515703) (lf 8265006115321614434320) (lf 1515703) (lf 1515703)) (node (lf 134705007206597) (lf 131954818023496) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329415221) (lf 107758045659144) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 86441664369572614215221262) (lf 89620667072540) (lf 127558113624156) (lf 86441664369572614215221262)) (node (lf 1581121) (lf 94569274638376) (lf 1581121) (lf 1581121)) (node (lf 12839492372788973043740) (lf 127550328922120) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1007727) (lf 7305793435686459179020) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 134148203937812) (lf 4630683653)) (node (lf 1400875) (lf 927841589735833654) (lf 1062977062656868440) (lf 1400875)) (node (lf 114362699792580) (lf 837764097012875308) (lf 114362699792580) (lf 114362699792580)) (node (lf 15638257863) (lf 909835982755938374) (lf 15638257863) (lf 15638257863))) (node (node (lf 3154239495) (lf 3539279) (lf 1044949469739221028) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 963886881576763476) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080987069898670224) (lf 131949717749812) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194343) (lf 5905874952) (lf 16175194343) (lf 16175194343))) (node (node (lf 1507488) (lf 3309941) (lf 127555697705016) (lf 1507488)) (node (lf 103916399583387) (lf 7084306414808068325404) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804116164807) (lf 1008916276016054344) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023667) (lf 127550328864776) (lf 2023667) (lf 2023667))) (node (node (lf 2214830097) (lf 1008895937198424092) (lf 990889780731117618) (lf 2214830097)) (node (lf 1630403) (lf 11274715176) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 1564692) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 115454224138260) (lf 1958079) (lf 1958079)))) (node (node (node (lf 891803995751956615) (lf 3162419) (lf 909820588183601188) (lf 891803995751956615)) (node (lf 8633859947400709554314) (lf 963877535123947578) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 981897982089117834) (lf 131952938975276) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175145191) (lf 1062963868517261392) (lf 16175145191) (lf 16175145191))) (node (node (lf 10035389081661512728588) (lf 3211609) (lf 97867675353126) (lf 10035389081661512728588)) (node (lf 93091568025198314593337380) (lf 123158389555296) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120410819158163) (lf 864793391358541882) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161132188991568) (lf 12348489736) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14698373275) (lf 3473791) (lf 13154058308) (lf 14698373275)) (node (lf 33539064504365) (lf 10469408796) (lf 33539064504365) (lf 33539064504365)) (node (lf 1549291054346960968) (lf 123159932829786) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 135256306679992) (lf 9395535884) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1335331) (lf 13087604776) (lf 9002893916859104002108) (lf 1335331)) (node (lf 1026937276495052932) (lf 8265006128515753967656) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9445746397716005126304) (lf 103360468844580) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3187075) (lf 14093533204) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10403029131) (lf 3522875) (lf 882803388063301668) (lf 10403029131)) (node (lf 130303739125901) (lf 13423108168) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405532684431) (lf 12214255668) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846266603) (lf 909804095508938760) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013723795) (lf 3440993) (lf 9002857875967457067046) (lf 12013723795)) (node (lf 135802102669479) (lf 94567664025616) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158341) (lf 116561118134336) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 97862440861704) (lf 7852679251) (lf 7852679251))) (node (node (lf 103914654638221) (lf 819744752043212816) (lf 134153975529546) (lf 103914654638221)) (node (lf 106115557187757) (lf 8265042150715703230492) (lf 106115557187757) (lf 106115557187757)) (node (lf 9224371956933029609626) (lf 8265123247394833252438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1130536563082215610) (lf 97865930522636) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 56628003282983) (lf 13087637548) (lf 936856480538820676) (lf 56628003282983)) (node (lf 127008023109831) (lf 131952670539816) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892515) (lf 936842187357421610) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 945857082320945172) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p35172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49a21a7c399069d4e360eb85dc90a32204428538b9026072c0d5818aa15342a427c84f1215542a6861850521514e2632486450f810abe0f382aea70f09e47af5385878613a29c1c631009e1964036938192361fde47c87f6860b04a4182537f83d21904108528f81760e4c35b87cb093e4c2436e8853a51e214a9bec0bb05251c1631b870505da4dee2f682070fda244a1a8c39906a14de6346808d04c10a861ce82a0a6ef3ddc7c0826f1f1d4dd63098658a6e70a749b8c6cb0d8e182a2adc52d0ab50f261da83c8a6df079403a82488bc312c43eb85e0a6db1114220847508114dae5918b77012e312a904d36b2412107c8fd536b8856104c90e43b38fb60eca9b4c42b0c260f3293fc27100ea49fa99ec67703ca01d499e8249251a1fea9b3c7b30f561d829b2cd611ad2161c6b253638f8a1e3a9b0c12b0a8d4d7e1cc870b0e1e0d4a93fc3b90cf649fc9ac535d80764d5a9adc1a1035604da9acc1e500f609229abc619079d226647c8898a6ab06849a9c1ab02794d4607d803d05ba140c95592b8a69f23e440a526b83da049c07f82150bf60aea425c89b102f220440b483d8bf217ec3bf48098c9649aa0a0c10f02e9047e24f81c70f9616dc35b839501760ca447d890112b224cc411885312ae2024498934b0526037c07086db0dba08fc319804d00ea00bc33b860f0492213c42588f912861f9c486883d001a17b4103811f0e72067c3d481410eca0d429a6c7db03ba0ec29a5c6b726930e5405d8290925f25344a7892e874f1f1c1c781c906e60e9a9a3c6b70d2e1b6a9a2c7c907494d0e2db87cb093e17429a0c1d907614cfe1da861907954cf603a92d4a6774a34416533990be203a998c7db26614cde3a887590f814cd62878116a66701ec123485f928e217a079cc5d0d2e359a076c0f3034a03b2998c5bf03ba1782997c1d3019203aa909d32f0c3e186c909532fa15e185c858413fa0d60874872413b8276068c09f532d820e13b2179c39305e54cae3f98892a5f70e3c97d5329806a0f2a993c3bf00ae034c204532585ee49aa991c08308bd4c860aa815108bd4c7e24f849316554c76441931b92b2214a98ccfb3043a3f2298bc94f10354c56095813ca6274a3c45a40b5a0e2439c10e8ee8816302c400880b4842707a4109531181061182935c1e924d54c3e1cb83b2a61b051c2b5530b8d6e1b72984c6b703fa0a4a242c5c501a61212983c08308c54c163ba84dd0af94c0e31186810d4d4c062db81c925f6174497fc88b1207241448152fd87260c3c97dc1c90751066e1c981fd0d6e0a4c0cd82f4a5f3074c09b52f78ee6053419b52f587321dec35e87c0a5e716fc2d385dca5e317041cc877d0f814bbe38c81070575063e38487410c1506360c681a1031d4b462f692d10d394bb6165851701f20462975c61503ed4ba631c805107e14b9e0e9813ca5cb08740fa806b25c720bc3f9c9490fe54b8636186f4a5bf058c2d8476382c615842d8475f8ec61eb43af52db88624b6a96ec92310614b6e06d86d309454b6611581f4a5af1e0c34e52d5805e036c04c52d38fbe2242968c91f128e2422967c7830a2a1cb2966c1e1007209dc0fc52cb8cea1a6a964c1e105b2099c0fc4813839604e23f2c8970fca204c089433f867e06ea963c3cb0d3a4b1644a89239286248a961c2d925831e143964849a5822122454c8a92583251c44852bf804a00441ed52bd8dce1b843e052bb8a0603ec08c52b98c3e0b740fc52b78e9604d42a352b587761bfc07d84d2a56703844a6894f100d4ac608c92af90664ab64958812a55720cc3f28813022d4aa60cf88eb129e2092953c09b254b22a44a387fa8e9b1d343a987c0a547010c1ed52a18d821bd294fc6c305414a762df85e08fd30f043f446f98c8208cc17e805904291bce37987af0df124ee33a869c8fd31a3404684608fc718443f987f70fc61fa449d891b0e5617a432c529b8bce195a94cc85f128e24e2242c6cd09094a5e1ce829ea52b17143668488a527445421a91109083171424247ed8fda2102452c8f911494a463d486dd12ae4a3e4ac892c913b251c45447df8fbe227282fc6770cea417a946c94710914a2e44f88aaa51304ac0dd48cf8fca233a943c63107dd4a1632c89178fc6245a458c6271161218e3f28862913f1f8c44f5283915a250c4665281923e1a7293fc45110e6213a93ec8a9128e247a93dc7c50db920ee4a4883a91630ef421d83da85370e7414d48738fd222c241cc839128e21ca93cc86124ef250c42552758c661962939c9010d5b24cc40446a9825e04cc01541318d5a17c4354412d826204b40155271824e049401543b1872e0ec2937c0bb01c149b637a86230ded49ae02e8214a4d30e3c1d352679eee09dc88e52659ebe41ec1389056a39f09dc7c851c986be336a8e3d1c909e214148e351c9a39213e48e75263825204f2930c4110856109c79341f583c207d2159c1e90bf60acc10b525f8f621eac1298350a4bb0f0c8f88a9b154a131c550525ba0d20b248945259a2a61b4c8a85253a4a6495492bcd1d093e2c8a92ac499091e351a929cd65166a126c68f525180aa01640dd524f80860f7a926c4f30a0a40ca925c3b50a1a0f227a6d24b249a00bc0198f4ca49b492c74580391ce9492e0188037007a39da924c27904de3dda923c26f04ea415a922c1c90749) (ReplayFast.packedGroup 6 0x2f407053698d821bda9abd06b0c3a41f29a8c0cb05354d1e49886daa68b1b0c14e487f90fe241a99ec1070e320af299ac78f0c2e1e4208fc399023d0a661ce8298a6670f049c853298c521a8a963c3b5258d0a7e0f4829ea61b07a49e8430587360c12382c1e30e094c061ce9372a5fb107c9c152e580664b92976d3a927394bae0189334a5af1f149a352cf8c2e4b3a961c61f25854b2630b92d6a5730e3c98052878b724e82937c271267949ae01a9368a49709d49c35245872a4df24b1c12924d525861c7934492bf07849a8495d876a4d5a4adc3b52651256633d9332929f1f6437a494d8b724c324a4c3b7250d251e01e92b8928b187c964494383c24baa499c7cf25f9241601f92ec855b079c15641f183c207c21d4c38f07510a461ca8290848b0794122424983ca0922125c1e50495091e0f2824688ab0ee422a48f9838a49ba2e8c5b70ba10fae1db83ea87e30edc1f842f587260bd2103c1e3040d0a4e1ca8292851f0e5414744518772114219ac391066907de0f081f683e707840f941f983c207e2158c1e7056123b61c79244874b0e3c1d243a3871e0e8a1d0c38f07410f2e1da83ca911f00fc92543c7876a0f1a1e7c3b5079d13461dd84d087db0edc1f643ef876e0fba1f9c3b707e513361dd84cc89ab0eec26a44cf8776133a2b5c5b90ad511ae2de846a8fdf223c3f7488d911e223243fc88f10fd21c6447887090bb223c42e480d911e20320cfc905033d207e482881e917b241445e4881920a23b2405c90510150036440800c906f220441b48039102200a3fcc8810ff1219e44088668fcf23e43f348f591f223d2472c8f911c9231e47c88c6900323e440048d191f22342498c933126122ee49988ba90b324cc42c4869928a21a246cc94511b124f64a7894c91d7253c4754877929e21da486c95912191fae4ac87ea91d3256447448d592b2235245ac959116921d64ac887490d72564435492b925624f2479c92b11e5238e49588e291e3250c47848c39286230a456c94311591ffe4a187fe91bf252446f48c192922302415c94710551f764a387dc9193251c46447a992be1ea24abc9630f51244e4ad87a8922325843d4490f92ba1ea2486c9570f5117b648785ec921724342f64909921617b2415c9090bd920a648985ec904f24442f6419f9052067a411c827033d1fbe415819e8fd7208c0cf40538fde014a006c7eb00191f9e3f3800c8fc31f8400647dd8fba003240dc1c30b6e174447e894f103605140ba894d0eda1e3c47d895910ea0b2c19bc391066d0ce61c883388ad316e42b445398b7614e229ec5bb0a7914ee2dd853a88db16f4236444f8772113a229c3b908a511361dc844c89a70eec269524d8a1a49322f0c3bd276d173e0e485ce8b7f16fc2f043b383ba0eca9c6c5bf2719493e1de924ea6c3170c9b053258c964c929a1c1c726854d663e792faa65b19ec9ac532187824c82991c3c126454c4638c932ca60f0f0498352cd8c364b32979c1d125e54bde1c892f6a60b0f0498852e9876e4ba2951c3bd254517062e09304a53f0e7494f429d873a0a72151c39d054512262e2848884b707ac12d425f83d6097a12ec1eb04b90f761de83dc87b70ef41ed45798b8215e21ecc3bd07b10f7e1de83de87af0ef41eb44658782119222fc3c108bd11761e0845c8907171424144818b8a1202243c5c5090d0c1e1cd830689cb0f0c272435387320d4a1a6c39906990d2e1cc834a842b07a410a421183d2084210bc1e9042d09860f58260856f07b415b42bb83da0aea276c3c309d9139e1e184e6841f07a41074407877e101a2a5c5c30a9515262e185488a8f170c2a3430387360c0a15fc1ed057d0ae60f682b8857b07b415e426383d6098a204c3bf081110161df840488030efc2004403877e100a230c3c108c1118e1e0846289d70f0c27545438b86150a2a2c5c30a890ebe1cb83ae875b0e5c1d645dd8b7e17722c0c5c10b0115f62e0857c8af717042bd457f8b8215fa2edc5bf0bb517662df85d88bbf16fc2ef53b3877e4eca9d6c31f27594de60f59378a56f170c95b52ef83da4bba458c04311611be60f486f8a7a71b0c37b429f841e0854322829ea7a3202410a864108812096412819ea79f00fc1e653cd90960f3240ac8f9102a045a422c94510894f2e095813690df25144375299a5320aba9e4c6c30de14f1e0e58136a78b074c07853c382a6061a9e0c72b079a4efe44c893ea77b03e49cd53bb83aa0ec29dcd34f127d4ede31583dea76b017422042998f820a640dd53b380ba192c20453b1819e032c01543cd876a0f329d7c5fd003e084a9d6c39b0e8a04a418145cf8b6e1f3c2e753ab9fc6453c0b68f8aa4bf056c92f53a9a75213d4287850b201d4ea69d4850309fe40429d4d0310a2e4802274c3c309d14e9e1ce80c7253d0fee09583faa74b05140ba53a38386241c0ba8821911e20829c7c1c9271d4e860a68773098e15a22e9c5b70ba54e7e35f86bd0c150c061cd8129060139ee73d939f02e205cc73a539f9d4205b47414e7b9d2e39ec0b78f14a73b405490684f724094e6e1da803f022e212c1e644e98e3213a29ccc3c3077a149a9cbc1510142061a1fdc5c30e920fec2a451f1a01647c428091dea72b459c7f4850123294e4e0eb813889d3041c2745391888211142378408a71f16dc3e785cf25fe)) (q (ReplayFast.packedGroup 6 0x944105860aaac7075c09585dd2ac31eb42a4555f8d6e127436e555d83b612dca5d555ba53a0694420555983561602a53c0c3294d555e1bd8cdeaaab1eb43dc86f0a9e7161c3b587c7038652241bd94f2875b07541d6555380da4b8c0fb5551809a00d4036954fa6560f22aa6c15f0efa15f2aa5c5a72a931f4c9fc5547a8260ea2aa2c1450eda0cdaaa1c7c70b0e1742aa0c7d3097a4a72a9fc7cf2a7554f61c283b0a983071c24a94c0aa77071c24d85d2aa731cf409182f4aa630c8ca98487990de21e2a9bc595181554d61139078aa6718841e655318faa4c3a89fcedf227e08ac833552f9f1a09dc83c40f381e63592a96c51b0b0154ae83a919b04ee3e22a94c6970f29549e09a854aa39f1daca194105a0fa473c8d44101820a04040dd552589ae150aa91c00f003202caa90c1d10b4e176aa8fc39902a606eaa8ec15306a1546e3d587770ef649b430553bf8d9a034c2434727a77e1c9aa8cd0691f0209a488654b7824652daa8bc33910ee2212a8ac0812a271a0c12f5511a63a0a42a07c1c9281d50ee3b9943aaa1f07149a587cd2636220c1d44141828e16340a054b5921a52d2a86c0bd037e1254a85d4892a1349cc06f54bd8f96071ca5e48239046037aa83c4d70a8d53f6a7e8159056d54160268206a9df1b34a775503853606cc18354fda5de53f415c47db8fb61772a80c68b04c153fe3b58790a7b74f6c0ba54fd8e2e15f2a7dc8bb1201053e0a78188a9f30a9c97b54f790ea4bdaa7ac1350a914d1e2c89346a9e74f643c7487190e2255aa19c7c7286553c61e183c10af553be06982a0a96f1cf417954758d6a201440588b5126a52da9d0c7c5037e1a5c04b93a0917351d445c54ed82461cf49db54eb8f561ebca74c57f29cf06b442054e5904205da9edc81f10f94d1e34b849f0f8e4d0c9ed89010f3e4d1a40dc5951035538e1279296a9c306b42bf4909922e2422a4bc46d08d618c4a4b8452a9bf07f418690e0a9bb052419b548586fe5212a6dc24d27db034c9f654d99006226aa6bc249009a1f9c427545b8216516aa6ac9171125534e0fd864f047553460e885be8bc3010c2f054a587325292a67d1f5200e145c8ec54cd835a03c2298c881028e1dac0cf85310ad1532e98b8176a9930fd421e54c791d623f2a62d269298705dc40f888aa98302f406f54bfa8d60f32a5ec6b5017a4e82a5dc7d72539521e0e58186a90b521c12683b103420694a4254b9920617429a0c7d92681520e0a2948282a3053c0a8802aa9070da4a4154b788da106c36e48238d5a208a45bc8eb116d52d649686daa967194c03293e4a9630f843278440a95f0f84236549d8d6e02ec45f88b5101a2174496949ca95b1adc05d88fb12024c6c3568931293b4d2ca4e80de9253200c49454ab916a11aaa54c7470f81529e35d846aa94b1ddc1a787138e261f02a51c1cf29431f641d8549f8d760a42a4ec2710db5526e32c9499922e20baa4bc873104d525601d809aa9271a2c131549189ae15f43d98546a91f02ec35b93a0a85b0dd4a16548d837e522435cc3690d71522e05d80dea91316543e385d0a90f09343d587af06a206b4a22530b920224c435688fb263602ec35b930b248a08940705485a88a1ed41a854838eda0ce2a40c68304b951fe05380eca513170c944547d8f9251ee934879128f324f4442547784820ce2a3ac8d90a7551ce3ed943c8ffb026c32c89170ff9502e0e4940aa7f74fec36d547189ae4d829edc7cb27b64d0aa37c04307b151b6184813aa8d720dc44d5469a4e6174aa33c0bb0482037c9a59465a6362012a31c0c308d951869ce80dea8bf1f64a1e545d8efa1602a1ec1d52879516e0a18174a8b31a843055457814a027c01554558b0215fc26b85b28e771cf4091853a8d731db40a283910b2a1f1c0e185b711f623f443a9317127a0ce419b817502ee1e443c7933500ea19dc38080f90d36247c946885f1056091c157873b0d722432a29c1d301d1514624f940aa80f1ad4a03544f817a11b420f86dca89b17cc15d544b81765126934941301bd511e06280f0a8831adca205445849a4a5aa21d2ef06a55106a0b943f926e1b6aa1ec321261d208641089549ef709dc7bd543b829a15aaa1cc263050d50de0d29435836604daa19d3db0ba150c63208212a85f18ac1eb542d8f9249a2a15c1d1253950a60aa857ea84f1ad4235542580ca0382a11c64b080d50860a3858f0ed615aaa0fd2dd0d3950760e58188a7eb1db496b86b7048224b498d887527ea0a42a0dc9350db950660af877d0afd1b7e1fa84870f72152236cc6df0f321b62a0bc1c1282b1f3493454139016222aa08c0c7252d503e3e79268a81b031c9f7540b8f9e49a4a04d2ff0ba1501e05e846aa80b24c436e54038d6a50061f1846c926f223449b53ff89664ff60ed929ca7f74fc42e953f983a217729fbc0c701d14fd60cb8338a7e717449f8c90312694fbe3619296a7db1b3494b53eb8d760a4a9cad3a927294fa67768ee30a163bd29f3c62707ad4f9607093e3a73a1b7240ec6ad10394f864678896a7bf1dac2b453dd925e1e42489c93d12254f6e3c893d9927a23f29ebd34327ab49cc07053d1844a41e21d9c397076520a64288828a7831f9c41353b7833e24429d0c0df0db64e764068936a7231b0424353878c3a4f029c1c6c10ddd4df61fa8548a6e7) (q (ReplayFast.packedGroup 6 0x3df61949093213642e485982f70676413c82e8a970c6609c4b084f7586520b8442887ed1e363dcc17b909721223dc419d90589ee70ca48298f71209a0cec8234f718cee09c49b74f6d81f658dc2f7860d1d123d8e37f80fb1ebb56c47ab86ff01f63d6e268852b080e42d4784c41f1a2d3a2607d82dd0456561241dc6ff01f60eec7448f091eb608ac0fb882d106a20cc464934f1256134c97592bb0e5a15840b1858f10753d6e1dd86ff1e123d6c7ae4f6185ee08527aec6ff01f6234c268852b080e3d9c20f8c9c9eb70eec37f8f0901f6205c9758f6c9e3718cca824f0985ba0b6c16a82bb057a3dc47b28f6305c20bdc19d8f5b1eba078c3198225009a19dc9bd4e899d120b2c16e8f609d133a241158f5e9d131bfc07d8117101e204495688c90fe620cc26889430a56101cb118f66907716c47d342cf8be618340168013059e3dcc744822b1076563c7c94edb8c62107c32c483b81f63dcc11595c31f2a3ec4ac2822b05ae0aec15e8f9d05c20bdc19d8f751efa18cc026826b040e591c0fa42cf81f617cc306802d00260eec16790d71e96078411595c323a63b6c8e28f0905ae0aec15e91f905c20bdc19d910b224a18cc0268075040e20ec3f04f09ab0a435a76dc22b005a563a167c5f30c1a00b400982cf1d8e32a4767c277058e0b5c7828f1b1e120af476783290676087c7d28eda9e130b4415d82f71e110b3e07d860d005a004c00783bb1f520b3c0f08277045607d441688351002018c7d7922d0866345a031c0770fba02640318d169f5f345c219841f2452593491042cf8be617bc7d490c101f60eec68b8a97083e42ec202840708de119c29590bd00ee19d422888b3115e205c00688cf009a134482a81170e0e0b3c8474fa98862345a167c46705760af417b832921320b3c852833b20c649bc93f90c108de42f27a3c2f70575252620f89489d0b17cc2f7802d0026003c7a38e85248203ec01686ff247e432c7d481e104ee0b747d7894709a620d44198561269e24ac95d92cf02c616c491c4faf85ba3d5eb1c88d29e8f41048218fc31d463d5c7a3852b080e4074296903a9e8f40ec7a384071a56107480e4fa58cee07d499d936e9e8f1bfc26292b71f4a4b3441688c909a203f47a34fa585923d1e15d8ff69d0b131474284070a564adc7d78fa51e8e490a7d7cf471f5d3e9607d8f4721aa3e94845d2ab25993e9616382bb23853d1e07d86ff09a2234c40b811705960b7415d908a9d0b3a147d290b72446489413b895e9d0b03ec2969655083a3d1c7a48ec31d0a1bfc0f0827709a2572c4a356558a5a1314b29cd2b2ca304ac2a2564f89ee13d482155278e96549ab26c5f10bde11bc202964b80321182431c04103f1213601e832b01f20924426928d10c620b415885e503f1592601080b2ac8f20ec4175645804202baa62c1c12989590e07c92aaac8303f438384d2ac7f18a4399563d8c525652b1dc68f050958e640b8116ac6f205449f5635803202bab19c013004202b2b18c3cf258a1a6ab17c399072e0e1c0538388ac5b008415b52c18a061bfc960562b8c020ae2b14c27703e94b2633b92c8ac4f158c2295625a5ba1a6ab11c41f2bf9195e03593810cad58863188656ac3f026c494893aac3b4a2c228561b909e2004acd56198e1a4e12b0bd32b0799585614582830d06098ab09c8a5104d584633d88292659212642483caac1f1fe4afe560d8bf21aaab05c5f90d455826abb88532489581e3409304ac0b225c380892b0e554ef628b93bcac0700f41139552ac0322644ae55ffa97e07daafec04f00d957ee15c82b70bf657e600d8216abef061414255f580ea0262af9c1f5106a22641e555f18fbe22444ad52e3809e4b8aaf7c68d011a098aaf6c95b11361fe403655eb80660b244a1490992121962af4d2e303e9579e3fb806cabcb19ec22855e38bf211829dcc0f90596573c9dc92eaabc303ec37f84d0ab9f184416595ceabbf0fc42f484d0abbb1344aedc8cf1145576630a949b12854b8e971806cabaf4b8c0fa55d58c224bf2ae9c5bd0186067aae8c89f0fc1563e07c82c72b1d573e38095b0ab9b20b43ef8948ab97234441a55c98fba1fc403655c78fce20d2ae2c64b00ba085aae1c03d05a2563aae0c6690eb556fe30d81f925ba24eaadec019015956eea5f81f8ab7318c41f555b78ada4c1aadac07b0cf6114aad9c077013556c6287872aab5f18b4ad74729906624ac39455af8a3e493aad6c6810d4556ae313924eab33566404c55a990ba255aad3c4af01e156961cc839d2b2152061cc839d2901568e08b93b90e55568638782b8ab3f0d6c645559d9252026aacdc075013556663ff8830ab2f210420455958e1a1ccaac9cb5b16b20d745b155918102096aac7c117255e250aac6c41f0c62013c1f8558b807a5612ac4c63f080d561e38380fd09a1561695581f6ab0707e4ac0c72b2aff24ac419557d8e021caaabdc1b5034e04daabcc7b10f761d6aabbc6b70db552ee25594baa72312bc9c8557586de2582ab9c3910eda2432641d573191a0d74641557386c60dbc66b557186ba048c39e82a706160bcc4b0886b110555be3e69449838a5122ab6d46b03e955ae0f581e9053955a63e8866b0de11c4e38b87128f231db43c854e380564ec4a715567807a07c22efc62d254512de3eb81db096e177aab2d2970542) (ReplayFast.packedGroup 6 0x140c37f80fb00c600b40f082dd0ca239dc95d880f255a232441984d3128e099413486ab0d061a0476b85631da939de3288063008605bc73d88291dae09a44af48298d0609f4355465185ba078428180fb005a19444a3826510524aec0b180971cee2cb273fc6830d4d39de098955d0b6520a637f806307ae203c46484d30ac204c42d894d10b51194616e85030dfe03ec32847638bf608521eac2d702da4ac40fc43d380c60f5c01684c507a610dc3b18f431e5613dc1ea4763898a140c3b188291e820f54794482985ba140c07d908a8ec7131475f8eb707ab14b473f43d381f600b41e9850307aa20a446589171d8a3b0c03183d7098a39dc3698ebb086a1d8c73fd6511a9939de76186110816354c37984351d6e18c432a48299d8a3b0c37f806307ae004400784d109a614ac3b185611d761b4c6a988291cfe1bbc3608e7708be3ae273fc7d70b5139de36086bf081235042348eb690533b1476087831aa91d8e21a8eb70a5a3afa1eac3d51de51946416883511924d3c2698763257513562fc821289971a3423143d58c3e0b742818e8887a7018c1eb8f4b1e920f4c1ea8f4287cf52640fa43d59e923d2c79986d309ee1bcc6a943d39d8e078430780fb081600b40098011086a3cac7a186310a5a13dc1e983eb08ce0f54767908a87ab0eec37d860109a211844678f2d0cea17b21e9c60f01f6229c4518837119e4b3426886fb1d9d018e021862d0c560f4c1ea862700c6003c0088013005a0f9c28184f72339026603b809887cf0f9cb27903a87cf0f9c75384f51d3d0f9e2f985f10c1a17bc1f38651099613547e39027045609dc23081f508ce20b441a87df118e3e4c810846f25b640ba26ac5f10c1a17bc41484d509ea408a54bc5a90b6625260aa858089ab118c230822b04ee07d441687df08ce3e4c2b088c909ea1bfc4a484d50a56101c80d4949845609dc0fa882d0fbe119c7c984f50016406c115827703ea20d440092d508de40a2265d0451f8a409437f822b0996118c230882d106a158423387df11921fdc7c9901f080e11bc295902d09aa10c406d800900d51946328904509ea40f2265c22b099657ac7fc46518ca23f1c414c4f51f81194633a8077045609dc0fa882d106a20c444e880112463dcc22992d50132026c34d869d08ce15842c580d702c61b4425e85b120550f9e7ac84f51ea90b3e33a86d30d35018e01680130022003c74282cf07ce3d3c0318d17086640f2265c1f504e609a48048fcf03cf0cec15e40638be617c430685ef03ce018c68b84331f81018e7d4822b04ee07d441687df105240bc031902708c211bc2338f932041018e115827703ea20c44918835100220b444e81e1077601dc33a80630ca2132c2294829845609dc0fa8831124620b40f083bb0dfe20a43288f091291194633a882b0d36194468b4949898a405c203883ba56e0aea414c6ff045609dc0fa882d11921f7c23184610ac2119c26984cd001214ac20389491fb1079e2f8860d0bde079c4168829045658a2414cfa91f8e3ef47da86ff01fa20a47dd846308c211bc2b084671f725904318841f009e232c44f83ee905301dc33a8d17083e3ee4202840708ce14ac228928309a1079e2f885ef077623244148fc71f6a1bfc0f380fd2c8213442b0852b08c6101c7dd8fb900ee013c3ee4829919217c430683bb03c208ac13b81f5106a20044148ffb01fa5904031856108c6409a414c60d113a3ea441482c91fe220ec7848fec907717bc202964d08ce3dcc7f748298dfe09dc115958103e90f9e2f985f10c1a0eec7528e8b1d4e39d413b86ff07ce4b34416883510664a34464880112561cb496187831d2e3a844148e932c82158423185b11d3a058cad94829857a0ca419d8f711d1d0f9e0f085f30c1a0b2416c82d31d263a5c74a82bb057a0bdc194833b1d1a3a3c319867710523dc2167c5f30be218342f7802d0026004400780fb059e1bfc41d8e7f1d8a39dc7ba8eb307ce234c464885112722a5c1658eaf057a0ca419d8f711d552a5e37f95b11d7d0f9e1dd84d109a614ac2b0840708c63adc75c863100ee19d468b8a9707ce4f0273fc6ff01f60eec0f082dd1eb63a1c7ae84d109a614ac2b0840708c639f473f86310cea158c2f68e83255a4b7c95d4f5d85ba3d727adc2dd0dfe3d6c7aec8c912721caa7adcf5b0dfe03ec268852b080e3ca42968f409eb70b74744c6ff01f64b344168835106623249a7892b09a64aecad892cf0ac2058c2d88f3c90771bfc07d85f30be218342f783bb10763a247ad81e105ba08ac0fb882d106a23249a7880109a64bac95d856102c605bc23185b12476489c13b80629eb71bfc07d860d0bde3d747b682cb1ec64d3c46892eb1eb53db62f78f6d119a22b47be4f938c62107c02783ee9efb3ea484285ef1a2e107c84084052c9a119c8418f7380ee19d42284f6d89a214ac2038f0921013d8e49f8f629ebb1bfc07d908d05963db449f8f5c9edb03ec9a792eb21993a2630685ef1d123db410c822d044a3dcc84b8f6120a53dce37f80fb0be617c430685ef1eea513415e8225045a3c247b94f7585b64b040b6893f269e4aea7b9c3bb1ee6213c46884d109a614ac2b0840708c63df27b9cf7305ee44fa7b6c5ef0c1a3a2437f80fb0be617c41dd8f6d05b60b5415d82bd1eea234c26884d30a56158420384631e12)))) (q (q (ReplayFast.packedGroup 6 0xb1c81050919fda0b748db508d843a575c033508ba712494410a50838e260af2831c5c5019206ea82ec6b5017a222c444880b117a24c4a2780e0a0b31b1430550558f6a2102827c0bb093e54249a150478f9e4ae2822c0bd092e1ad423647db83ba1f6a762c0411d894106040826085671f5415943af839e0eba81ec6b51d0940b60a3902ca077071c24a9542a05b070c0bb502b920e22349ac50298e020aba813c411279d409613f80aea04714b4ac3501f81f20b1c9cd50178e1a13b2804c70f1e8d3fe601e92b103ed3fde2f9801307b93fbe00083cc9f9f03e438092992b9d3f160f08947267625627c9cf93114a20d27e1c62d249d204611581f68fe71fcc4084fbb807a045a7d8c6010be61aaa7d7c0412bfd3ea6040825e9f4f1fe4453480f89f2203a7d2c04d2aa53e7617b82b89f2b18ac9514f7d85760d4a7b6c3b50a223ae4962935c9ec70bdc1074f5d809a4b927adc89b100657d276cc4691db13d6644e8f729e97185496c4f338c2a07d2796c68304c13c8e21383ca9e1f53641e54f098b2a358a77dc495017a071ca3480e09def159c2b293b68ac7158cb2048638c42218a76cc0510c720fba76bc1630b5d3b5695384529da719d42b1844c9d9f17bcb064ec5879e51ac4314eb984e24b22758d63911353abe19483889d571c3c15e4ea9808255b41e74e9d8186527a74bc16f170d3a566c685d09d1f155c449c8df11253a363e792fb01861aeca8841b7a54603a20d4c1b7035204da744c7cd0d6a071424b8e879b0e0ea2742c7cb093e4d0c6c6d3f10db936263e683a29b0f50144444a9d83921f3c3b5858706de55d4485d4790f1d219eaeb807090a3003c2f783da8ca30f0c98845ed85ba07da268c68108b90fa63be815f06a10f962f183cc87ab0a0405843d38f921daca3d42bf8cea1864b1842b383aa0c94987424b80ba508a111c7d10ec1080e07c87010596045c99c82b08403088c32c405380a63ab20f3c2f705660aea05fc6112b61014e77a83d3017e3a4402982dd09de00b484540539dea3a444af81e7005a02fc77a861f07a613bc74883d505ba014c031801104ca080430f88350d56219c3288f18840313bc40a41e7805a02fc77a83d31d22014c031801112be099413b82690c3e13bc1ea82dd0dfe205441a886503ce1aac1588867065209820f3cef71e0620a476941698ce21b0499b41218c823d82029c053017f03ec748405387a63bd42f686010ce61bfc1e884ef005a004c00783bb00a63a2c74e81e10c3e01dc090882d017e3a4c16c82d3057a0aec74b8e9506520cec17b8e8f1d1a09a49b781f52c22213c10087e6824317e433983bb119220ac3ee84d10a560fa474240bfa59a07e475282690d063a3a029c3d31dea17e437f84ef005a014c16580bf1eae048205fcef507a6014c16584ef005a422c77a895f04d23bcc3418ed080a702fc029861f05ba1bfc27789410e5502fe016805309de0b74b1c405380a602fc2f685f90ce61bfc1e884ef00c600b4009800f07763b1475c8eaf0d0601dc755812111a6232c46688d1102e214400688df115a05a47608ebf1dae079c41382031d620b5408b42038c0219cc15e82bb06520bdc12582031d51079e75f84ef0c223b0c0f385610226058c2ac85c70b5d079e6c48d8d0bf219cc22a8e871d763a8409d416980ee589a090c3d109de003c2688ed71d7d02fe0f081e51d8a1a0c75540538c0217e41e8802d0026003c26286171eea014c05f81e11d563abc759833b057e3afc95b8ed7153902fe30b86730dfe0eec09080bf10550486029802d0c2e3dd43008013105a03047558eaf03ce3aca060c277128d02fe029802d0c2e3dd42f685f90dfe0f44277800f0776232426984d10a56101c05f80c10fba0fa475b82dd2115030603b8efb1e1e3b54791833b07ca338205fc5b9113a0e4497b8773029a21f444080bf0fba01dc75c856b05ba05bc74440bf82420fa475b8f2305ba3a247b981690182067a029c02d0c2e3dd433986ff09de0eec0f28271017e014c41540bf84e201d40f2802d0c2e180433986ff07a213bc009800f105a251c05f8eae80a701d40f2928d26de014c12345ed8c0219cc37f83d109de00b4009800f0d021a342f68d871d163b1475580fb0c2e09c40f28075017f242c7674053877623243ee84d309a2048405f820307d24bdc43b80528bdb17b46c3c4ef0c3e003c009802d07a2361c37f86810d1a5604433d2cd03f209a476c45ed801e004c01684ef07a2361c34686810bf219cc37f83bb1d163b147558eaf01f6185c13881e500ea242c123828d1d7e3b5c26888d3119e219c00685ed055e080c17082171d513b5e295852d1dad242e2fc86730776213c93b88d10fce242c268852b07d23b5a6c3cd871d273a4c16482cb1d153a4e74982dd1d5d361e34686810c0217e437f83bb057a0aec19483991b0e3a2c7628eab01f60b540f280751ee23ac442782f711a21f9c75484d100a214ac76bc4071d6d361e34686890d0a1a0433981e105ba187c1698d871d4a3a3c74a8f7105ee49dc746890b0c664cdc7514ecfa6de0ca415e4ea18dd21a8c33f867d266d3a6e31f840487ab09cc1ea4e89a5624b32743c46708d2101475b4e85880e3a6a1e9c3d31d2139ee16c827303f1194619d826087a70f4c77a86511d5939de16d816d2575203e2b18d4e8ca3) (ReplayFast.packedGroup 6 0x2248ff56818c861022438c5bb10e148ae38782baa43b032424152158f6a09ec1a791fea3b70164b3c4f2f89b6151a793cf2f23b610c420b8f26a3b73cfc20c921c9e5f3cbc90a841f24553c2e8ed842708663c2a8edd1db08523c5a8ecd1f323b210ac78951ff8d0e098a85ed0bd23fe3cbab3fc643080151e60d1947896db0d5c1b6836f16d959560d19654acef1c3cb3b567d83d60a1a9b6d36d0c861102a61c48d15010e960e0836d29860e92b3cc7bf0f6a1ef43d79678acdf0d4c1c44a6b8d0a11824d5ca6b13560db450d55d380fe01f40dd433f8f7e1ef4b3795d3067d015e02b8404acf71a1c12f5679a712085aa66c1a1299959deb138526aceb341467e848d19e159ce0d68352ace307ac0f68a792a22294a655c587195559be343825cacdb1a5c658566b861208d2a81c1eb03d207b4a81414186da0502b34c1fd2a71599e3d787b92b81599645e888aacc718ec338566189362bf2b2fc1e9046d22e6061848d117150d6a1a9452874b07041b683a4acbb071c24a85d2a10b1644842565b89621bcab2cc5fb0c021b3ab2bc1a30a8d30862f0844496972d2c5a4835b18412d2e1b68357169559560d980f0ac9f13642a348218b2e2082b23c6871f514f6e9538369028a4f6ab1cc67d0d4d41663649058969b0dec5a65611864e5842b1bd6290c1558c626c81338a8e150c0998404ac530f0c1df8542ac4f07b41e187190c1558463d787b90cde1d82b06c129063e4b9a844c2cb211158260f581e9187d580e26c9360abff13642a155f583ae16faaf9c31b042d57ae1938222abaf03540dd4b01896a03b257ecb01091a2bf2ae1c5492b86150aae9c08504bd51d66b38d21091a352a9d1c5810356152a45cc123117120863c7882102e90cd63b68334a18318a43ad48b987c61cf445c508586de51d262bcc4b18ae3172438c76d10e1315e2468c569fe3124462b4135826a0c1a29cc1230a713ef69d185d09d8f3fc48608fbd05964212035c04f2b1a3e9c0354e939d263b1a438c3930e7a21c4a9c55cf834215f245cc8b908d9570e09784eaab6306ac18354098f9e502447650bb8f96174a810d0212175482643782f49e3f482478f558f8c625762ac2c041079d51a602794692c41539625693fca8f7032425493c490cf00cc43351ffa42a104c8ff51fda3fa07d2987c04103ed487e3d7943ca4170104af951fda8f620b27a0c325261d3ca60e08f0386ea2582752cea5058e3c0a790c14729ca53fa753cea71e823ca42078f209d4f3a9c8fe841d24153a9e2098429243d3a4e7498ea7058e3c12ac0c03d03e95596245929caaa70b7428b8ec490371f1c40d5545a7664c9c14d54d5880a033c14d5375a6ea53541e3553d80020f2aa9accb51626125465d552f80b2085285dd0bb1f720b2c8405529810602baa8dcd530d2e3552a8ac6971a4154460af8352aa0b017410950a780b2429aa7ac69718013b1e7498ec69e3f3cfc9308f1ea9c71ebc3dc8760a9b312a436750b5a76a0852825c2cb2095229600794d8907f20fc45292e8a14f0bf410a4eb5a16a429c75a840f1d6d429e20e8429214d536603f81790165534644394bd90de54e2a44c1d7253942d675f90ab082642d29a8cba1173a0f8c5d2453b87c614ea238c4710fd24d42a3dd28d12b151e60d980e8a8eb173c97f88eca8d34e04035530f83b24c3aa28c6cd097d513e01080aaa89b0614058544b820213b2a20c7af0f721d6a61fc0c7053530d661a836f06ae30fa61acc3506c63122a16c0c7039a03c2a11c081015d50166308c3906ba310aa01c1a1035a03a29a8c6cf26a211829fac03f0a2e1c049c353bd85964ef208cc1190017002c04d53f181f240a2846c0332119417624e905c909b0b0c4265391877258429bdd56b29c54d769b89564a6731ed4a8d532f891e51d2963c619258d1cae308872a9e4700ec7914f758c2e3dd28e7c587239d4c4601e958ea6131adcb0452fb85a2580a97bd52f23494bae3e29528a5cb125ca5e52df8f9a510296dc36727e94b660e2944a90370d8c40d51f98a1647e2859c63b2165413e0e3904e9d8b1884762502d8b1240b2408c61510214b5601c9628a04f184c8134fcf85963f3a060c1e1018139de01b8e76a59b00ec1e752c98c3224ea167c60f059d4b161ca95d2a587123ca0152c1838e514295dc395261148b6310922ca44f09c491352b98a3658f2958c7d9261d3d2e0198f4a9e37089478d52ab89524cba953c3692a894a660e0942ca4ff070ca44526b83ae4c52920c3b524d525660f28958928f07844a348ed8f9e23b291fc27f2a2948ee0649390a45b01041e55229870e0e340a98352a44f01d4911c677048d47ee214850d079947e630e84290799474e2b68462a38b1d2ca7a51c38c7618f43e051b98c4e4a8a892c1cf2a7943362d290cca217020403e9296a1ab1744a7d846ca19b135c59d4b398042004c073818101592c9e59c8d39164e12546934b3b82aa15f259ccb39093612446b94b399676123459c50cb80b6100a85ed0bd084a10648fd50bd9e4e103478f50b98356068c0c450b38cfa188c30550a58c86101284cc0570375425e84b8b330922351a84bc49b091a2caa849d0930936126459a5093966612746b25091845a54d2817c1cd018a06ea7fcc0f91ff13fc67f882c705ba46e27f8d02f05923fc2810d0910592)) (q (ReplayFast.packedGroup 6 0x7f4922555f8e821cfc305539d893a1f3447c939d2abd5d3e3cf878cae9b1ad424b86daaa8f0714aa3574b8252075c18f8138860b0c7c18257498e861d6aba3c7432e8b0fd49be81b3090d5d0e3348222aa8f551c070574189561b043eb86f6ae7f0fd4221573b8f965ceab9ec45909115cee0e3849f0ba55ce60118462ae6f150402d8406ae6b14741ef44e38e861522038c4e30b0101be038800100dd5cce3e984a50bb15cc635b80bb27515cbeb618eed233210ac8af56c3ad8610cc2138ee2acff1004b3f972d8c8e1f0282ecc8320b95cae8ce82c522615b9e9ad8188ac93092c15086cd2cfd56a60f482a2a55f0714a0a50178a52405c29151c9838a49a282eccfb06ae3392643c1c50f9a417493441f78b7a0e5435d95a90525044601e81f7255e0442622c6b7121930ee6228c8718520d5c61d4c8786d60d646434c45988a47246485249a4925b9cb245729991a3094620836f18a93236b948c8d06e63292b94c36b06f233ea02bc5fb00ad442688491612346145c7f157278bde17e43525725892e55bab4ec1ed024a04a4b4e518fa2c2463c2808fe2ae4706fc1be80971e415c86344845cae3f1ed43d586f0ae3b1eac3d9875aa4b349648a4571b8f6a1eac37a57199d3a529c45e885aae2f075cb8ac7d3253950fe3e6943f07455c4e335811b8fa21bda08ac11b000a0452ae3c67f266d07c6ae381f082e705bc0b98fd4ae2318ac3515121877e4482689c7cb0f8e344ab87c51710c53e367c68269223547ee01891fa9e47184c7914f75806e3dd2a5fc6e3297d434e31090d2ad8b1a3cb62564f8e8e593aaffc7472bfd518e35d9462a3f300d48fc48118066204296ac61b25a95c2e3e993feaa0b192ca824ef78b723bdaa59c30b2b4514c62dc85309d4303ec40a45c58c463a820b4c5c502d14ea624e94b2a6db5a8c9b652ed861e3342933c47521494486321860a9eb73d6c1e5427984f24482932d2652e02499c1348f8e8c7718ec3138670a49359247bcc50b0a1a3fa2422c231108a221a13cd24904f13d96342845c84f309e47b2826b1ef109e613b8278a4ab5c2c92a848d1a9140de97693a90a1a13cc81b570d8c461a9ab85d2551ac95c263da87b90a965c1e0d5857cab7723c444a53f3808256ea884d1091fd214447eb51098a2a144c8b350518dca03b2760cec120a208ac10e91088c8b19141084f7b8f964fcc36d4937926e5ac27b4cf6904d63dea7b4cf6904e24182b82cc41208e314ab81cbd7208e2fbab80d26504d6499a82dd701234909e6138827920b55c06779822b20f55bfea3c92e6ad5b074ca1a5415926e5052b55c1c903862cfaaf2d6ad1a3d24de49b96aaa06701ecaf24f4589ee142491a4ecd8a1e141c27a90329d833b34760821f1e8952fe3159638a1a301449e05051a1a20894828486390c6188402094beadfb4ea486792ed275213cc86356fb92be3ce2764c2271d915be607d850127355bde431946b24595bd630f91a8a487185492150d38c32184c86952118c2a186c3109210ade7191410956f1a352145c7f356ef8c665bb610f95d8a6af4d5c30f862122cd3bf637f87011df91cb6380872cadd700249cd56e9a22e09ac8cd56e7a33a145c7f05649a2ce457c2878fd69d974f447788ecb1d594f46b2493d120915926115821d21dd43ee77882291d59203e7ed8fe31fae203c7ef50a180265922765c22b043e3b22759d0a11e2e3acc10f8ecaa14343ec8508225209943ee10e822b21f55b9677996e39d5a09ac76856e19dda43acb6fc21d20e95b768b6915f08263bb285ed6dd21795b26b6496ddadba10bc2108ee2adbb3ba4214915aad935b248c156dba31209ac88a56d9a2da3bb420f9198adaf3bb48cc822521d55b563118670ada7446c8a8826720f15b46b688ee9230e10ac8ad56d1ada2108c2188ee2ada33bc42129162a0c75954a6680f120c6015a846c04d21195b3e776907504564662b66caa709322aaa74ac7cb1d295b2e5f48bef0b262d02b64ceed084a457ab63c61b03ed5b1630c9212ad7741c413b8f86a48f491cb5d52619e3e4984b61cef10852458ab60d6c120f1498621992611dc55b0688d826b23495afe887826b20d54446836826b2221491e923911d04ce41eab5ec26d24924472b5dd10d22a609ac8344d878f9a361ca0b56b98b12353ab5bc87b10b23a72890cf9b224209a485144e78202139ab5ac015004602cab59c7b90c8604ccb3f56b18f9a0ea2b57d15f20ea482e310920aad5b124c68a56ab8f9a1b6ab54d19722be45e4407918ca7f71f2c9fd56a783921f3c2e992ff281d5a9649b9414ad470efc1de8440ad430efc1de843ea907093c04f828690ff49fc43f9482ad3f541c2d7563789161bcab01d6032c6d1f8648b87e0ad3b0aec3039270811f06ac0d9808f24e147fe0eb831b24c51ef63df87bd0d0e098c8ff808503755a6e2d193f8961b2c342468b08964307ac1414b0796420dec583420780a2081ab4cc1a30bb90d861b0836316e9476678591d8ad2f08f417e8236ad2b06149fc56938cfa1a8ab48c1c90ba55a3e49e878aad1b0fd48e2568ba12e2c8ab44c49f1a0d5a1e3e390d495d32ba41b7837515c52ba6574836d16295a16ade8404a42b1294a4443b1850a0ec404081a124295a0e00a8023015956f600795bca9872aa4a618a94a7471ed43dc93a2a3ff) (q (ReplayFast.packedGroup 6 0x122cbf397df0f721ed423c95590a8d5f7e095848b2fce0ffc1df97e31a6e16dc2a387b30e8e5fa442084570c1600541ed8a8b2fbe122cbf38d370a8e5f8c22b83bf0b6e2a9c2ae57e9835a11ec2c057e78a8a150c0d987b9090d5c562dc85b70b7635fc3dc9360acaf5c543a19656ae735ce43054d578b7616e46ab57df80d65f7abf2c5b91a355f8e24597172fa95f8668d8b31093a3582befce6b084238eabeec50b1c755f562db97cf8b72357abe4c1b30a955efe24084830f6a06b42c054e18902120c3da94e0a9cf15e42bd87b529cd51760af945ca7474e8c24057a78eea1de430557338d822102b66c04f2f6e4f86aed83ec9b5b18749f04a9f8b7616dc6ac48c78116118a462c7b908f2152a31ed6cd1515157631e87470c1512860218083015901ae03586d3118e10b42de85b709422314471855c918f366c711806b0c2210c44638dea800716f42dc80029237141c71c47e3af3205bc45788f30b3501ae71186111a6e246cbdf8e2100d62a7c1ef85e1005a36946da8da31b060b74115850f0fc601b4004958a953f388c2778a9f0b0614646d697cd2fba5f226d6c4ef1b9e3984bdb88d32faa5f22559c0d100552a7e29284ef2f4e5f3446e87df2b720ef43278d3709162acc54f8dac95670ef402192a308862accb9984df09ba135cbe783f920b25e7401557cf8b7a16ec2db97711ae15ccebb89748956716f42dc8ab307ea135c55a4ab38b7a16ec2db8ab32e662b22bd3c3bd0c9e34dc2458db525462a7c221573faf4e5eda035c91b2f7e3884035864f1c465cfcbe784ef2f925f74be68e691bd6373c28c97c12b963982beec4ef11ba239c46488372f6e5f7428c8dd12f8237b2beecdcd2f8237a2be4c4ef1b363674be6851911ba5f246cc57cf8c9e246cbdf8e2100d65cfcbe7942eafb720dc47357d39b36143c6c257cf9c461e842dc81950b7616dc24597cf1ab235346ab93312f9634042d18b871aba0dd4a3e57cf8b7a16dc1fa97d31a8d5f2e6e8850f1cd15cfe1de8d371c4616f42dd848b0b062a7ca1794eb1a9a5cfc6a054eb8a0e14546e74a9f8b7a16e42dd85b70a4a5f2cbe78a9f1ab2350c6ab85d907ee1374a7597d98d02182abe7c5bd0b720fd426b8d44af9716e42dd97ce80d7193c69b8e230b7216ec245844307b60f5c01684ef00d65f64be585832f9e1492becc0532f6e5ea4bebc8d32fab37acbe8c8372f815f2e2dc85bb0b6e346468e8d1b09ae1684731406b8b7636146dd8dc70456036c03555cbab965edabdfc91b1c16388c30897beaf8700ecbcc88a907955e3e2de85b900f619ec22a57498b7a16e42dd85b71afe0fd46b94d37af8634dc313891b2e1739ac2178d9eab2f5e6cbc78598923710b42188d9a918f08ac36985bd0b6e1284463891b0cb936e62de85b72f3612846c0c8c1115534debe186270c56122c3798d369aeb1f44ba44d37af96388cbe197d10da636e431385ef0b7a16ec2db848b1a6e34f46c0973f1ae934de02185bb1a6e110ca20970b2e2a1f4c0d281d10eb602b4ade87430106565a69bcd372fa71f4cba457d18c5638822aec5bb0b6e1572be6c5bb0b6e15526dcc62b0b7a16dc6dc8df10da6128446288e30b7616dc2ae8deaaf1716f42db978a9b7318ac30697cd1b715f3e68c84d71a3536e66dc86d32f9e360c019822b2d8e20bc48b865caf9f0b746d157cd8c56183471085bd0b6e1b4c13b84a11182231c490891b0d36179c32a57cbaf86189c70e57c39c165f0c71157c991925edabe3c5bd0b6e1b4c25057c59d1e0f32be1c60d2f625efebdf8e18af830b74408400391421f7c4568891089e000c1e557bf8b7616dc2858e8f078d5e662de85b92f315ef628b82dd02295eee28585111cd15ee670d85998b7216dc2cc53e189fe0f349f097b78b7216ec37f84cc8847108c2108e6aaf6b38ec2168e36af6713d471b57b1af6238dc2178d90af6310942108d9aaf5f16e42dd84ff0dfe5ebc4ae45998f061662bd7d3e109995eb62ab804f11ba5eae3ef83ecaf5316ec2db84f70aae5e4cbd3c8c911b95e96aed9792af4756e4bd0c55d2f3f238c451579d80fa020c420579b8b7a16e433a844cab7316f42dd95b8af3301dc2275797807e14041e493e12f255e560b7859aaf2716e42dd80fb099d5e46227978f913a23babc6c74326c15e2e68f8d151a3a1f5c9c15789809e0fb2461c5bd0b6e230a03cd28d00f209240a487dcaf0f19d422957858b2a0dd496057838fa64e32bc0c7cb0ba15dfe24f8497196550260e49408ad175a2c68e84951a295df61cd87450f815dee39a87b905ea07ec15054598d3e5162bbcc6c32e255dde34186aaaeeb1f34b9844cb811a132abb9c4af018e4a7cbb6c05d2ed95dc60eb85daaedf198c32f860aac8b004cb225251802a008c0574feba4a2085a7dbcfb705ba0b247f5576d8c96101299dd33b03f154063a48548a0ff0d04a804fb79f6e0b2c83f575d8d864a7cbae829caed71c4c15c5769881e3b92ac1c61f2b05032e00c80cb042a4a7abb3c27b01611c4638a87110f815d96140944caec718ac1ed576181964a5abafc519285d5d760658260918748b446184a0aeb7190410a57598df204da1d9c3250765230e4618894aeaf1c2c38487c0aeab06fc1be809702ed5d4e0e2837324d150960e2849128494b863e892e0a7d7030c9f557518d76) (ReplayFast.packedGroup 6 0x16dc24588c1118a1ed4385848707ea2a9c1e0806b0b6e182c3168d76918b122c56484e1081a16dc46283f5090e5c2469ec4d71aa123162da806b1592231424588c108ae0f04270840d0b6e35e4305862d1a7a35426bcc4e1081a16dc00a85f715820f6c69e48c58e1a15f40d581af118a5d5a69ecac909c201ac2da85b70916135c2be81ab035e2314bab848707ea34f46bbc6250846347269ecac90916121c1fa88c108ae0f0427085b70c1634eebd88a8a9a6f5e9c30584570afd3356ab3803d2c852b262708a9e95671c2c3868b3a8ddf057c3be834e881b16dc2dd84e1081a3562274ce670a0238f2270c48b291110f63a1937c881b10f420697d488ff18a431286ee881b10340d29564887b10340d2848b253a10340dc85b500d611fcbab85b70916152c4618481078210f455384e1084110f6206847f0a962acc24588c30902115c3a4806b0b6e13a4316862508792ace23f848b081a152cbf388c38f6614fcbf4454b819206e40d985b509161f042a583bf07fe0fd403585b709162a9cbd386290c4a1bbc2bbd0931a39152e2a58577090111fe20681b30f7211fc2a443dd8c5a0f7400a860a91831b241ff8486881b01ac2068ac90f722304386936091831ee4b1486c509de01acae183f508f2230431683dd002a4482460c6c100d616e466a90590c521894461842311822acc69d4ac9881a01ac2da848b1082121c26e83f507fe2b22211c4232f692b2603584ef18fa2b2434785b909165f549fe92a12fc133562dc85b7091652245684c7d8c5a0f5a564c3c100d6230c31486812e71230e71e8e6d0a1a375222dc3c10c525f62206c48b081a210424383f509c2116a26ed7570e1a230a22dc48b090e0ffc1fa884108ae0f0403585b50b6e13a426e860b08b6230e38481b50a8d13762db84dd154e17660eb94ba89d30f04386856d0c16176455344e180d616dc245862d0c52189437784e109d238dc71d842d0da6522469e44e980d618b431484e10c4a16dc24584232f16347436985d91cd615b42798e6489c338f473684f30a0a399c2b68e70881b01ac2db848b09d213843168625118615b423c85d9081a10f468e4ab38da638ea270c06b091613a438687b92c521b1436484e10c15230e035862d0c4a2acc4608e311c6e38ec21686d31b71230621188c12f36394c6f286d31185230644e889111562304be3922d1bdd2ace03586291c4113a63dc97e70a8e11e482a44e18b6e122c27081a3253a2a9a270c6c10f7216dc9be84dd89162a9c5558a7f27fa12744c3445baf4e1f04420874708ae182a226c7af0f5a5d1220ac5fb0bfe0ffc210406b80d61f4c245948900d50fe633486f680d75f8c0358e230916105422683f908b613bcaac84e109ba0fd427483f52e16121433795050cde16ec2db8c7d181a4eb466a81fd1be5138671197e307f2116cb85844d09165efc22684150b7616dc1fa8d5888b70fe422684150b7616dc22d84dd07ea149c6bc44dd891610541fc843e88b70fe420a848b087e0f0c22684152fc634dc2dd85b709160fd41fb8ac91af2137482c860b08ae50dc42043f9889a1054bf18d370b7616dc24583bd08b635dc27083f507f22b246bc84df09ba0f44015905908b2033442044e1877a16ec2db84e1159235e426f84dd07a2146482c94e1090e116455944e189c2135c56084209aef116c20a840b00d6388c2de85bb1aee10dca758d9b1cc25b3472154eb8b7616dc20a806b08b6388c6bb8437081616f4a7588cb2f6e3664bd68e40a9d716ec2db841508b6102c46f85569aef102cbf7445b9c465f8c226845b082a01ac24597f3086e120424187b903664df454f445ba9d65f2c2b6845b0a1e140c730445b9b9e13d46e6444d882a5fb46bb84152fea10dc2de85b71a6e01acbf185bb1ae22adc55c97df08b635ac2058e230b725e9cbf884e10c1619ccbfb8e431b36393c02783ed114222b422657f78b7a16dc55c8ab71a6e16ec6b897e31c4601ac20a8d7708b635acbe985bd0b6e34dc03597e3082a16ec6b88ab7157235dc22d8d6b1c46143c2de85b715722adc69b85bb1ae25f8c03584151aee5f7c22d97f5086e102c9278da31b8e3724bcc804f25160fb2bfac5bd0b6e34dc03597e3082a16ec6b88ab7157235dc22d8d6b1c465fce735850f1ba55fc62c081ab0a8a10dc73584f51cc9116e205845aafbf35dc2de85b715722adc2dd8d71082a102cbf1806b1a6e5f7c6b5845b89ae0f4422d84372fdf39ac73297a91ba55fae0ac802aafbf5f8c0358e232fd639ac27a97df1cc95faebf18e232fbe5faabf6c5bb0b6e16f41fd8d70afd710546bb84370b7a16dc2dd96511ae15f7e2b697dda9d65f2ab85d70b0a16141c27a8e390ada38d2b85ce3709fe1444730856d1cd135de2de85b71c465f8cb858d6b1aee1c94659570b8b6e16f42dd8d7109ae149aaffc7430a8d5566bee8e6a88b7135caff95250a8a1ecc3a481ab0d52182c22d8580882b16f42db95591a525c2cbef8415085e364abefce430832366ab85c5b70b7a556469497df00d618fcb8557df8b6e16f4aac8d291a6e5f7c20255598b6e556468e4421a0b21204243845703665404305440d884238dc2068e42884310542108e2e9237246c71b5559953e5564bf184d71a6e0f5cbd85559aab22a7abefc00f07b65ec282ac1ab036641542c05559afc6))))) (q (q (q (ReplayFast.packedGroup 6 0xefc1e09816a553071c24f8f7a8a6f24442978537255215a2a13c3bf07821b042558480a05b0bfc10a481d903a40b2892c2b314e527fe34b89fe839f073ca9849c18faa44924dbc80b01c11ae693f881b0d7125364a685970b2a2b0a4a6c9b70b22270245bd427116e2532410c10f0e4a2082c12c5a329e1608e33796a2b0430da43c8581f8d9a0efc1e080d30911607630385f50e65481e917920709fe48f2c0dc3bf07865942c0cc3c30aa6153cbc68acab02f1b0424054f182aa53c2c0ac1c906ba473ac09d4c128ca3a7294ac0d3252948b62f785fb0cbe48b2c08c71509c9603ea378188a4c70c7c931580d901253baacfc1cb2a3d423e1ba8b6696db2d9c5b6959e9ff7165c5c54fb5a1262f92162c2c505b23fea162d08f1f8e0b147da508f85860b6c847569fad3e16cac05c71109d54f0e1c193c2862f0c5c1804fbd838616247de40ef819212bc07750158b2a070ca194bdb976240545ed58098d160d0413154fb88ce114280ad4fb28c512362468cba9f6f3edc80a58078cfa19fc3e0560b8b223002aebd5d32bad477e2f7960aa07f18848ef4ff5a07e3f041648ff4b00b4dc43058683252d504633e8683282155b6a778a6b0fd20a72a67c7d3285542162a69084a4230b442868fae825f04bcaff50d387120a2a857c70d09d542b690890d3215e183c85651df808255b41e6500b8f5a151a800d4cf23be4004285900aa3bf143428791deb00753bc3f458018c8e1d0c20457ff8fa21b12bfec5b30b5e15b429357fb807e0f2abfcc28b01020a12bfbc7ad0f721bda750c4f71d413ebe3108faeafeb1b04b4047618fa61d0c3b057f1818e0a82031c3d900c60f5abf7c0c90d8212bc42057ed838616242e857eb8c824f32bf4c68304fe4102b5ec78b125e1b5a9e6c1292a5d4dde9e68114a4970d54b5e93768e97492c83d82731f1d04d63a58134a16344e41638fe8a02b4054858561bac363dc2bf3c2552fbf1dec1a9487986c60a9ca7c8879296d0806319820089930134bef43bb809e0eec3ef87dd09925632bf1c31b2b895f860e984beafbf0884036578b8a365e2a26ac4632f961352becc6890ae6118abe7c6632abd5f2e26593ed08bd11ce043847308bd5c867d395fcac9b15ccb9055e3ac9a11bc1ed800f0022578c20257c98dfe560abe3c46f08094f86027841d0a5a4f8426757bf8c5a1ccabdac43b27cd5ec67a5822b25c55e2e38691b18ada13aa7fdcffb058e0b5c8d84ffba0160b047fd43058e8a0c12a09d41301b95d3e19083acae8f05141b481769e43163c79057458faa4eea2bbc5f10aed3c2e7858f1eab27062cad7818696cf564c5b6836116cd5c9631186e90d455c5628892cca0531d5c11a420590be078c38080f910561f741029028a95306a4bab45c38b8652a2b85c5f30d455c2624b94148b6b073c2da55a38dfe03ecad156cd8a3e590e31683de9cf7187c73d40e3839a062a06ec0dd0326038ab14c5090a0e3fa2a8bc7c9028e163ca6254c7817a5c922b5c5d1298e15aaa0bc35b282e0514a8b55a98f3a0cdaab3c2cb20f95596322937f0ded55660638c3f252e06ec365952ea97317bc2fd8732a1c31f2ca5c4edf8436087476f4ec99d924382a75c6b70f965cec24f8d8ca9cf1f2cb9d849f295953865398a6f005553263408462a94319ac37953fd8c0a17dc3554ced99da31841ae8c3899db0dcc1ac8ceca74707ac93289fca36b4df4b3e50159f6e46d41639014a6fb18142fb86a28c07180c2fa86a2a5ff17bc203529d83d656a2935c66b0fa20c743b0522da73e1bc2890c61b2c4a4b52033c03300cd434618781fd21c105ce33b869c82e305cc7a781711f0141565c28d550b2a354276dc6e9026138a60f190d09c4f1f2434b974f287d37ce07d85030dfe134a6dcc62b2b5935e602180ac9aef4a341234d3b8c2a08ac7a594991db52b260eb813695831f6437848d7ae764bfcb58458b8b164a1a462c0bb1045230e47588d691831cc4397860a8e130e7436587c08d8b4e7c37b463d8c7e1002035c48b2e2e01aa0aec15d2fd516d61c294a08aef1804399454b82564f1a26ec155283911f6add859a88471f7c1f5406b80d60f762de85b71a8d01ae035842309ba122c1ee854b089a10562db8d1c80d70f743d6854b2c52122c22684dd00d611f43d785b7082a16d431e860b08ae210406485768b6b1f441ee406b87ba5f54035830924d616d2035c3dd00d616d62dc85bb0b6e1f4c6bf406b89ba0f743d887af0f5601ac2dc85b50b6e122cba3874d0eaa34e4714842d1c4d176e0ed85da88fb11f42a5ca9f09bb1f4c1ee447d87ba01ac38684218f5a4d82206d7c9090d0f76035848b09c22b241ee870d0e12103421090550a8d1086035870d0b6a5c5426e440d80d60f743868ac90b6a122c26e84792fcd0f7656484e100d616dc24583dd0c5a189421194c91a390f762458ac908fa152c1ee84e1081a01ac2da85b708422b0426b851f2fce0fd469d454b87860f041df93a28843416420a84212f4e182c22b88410372230c3e0447d89c25f52211c06b0c5a108a1eec5b707ba1384be743dd95921384206806b0b6e122c23e94e729c20f0c38684d70a7e0fd41ff8ac11a5e0f742a5884087bb01ac362912107ba108e312842288fb2b24270840d0b6e23040d6847d0a961ecc69e857c9183115c56484e100d6) (ReplayFast.packedGroup 6 0x27fa0bbc3c10786517452b82a7143d05d6475856102ea57d45588029054a21ac4c48aad30561f140c98aa50ed605dc2dd85830a5e2a6c2d389b3037e051c29885368a5f15840ba95f5156200a4152886b13122ab4c1587c503262a943b585bb0a56160c27785b113424eb44d28a3d06aa1cf44899362832705dc2dd83c107865174c128a5713660e440a2876d037e4eb4a768a3c82ef02f405d93ae82eb158401482a51502153c2dd8583148e169c2d089b3154a2ac43e993ad2e2e051c3b58a3d09160e4c091873d02ee2624aae94e5155a2a54c1587c507c6243448787a91032220c4a588d9117614f496180fd0e0e064c0ba417782460e4c3b58147037e05dc54a981f284e284c55686b701761f142974177837e1cf409183930ed6051c2a785bb017a0f8c29887ef0fd6222c4a988db117e206429e846d01fa1c1c3cc8175a24a0dd479491ab02ea4cd40bb80372965291e54089518a9e2a6a475c38f224921ae1de83bf10d50b363999036827351742d74029b0362a8455882cd0272606c4a88a4711d604e4166981b12a2291c0148a1e948f291c4d98583039616945548aa52732061c3e3876b0e3a054c3c78a5729ee252a523caa906b7153454d40298c0e00a41ad82bb1467072c93149c595be28ac1b7908e92a32ac44a889b3134b5d145398a9b134260949c38a1f06de49724d0c725143d25462d389b291d75d14539836f134121ae259843e8ac3606c55042cdb0360b34550435b950e0b5c56242cd859a04e4475908e859b0b34c0d813906b616845588aa50ac21c7450f974503ae29cc9318a3d0cf30c2c4a844d3877e0f0c26945618b42058c987435b937a0d6c54d44d3a00614b4802435b8786134a166d81b02720f0c1668aa106b626f454d84d389a613cc802435b82c60f041e186792e8a29cc1ad856114b519e60b183c107861534ba28a7306b629942b0d45d0b55134e1de83c309ee14348eb42cdb036160c1e083c30ac20b345658ac728ba297c567876d254e1f1c1b4887512964e6438e878e859b15842778139077e0f0c5548551059a269426986790a5a3d9c16b8f508cf33dac16b8f5289a70ef41e186790a5a3dac2698fa08cf30ef41df8f9f1ece134e431837122490b36269816d0aa213bc3038029077a0efc33c852d150e3ee480682730c424fcc1b682cd057629cc18c8ffc8cf31544277816d0c0e00a41de83c3150e403c7df827310c60db416682bb14e60c647ff44d38aa2070c2778583077e0f0c4358077137a00ec1e48891113a23242299787089e17ac33c84d323ca11a4a198ab089a713bc29684d301f6400a4dec3bd077e0f0c8eb852d23a926961df83c31f2e14b47cc4955871e14c4445929891d70dd41b68a328a5f16e40cf8825122223ac29745618ac23b5a435c3bf07820f0c8f0852d23d904e6c0d8a1f303a0d5430380290bea21ac55f873312aa0aec18f813892ab2a1c56282dd210121b698b8885074105d60e0814702e921ae7f683091fe64eb4436832506aa29cc8438ac715b2291ca5b886b110623b47948ad30b4e26f2436ca1f1fda4e6438e8ff3275a0c241aa832514e626944a88acf10da52da4a8c583153a46ac4a8895510de2234a5b8f291596169c4dc49a58b06294454e91ab149625542d3888d1e522692436c58310da21ac49e888311da46ac56f85a7138a07041d051ab8ed61f243c7508787820f0ca2e85a507113fce303802924d53fb6303802907820f0c7f98fed05760af4a2e926303ae16ba7f6ca1f1fda2a82840c3bf078646f429691b69fe7287c1aa85830306169c2d293990e3a3fcc7f68acf15962b1c3e392630ed6290c3c7894b10ea53e452f838114e60c2c54e4ff38c0e00a493182ba9fdb0efc1e18a87158a0b448d5852d23592b161df83c3210e14b48404a87877e0f0c7f9852d1fd9263e1138fae8b5b025ca6241398b060efc1e083c32a4e04a455f81390342074c0eb81d50396263c5618a730b5a15449608581150e2b143349366b03b0ef41e1903709de6072b74d6e920e94c3e1de83c30a4e16c20d8c1b10f8149e6310930e856303f419582b124f24cb2b6fc15306953aa63108ea8a11f5d145394b6da11e2db29c3c6070bea4beeaa58732a4d70c7c15d411f823e127c98549cf8da2119c260495b8066186cb1281f48c071d1493544ffa0ea3bb41de83bf2dba457c8b6804f0c4213fc89e92fb1fc113fe27f8eed077a0efcb6e86031436256c4bcd131058e3f824adc60700520c6c15d4603803e17f44eb90752dbe08ac11390eb233244f47b08757226246741648a1a89ff0ef41df840b0882180c77684ff20e919b630c895a89ff0ef48af80350432007c2fe8227043a44f487584ff1ec244c227fc3c3231a1c1c1de915f0eae467427f82c9270d180e1df83bd088225e44e7866d0816180c55883bd22be41d48cd8697241560ae35b86b5275f284cc0f8a949b1b4b4c1e649cf877e0ef422089790cda2ab24e5c7b30f561d724bcc3bf077a1104b50897913de0acc5398d8d139e0c2c4e54d8dad425834ba58305097e607c9d749ef877e0ef44f0c669088125e6334864f13de0acc53989e112f260ac0e288d7094a27aa4f0c9ef14e61f342459829096627844f586b51b1a5a42c15c9e11d1225e2103c639040d5c063479700b0530efc1e084a9243914be2978568b04f)) (q (ReplayFast.packedGroup 6 0x2f40e381e903d655ac14d87b90d5e1ed40d681b32a062934b3587cf071e23b4a04888b0b0622f4236846b07c2111c2a4857f159a2b5439e81231ded09d650782ed04ea07b40f481eb2ad64d1414d87b52ce6299a539ca5703d207ac9a28aba84eb1f3c52b82752816503c1998a590f462ad42c38abc86672224498888b117a1ad464390450dba0f84327844314fd09d652b81eb06aa29cc52c827513f22c8414280910d1e4b9213ac1eb06664b94137827520c10cce0f5826d04e64182176ca51141e295c55b8a8d13d22a4456d86b50b7a07b40f481eb2c1255ac14d899515061ee43d787b5016e06b4a8183531492298c175943d14f50bae1c981ed03d207ac3e681c5225e4454873833106660bac17693b6952307a40f59344951b283c0f481eb268a2a32547c7c92ea52a365078a572c122a345478a83132e125455d4a8f83d202d2546ca0f2c1229440f48adb150602d2544c0bd2a8d2a0e5288a0f14ae2a245418994951329445078a57093e125c55b4a87a582502c541c49313152a062ca940a94e707b40f5834b069a06b43da929c94cb18242fb92fa859b07141664a5781a61b3494e4a51941e07a40f596092ad64d143d78a5727f24df45288a5facfa4e8a461c8c3250d295e507960903d207ac9a28a5689ff1cf427f4a5b9d9608dc4ed4a57ad064df48da93a294a307acafb9250949718142fb86a703d649449324a4783d60a14141868f01223c82521c68f2cf9243e334938285e756a417948d5a7fa49923d1c15f121d1e560e885a703111e4e3ca87970f2514ee1f188b511aa11b43d1853a8a6f14dca9f4a3d869e0d2c3458fa894770324ad34a2b802e4aac22292f90106010c9384a258dc61bacbab4a1fa0ea13dc8394a1b8c66185410f8658942b188430990788fcb00fc3f24a13996e127c58749ff93fe3f9a505cfe12c523f8a4ffd1a521e241ec89b821f262127be24f8afe93d700fc07d87e58fca0f324f2cd2d19c634c46958879199927860d993c692171f2448583a293bf0f6c85e8a7e93af1f3caa349c586de2e3a4ded2611d9627524dccecb13b526ce7658be49357496c8aa49a5802e1ddc3bd976e8e0f3bf478287071e75268631c8e2893130b24ac149858a1613d490144f18a0e1414278920482e305c49d549518d82046a4a6c369192d244e0e181c1037e2c7a487c1ed03d61df41a948eb838206fc4c148db92fe260c4be8999130255c44c848bb8b6615ea45cc7cd1d0d224e31186a290d7005c397873126b9206630e83cc8fdf127ca474239864608e233cc7d12791181e35d88b88c071f447a045fd8fa257021e0c7cf0781131e39e84c68b9f02f424a93d52cb9162e04b82411eed157e76f8ec88a6f49cc47c4531806a57b227fc4c71186162a263c4c70a71134e24f86da87871f1c1b985cf27b253fa1e0d02b2d210ef636086f0874b071ca73435b86d24e9200bc01709fd007eb4788fc802f606c00b83bd0786148c00f835b002e5e0c5618adf129a0e921dfc30d2cd10d6e00b83c3077a148c1ad8017077a0f0c1df8523157d0efe00b83bf2f062b2a1dfc01f1372164c1d2c017077a0f0c014d24d202613dc901401f8052005caa4801f0a62608c56594f1158e2afc2c28a3314862794512830d074a0c9453996a10916411a1d2c017077a0f0c8e884f32395007e00b9549005253c454d8017077a0f0c2a6854f15a628ac54684c7304627ac00f831f224a0c448e391d0803f27ac00b801f0bfa0f0c10a83a5218a441410e8f36874b0ef41e185052152440410e8f1c859b1ad4b844029802e0ef41e18522804b13c48074017b0360b341d28aa100520efc29b8a8d30322b0c51582b314e6005c0c2855f0b4a4e645258adf138a2b4c38e8679137a134c20782c72135005e0148025002e0f0405645f5864e08e6335823887830b341d28537151a606c55083bf078248ec55c83e3077a455c2148ee48a6f0f04166981b074a2a842a882b314e614dc2fa848b304e530a29bca1b0a6e0c4430189d68beb160c53987cf03921744483888d143655d454843c1b0360e9455080290122160c2fa8551151e181c4c291250fde0efc1e0848b0926487454147ef8b060e7ca0590471356157c29b4607a09e4d0c5058901303e1ab4a608a828beb0b3455443a5859a2aa44f78aad30362a842a68029004a005c54d982313be17d40b180ad30522a5424983a48beb287c4d98ab1030a157c2d29745273228f45528a730e3a0c3c54e43a58f96160c2fa96a12d46039432782b3074a29cc36e81c921c224d22fac583004a005c05681852e8a29cc2b0d46d208d0e96c14801f0bfa1abc35a86b7142a608cb06821505410b3616695f5150200a4166955d074a009400b85a701590e96c0d895115410b3630385f5077a0f0c55683a50b4e0b3454d43a58fa6606c55080290122160c0128017015a26cc9ff8a810a9e0accb068a9b14e628f42d087cd154a287c0a3830b0749157e0c0926285631c1c158453d83964d4c0c3453794360c2c51d4531957e6064544452f8972130c06484888327157c44983c882ef0c9c09d41758f9a1b72014c1750ac216ec01482a5155215342a88a9b15024eb451e873d077a0efc0bb89e1155905de5548ab10f8e0a949d68a3d0726160cc158177154a16bc3b581cb121a287c9cc894b054e1c743c58a572786) (q (ReplayFast.packedGroup 6 0x3dae33286610c153d9e2c797229ecb025ca244f5382a206227a8c08d0d1a097a7a2c0df0f3252ac4024f4181a200aa79bc3712815265e3b689969e53072c0d581871e4302740518db0909b1694426456b828e070c2b54f1d893e071c9eb4f0581024092395c6810c5618fc21b83db001e004420384630aba397c95e8db883e7187c16982290e5655fc0f940018002002408b4efdac260fba1a1c34307113bde982945c83e307840f84edf8b4217740d19506907f20fc1034ed78e1a14749c2491d806a5c84ac6465d80de1fe448e865b8cba178c32d48c3806201b2321c6432e59131e46184c6802f005cbff4ec9802e6012743c017245939ee00b97ce9183005c4604d37802e34da72fc0172f4d157600b855c82bb005c0ae46c5802e1b120a8c01702a1397600b955e9cb7005cbb74e59802e5162047c017011d395e00b90589c97005c8594e33802e4dea715c01726b9389600b93709c2b005c99c4dff802e515a6f3c017273d372e00b9300831f005c0c7412d802e04b26d8c01724e11aa600b86a88057005c015460b802e182a226c4a5089a4852179c887110621bc43a82f29b2f1fa4be58f652ec11c5638a856f09d9344e00b874d0d162302643d56720c92db60f48b218eae3b2a4c4c03d0e031c044c44b1f83da07a416e904a921f1f444874ae18f6a1bda0d8c1af03612a162f98a84930b141c4c241758d6e05d256fc39f16d90b161aa82c495b355eca5448d78392235a56ad0972d152b4e25a9772959f0714bba4971817a5092303c5510c0d1d1e3a38970959b1f3cb484acb807239ea563c61d2e2905660e296b080e305640384ac58f9e344a561c4352bc52afe0358dca957701ac70a4ab980d638ca55ac06b1b2d2ac60358e5c955b01ac72d4aa980d63892552c06b1bfd2a8e0358de6954301ac6d84a9b80d6397a54cc06b1c952a560358e56952301ac72c4a8d802e0a3413a93b0950b17ecb3b433f8d0e0cfa537c40b2cc125c62fd963091ab07949c848738a1e3d121b0c35706c105060e081408f2319acaf5478da7da551225bc609004e4e149ca8a8481df03bc24581cd0443595409b40ef8e0a07a40778185096e3b2c3c6855f2092419c1108eac8f1b1d5c92485291531114eb6d907081df03bc13281eb11a903be54689fd039a1c141c280a7070659f4077868f08a512de2fb81e9002a0f6c25a80b488a71c141aa827503be2abc5378a1d14aa25c454987c906221db42de86bb0746222c4418885117a4c6cab9893d294e4fac74e86370f221e3433d807b0b061c8c38f84b7104e2a9c439981508a52a36245947f13f92a0e0f4830494e703244204a67838a2014356931b111249143cc83a894af3ddc1338f5e94a3122cb8b42ef90b621640cf82ef0f51214ea07931d0525134e35b87cb2696214c26947058e0a09940f593fd248d293e5288595149d29464dd8587137d293e2c78ad0948f1d943b5876d2ce1090e19b8243067129163eb94888e0b1c14520c1e9064e08d251fc7d725e5279e0358e2a8e0b5d1438289e714fa294c51f8363143128feba28a3f13a5279e4ed870513ce28fe0f488eda1c623b48344a0f82aa1694a0e49e7955e0d7452a49a3aa121742426c1550396062a382c70513e2283c52781ed03d60d2c0a989c304ea07f4ba28a7d03d2438c1b68a2e8e0b07b40f5834b02a65d14382884d13520dbc4cf484d84ea5d140f681eb0696054c38289e7141e268c0fe87a306ea27ec53c858f14820a0c3d181e9109a43b42fb86050d4616bcaae9682909b1e8c0f681e903d6414c87b90dd147e440c33d807b109a3f2a520d74506ea27ec0f5963a947f005c30485f70c0a17fcb9c49a3946e0dd44d149e793a60dd44cd4705ae8a09d43828a3f03fa279c4e3470583da07ac1a58153069a1d9450787a3146e27dc52289a30382163c3824a3f83d241340f690f503d6436c1a58153069a1d943d183292e8a28fc4f38a41061a0b2487c90ff0eae3aca4f3c1ed03d60d2c0a987a313a6279c4cd87c90382291a382d5170e0a51f2520c1ed03d60d2c0a9899f03d607b41a687652e8a29045288a6f038251f2528c7a31487163c5514a4183d25d1419487a303da07ac1a687650696054c86d90f5209a58ec51fc9fb138e28144ce830f0b1e0704a8b890b07a600e4164861f26763dc2507c1ed03d207ac1a6834b0f6656c24cbc14510411c16347809105110c5e0f681e9062d090e121870491db087477048db8122290a13aca0f03d207ac61f82748a9304ac271446b83d23b2a195c7cb0d6a4f8ca6042ed8a66264213ac275141e295c5288a91097d09d650782ed04ea58245418a73092a2a444cb427585da2a34507827503da07a40f596092ad60a6c4bb87b90f5e1ed40d681b32a060d4ca1e8983039225fc195899912fa236c18594090b0e16444c6950713250cae4c1898106ba266213aca8d141e07b40f481eb2ad60a6c3dc87b5035a540c1a9827513a2273419589c885d71a949324275941e09d4ab587b92a061ebc175943d146d0cce2a48a4085d7283cab581e903d609d417581ed0f6a0a6c0d6835314a62864195c2a7225d0bae90f956a84eb0bb42db8a8d141e295c0f481eb0f9e09d4235832b281e0cccab5829b0f721abc05b950305d628fa195c27503da07ac897832b222911ae5398a9113da11ac1ae8ae088d7) (ReplayFast.packedGroup 6 0xf4c93488b70d2a222c4418881117a4c6c48693df28c63a7431a8134821b1e8c5218329004e00740118015021a538209ac70311a9043613a80bb0f8a1adc382835503be4abcab791c90d22024c04a888b1106207c40588bd2636516c47c934b052601349b7884f0fce0edc8228972801b0aa4006813502960644553826504ea02ec3828355038e08e4103810d06fe285c52c8a690d76165493f968711f623f498d88b5262e529ca2d950d27d6024c04a896d04ea077c02887e7109e4cb474e410d838e16dc13a80bb0e0a0d541ca896f14ea294c35d87a314f229f437e81470b1249fc3e38a47021a473a103c70506aa502c2ca8589040d08e63828355134e1e8c1bf89c31352293ca054191829604d400682a904ea06445038a63137e025c3d181bf29162b4456e8807028e293c0fbd3172ea90646011800d002a02ac0a581350e0a0d540f581c7032226744d387a31376270cb8091ce8323071c13a819103ee025ca4586ad120249fc103ca690f462b5a0fbc9f90f4628120c8c1c70b6e09d405d870506aa0e540a38589032228044b486bb141227cc93f87c7239e1dac086d68729e623ec2b58fbd0cea2434391810c8323071c382835504ea025c40e948a829704d400682a90e0a0d5413a839512ea262c4b289951302070c2de80c30d761e8c4c981470b1205244bd899912fa49fc3e391cf0ed65a1ca7988fb0ad63ef434c8693121a043638f8b1f0896043408586351c5105263d189930b12051c382835506fe260c4cc897d0f9e5024a7982d51f7904d600682a9026a25d40a48994826b04d40068aab004600540fb8239073e267c0a586ad120226bc93f8aae8297071c13a80bb04ca038410381910296206c557420783d2081a11cc329001a0e243824207a7a21ba405a41f785522a9a0c8c9a928be266a0a5c1df145e25aca46414992fa206c4cc4135826a0034154870506aa09d44ba898b132a25ec0e1814504825c6474e844710b6215448188bd258a21dca3194770f2e1d943b985d10ba6264c2c185930a6a15e44c684d7132104d600682a904ea04d455b8a07137e09040df80971d3a5194a4541358046003400a80ab026a09d40f589b50b16280209ac9fd04ea0904c098097135d0036557870502960e041c28aab055209d41aa8191001a2adc5038a631452090474e885510ee0cd41538317149100363828381070a058c13a81ed03d2003450b89f90292297409a8a35047227440fe81ef209105263828381070a058c0068a590c12009c01186050a5607dc0a487650ed629842309429129216949c241f78e7a0c5c51a414984ea1aec3e381c70b6e0e544868957122223ec402885d117a40ecb2e94c126e600bc103400d95261db43e385b704ea0e540f681e90d76003442d89111d3a09040a48a03026a27dcba88239138d052639e831713ed003613a86bb0eda1f1c0e385b701760e54481880b117a40ecb2e94c126e6529ca31802f009e107400681490a66255c42e820682934ba41f8863503ed00361dc80770e0a0d5413a81df114e2284401800d115a026c0a495b52d6e51da0c8c70506aa09d41ca81ed03d2262c4ca897b130225f42de86bb0f8e1db41208e9d10b6215442c8903117a21dc3d49463066a51dc153819112fe174c09a82ec82972aac154870506aa09d40a5898b132a260c2de86bb0f9e5a9ca07940b1116220c2c188bd294e518c22389990b22161c4c6899302aa1e8c2bd898109ae0bb4ab9414b85de29f456e8abd04ea1c141aa87cf25b2503c445880b11f200bc441931b117a502cb5381630d76529ca318e9d27d601dc0a58565040f0cc4103414b883a013c1dc870506aa503c44688830f9e071c2db827501760e540ef89570a664ba445388a1001a22b4ada814b0fd604749e342ef85de2a9c3f68a83146d1fb63e381630e0a0d5413a940f28164b6444588830b0e202c45e931b11f22a4c103c02f012209d40f481eb294e518c74e93eb00f656d445987ed1006081c04d93d1016a1ba493242ef8e0a0d5413a82ef14f62adc3e491c911064c6cba88a1913d10bbe13a870506aa1f1c17796a7281e502c96c888b1106161c40588bd263623e40178a930663529ca318e9d2ea21074ada960f11650bbe0e3870506aa09d453a82ef14a60e0c3d189fb14f2550c8e788fb12024c6c3568e9d04e25302177c2750d76291c3e381c70b6e02ec1ca81ed03d207ac50c89d303fa5d4486c90df06620bba50cc66b2cbd267e056967c85530aa452d41f181f207c237ec2750d7616f44cf81bf145e1c141aa8395071a0e2450c826506521e8c3e49299144e222c44188850ed6163c1e98881117a4c6c486893d0f1e185ca1094631d3a18d437e88d494b75c5cb41860503d2297cb928a5a94cb08dc4e342a99f962aac4c3870514ca0e1430281e9055228647f9967d1fda3ff4b9282369ffb07b47634fed8c0a07a44e98fed1d953fce3eb96950e090aa61548aae9fdb5c9405a42a984ea1c141aa87c925b247244458883101622f498d887511f200bc5498705070609940b1835504ea077ca5394631d3a4fac1dc807b0cf6014452a8a1d2b361db43fd80790fba0aa419b4fcba4a24ff49d14fb9a5b626027d0c2752916519c4058a69126a4b5a7cfcdb1026d3e663128732993f327c650854d19393e5eb1f875b1cb65c327bbc05b2131)))) (q (q (ReplayFast.packedGroup 6 0x90605e949e84731c942cb878e840f1cf429c414b8a5a03ec2ab88dd0fbe2324aef4149a5de5172086ccab1959037e44489310f8a1adc24f97852aee043436e400d801a2872011c0972a15003600680df0d821f4401180ab894e0fe2011c149015607b49d68023040e052c4ed827503fa019451c414b84ea25dc0fe897e8293286406f41358ff6566a06fc0df015609d40f693ad12fe008c09a81fd02920c9c4bb4135804607b409a40df9482037a09ac2e322720b4c83240df81560acc01181ed275a09d409a848b2e2e037c0fe814b149904d613a80bb0e0a0d5412081fd146e29340e282390d6e04d4a8789372ade09c44fb424184ea02ec382835513a627b40e282390d6e04d4a8789372ade09c44e3402383da07a4011423986220c2c4e6420783da3a4a0a4c1ed2282419c16491268157081c15981ed03d2276c235875701560c040a48a36815711ac3ab80aa840f07a4814823683bf118c24441dd8fa6556a0a5c49f1491052613a81e929bd037e4f68977093e27a2055c1e90abe0c448334023a1be412416490f2801b008c5558987001a02ac4c3800d15261244afa8a7e81572a4c24a8aa6804700344c384971525003613a800d004602ac0a4814b038e02ec3e586b7117e22d4a4e885d101a23ec496934b0526038406f973b2aee1b74026802f0cee183c21982250d3a579c493414b801a02ac0a48abd0046071c13a87cb0b6e1adca039045029609040ee8f7b27f615942b3823883bb09d4154844908960ee405d81df03ba4d0c78e904f207a23ec017804f0c1e18c4474869d25a2247c3b78079077615a20eec2750552071c2c485650ace081ca6081dd0d5a240485d42078772071c13a80bb0f9616dc35b870506aa0e5410394eb2176173c30788fb261600bc027931b10ea2434b0d82430525081e1f087cb0b6e09d435b839503da07a417586dd252224d449687350a664b1498d811d040e0a4a175c64f0c1e18c420d846b12764a1449042a98896071c05d87cb0d6e4d2cc09885b2636240c405892d2fda0384abb86dd005e183cb0f4241804605240e3800d0f96171c2db86d104ea07ac1d294ad0ba215942b381dd012208e425f8f6884730f8413a86b7072a07b40f493090db652d449a87350a664b1408e820785e20c1c19941dd838e09d405d87cb0b6e1adc1ca94c10656208c402932f0c9e14d498d890d08d60a4c178883e8297052400680ab157a4114a03802304ea02ec3e586b70296216c49a934b052655dc36e86330c9e183cada816711560e9448b841b08d619620b3c17324fa56d20a5c275157a071c05d880b01be03843e589030ba25cec2db8395280e411403b841d029614d42a6819f02ce167c477889d2f0e56d4269414b81761adc0a5892d26364d2c14995b525164ba20a5c6b72aee1b74bc3928b2b1905264cc80ab801a008c3e585b704ea1adc3828355072a02ac4c58149150e5a9ca0781c9282a16442c387811116220c4c68993121a22f439a946307c214cca928990829309d44c1814b12ea49fc480893125ae25ec0a4897d10362602055c00d00461f2c13a86b70e0a0d5405d81c70156077436d93fb0fde473c49a892d101622f498d80e1005e0acc13a8a7515060cc451b41dd83ba1a5c34782750b2a413c04886b71d0a193c0e387cb24fe4c2c0f4967d14c9077634b82750d6e02ec3e581dd040e506c13a80bb0d6e071c103885b05264d2c34886950d2e1f2c2db81e90c9e090445f880d01c2037c112804d047208dc4b3424184ea02ec35b820710b60a4c9a586910d2a1a5c3e585b7072a077ca039045077201ec0288241044a107c11c94c1209e20142c38781121a525c39c8737107d090613a885b2696501c82280bb0d6e0a4c319864f0d2a071c3e585cf1e3a106c2c3846b2b6a4a14455423990fa1c141aa8275072a077c01782252c36566c3b687fb122201e412142078d221a5c0e38903101622f4aa180e101be00bca0380771da9077638289b514ea0e14500410d8d2a1a5c35b81c70176222c441890310164c6cb9d80e101be4d2c149802f0866089403a86330ff902ae13a800d0d6e008c05d87cb0b6e1c141aa83952f0a4abcab78a872d4e503c42986970d2a1e04445888311122434405931b126218dc47c934b02ea00bc219822500ea1ff2011c00d004604340558987004e007400a813529c1043600689fd0da2292a055c00d021a1c140558385070227f413a8aaf25b62952055c6d101565a0c8da40ab8da217dc011860503d6005405582eb1339052e3828275070a0e047dc897a821b09d400686b7021a052c4c589951302030c4cc87c5040e09d40ee897d062e25fc15392a710f654c442c92bb12ed081e0a28275018616f4382835503da07a4475898324d2222c44192c5263655cc08e82930e6a0bc4183897e8297043400681bf0296025c7d0414b829627f209ac27501761adc38283550269052e159814a83233fa47e882c91f65052e013801d00460054a708705001a0d5413a80bb0d6e04d695788db2add0436557810d12fa04340b18275001a1adc05d93a113fa1c141bf86fd1441043600687a304ea1adc086813501764e844fe41358f8a1c141aa8275132625ec3b5858f0d2e4f7496b410d801a1f143d1832904ea1adc3828355072a09941bf88eb021a262c4c989830b7a030c0a3876b0b1e) (q (ReplayFast.packedGroup 6 0xddc1bc8b7484db546452b827304da415a3a5c74b20d23e0413b915292f719fc35549778cd625ce193823c88a70994b2a94cd0f7e25ec4bb971b08a625cc37a8a5b0d7a269c85e93051a2a11a4889917d04d641ba806c6130c1e4592802c03f1f65400e30d96f49fff26047db84291d253ff63898e5a9feb07549584ff38c461aaa7f6c1b30df20a827f5c7d10ea2261c1c34fcb84c25d7432080ca9f7b0cec15c860120813ee6a1b929e9f572bf43b996fe9ed71dec3bb8f6a9f4b5ad44c3838a9f43187431096c521ad3dde04184889eeb3ea42294f698c7e5402788c3990e6e1d2639c87489e131ddc1a94ed59cba1d6a758c6291c5321b43524b1f8d162c7a70ac77d2a21344e436877e999739742fe4cb58c5222dc3994cab8d7a2304b334c878352102258fc34104b92c5e3889384961b08f411b97e308812bf60d381b901d12b863d58ae095bb06a42034ad792ca083a568d5f905752af66d880e701ca06ea55bc4b30bb5044630a8110955f015410a4a93a9de12fa0a8c0a302a12936146827502f2028c5264a8790121102541c7ed1d95017e093805e94ff1b0c1468275073a1f4472e873694fb1e0410a4a7b8cfe1d263bb860a8b87170c3a4860a94f316545af43c38b0e0f0a4c0cff5130242248674a758c020982537c5171f5529a624a8cfc94cf110422284a727652996315882894c71f5c25886f694c30e74321932694bf1c4452ec1012709296e32184048d8f0a3413a86cb0d8e2304a204a598d121cda42ac74f0eaa1cda14ac28d04ea0a5412b885494ab4c7c5884a5381123cb2526c39d1b6225aa3dfc1a7037203c23d8c7b10f7e1bc220cc6a92195105e20c8f17082e3c4220cca4d23d610648f74a4d949a105e20b84311e19293e04b8b6e949b107c8f14a4ba9c655a2524c86d0d5528f60408a3d04b5291e324902c94874ecc2204151842a054409681ba945f06b40d2818a940b28bc5028b6e945f0dcc1b88b808167010c361910b145e02ca520c18102f606ea3cbc705018e1e5c76440b3815e50b405947978d865034a6687972fd1165e28691fb0fca226c00485969427284c65c4a39a7da12fa232c0810d1a4de477b8464946f107ca344a3591624f12517cf95096a2862514c517144f0b747d74a2583964a22510c62b0d550ad615a860a90ab36c442a4a1d891212fa50cc043015d28063828a00942f074c8314563a506158a504c0432845281ea54860a940b0df467d4a0385ee571232bc04d0c66195a500ce1506a127f63e894e30ded27ee3c0821693f3203405749f784461d7c3148e5c93e718a435549db8f5202ca4e6c7830f1245524d4c9a9190d0b56316851d2b290b4616882d520f926d61689070902736c4409499d933a26d24e1d6bb231104660b78119106926fe72f8578823300dc9a78801023126ee8a68f89233a466c7ba918c933b26ec4ce8c4c937729bc2488c62936b2bf458149a985ba42c24d3d11122e5267e83b911904d646824cec49518a517b630f803d0bd9266e01c809893335e7c2aa499591c615524c9c2770cea44824c8cb0d1621124e38982ba891b124c4c8848f091926462498cb5093232ca422c8450751263658b84951995262e4b78970930f0e644d2873692f325e483a4651a67a506432843bb8a5a03ec37f95dd0775260e16b82d91fd126067fa82dd058e4702249cca31936124c650497f8d82598a4bec51d18f925ee3f3952292ef25d437991b901d925d67ca80ec92e712bc950496f861e07f453343c189360f024b6c39b025206ea4b5c1d3018e06ea4b4c33b2679259e2d095070f5a17724b2c05900aa06ea38cc1070e323d1a4a4c42b04563eba49dc61124e924d6310901e925b18749e7490585964fc2425c517120a212c40c4921817a1ad49d448eb91d6312a488c2dd2e1d23aea8a8d1e91b741f48d3822b1de9235628f97b4835306a47bb46438352190a395c1a90e5522de0d48a24915706a4689487b83525daa43bc1a92bad21b60d4980690b306a4c0548558352567a41fc1a92ab11c260d4870889cf06a4273481d8352420a406c1a92ba51c460d487108ffb06a4b3f47fb83523faa3f9c1a92b8d1fbe0d4977c8fdb06a484547e7835240ba3e0c1a9238517160d485c48e2706a438947a98352547a080c1a902011e5e0d494a4853306a414c478183524e223b9c1a9266d1d360d4874c8edf06a495e473983524bd239bc1a90f8106ee0d481ba8e5b424487d414183820db443681408e0706a4388944a8dfb06a47bb84048db73ac41e4469986ea5022349c5fb0be619c231bc82f122e588231ac0332bb1173e019821d1f49167e30e93bc8b2f1fe4461458b806654cc99585688b0b09dc905456b885240fa2b4c033009a08740364121846604822b3c02104c1112e20e844a8a734cac46145358fe63eea269c26b02e5112e29683bb2bb6561a224c6410ce10fe6219806d0fe6044a1e9c03f26ed0eee29692e8874b187c164872c8703184c01f83ce86ff49e4310946b2b090cd601e96ec86672cdc2c38b30866330042c38bfa86570c5c6b38d5f0b1e2e2a18bc317171e161c5c443178b123c22086c10d19610c1e18385932d710c1e5c4858517090c0630085f30d4d0bc63fb88c285df18ac35342ed801e58d20a5c04f02950bae335823c85c71d0439f87b91cb255a2154c31f0275) (ReplayFast.packedGroup 6 0x2db44f4425584aa0ad41a7494d929a32021b0c3612aad0bae1758f1496a7571411b46a98d52151a3e3c3270f8d279607686e913c92d366908ce110362dda580ceef21da087483b4a77813e295e0528db125f107362e381cc940317bc85349df8a46040480b47c783a60c2400b87d105661f1c00a85f7003a1c141aa89b90cd21d5c1ed8a3b1d3615244ef848b0dca1ba4b3e80e5014e58bc1c487a31b020c5c381852928124e5453b49df802a17dc4ef47158e2a14a24dcc1e91371279614580168443074c11047c7802e074cb56809f014a3e7a396c1d3002e029ca1a45c393ca3272175d1f7213e34ec8f441cda0aa16442c98b8e803f1f1c00f85d0802f073417580168abf0dbc5d6425da88e3a6a10dc5c30e6d07f63e88e86827b19a409e41cd864e005a09ec7d10dee1afc3798b0119563082063cc2d1402308a00bc0c7002e2e7a077c7e7169a3122073d3cd03a625944b58212818f086407380c70cbe4f3497c40c78e5a039c10c831f018e032e3618644818f0c7c3e886f101de086407380c728a63b3c10a80cb2a4503be10c80e7063e073425a880906120accaae81d31476005c12e926103f9039eabd8ecb01ce005c33493a7060a0acc52b865f03a628ec077855f03a65bfc09e88b1114a3ad2077c01701ce3b2c334955d03a628ec10d40e79d96074c07386e50441039e765877316a6005c0e98a3b2aba0acc9d383050cd20c240fe82192dc21d443e880ef0e0a261c0734b5383a64f2a073c0e70aa2316a0fec1fd18812d2619e82b88437315c10d4a57986230648688c408117022c22f4a3792ca084a513c09d014600aa50bd15f1d8a41d24edc33d103903be1c3838d01de26923d4c4252881195e0aa89da839b1f440f49565281a1b0c970941127a649b44d38fca81970734a0680c7274e032ca9787a91e5907f66298c19186231349ac81fd0cad28061ba8b4893b706bc0d881531a2521c662a8375169d1f9e1b7836d16a51e5e28b850323ad1e0678b841b1e19195e98e93ea895f0844251d57b0f0110964608c7c88331d444c340e7983a318c35d80e683b3110c0a8c8a5026d039e6338c47183a2ea46328c33187a1f240fe8870802f5ab400b934103b2039c37484191f2a109491f815116ea0764b56801701ce109491f815108321ba43df94cd268218fc8318a01039a276a212c6e70c461ba49d386410f2d054600b8ee12d5a076420c8f952286039c3749149084a1b4406b910d02a21efc31f8a16883319a40734151a4764514b0384a3228d039eb56801726821c140ec897704ca1f9c7ca84af290248fc04080c7274e289c52b80e708323b3c9308a050cae25940a84a27a74e5ab400b81d90da2035c8348ee122a228dc1158a26895f5ab40ec87e71f2a005c9a089770da2035ca06972f2da632342574a57ad5a07643f38f95002e295a257d1d9095d1f9eb5681d9096a5334b2a87bf0fce25ac91f47e7896a1efcb2a94cd15c2102cb56801726821c140ec897704ca1b4406b940d2da60d4425789db039a027405187e71d9e28ec01584432fee1024222862b1e5e0f7a257d0691dc228dc30a80332a0a12bc871503b88d2451a809cbf317de16545a04b5b86ee2d6c1b98b629db30d945ad4b5986b20dc45ac434d86a2055c249834c9b0355742d740178c06076413293fd2d5a005cabd8ed8802f360413281d91f624ff43e880169f5710cc7724fa5857648a200bd7f72182005a76ccabd071916369308be4860f0c1c6af8d510b1a2e2a746c5932a6d1cb6396913e9bef149c2d44ddba0fa09a488f4d8183b21ba43df96550dc2188c132897b0ee64b9a4d3ce5d130d086e83890e7043644ea229c399037504fe09f8ee283b3076422986f29343186c07c958a914b016c09584088caf28140a99012895f089432b44538cd21f4413284af03b21bd4970964708a5128e23484a31b0240ca428c67b00f611a4b0e8ed884f3276c13c47b1876e268232ecbd917fa2fd47468bb4895f03b40ecd60d0fa212d4257897704ca1b4406b81d901ce22943d893c90de21afcb2386452dca5b049238ecb10a2269c20f865c914b3eac0ec8265116212bc25a80e70cbe491c6ed88a51bee1b943e8813b0eae1d447d28185249214a468b4fab8dca076413281eb2b4a04ec3b9868b134a41025e0d14308523b82428c85124cd229674d8851914a1bf219fd4410de1076693288510fa209943a5947927921bc419f81d9039a0e32428c97704ca197c3a58fab10a1181e5e28bb9175e2f1c3038bc0a05f2fac5f4854d17dd40b600c820e9f5741fc0658b1e90a31b947d5425d84222144107425b84ba096c2f892bea05734746908b770b2a3474a058cf0a053160ca05502588563bca753d24b04f1276e4ed8b66957b0274051817915792b4eb5f9164883302040f580e501ce12d42578ad30832097c00785f9080928de83491511dc208ac51b4e1fa0d245441158ee09bef269c75396bf08265b8a6edcdf71c3e09ac6ed47158e2a149a80fc0cb04b933b61328ced19b20d9c68449db86e20df41b28cde88330204ac8841913b5404e8098cfb06ce335a809c37306b2339252bd6d114ad403e7ea82dd22a9289e770915104ca3e54bb691432fde10ac34086ab0c5245548008a271fa928de83491511dc2451430a8033146d2dd685e8c8c94af4d04646437786d6))) (q (ReplayFast.packedGroup 6 0x1ba452251d5896204c28e9cbfd17f215345fb4c0da6a245a2455c1eb1155300e6018c0d0a9e301a601c5510aa6300a8e8c0170975473e0408db0a39b18fc56e48ab91561d4a8e5c48701a250c28e3d0711dd2089c89d42a38d9a0a8a8e1c0f905590a8e06982a2a3832ca404b8b7ea37f149c294853f2d3d46f600983da82c300640b089648db7002436d51bb9de63ab413b8e7880d300d403451b782c206a28dad74d262641127b3c6970f8a3d9a84ac1ef0b2d3c1e8e68f07045642527ccc0bd2d0d30f69ac8885127a0dcc61e85c925d51d4e3a994a91f3146ce31691b18a3e0f5a8d6c0171611192695b88090a861514324952ea28f18fc338512781fe0af2890c2bb25de04ba867d4f517fd430e9778524997b395c2404c8999120d7465e4d119a2233ec1bd8b6ea15703e407d91baa023404485582c7236500a68df9039058e4322012d24d0052142401250c18eaa52a4893505daa9a4302821cd2119e20dd45bb4d1186de0db45c04cdda242101a652ccdd06c63442641cc8320ba32927dfc4f50a1e3efa81ad035246e13dc821503589ea143c81a4fc1a1863f0428190cea28333fc6aa836f195144fe8928c8f16be0dd465851278efe2152162c2c5135544964e28d0906f62dc24e2c36d1389448641e8642a2231b34b4041a38356068a882c18302fa06ea81dc9e5207606447629004a207064452a4a238322288a880d7f129de5a02803d007230543fe3698fe6a1f70cd487247bfa07e3f5a16dc2db1f6503fe07f87bea1f3005c09850f79cbe1cda87ac7450eb5438683f88c0a1bb1854a4d81f4a10f0a1c843828aa1b721b499450d9a3a618048d8508f9fb2423c8ba49c983da11ac0c889c888a748ac3878103820603fc22982b8a1a30b7483a42d185a2419c7e982dd2281432e2d79016a1770b5c85d5023a0da41cc8119064a18b499419d874aa1832cec1c450bb858e44a2859cd410f9a2a22858d069207e450a854d1df1b01427e28684f31fbd1a2634286890ee5426e387873294b31a1452c509795da2f2424f8bc6a07b425c81e509997ca2ffc24c8bfca12f4c7c59a84951a9142465fa8bff092e2bca168c2d11f660b4c7f44fcba4aa3f2a847c2dd20d90b6e16d907c94ab54d4bbf8a5487cf286c30a83e6936b26d47ee5063a0c641e2845c577265142263f78a7ca10f09341c450838e0244ba807d00f20d10dc61be8371192d1ef62418481277e06940d987bca103544c136507f8d161a1c42a50639fca0b748d3439b87361d144365061995e2c2c24f8cac9b031d546c0503ba6ae40ec0c8c9a903213106825889290e321c46205059834a1222230ca6b08c2117c3bc8854a0a71f4c25f505190c63ecc83293f520f94136c0693bea09717e42f88670a07b2ccc6a384971ac940ee4f28ec5079e41f4b029064a00f3f74838918b225e143c4c44ffd9fba14548c549ef98be27bc62e4fcbabca34727dec4f924653e0e38a87729efb3544596849f1aa5287e50f8fb29ecb3f2427b90e89e5f58a4505850f23453cb63f9970c9e53395c2434f1797fe2bcc24f8bfc9e2b41a4b7b91429e1b4fb4a824ec990964192743d1591fae41ac8878fc522cd38ae300970a9c4f5414325878c9b973f9483c82c7226936063a7886d118130e66308c5d184e2d4440d8c388347068c0c345978852165a4c3c7d1130d18d611586349a270dc47b2499786c6265a11cc37b047127ae28089ea90d7315c4354b5998ae3b225a5d66d184d0dde5ac8b4a81df0ddc07747e786d61f9a5acc36b16b132ae3408a20991b1afc6554c6784f63ef2526c09d1499212e01f884a89a7186c2694c658e0a3ca2542c6011509318e62b8e2a9693315c6e5496b8e2e2d221cec39d12d5316e02095328eeb125ca0340718eea01c262bd609001931362b685190be2118c01085f309d528ae2548a2a92ab163c4aa4c498f8a5af2410c37b1041311e28195a2907f0e7441f4c3d86e6389a03cc1e500f116b61b885ac84e309c4b0d4c3384ee4482610c1cb2dcd1fce33e87f284d33ecc7e682691e9d0cd63198334983b1a8400b800d1cb2379c3264c19a0d6459413b8f8284ab3ecc7f382771e9d055e0ab825497e735446a0849516591b6e01f86da90a341b4837904920e2214482b4b939fae41ac163912a96eb149c29485a509d92d868b3906b05ba3f5a29bc49b0a6d27968b3912b20d626247eb4929925227941b7837516c12dce8a2903b22912d36684859516e12bf670a8388954f32645a68d1c84c70a1c1318a3b850e0cec14549e98fa207b43708ffc802f583400b49e599260dec5b94929972634441b68cbc8f8f1c442a342558e0a09541a847bf820606ea00bc0170275026604c892925951cb63e8875c8ddb2d045f9837517ad056e010815b1ef9180e5df836f180110662ca8d2084bb0c8c1c4413da00e427416391ae802f0c9c3df813d03a6005c4f280a50e0a027c7cf413daaba1f1c55387bf0f8e1cb4301813d237209743728418896b3bd4214916684bb074c51d955d04ba42f468e413d896a04f2301c72d0f7e03b482884198dda180c20c83888f7f55743e387bf0d8619144f447bf98322bf400b80a52aba1f1c13f87bf096a5d8cb978d1c8f7f50340e994cd0f7e2dd257ec7c703a655749fb8afc98331f443784afd83a62bf4a018b7595ae27a67658bfc856b) (q (ReplayFast.packedGroup 6 0x5460a8894d135626cc8ef831f042126ae0a8894d1c56477c18d82371932085c00d82bb032125360a882cd0c0609f49f6922882a30b348ef81d7088a11042528150884310849c646038c0625341668705014a027c6d88ac8929b0b343019403290e03b4259848b17e21a3c8218fbc8c0726ac4a682651d96180c5a449ab846e25364d582cd03ae09944a68c9914c20b144b1813694c355ec0eb831b2b8a47bc8ef8c832402410a4d5c9ab064e0b344d984410fa651043ad971d05421d0c53049ab859a26ac13f93ed129a48a625e971693570c9c9148283049a38ac6418f9d1dc2454483489ab04562ef2914d3b5063e4c324a6c1d72796253290fca7721160e64aa5838895eb076c07480c515e92d160ed957b168948060a987faa31f1f4c76a4b45a8062d125f8c1db27ed2ece2598444929b25342224bafa9de5fc425e44f9a7da132c94a4317804a463c8c684f922bd0b3618b827f2d5a0b32578cecb0b110b3618b823f06122ebc166921f15e248047654af197ae2fc4578950f1765487e5d782cd046e48060fd868f1646347468f8cf1212631bc3e79308859b2ebc18b824d064e0b32649cc931a610b36261868f19060b3418f904c975f2ebc2225001a0d6458c1158ee2975f0c9c800920104ca0c5c13e84412a0a3b2c277860321612bb65dd8aed2a1e2eba900c265064e400422095051d965abc22084bf07ea474a800ca9308820c9c18f88089e2b5a4c2444c3f814202a40154bdba2be40fc83a4a3985ee57ea161c2c32176419218bca39062e0a045d8c705158b02a405081cb1f3d1e364d58f14862f28e4140878d046e480451c878d1d9608dc140809106121114220848b187e0f84800836112520fa456296ab062e174448086ad17b651ec8238bb097b75aac5ed500185021c14132957b14ee2d2680090b094ef477c6c0908a8f1b28e43c6904323be0a043828a772b7a2d24854478da3be0a04382844508824ed43c683f514ee12fa3c6ce270f1a57ca61fd3ed187e12fa125c24b256e57128f7d0691dc200cc8f7520fa0d2454477091451e96013cae6520dafc608da8f7d06922a23b84bd8914496934fb425f903d22910346241848101a25bca02bd3ed2eda2d2402b829a8413082411b50a9842e0c74109484b9d223b8c76e884b1de933be11b831d0ff53296222847708812bd68ef821294730c9c51c828306aa0114a1b945326b64df418f8ca51d962bd40e5854b026e33bc09395ad0bde4ccc5f24af587122bd4924935f2c7d28e61938a38994b1a3c404920d08824fb41664a3985060d54a1b945326fa1a3c184831f1472483476590a917ae2fc45d991ef194942a618f8045286e514c9ad957b088a1104854920f071212fc0e5846f19dd483e293971d288548368ef8210968b477c3fd4af59816301c6048af517ba5e145a24a3985060d5434793ed059a28e422242cd859a13049299207a0e2461c1158ee8a40b41dc8cf822b1ddd2d9e8718ee12aa2450a51cd3ed2fc24fdc51c41b185f20bec1a481b10375290e1cb839906c125362528a4286c325345b38adf06c1480ea82820f0c8a0154244520197ca410c7594bdb8ba2411c5ed51f7a08e2eea4a6cadf129a2d9a8fad2ef0a4547be5788bf1093e2fba8f3c4891e8303347a05093a126495c68f5147890e0334a644fbd9a3e33c45bb92df18dd33be0478136994b1adca1f4b099612127c650407180e20ada393c8190c3a1c9a644c623228d26168f9909d1e2634ec8f347298c3e1ca40fc42998ade0a6249bcb0f192231ac65c81c5126d0d260dd8349224d204e00d8f6089e326142788c890a22204a644c4f11f7a48321abcc89194a0dbc1ab8cee9927161c6964c899912324a4c2d207130a483c2799234926f1adc49b51af82aa15ea462c2bb024a04da449c39511891fce3f98892a0571d3c86d4ce5ae5647d48d782c92139086e3d987b90f76086a463c681118d040e08182ba90ef0a8c4049294902713ec900437d8c86182a0c0d043205505eeabd818102f625940c0817b10ed0d961b2837d19c914f6409853c877b0ef437951ed9cbe160225dcbfd2c162fda1dec3bd09754706579849b17f946de66e8019003646da011c1c70045293e527940b23813fee0e68ffb1acd2ec65d8948b15dd453e0d481bb0dfa03340154bed87322c5ca2e4beb9252126c5724813815202844094bd38026513a5e6ce151ea25172502c401080617e4b254871940a21c231ec63d080e006406894c91081131e5e98bcd17d6131c5f640d58576006c06a80fe8abf2f445cb855f1735293e5278b1a8eff210465e80d1080d0d1e1a3877e986f2d0c04b8af2969f2d3c1b48c369eef1f4400b800d130e20727aad15522a61e0c8a74ced94b24c1a583c07d1eed29be5378f5495d33ba483891871292456a572cae9160e2b92301c60317b1021e04381ba97a32f445f1836b17952cee676940489bf137c59d4bd186f20dcc5dd436397762f441b18be29d1b2d145ee8c071d1a411a2c4cbfd17b22d0c5fd8589208d43de40680ac8f8f1d0c27195c3036a43da2aecf690c1615743e3502f8c3658940fc44e58e221392601cc03205d47a65df8bd51686300440d8bfca3cb06ccaff4161803605828d8c62b2361478e73c80531dd52f9e8d99782859b2bc45eb8be7059a2fc28f0c43323751dfe345877ea3af) (ReplayFast.packedGroup 6 0x42409d41b9836a06e20c7c43b047904260c783ad001a054484582d51b7218a428f91df0d4629dc4df874f0eaa0e5c0d781a707320424ac981bc859b1db43b58ce8831f04ec193818e837b0d841958e2c831f0eb43ab818f037a52e43e882b10dee1b040e581d8837b00341d68757031e1d3c3e8872f191a195c0e59487272e25320c7c1bd075a1f4434f800d0c52063cb1e82b10dee110c22283df001e4d84bfa42b1aaf632d20ded5f509de0c2434f83ad0c520994347840b001a1d3c3e888c10e5e3234362848b094e0b34192831f26b650dcabd83fb0e6e06f460e8ecb086a0ac48fa91e90dde1622158c5af0efa2bd20dec7d1001a32343a787370eca1c74132880914ce147428f857b21820caca2282eb041e2b5c49495bd037a007c9028fe3056205b45a342cda60a0b323f9c29f1d950cce1998b328c9b1cdc3268e5e875b00341168a7b151a0e5c3f983ac951b00ac09d4a7b8ebe5d14015422d8d421a7c6654229995a32a42c88cb0844f3c1c1138f3104523aea113c22d044e42fa4f6c7f7001201b24edc66f0ebd24de3318936829713dc0a549ab8436580a358c7ab0d610d7e1af8c3489bf169426f41fd8bfe07f24d3c00d002e2b6a3cec00d002e2aaa165c00d002e27b2121c79d0485047e3e5811e840b0b2c1024955876e3bf249bc7d1134d247620d891c918f07044aa46b18f6a276a1bcc6b10d6620aa1b5ca7b2a390d7e1b5835f06f2337a3fdd57b0ca11f1eb448b1c8ca34d6c22093cb190d121691690f286ef0ddc6408ed91845112e04b8c2687fb600c7a84087918e021ca64436383464f1a1abca8d069b389494b421b8f5a086a15ec7ad2d310ac67d18fad1ede34ec74140ff81fe0ada141c43b046d056e79a80531d0104265d9886c81ab3efc86384f71f8d00ae0a8802b04fa035408487d30c565c44bb18e2b07ae0e6c009954b05760e249ad97de8213035401582810212056a0c1c2dd1d5905765888b091945056e0a884c30c560994b4986a31c560f6c849867f1e9a004c7098ffd0ee63cbc15d410982a236e406a802b0c560994261975f1c560f6c849813900260e0c15e900681ab0424bc181090fa6102c0158281001a054431582650d1e0c24b88969323be38ac1cd815d01aa0e0c0c185a30b4e50ac0be82b92f6a122c21a81912af23d343e3893709ca1fec8c640d582a236e4084862b2d260a0c0ae87d32e220e6c015827d07125c5c71597110cfe056c1cc85d701aa4d6cbf34283894a07720aec1510c565a4c015827d2401055e337920c82130544015827d0212055c6dc862b207a32f42428437241a26aa0abc1510c561a8c33f9693005609f40848db90816099470991151fba462c8bb90710ee63f14803828d24520bdcae28442827304e41c441099b723c52015c02b02125e0a015c1510c561a8c341923702a218ac35186830cfe5a4c6dc8109001a099414185e1008614940ab815d25de194499e81070fde47141fe802a82af010c50e916f035a06940c5963282130424b8b81510c561a8c341867f1c56477c6dc810904ca48d42f080430a32055ca8e815d063e0ae20aec2c520c2401a0abc00d2b7a05742d7410982a2160c31582651b725a4c35191df1c5619fc34192350bc23e5402188b109de146421a957902121f4c2d387ef2b7a58cc1a68e3310f60ac2084c4350816122c1328309097e28748b7846727da06b40d281b302ae483c0848cef06ae3e748238ecb06c50ac61b0844b05613ff6838918b1ffa420a797d0072306461c77482f7086648a2505cf2f1416467428a9196943b2874261518590124a549014beb97d6410a7fecffd230948ee0c890610b9d48de7ca82829e2b50dc31584351e2a12fa91ac2830d065c440a840d1890a541406841f1876e013c0f845cf9fba462c83882dd23163ba483885cf21cd48be7488fe5083e3f62015d25f005548b67e482dd209148a67ee918b20e2461c87382dd0669487e0eb93caa31b287c8c68f652dde40d2900d437252d46367f0919d12be46327c5ceef01b63e2a8f3c4352389467e81c923d0a0648ba8b7c00d086a479c25f4ce5a2de467a2e7c61f0b9d0ac667282b0a2f35db4242824aa2df3bbc83b8d3b22dd287621a8a1c9c6738cc10b444ba28a438c8a5912908963b825b9cb73241d0ac688b914d22f244c4158918c997b003471595ad197a40f2702cf470bf63d825eacc0117f62fe45e78bd510f22efa521c19120c10d0e3099374837306e452183431c0947be17d833d0e6d2c4e8b1903f20f12c465888b13093632ea588c49d09322c42868d0771d5245827dec399056d05760ae91ec8c07093c301434387120e641a14c89a1a23f820a8c1511e1a3224b97815099130544205832719113d7e02b95c49e1b5b7478684292ed13c36771841d22ad11261198448868706ec1a1873680af4fb402b40cfac92033c069840280af015cbb685ef29a905460a8957b0fe52fc683e90f3043a3bd25d9c1a70bb92d4e1cb87f29693036c7af414982920ae23ded5ef0f792d1615b871706a12bd61b090b0950f53643384151864a0542530ca871d9526ae78b903d1e1a3b2a301ca8d05350c5618a8b52859b1fa41414151859a0544301937d243d180e0a887050c0525360548f9e8c0755ec53b41518c060a04166815117662fc44a68af51365253618d8b45046d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3be52e9659162d023e022808e811302241a28a75224d029e06784f8805303bc01481d327965ab4051809d278e04ec7cf81250bfe18245ba80a70eae11acb2a972f13aa12a43fd40a783a603bcb5680a3013a3e7c9e3812500524f2c6328185202e1e8c09d80a706420e1a078c04f04f503beb0696ad01de027c078870514ad0b2e7f2842b1d2103be165813a818f03bc0634365ada2562485e42cb864a074c014832706ca5ab4a91930d214203c400b957b26b64f2c20584ef138e26e41bb89d10eae2984165436583a64f2c07881d3026e049c0928029002e271c38a934d219604c4377857511d60d948a9471583a600a44e380f109de1c5443889b99faa41a48a1893522511c560e98137024e00a42bacf0d2b125cba1bbc71506ed0dc65e0914c851332c453c8cac81e303c409d4069806a553c034427b80d200d4b0b40f183a64f2c01496ad051255ec13d80a5013e005c1939437026e4d6c7cf80f1024a20fc2ff86050bee26e454384ec818f0dc406343658aea0d945c0836716d115d65a78c54811715d404542cb973e157c86782ca93a318a43aa874f1c51271e09b8129150a2312276c7571f050b2e85191dd1e32162c87e41b78f661eac7584029827606dc0e996ad0146027401481ed1f3d00a60db96ad013a028c01481d3279604dc7cf812518ca07ac30481850a4a13b470a965504ea07a4053848b116208dc76582cb13a2271c96d89f093930cac4afd54d07111fce30a86110c1e435a3c0cef1083a45c23bcc2f726fd18d664a90471975181e8838f3d211a4322131ca3b2c56098a162c607177906de16281d3026e04940db8705024e37fca3c42c5a86e5ab451a8177002e04c40db802903a64d6ca1b896d026e0494b56870500863e7c0408635058a049cabd92470fe62e5a31acb4511890dde162834f06ed14d67508834836f0c940db428383222efa0dbc1b70052074c09b8127024a50dc9e280e9087614d4141838c8a6b0e344e48dfe86970ad413c841d1e923a8cb7d8ec2856b106c2198f2500a639f20dbc1d3286e04dc092812701d206dc2fb8dff05130c941c64279a44a486480e895f216d04f649f934f1f7500a6014813a81d706ac1c6838906a607ac1298db081c71e04219841d23d500a6014862d25465ab2014c51f03a64d6c09b8125024e00a455b80e3283a289c0bb82b481c7147c55b802926b61474071954d0afa15ec3bc80171b720c9c1928757056a0e2451593050fd20a2413c8c5c81c70c9428f8ab7065600a4abd83d1002e05dc3ab87550e9e436c0718bfc8053074c09b8127024a4d6c184851f0e3a00a4075941d014e289c5b68327064a271c16589d3187a27c2075c5c726b650dc1e8851f0a3a074c00b813d2a9a15ec6dc832507121c147cf8083011a03ac7538289091630e209ec5c72af60f44184851f0e3a005c1958327064a1d5c3aa874f21b6038c5df8bfb17b22a7460040e3a86e074c9ad896d026e049491581272af62db47608f9f279a1fb4107883d2906095c1c6834a8053171c28f851d0c5a0c94a1b81d326b625b409b81252456102c2778029027a038ca0e80a7149a0e1c5e68979021904f69ad832b0b8255342be838906c21de43ab87051e26182c8f9862f027a18d484e4029a86e074c9ad896d026e0494915840b01ae3cf43ab8029219248e411585348507049c09294531bfe59540f482828a6b40e479e90c9215614d40374af1a2ca3ebc83d4adb9776502c5e34a8d837a19a45464aaf91da2d9a555cba71752161c5d64a8daaaa17f2180c3012c7d08b68ad822d230529ee50a906b0c2a458a53bcf8d20f1136e01084db0d5106be3e881ae85830b047e841839d22060c77a4a678322055a494cc91208e32da1b8c37116b516261b9947c837b0c9c0de44939faa42ec8344397a7d64914595437d9f7a124a171d15f1f5e41d20abc15720d63f5c7fc912a82af3ebc0ab907c837b06f43ac87510cd2188c084957b1c510a76436837c837b04247d881bd0c521ccc0de8109001a55ec7678d80837b04240de9441023604c20dec325063e110408491d5053a06f4095854b237d0a76530924917ed06f6a1b84411012042429392ef02623b3c253929f0ff610240e5801905da06441c69081184d06e69f78aaf053906bebfa86f6834f3eb4741822b1edd063e084813082af3ebc7648fb2821306e40de81b90646003408482e3031e055c015828121160e5c0d38399035e09720abc66f2ef2055c221418f85c606e4193818e872f003453b802a85c70b8c0dc866f02a208f2171c1b9001a0b8c1939742870b14347a7422d8a1a3f720ecc5b70b7616f46b841b9827606e40ec8757072d076633481b982120a0400681b9070a07640a8802b0396422c0d7c51f14ee06bc0c441d9845a1a840dc81cb001a162449494b90fa2076437b49298fa21cbc3624589845a1a7c08481b907060a0437586e305621d3c3978657283a16941fdd57b218106e61fd81510c561624006969314ee0c943a78755034e06e22c4c3fb064a00aa1fdc10904fa0034350822d07f61f4419286c526b64d7c1c441d98d8207621fdc109045a0c2413e82650dd61b8c192874f07124bc4afa858907f650dc9f7458989162bc21fdc32b0b5e5414672422d801a08b21d6c595166d0e5e5a9802a85d741c48a482d71fb906f6337823c8213) (ReplayFast.packedGroup 6 0xe3c617463d807209dcacc92d4890300e410f83e685f71eb417d837c86bb451c26840878cd619a404341b582121aaa043d57b0dd21b9c3708623002e0034395869f10da1ecc043863f1cb2397c38893610c79021e4f4957b0e561a7c4368265036a1ba43708623002e003434780872662120437393ba810f06d4395957b0d3e21b44f491d714921ba43708017001a021c56a91491a4233c41ae893719c1021eabd86e90dc2188c00b800d010d2926132957b0dd21b843118017001a1a3c240c35504fa0a045248087890e12040d281b3010e197c72f4a498eca2b547c3907122b6445431080751a42347480a88ec93d31ba4b6481b58dd229140da486d802e003473d876e8e5704ecabd886c836b55ec0da872a90db1b9c3118751149106d634f8265002e06d4abd86e90dc20034a1b848715aa197c21289e9200d1cae311813b0ea21b9c52441b582761d440da863f0dce188c00b800d0c161486abd886c836b06d43008ff2836b18fc31186e90dce1b8400b800d1cb206d409d8af50a42100431e8e5f02d355ec0b44521aaf61d5c311800d0ee61c4472f96571bee13c42908d16836b18fc31183db285e003c74d84072c9e06cc0da872b10812bd637496c8925b145c4964ad188523eba55ec27f02612ade08496d48c6f18541158f4b083e18da546c04f0f0d1ffe00e81088db743e4bb240698db601a21e9c50d08520f4a04dc07524ee1ffc4918f7101360da40b94a87a41a08f21bdca8706f60dd45dd4a87967a0dbc59f42dba01e260c16d4a7992ca5d6a53ac6770cea448a530d41302b1297600e84be94af3e248cd915f0c3223b2529c7c71a092936084828a947f013410e8786947b0034009801b2c8a3d4a51ad5bb079d28ae01c80331cf1289e57d8c2500ca2e5a409c8130261288e0738c931a5d204e38a813a836306c40814715802e18ac0de86290c460c9c51188130e29288eb978a1783223262409c5f30bde204c7a34a07a5de5534a7e49fb802e00347f549f1816a4a8456a49e3802e2a32425c13f26ae064442583d3263127567ec89eb22d5274e374970c93a3102c8528f0c939b12e451f84bc938f4a8c61044b9a3a212e217ac2f5138707eca77453b817a4dcc29d8804937b0e0ca1c49ab88723a6a2b3d265218a159c15b499f8cee0922476c03b1e1e5252475cf75138522ee00b8af2907f18fc21c97c68f470404bc545dd8b42135c76f85dd0f66573a3c3c0332bd11e0668f8b23092e34523bbc5a510791bbe89a8edd04564192231c4f9205a118a328cfb31fca08ac748460787fe26aa2ffc965148d17de8f092f68b57433c5cf44b7ade245921a3d1671dea10ac8d34317a04a459217fc73705fe27ea171d24920ea3f848ce82dd05c50be69248a168597189c1ed427581fe040c0a987770dde0d42136d2ff07b508862f785f315a107be315815083db14641ef408985f202240dd41d39a8e3a7463b40f18f02106c7d540a58f0e27348d440a3a3421e148d1409d8e260d1c39b402985963f5a00ec01d036a4be200ec13b014a5ab404e80a303a603c405296ad003a0274051802903a606147cf81ed0eae282c51140f18e0a3e7a072d40b191d0076110801d014a5ab401480f128de027405181d31f3e4f2c09b81e9004e1c14b0c80e51d96061418b89e2803b00a407896ad28de029404e80a303a63e7c9e5801d0aea12da078c2210952029401481d3026e5ab40518f210bfe17dc1ef87fa81d30cec07f40e5814a51e411b81e915790296110957b014903164759152814b04ec0e980c5014a22c4a1a40a5864a50dc06280a5064e074c09b935b01d20392077c62d0eaa41fc50340e9851a09d409481d328a620fc02191ce81cb074c01481370252049c9ad820f28a63b2cb5a85e100862e7c6d883df010217cc3169247118a0392052d35b01490396b8e966e814b0314a1b802903a606eca298125024e02946ff85f707bd03263a58a5304d90316193802903a6005c07480e50d2658343ab88c501de03149e58fff14ba4e5465440c5818a032474d8f0c81df005c074832701ca58340e98693118a03bc3ab802901ae4f2ca1b935b239a29749ca8c9d189e34ac0788be913023edc81081ef0a5a1874863439d8c86101a073ccf3208e34ba072c325073a03a4077832701ca548c014935b0fa65cbc5f28ecb01ce291c2f785fb0e661d6a072c32701de03a41ce80e50612122c01481d3002e4f2c09b935b024e04a4b9785ab1d965b3c073829f15ae258c14b8c9f0bf2064425c904110aa1df4053439d864e074ca3c9403073a03a4b978be51d96583456b45abad965c0a074c0e9064e122c07784b3064a074c09b86f9061200a43ab92491d1a0e3406388ec81d3074c19380ef095212cc0148017279650dc32885f90bf65c9c52e90ad03a604dc094812708824f2c9d9935b286e00a406b80e914c244049828fa9117616ac183899f0c0e00945d140ef81de0c9c0e980172d5a027c0528f9f27964d6c2ff81e90bee2b7433889bc8e2b3b2cb978be481e303c464e40ef8952102c00b815103a65ab4072809f014a3e7c9e581370bfe07b462b87fb114a1d5c3ac864d0052074c00b80d7026e0494077939501e232a2377cfa9147a1804081464d9f42484a078cfb71d2603c481046099eae4ad2235d4d107450dde2c087b50c990d16188830d185d)) (q (ReplayFast.packedGroup 6 0x55e59d89b8819304ec19280510396498cad0840b02ae30ec14a8493137230a4ac9862d249e032214ac13b064a0956028838682af04ec19280510396498c0ab83872b420d7c249415782760c940288157052a095214fc1cb26b6062a14acc97185a0d64645425580a204ec192801d02ee055c18480e9070e0c0464b8bcb185a32fc58a915322a241a411582770da629820abc38702ae3f548a6850d09ee450c16a914a82af50141b38373190103960728cac81d309d40e5943724c60144abd80ff278e04ec37c87590816058c0ab921504aa49240744259803a4182074c19101d109569e3813b0df2102c00e843b2475055e0e5943724c60144abd80ff278e04ec37c840b003a055c21d94cf2206173a0abd3c70cc222940e594372af604ec3ac83250612152c327801d087e2974aa593f90b46139c9ca8cff165a354c7448d4080a3072c09b82590396054c1cc801d001a04ac1a7813b02ee1d443ac86f900a2021c33489870dca4734a67800d130e1b0c37287390d8219a437389f111d63032028c25902761be43ac82950396498c1cc8163003a003414f840b0cca3dac330877306820144654954b20c2173c25f843b1cae2a14074d3571096055a028c13b0df20d3c0d983990396058c16d8191090a231407492ef1e5a1bec300829b2cb2119c90a8353150a2d849ab81e3081600741bb84710872517454b8255101e014431c89eb12aa29d48c9437788163df42e74353881604ec37c834f0366007421d84370b9e120c4f790c5008654a21a0c259053e1994205834f003a04ec37c829509de492421d924f299e173c0989061032243144f7429f803a05dc09d832504b21be43ac8751024a04ac09381b3052a193c0e592630732058c34982bb03220d4c7f692f10e060ddc14f834086ef096414a801d02ee04ec0e59263024a1a4c15d81910df2552c8308bbf098602d21a9d6630c76183492485751096299a1a0cbc3193a32e45878c9118d601949ce429f89de4f9c9ca429584b209d63ab813a84b3011409d42578a3e5efa12ac9d522ad011612a87550396498c9e38125245601141a78127286e0c94193815307323b2c14f96cf1012429c3f6834101e252e4ac984ef08825ca44dc4255808a0d3c9e38125024e152ca1b8325064e0c240e5926302a60e64194801d2e3a095c46d8ecb053e5b3c56b90a70fda258c14a85fb2e4e1f4c0c886ef005a09642778b750406010c12a8c2684b320240788c9f261a110c504848b0452309c494850f04a9095eb8e8045064e072c931815307321f445414045869e4f1c09281270a9650dc19283270612072c9318399003a0964a208045118a38140d886010be61f0c3e887d30d4a157c150825717362bac5d68bab17522e5406f83a284af4bbc0e5801d0ace09d47d4944d2dd214948e9404584b25c741a7854b064a0c9c18481cb24c6054c1cc82570abe01140fd87ed03221f0c5dc8bbb08d62f1212cc34f278e049419283270612072c93181530732007438e922b0abe09641bb8b9b15d62eb40e287c912c2220c442931b127a0ff41a98855047e1b0c3608b9504822e821fecbad0eca1df43c785832f062aaa1bbc259064e0d3c0e59263278e04949158045214e3b3c0fe433186622ff212cc327064a0d3c0e59263278e0494915855f0eaa049ca1b8153073209640228809214e1fb414f94b9068213bcac98f0b13710966192801d069e0c9c0e59263278e0494915855f0eaa049c2a5943702a60e645cb825909261fb41a0829e869f072c00e800d158a4f0a12cc30902a60e642af86e117322e6c5d28aeb175a2eac39e81c50b761f241d0888304b21abc3da890d06a61dac11f8ba72a1e0d3c5ca86c72c310d3e1fe945c84b321541508765188a2e5212bc32702a65c741a7838303222e5a022d3c7024a152c0a980450fa2095c12c971d0eb60d4c1a7873f16ea2994aaa4259803a00343e882650e621cbc3a78de70e723c4435581fc84af01143e88265278e04942a59437064a0c9c184929f10da3d4412b825906ee30146058c0717ba2f0c54e871d03210dde2a593c7024a1f441328f5104b2054c1cc81cb0b520624505907f1f510966a2e8bed2c32510212bd3c7024e0c9c1cc81cb0b7e52eca6782830fa232d463e86f113a22f92022c327064a2f442a58309003a095c0228c0917922bdc60a8be1181e06443929085151e1d54609888527f2168c49e85832356304212bc26509de04c42d589fe808b00741328327278e0494093854b286e054c1cc800d10da1b3c12b8259054253bc6d887b90f5e1ed48889441069e586475884652172011412a952b14d618b42fb837704ca16a42d585c723263bcc0a5917288cb4f1c092854b288258641328127008606142328ef726da5e0c60196a890db09942a5815302c6007400683532dbe3c2470a97df0f661eacc08971d1f2e1ccc93296e92dca18343168185260e203c2cb8ad28d9f0c9400e8265064e0c241cc823f15da06444bc907f1f5252e43aa874f073241fc38e823f064a0074132832717a24f1c1848153290e42e458f858310aa3ac42fb86af0d9e21b46c48aef17ae2f8c5ee9347242a2f7a436c883110a4c6c49e92eb176e4d2457c476fa59601dcace472b80560a2a388d6c918951b9e1cc800d15aa424c95089a50edd06c638981b085df1a0417746e18726) (q (ReplayFast.packedGroup 6 0x27e6abd92888f8355ec3e045c5aaf61712389d57b0e251dceabd87728e9b55ec3a64737aaf61cda0ddd57b037527deabd8a5e93db541c26b970693d304247ca443fa45e3ecc7ec8fe51d22235421f49d58566095612a838c93a3109c90843fdaaf60ff23a4c7b30e9106d6341801d036926f67e5801715a900860088020838306fc0e08603803a2c72010c0210c05123e24e848f16551a662ca869893732d3468240a7814e12e20c6c7d70dc105c63a581710319268600b86a10d3e1f440438991801a3b524b0c6c10dcd256e2378a0492ab1bcc81e494daaf627e249dd5c5256e4eca49bd57b0c4a021c99496930cfe1d3248bc6c1277e472a232c46529324b52424c61910922562487cf59105919c6313863f086e19c23c9c01d15fd1b5e4448931110a24f434a86d70c221e4a485d57b008643da475c43b0c75235630d86152349231600e8af2917708dc7658b9e914b1b0ca2846cf8d9e130a439c00f00323e7a1f3c033043a10cc1f3486d85ba1f12433c6812e49215e7a0848290973e3c06d918884af1c3c12b43f980620fe23cbc04d0f2e20ee21988c28f2f4e043cb400b8016044a417c429233519263248e268fb322ec57b4797844a24ea381c46f2609182607d86088db71e5c8f8447188e221cc28a84fd2465196e00e8781148a2b52320c7d90dcd1326043811a8863005c59142938cea2552139c2fd15ad09a6904885684cf1adc14941f384ce18ac7d98e91006607cc02195af0db6493c0f68fe905b613bcbe48fde83e707cc7f28fb31d2200cc6df82691fd2187c139843b2f6a5d7c2778fdf0dfe560c2e282d084e73d3c0438fe11d223f7407680db085e3d747e4864115fe2adc10c886684d3021c46a91b101da063a0f9cfb31d2218547f0843303e63fa4ad791b11e9e10c47ee8435087e3f620f9ce911fc210cc7488fb31a763f640f984ef0bc250bc7a7843508623f720f9cfb31d2208ac7a5882f122e196c3688a1b1f9213242f48d3b1fb21c74419892b0c2a20ec0f98fd3026238ac501801d005652147ce42679f6618ac1348f4f00861b6c3818fd504ce3f32134c09104e609a44148fd4886310c406d8fb30c2a08ac433481b9036064a41dc71d1fa20644abe480f803a130a3f6c77f01811f86626851907be004400990d88f8b00f42f6958b13da20d23ddc01d2b7904be097883a8f6f17542d9477f906a00f416e8ea08a6b0b7401e8535128d1c9604389f68bff1eec2ff44db8026136a1a4c7b70691052e20e814a85f71ee417d4717894e243a066c0cd2e791ac63db86b08e07007478246db85021b6a0f7c6a103dd0d3610a85fb03d217bc1a6820e882f105c5b9411f838e047a37ace570efd0c5618a823c86af315c1ab43498e2e0d22161c355058509ee28686192dd609ea373c6f7010e1bd2370c5a127191b3e36084b8891b328464d848d092a46b2365c3270ebd1a9614580c681e303c4b6c4665a702230a323c6c10d7a005c56a81bd021228821bdcc37173d0db61bd8be317960db45a34639803a00aa31bc01d164517de69085bf8b0e346a2bac5470a8a191c202455f8e6219943af44eb8da6256a264c22b0c2a1962240c42f085a3bc223dc47b0f9a1f246b4447b9a0e1f1468444799d9608dc5ce447190e6467a080d5b70ada180423984eb16720402235c5c11a6d0806219820127021322232c431073110fe1158a8c87fb1dcc09d43998c2a1b4c94d8c32870b18542158a3e829311bcb034071a5de0524a2e807086ef013cae8958c86bf485c79a841f24610d660588f808697021c1ac96d10d4209940438f952ebe46c41ed801306be0d2c7934367a882046a1afc087046e5fdc5708017001a192c8bc824b2eda396423c847b04121c6ca2282b686b33ec400b800d06b218ac6f3971286b3021cb684059aaf656f402a805914810cd674e8d14859b469c7c8917520fa3bd46ed863685572644248849b196506360c68b50814b1e0c26940a39eaa029405142a1881615d214dc01d0161093e50d93810ad1078e3b882ab29b903a60e5801d2a81032609d8325061203a40e5926302ee014400e875501920b341aa8359066a0d7ca1b935b278e152c6108127049e078a14acd551a9e339c66888791a99093e2c1871d001a0a6ca7782a11d96093c9b686c70d9629ac31682d518162f748f6829483c70d64abd805102ee072c93180e902761d5416680c906be0cd400e81092b42102c1328ecb050e41fcaf789bd00e6078c86f90491f924c4487741e39e9a078c1b390791f66419483d906f1d5a18cc07c860f077201343f0865886cf0d9c30a8481147e39e21b3cfe5226a46946e589a086bf55ec40481cb26b6308422087ed0e16095a19ac0e9027603241668359003a04240bb875509de0a1ca5c826500a2072c93195a108160d7c1b3862d05aa1ccc50f870b066a2b641bb8297095d0cd619a8fe509023d3a19ac385066a12041638f7e870b466427b919086ef3d948754367881642d45c98fd720d643ec8b1435f8396498c27794b902ee0f1485a8577003a04242058a1506be53bc3fd435f878a09940b189bd00e6295c476838486b303241a9c01d03960034050894c86830d04289850d232d0d067f085051fc50b3600e80c9039600349cb894d06c50a56166890a819301440e5926302765684192840b019213bc1c3829f0a3e) (ReplayFast.packedGroup 6 0x2ae44098a1b08723644717804f07da22844568ab90dd239fc9818dfb2f1e38c250dc05314362af60de875e9437046487c49919c6e1f8e20e8d908c473fbc1f640539c46052402986230fc637144c88da294031b8cb1c49918c3a20844a2c50b1c311f8e0298945023205247118daf153238c401d8e4f0a160fa450d462380a6251408c81491c46188c6d480370fc638c428b8e4f07d316ec2db83e88fc7388c0a48119128a014c6d486230c221f8c70549498b7216dcbca4623929216ec2db8a01132236bc6db86230dd239fc6d3978f1b6a22bc4718558932328044c88a1b9db6394a500c5170a1e38da4c8c9910c3a20824c8cedb1c7525265508a99157218743f1c5171041014e08c80530fc62ac404381308fc7046402981310dd23872029cdc11c4605244a2942f09de18ac08c85b90b6e014c4a489d3132237943f18dec93a716e42db8d950fc636724c8c2dd09de5f0441a934f132239440b78114932320b444e9798929336bc6d28d832f8220b444e978f2eee369a029ce2302922514a1784ef2ec65d7c0298da51b6a36cc4a48d8280a718ac71185b900a61f146f9899111a65f446f247c58c2237a4730822b05ba10cc3e249918b7237cc46988cd102e20dc4568e772f825e3c6ef88291bad25263bf97c0928b2aec340811913a6204c35380170dd62642029c0531b312086bcc88a925992066bd98e348a6b104440c8511a5a656e21f4c42705933a3c40c4119803a052408c8e2283e720dc47b4119821236a46ee82650232386c0f98e0b2aa637020f9d75f03e6386429a8e1682330b24705942f09de37044a382dd02310b2655d8ac70a2222447548ec511920b4c16497b71c06380470b85c503b31c6476541499c4628040ec8281157637e46ee8e071b1e00cc4a2882d0fbe2274bc78e0f2c0e05244108e0d1f2a0d2470541d982622804711801715761ba46fc8e1d07d202c407481d887d327a41408ddd1c16381c0208945105a1f7c44e978f1c1e052470684112b7107662dc85b71abe2aec50080170162388c0ec8e0729460fa459d41d9802e02c42de85b90b6e5d9470d8dc10a2a2524b0381d91ae635ac26b91ae9293005c6e097651c361ba470e84a71f2a382c6ee851505ba25246c74a019c462af455d801d04fe020450c86e91c16363c6ee8e1d1b82145c16e89489367233cbc9496780764cfa1a4c5bd0b76013c20983ec86071ecc1a48302904312a408441998f3634242dc8d030b7634042db8d050f4206640ca80e903ae04ac5b8896719fe2084647426984d24912439c7452e8513fe5a58cae89cf1e0c28383a4852b50dc24340e981d21f4cb4d40e98a965e0c0e5801d001a21cc56485a7039606cc273812901d257d427f84c7019205dc1c187d32e2e04ec1848bd5052a4e5421d875b148e3b2a43cc1592cca41122e1c1cb003a00349cb8f9e89ff131c1a984c7003a03a4afa818f0515131e07495f501925e0c2d3805105662cec1c38fd522aa453416d850f19510d7eafb8286856b1f5c37841df8bf63e92015c02b026103a6bc1854b0396169c2d18aef06be03a49ad81df28de0f641eb8c7d27ce018c2f78a1b056a486420e8f3883bf03a443c8f0c81d30d7c0e585a70b462bbc26387d300a204ec19393c7286e049c52d80e903be13fc81b41df87b20f5c63e93e7002217c4a2081de81d304ec0e593c7064e1f4c26385a70b462bbc07484ff272a50bc9f3833e89ff1d5ca5c90a71365131e2d38d2b09fe169c00e8b25038a34c4028974b19c63334ab88c9c86bf072c2d385a315de160c1af813b278e0c240948051064e170c2638aed272a0f5c9f38a012dad2bb63ab94b9214e3b2a1afc1cb0b4e168c577935b06be21e49ad835f1e1921e69ad81cb14b25cba27fc5a30b4e072c57682b30a964f1c9ad8aef025213fc43c835f87ae4f9c03185ef14360d7a43cc5a70b462bb4159854b02760c249e3812909fe049c0e58aef06ca17540288a5b1e3e1d5c9ca8879192113fe6798cf519f633dc66184ff00a2335a576c2b315d9100e0d4840295df50dc2734aed8a96169c56e48799a1e342c6868cdb10f2331a575c127026d2b7667f8cf10a9e34023fdd21508721fea56bc2b11da92b4e9278440958b007425e4ab78c9e3b2a14ac29519512aae4b28a08953b0b1c66a44fb8c36507c0fa447189f611c47668fe8951f051419b44fb88e2467c7f484fb20612a36408803325c52a1617b896a8eeb02f43ba94c700ee525a541cae71706125c5c64101aaf60402139d57b04e529e6abd8a78873b55ec1ce4089aaf602220d8d57b03611e8eabd87a285ff55ec17f409daaf60272077d57b01dd29f6abd90e081ff55ec07f4a75aaf647ba14ed57b053928deabd8a3689db55ec2764a6baaf640aa533d57b1eed1576abd855c89cb55ec2724a65aaf633b2530d57b236d2906abd8a4094bf55ec8a74a5baaf633723a9d57b0ea52966abd91cc82c355ec0b048abaaf622aa52bd57b22091a26abd8688836f55ec0db4a49aaf62962230d57b08c12896abd908893bf55ec4ef4a1faaf6360250dd57b15b92856abd8a5a941355ec53e4855aaf62152501d57b15ad27feabd8a2492cb55ec4b246fdaaf61bf20d4d57b0351190eabd8642916f55ec45b487baaf621ea42cd57b10b1139eabd84e6903b55ec40e480daaf620323fed57b0ff9)))) (q (q (ReplayFast.packedGroup 6 0x18742ce8163016237142d382651282378441b89468c3b23d449f85a79c461f7c55d80531c7a07cc71c95971c621e0c28385bd1b8a169c717846f0a5235b22d3c5bd0b76013c1f985e9259e0b746f045079b2207cc71197bb03e6141c6ce4599882639b2283c0531b42388c2d384138c3a28d42cc41f383e6382a1f4c9471bc109de6c28dc900060d220f9c2771576388c0f98d9b006a373c1f484131b5a24b473088910ada1f7c991834908de390a209c40b082610ac72185071cd5188e01a85a7807e361229ac40b0852103c6cf8d9308de18fc04586fc8a0f11bc41f808b0972175c0d441f39c46363c28581f289cf16f42dd85b7081e155c46e88e30fbe225c31143e980a6388c7368dcf1c9e00fc28b82c884ef018c13b8daa874b145c0f9c5bb0b6e07ca164d79b1152257213bc0631b6a018c71185bb0b6e142c6c181f3a3f210a474741499f265f02060c5bb0b6e0524177406380c6388c0298a9b01822ab45518a9103e62a54283859911ee23cc47a8837124a24fc5658eb909ce279c5528969155103060318e2300a62a6c548861701822ae401d850b079e225c471850b0b7616dc2ab8429156903060f98a950fc22a6455185bd1ee622cc41b80c1157d07ce5488abf0fda2a8a0a4cd51089a3532031ce230592018c01d97af1c2e388c164881900c600ec30b83cf112e23cc2cc88e304ee388c16481491032018c0f987850076185c4108e0f0f4a16e40ca819d0f3616dc2b682ef1a9e357c68d846f0bae169c25584ad1712358459893a917f60e941f485351c850e9603587a51b0e54c40cc41f38076185c1e7889711e6166447185b903e609dc2b68d6284ef16ec2db8e691b3a10a42ab41f38c2e2084707406380c6382c13b88190592052471188d303e636ec6e887830b3223dc47988f5106e249449f8acb1d720e947ea8dbd12d2370a0f9ce230592206413b8e0b0292018c46981f3098a23844d380c1105a1f7c7348ac31c8a16f42dd8d9d009e10741f648e190320b2471185bb0f06166447b88f3106e24940608eb91bae245426541f39bca39446e4859903e60302469c4c50b7616dc2c187e10a32269c6e493e70182394c6ca883511ca23842aac4330aa9018e13b88190592388c0318e4d2f6e234c41b8dc901823792031ce0b04ee206416481491c4616ec2db8ac31232251403188f12ca23562478cac3132a2522031c5bb27ce018c73288f11b312656a9287ad0bb925260a488190592388c2de85bb1a8616ec25584ad1a322cbc3d28195033a1e6c2dd8d5d1a9a356c3c185a12752398c6f695cb25a925166ab8ac32ca1246645388a3106e233c47997b70b32269c0608dcc922b355426b8d5c921f22bc6a842779032388c164814904ee382a457c5b90b7616dc6ac84d71abd09de2de8f73115e233cbdb889d123e238c4598837100619d430b87a5032a06743cd85bb0b6e243c48a82770182266c96a869b1b9e4ea42aa49159bd637a428c97b51a2e37bc2198d8a921f16f47b988af11e65ee240cce232fba0b240a48e23103213bc4a288e10a1e16f46e297b50fc236ecbf98dc904ee5f4c4878f4a91c316f471b87e11bd6373c727890f0181206647088190076142cbd78e6091c313bc03188e10a1e3982478d58d1c8123860318dcc8593014c1648e6c914301dc2de85b92f222522164c05305923682227c5bb0b6e106c4cc95b88593014c22782c91c9211562de85bb0b6e1074bd6444f80a6388c2878dd48593014c1648e3d158639546d0807700a60b2471e81491c4616f42dc8455086639cc313844f115e233c47997b71cce24546ea445580ee014c2de85b90b7616dc450860d0c4e39cc6f8822b0aaa2374471889d123211542f386589143014c2dd85b71142399c6ea855711c223c448ac9491ce214641eb48a180a65ea46ea42c98292014c711861d007639b428583e9104239cc72a82c91c9210046d08e67085236b2164ce230a1616ec2db840f059110062de85b90c7e11bc6d084010852349c26b8d228cab16f42dd8655114624544508e46922b16ec2db95b90aaa5cfc72046558b7616dc4ca41498292102c71185bd0b76195448a8e0b0876391c6cf804f07da228c4718e6b0b7616dcbf98556922b10d421c8e3a8cab052432a84351c1519567118e19081616ec2db8a1b122a155446e88c92f6e19547204915922a388a50dce19081616ec2db97a2934f37946f687e11bd1204e13b8f4a8d4f144499f41499c4625140a486558b7616dc17784a52faa34f46ac42ef8b7a16e42dd8d431a8a135c6a041498816388c01d8dad00a6399c99f88910fbe046472084391cca0fa4730411986923662029c1491b52388c08c805305de286c0a48655134e1a0453188130d4d298e2de85b7094e12c46a349a79c460bbc50d861d00a6102cbe18e0e8cab2a8430e840b2f862a64340803b1fe62ac454883e98a160fa2177cabb0c56014c20581191c4616dca5f843508761954563868105de1b443758a63134e3b5232ac43b086a18ac20585bb0b6e195472189150aaa237444e978f036a37f248ac50f1b8d19562de85bb0caa56e4450c3ed009e367a32ac8a311421f7c47188ad122a5e3c70c8e1d0c62184431585bb0b6e155432a850f0da239fc6de4ac78b7616dc7298e3f1c9e56e445188e30aaa143c6e44a1b80a6102c08c85bd0b76) (q (ReplayFast.packedGroup 6 0x16dc6af803500c62aec2d282b12115018e1ee8abb2faa055454f806305263832031c06301fa16dc68e80f3881e3862031c0632e9216dc2dc85bb1afe00d42d4851b2ca1018e1ee8abb094e102c2c1816301fa36a401a871d0f4a1e842dd85b700c635646b28d6707ea03cc72a8c490c265f0a079cda901fa00ec2de85bb0c324cfc34b97c3112223b42108e3e80c716941ee8abb094e102c2c181631b5203f401d85bd0b7616dc237856d00c6186499f80f3112209943ef88ed000e0fb46e397971c81018e07e83c5006a1c7403587a50f421e6c2db8dd51c9213a40318d7b1afa1b54497878a8a87143472744a988de113eb288a9e857b16f42dc82bd08de351420ac5dd0f5a105215ec543057a1512226c6290dd61a8a210c0072f55086e6d480fd0076104435340fd9b5203f47058423089a00d4316840b07ae147c4be821b08424fe40e890b90f5a151c6ab444d889a2a42210c421156a10cc5584421881600d431683d70a3e13bc4be84210b76113c7378e971ba5113e2058433083636146c9895b13a5113601a862d08160f5c28f84ef1b9e366c7348e6b1142107c7278ac31c85086e2dd85b71ab2382c01a862d01fa102c1ed8015001e0f5c28f897d089a1ecc10d97d50afa15e40d584570ae91136705803501fa102c4be9360884709d401a44158f5627b215dc4fd2f2503f66d480fd1b8a0aec2278415084611342aa84a9094e156471b8163006e16e42db8d5f1aca16946b3818f1aa238f427b86971c6a052c2b68e308ab303f420a82bb0aaa0fd4227844d1b52108c6e285b71c7242e471b85450a12243a2aac3dd089b36a422780fd0576105421185bd0b7211340e88d44884737142de85b90aaa11345c18d4502de38e42d08d41021e108a2aac5bd0b7216dc2aa8d73172205bc71c85b31c6e135cbd48e348aab00d438e806b0f4216e40ca819d0f3616dc25483f51c5e2ccc6af8b8b02de05b471c85b31ace13bc26b878f03e64aca20ac2bb089e2a7c2de85bb094a350a0e8c5a302aa07440c442bb81fa37146d482bb082a38e40b78b76882b0aec07e841508be345c6e28b77021e326222fc5b90b42346a15dc5b701d23472149c47713fd03f622780350b7a16e42dd85b70c5a03f4149858308be155415d8d391a5234d45458ab302aa34dc72b818907fe416215dc583217210d415d455581fa42e42de85b90b7607440c481550aaa10d425293f92ac235ba2aac0350c5a16e42dd8d3307ae25f480592f288bf03f42c190b9006a16e42dd8ac308be07440c4932102aa1294699897d0a89117e07e8ac30b0642e415dc4e3153d0a4e22780fd006a18b470d851f23665b3421a8011002a0a4c15d9651153e12942d1845e857716f42dc85bb2ca2155415d85a88aab00d40aa94b923d90a4e16a803482975e6495295b281fb00d46d480fd086a10ec0a584ef0a3a0a4c6c28d931b325e942094293852607cc7218301af5239020f9c1f308aa228c4d98e60852716ec2db8dcf1b8e26640f9414b9b5203f421d84351e9a052c6c28dc71ba60a4c6dd414b9b52363c21a85bb0b6e052c6f18deb2f4207ca0a5c4350296229c0f98e0c829700d4b218013001e10ec21a85b70ff20c047238e6b08aa052c02785091cca230c2b48e6f215e3b5c2b782191bea1edc8f38a08860320dc3fc822b10263d2c13283012bfa3922180c03514c60c02283c50908a90aee2528d6e81fb00d431685b90b7646cc1eb83db12fa13bc00980150a0e15546c28dcd1b9e03f46e1870f1d560aecaa692b71a6503f62de85b901fa59049f088cd1b8e22b456197991b9115560b78e692f52398a283c035236618b42de85b90b7616dc5bc8b7f16f62df44ca83ff158626fa227cab915222afc01a97a905aa2a52211c5bd194d104eadc81f31b3d0fa62f1842311b90f66213861307990e9630984272f890a4e11595b91f4e588a0a4c41100c7144481340538cfe1d3201ac0631b5200d455d80531c4616f402188b1074a13bc1ec83df081610d430697dd2fa65fcc0a483e90a1e37546e68dbb1b8e04040f080330456563c318804f1b921c8414943a5957600d445880431c460e941ec84350292141c2098d9f089e364a283cdd3089e371a209c4551c8e378c28397db2f8105262de8dcf1cd6366c6f581491c850e9670c8035082614642aa8abb00a6388c2278559074a37446ea8dc72b2e2b0c6e443a59c460e94473883711ba227401a8abb00a65f042cc8ac31bca5e6c6f845999c460e9447388372f82113c6f14559806a104c28c8555089e364c01a84130a322aec0298e23158636746ca95971b41155655d80351162014c7118e731cd639bcacb8e531586391c22a8d9e882700d455d88b11c4616e420985551ba63994018860905ba37ba2aace230aaa373c73097d72f6d155671183a511ba2324bdb87c51b99104e6cc8e232f6e232449c84128a0f16ec2db85588827388c37f8035157622c46cf8d9b1b0a02fc16e8d8a87d3131427a84330ca90e962dd85b70aa907ce2de85bb2f1100d671181f3006a246c01a81f32f76388a01ac1f307d2141c01a8e2308260e940298e230b3239a2209c0531c4637442098dd487d300740f9806300a6388c2dc85b71b5638f471c87830b4e20b4477859d02c602c46e2826507d1169e0318dab1c46014c71e81f31c721e0c00e85b90b6e) (ReplayFast.packedGroup 6 0x1b8c37482ed2c8a01ac0458d750ebe5c7487a839d06fa498419387d1144a3b2c0c88bbc811701ac00b80630dd22af2035c0171342018cb2282ed0dd21b8c3e8862b01661d7c4bd90f505fe0df411b8ecb0505018e043836680a70bdc257403599060dac8214005948216ba001ce19006a000c2118dee8007363c6e080030a1a10a400240359b82000c286803f0b7616dc1d240039b82000c031803500a638bc31680432546590c205851d0601014e7058dc100c600d4316804300a603f420597a92e6a2a52029c435254500162dd85b71d1e316a001c5bb000a014c0a480031cc23664732891d045637a2001c003152201ac55f4003806a1c34029808b07c249840a480f30182160cb1f810100d6052c0018e6c820303cc06080530292374c309819481830524311805301160f8493084130fbe22440608613079a0da41ee8dce8183014c06040f38292188c029808b07c2498420987df112200d4277851b079a184c060ce6b1ba6367c2838e6e80d705242de85bb0b6e103c286855707d2139a029c03500d6030438680f31536021c9be805281e700d4060870d00c603cc043810105021c14029d1df1c961894029860a8203189450081b70e9903ce0358e208183001470b406b8c9e022c08080c109de01ac71b84551b2101ae277810101e6001430c806b078e22443ef8119115e1294177410181e6022c55c819d156903060a4819901e6001400181d11b32366c080850501810746079819d8c3257c41a4419981e6193c035410180c636646ce81011b2906560798063020209da0a5c0631cd20404727406b80c6024403587a50b7a06540ce879b0b6e347468a84ab095a347c59194610db903ce04580f31321000e2de85bb0c325e6c001889d07da2244a9e41498116382a07ec0350c5a4a8c031408b806a18b40028063249e13bc28e821b1cc100160318035098a022c00295af0c5a39a49518dcf081613f40f98d9a800b022c0028e368117001407e84ef09ee022a07ec0050b7616dc07e88cb11be05243f18556829303f4465889f00c600d4316814911624a8c20584128293115455a40fd800a16f42dc85bb2f26133c26680090bd20fcc45188e32f9a106c0318dc5157e22c46e9408b80c600d47e18dc4800b16f42dc85bb03a213cc207808b099e1334002814a811716f42dd88cb119e227c44b83eb07da178c7f7406381fa022c0cc8063029207466e785012f26232c44f83491b350526031808b033236a407e803b0b7a16e42dd84f3081e052426784cd029700242f28d8d07d9052607e808b0332103c03184f31b5200ec2de85bb1196233c44f889707ca0faa031c08b033200d455d814b0292018c2eb81d101fa3734730850d043711546cc408b9576052c0a480630bae175407e83c508de022cb2681a90c861fec50a41998332390a0e8c56d08e61e8a0ccc0fd1b8e14340cc8abb00c6074425297a905de39020e8c063029216e40e8845f1a5907460318149029616ec2d0856d2ca506660a58abb0292018c2eb80fd084e14d20a4c0fd0292373c0cc84291b0906660cc82932fc906660a48dcf0592052c55d80fd03a2374c4338dd50c3206642738dc68333052c55d846f0331074607e81491b9e0a4c164814b00c62aec2de85bb084e0f2468b8dc7082a11bc692414980c62aec0cc84ab095a05220ccc2c901fa0f142de8d4105de148a0a4c29300c6052c55d84bd08de558c149814900c61f6c0cc85bb1aae356c0e8821b170d0a4e164814b00c62aec2de85bb094a350417782bd1a850526164814b00c62aec07e80350b7a0aec1498681089a0f2c7348e6f084e0524722846f140a13442ee8d228797018c01a8abb02961a0422693f9059236a42dc85bb02de2e145c48415170d0a4e1648da901fa00ec2dc85b71ce239b4739829308fa0f6215dc2c902962aec07e85b90b6e219c7388e6d0526166c47788f31192225c15d888f1cce103c2008e48859303f416483cb07bb144c73443cb8592373a1e4c0fd0c2636a401d84110a220f2a164c36901f9052e07e814b1c320b241b4c50d0a0a3742164cda902960b24bcc889d1122386407e803b079210a44e98d84859338640a580fd1b5216e42db8e511b920f740b7859b11e6225c447842913a5052e70c8063029616842c180fd1b520da4bcc889d11223c8c164850d1b810b266d480fd00c62aec01d80350e3a1e943d085bd059235046aa8c490956354a1b4c063029616840e88abb0b0603f46d480350e3a01ac3d085bd032a06743cd8dc907ba2e146a08d5502da1294256878f1a2e2cb44a98429136d052e0a5836900c62aec07e806b0f4a16f42dc8195033a1e6c6a78d4509561294256845f1ac22cc4213842927c90da60a58da901fa00ec01a8e4f059220847368613126e39aa0a5c0631b5203f401d85b906d20f740a58265098e2e221eec0fd0a8637221b4c16309de16c2031d7d50b7a16dc6a385bb1ab210841ee858300c62aec01a871d0f421e6c254844f08ea13a4a2e92b719d6334c6b383690f1e252c43a8a8f054e32b2274c51b0ade14fc3db8736889f0f740318035089e146c2d944a98b6e16f46a383dd157615b425444218b6e018c5c543dd80c636a42db8b8b1b8205bc70d421b9b5201ac3d2816f02da391410d8d86852736a46ea816f1ce1018e2dc85b700c613746af40638b72))) (q (ReplayFast.packedGroup 6 0x2dc20f9d7830fa60c9ca398b7103aa07ccafa85d90f2219ac5bb87b30d961ff48d9926083e72e3ca39913f07ca51cc5b88b8d0f9a47fc5b2832703aa2e1c39e801d15ce07141c997830b061f4c9348883110a24f418181f30f1e1adc35a871d16ae2e0c365875d01a6199c39f8c6286070074573947316e207145c687cd24d22224498888b117a0f94193971709165e0c2c189ad13621e7c3b3876d0ed61da436e86d716d6193c3ba94e317060c0c069944487cb2e3400e8ae728e62dc40e2971709165e0c2c18b51171e1a5c1f283730f3e50521f2c6970b110f760fd8eca879b0c240eac39f039a2ddc00e8ae7001a04ac3a1978d07961f443ae82230e1a396c7b486630d7a1ce498a873706c2075c72f8b8b0656126ca0541cd96e20f2cafa8b8b025604ec09b943726b60c240ea8b7107ba411c1e681cc87bb0074573812b0916125436f8b82879b57d4095858329220caa1e5cb8d243e0c2e1858907111a0074573839f0f9a0f1e89f91c8861704ac00e8ae70a920f845c5830b170610f45bb849f0e862b341e393428617127c0e287cd017a1ad482291b521aa22fc44691c90f122e3a181c7d3242a2ddcb8b848b171a007457381c516ae1adc5678b43064e47fc5b28b5f061605d445c864f0ec105d63e9921516ee5c5c2458b8d003a2b9c0ac888b1112202c498830316ae2b3c47c8175168610cc193913c860700745738b8d02b2221c43787d3170e1b3406983030e6e1fbc5b281232ef50c0e06981d707962d9418f812906050f2e06986cd003a2b9c0ac888710de23643e992152f062e1ca9c81fb05460f2c244857309950f2e3b28b772f06160c3e981d7170e007457381c5073e0f8439d854f170a1b845c7913f14c251f4126869716a10f26095843d16ee1d0c2ec8b8b159a411c1e3c553170a51c419543c5838a02f41e28a8926e61e6440288b5295e15221e2c46701ae2a0c24a8491171657d45bb43bd8c2208ac4364367844a1e5a05fc03d05ba17b4aec88330bd224ac05f435f803a3c5a0d9c34d1d95016602c806b0cd6292c193805880b7320c7598be480b301ac02c87d10de2538c03587d100b21bc435e955503fa19e40028017001a016cade90a91d961d6c46083c928de163202dc06b0fa2016437886bd2aaa07f40028017001a1d6c46083c90fa20164035801701d20ef202cc05b000a01ac3e88017001a197c33188b10dca19a402c813b0ee61d443ab89a51cbe29941b384b9160e13e424494930366138c276852906be58ca1b3c06b116204ec3ab864d002e1b943a8805909de19a400285c72a9658cc2768a670a5606dc7868c9913025f147db40598dca198c32f805b00d61f4400b800d06ce016409d8773134a397c1e583c501020f1a1e5c5b50b621f6a1e3cfb929250f161e2828480b3005c1b380592e965d6a02cc0592a9256f21e2c38906be4fe21b3c0050dca1d4c458848b0cd2198c32f8017001a04ec18487731cbe16a488483c480b700143e8848b002e0034b2283670796016c32f8663116219a41fe8e5f097204ec3d98a6506121d5c24481b309c613b42d483c680b7016c1e5c367000a005c00686bd0d7e1b94a2086cf11820f26220862d15a50d9e00b8366878f139427883c59e1a0acc51143a586823f5c284915e80b71f441e2400580b601ac3e88017001a001421c8c8d0de1001603581fd00b6005c002954b09565a12002c06b03fa016c3e88017001a1b3c25c83bd08ee198c458813b0eae1dcc29485271cbe5cdc002405b80b6005cb1983532c89016e3e88017001a016c1d2865f0cc610e4372958906d61cdc72f885926c10e9602d83a5078e129cc0085fd2972152c20443a580b601ac3e883c900d61f4437884a700b660042fe94b9081212c43e883a50f6a4d84857935b28a90f2693386f0878f1f4402d9267078b01ac37843ad802e1d5c1de405b802e016c9e395bc874b2924381436b8f661d0c1ce4261a03e0982099c1330a8e06ccb994349883a41b48ba917306923f621b4c38914760e321b3c0e901610d267c287ed22d50d167f693c6860346a4135911e85ff1dac15d42ef94ea2072176c49b0bed0b2657383ad16650b0e285810485570aac24640898112114a11ac31d0469084e25182128583005c0068de6857b44dc83d82c71fcd000e00188928577000c9db42b1800652d2149c0032ae50a0e001882284ff000c412419f8006067a13bc0030fd5086e001895683e7000c48641d1891625520dbc041200a41aa020c041007a3f5a0cec49305860b047d94199a67a06420cac9bb1fc1046608c82a9068a2e6c1858b988297064417b82d08293259410a411998462e5c18782a9183d04064898a4f1e6e33ec58d927f004623f40cb94ca81fb347420c8b7681e734fc5948b7f19f2314c3e48d13032e16b2035c087006a022c4fe4035811601ac31487d1002e00343ab80f304ca27a4084827f0502046c36289510e1a581cb6896b305661afc00b800d006a105a079c06b0fa21d3c29089f2818313cc8a5408b80d6005c006808b0bc227a47678a1f0275022e04586e900d618a43e8801702761d3c29086ab056209fc14084ef05660c7c0608bb12b7a50dc1a640c184ca3b2c1a9836d23b242c2059c69f0e49022e00b800d01161a7c1938724811701ac37486e3047a27cc33f885480d71f4400b89a100c6) (q (ReplayFast.packedGroup 6 0x89c7ee913b20e2456c8c389d123050a0e85e95fd22d109fe024804b0505098642091e50de90016002844084b705dcbf54203838a02f47a29448805b00b409d4195a8f2151a0b8c28b02e100b6130843b0c4e0f5c27783db005a005400988b10eae1d443ac8203032a005c0fe866b014e1b9478883fd04b6499412f86b106720644513425f82e20b6c28c8a2723c50656193843b0c4e1124101827f0eae09841ed801107ae22c4475904b175e097c932830b02e20b6c28c91e3032a0d24612430b864a0952101c2650eb21d5c130843b0c4e0f5c27783db005a005400888b105160a1c18587c10ee6007437286cf0d0e18ecaa5860b04320c8c12e83690df60ca40c883191f664194101907c8633560c7f48a9d22710c2e3da9809014e11245d7427f8eb2098421d862707b60054008800f1162499cac4877304fe0a2c14398090d163fb42ae427f8876189c1ed800f24ce1dcc4d5958904fe0c2c3bd831886733ab477a87011db90c662a5838a86170f6c00a860707ad09fe21d862707b6003cac4826107ae22c40b885192f19098621d86e902ee3102109c50f077507b61098eca83b71cdc19e881c83732cbc68c849b1ab103b696a94990731027eafa818f0372005c9ff84b303b61eb43d78443088a176c3158db92e2229cc2fc8605026203b4a238043013e10240f686a88373021c08dc01d031d02b602180b1015a27a4bfc40e3a77e1ef2005c801269e05bc00540a78276033c32f866b0d861dcc07183b3063206e434580a681c7033c32f8663002e003436187731cbe1d444c3875701c613bc04392e100b21f4408d89fb16761d2c7c0915520d2098401c8701047e44a49a287131f3909863a58f8122aa41a488680390e020274894411b819e005c00686c30ea2261c04392e100b2046c8694251828a067c43e8338842b0e4c1c783911981046e06786c30ee6038c04392e10cd2005caa580a70d164fb44e640a7819e197c3318017001a1b0c3b98e5f1fda021c97086690fa2157405340e3819e021c97080590cbe19ac3618017001a038c3a88773130e046c0dc868b04c20acc1a290d283ab058410a411b863e038e06786630fa21b0c07187450fde1cb4385873281c7033c331865f0cd61b0c00b800d037222ac4e58a7f04a209fa067c7d1008b1b0c9e483bf0276011436187d12792005c0068715143e43d4193830a808b1f449e480cf1d9e1f449c682b3279217bc02286c30236122c13281d5097253bc06993ed0c965114414836101c62a9a067c7d12792005c00685f90e4a17bc76a87410e121b0c08d89f325720754bc680cf07820feca1b944487831b842b99295097101163e893c900d61b0c00b800d07820f0c39287151daa29fc72e8ad91182195c022877728390f0e3e893c90bf217c430089e116b10f063e893c90d860efe1d385f90d060e6c0dc83270fa24f2436183a70aee1d7a1d3c017001a046c3e887250e2a2b5a178c37515010026ac5883500120bc2010c0212ad90dce115846486b319ec115826b09d50c2e3e886f103721a0c4608ed484ff1f44331865f07fa06e43a4868b04c103161c68871018a005c9b58358818b04c406240e381c62612111c2db2b420672108c2190cd207f49e482111d950836998903c83e7118c8c241d5802e04243348678839b532c13f419b802e190458e40b3802e0424a5040ab83360c240558b8d078a171c00e8327063e0c945a18b6516be2dc4499830b110e2e1c4379539077e02cc0f9419b82ee0f140558b8d0b8e2d0c1598b7106162e1c0e681d516ca1cf41878933110e220c437931b2a72066c05941d585662dc45a183e5060a07340558b8d078a171c1598b7106162e1c00e8ae7093e26bc9ac88d7208e07542a6858316ee2e142af8b8f0656037c5ab820d26aa11aa0f9c0ab171a2e0c35a83c515ce127c0e381230e7a0c3c49988b903e6221c1129208839b0f142e3801d015612fc5738b8d16860acc5b8849f07ca44ea055c0ab1fea0c9405540b393862d5a055c3c5002e2b9c5b881cd170602ac059830907820f2c5bb40b3815607345c186c116e2005c57383c5135e088c5bb849b07825a9c1b080b30cd6261c5a18745061e2d92059c0b304462ddc05581cd17061b045b8801715ce1f441e2956927922d0c5ab80650a6d02ce1e28b710f9e005c57380ab04462ddca9d8907111a26bc5c783a701662d42111c0ab039a2e0c3608b71002e0f144d786690e2e129c347810916a22e3c7d88ecf06e60f0c111938f17121ecc2c194e908b61d7a055c1cd17061b045b887d1079207540558b7683ab0f142a881d5170d0f260e68b8316e2005c57383c506124d64445890307962ddc24d855107922e1a1e5c6c10e2e129c26441cd82ee005c57383c516e22d0c1e58b77039a19a45c383cd26b2221c437813b063e2d941ee9538879b0c2418797430e8a2d921e5c0bd092a1f3c0328efb13ae15441e68b86878b05d45c54303892214ea0f9cae7171a1f345c18a83151105d618183c503e62d0c1e583e917060f940ba43e9878a0f2c5c38b8d0f9a007457381c503e62d0cb8b848b0d6a5d2c5b2830f2d6222e45448887044a52f21e2c1f316865c5c245801d15ce57d42ec8b77170601941d98b7112e2201435688b511120f141f2c31116bd0f1600e8ae7038a02f41d483c50f3250045c343038566) (ReplayFast.packedGroup 6 0x72c09b85c30152068a0d5c4c30355077625f81bda07a02d20cdc327033506e625c81b5937a02d20cdc23d0cde066c33580e9035f00740d5d0930169066e33580e9101d066619389da82eb03a40ba41978cd6245a0cac1ab04e5009e01384da831f005c4f8418ba2de130a0aac2650acd053e1db8376813709bc04d410988160d92077c1eb01dd035e7bc8a6e819f07ac53e40afa3822f9201ac01d0b8e26f4849800d019e172c2e685c90b06122c06b849b1a4216542c880ab1a2e04240dc813b006a0f84184800d0212055436082b319e20ea444388d90e7633240c581cb283a25b40d4814f2f3a30fc057418b801e56240d740358276122c4de800d212605543608487046a06940c4803508ae170472d86f281af035c09d414f834a28bc0a784df147a0a04b8d41098d82135c86687b30f5610341ff8e5f08fe149206bc5c70916160c4de90930592033c59b8591165a035c0848155283a213414083832e361bcc585905d0eae0662099c7ab0dcd04262e382c90396160c2e382c9019e05540c585cd0b96171c2458583137a424c0678b370b222cb406b8b1d06120ea444388d90b920e1caa684c509ae06e4103831f1631035e360839f0335033e2e380cf05da005c19940cf8b8e17dc24c93648167112c5854023804649fc0cb81f711f9005600a81bc8117027cb2d4063960e12fa015cffb20a9007e09d8325002a18ac04f83d72a960f6c007802b005a007c098809f09563b3c062840501e1007e00a809f0fa6007c5f389a0803f29ac31c4015802a00ac08d801702121b4425386eb086a102c016862b0116033c0da8a210ce619fc290839b0e6a1d0c09d83090e9e0b341938017095e3b2c45d89d913ba30045df8bf5176a2f3c5798bf914ee1c7c39186bb024624243198268802b00ac31592a307b6003c031897d002a1eb43d786eb23be36e4261852f032a101a00ac02b002a00744bb84c2802b018c015862b236600b4245801501e20acc4e38180802b00ac016862b07b6003c031897d003a130c06791b3116e1c7400a848b0d1e2b0c125836b053a3b2c3b28af317fa30040ee81c7003e16548d780aa80c700ac407862b07b6004c1eb802b005a122c37186eb00c603c41598cf11a3a04ec18490471932160c0c882db05de430a031c02b0dd618ac1ed800f005a0dac3ad402b8166035c05a813304c2018c0c79093266200aa0c7c0b301ae0984031818e84c304cc05980d7001a18ac3aa874f0eae0d2c13041338166035c006862b026609843e880872fee0d2e37b86c50a421afc7d881090849098605980d704c2063ca1742618166035c00680b50c564ca4397851d0bf219f4340818f04c2093a099c34b026604c41a5c0870ebd07765798bfd18020cc45fd81c70ed6007a059c0b3026204ce09987ff12e904ce05a862b0212424c12796931b720772059c62b0da21e741c5866b2fee2b841c780b30d3e10c41eb83db0bea003c008834b01e2192c203860b09b227b4a648132871f0e2c31586ab0cfa5c4a1c5c01715e602d41c581090862021c24096ce871718ac355867d09910dfe146943086cf3b8c7548eac861713041854349a0fa46a48b38f9111b616121a2d72f2d9e2f6a185d25301690bae8358ead085641e2169c6870d161dca157c01d14990ab61aa86a485071f448294251a43a003442b41d1803a0742127c781091e35242488b34846b122c849981715a908b627796431415089e62b801122163d4a10fd52107bd07a63d783b082db0b1c748413d82961212088d5050c8a121a07ac01d05522f4c91540b5827a481c7748111016a26d489d813d230e41c430a8fdd007a089c8c1843325fa45a4992824f21cd02d67ee80b5231603d40b6851d230203ec277813d230e41c430a958b027a481a0b6c111016a462c07a862d213504468388227027a461c05a918b01ea18b47ee91831c2244bc07c82c7043e439c0f482351dd2481c11684331022044427b8a8d105a20d48c09169251a217c3fb924f0e1a192ca828809107601bc7c3860b051a0b84003804b009206fc04b816d0ce6091c15682af0ee2094211ac4ef045b41c409e91871fba481c988421fa25e04f48c39183043e10cc774421f9fba0b1c09e9187007a087c4a188350fee15a47744227a0e2089c10c813d230e02d48c580f50c5a3f748c1909b225e4c4427b82d52301089e10c813d230e02d48c580f51fba13bc28e918101f6089c838823d0c2a4c44ac5912f05d61c3c17b8f4712d6006c42a86c72cf1089e11b813d827a51b489d413d816a1d5c8c540f59fba456c01f822d23063ba4b6480f5230e1114920861320e22ba490382271136165c2c5893505d615ac3fc816321ce44bc132828305ee0e2c19d8f5e81eb460c774822d22b602d48c590710eae44ec4da830a816b3f7483882dd0c3e03d48ad813d046a5b2405a859f2df244bc38c9180846b03d48ad8fdd20e20b748c1850f15a23ba209ec0f505a6456a07ac13b23063f748388ee90672461c313861f05ba143c38e813d0b9e02d4205841d0bda562c8b4877f01ea03e431f9181225e4bbc99e962705f61d6411a8739209504f68c18fdd20e2187c16e803d0a1e311c8c08719225e03e409e957c8673143c21983bc863310cc1b3430b8852263a02ec05d02410b4e838913b05a6460c28591c706fd0a0e1418ee8844f))))) (q (q (q (ReplayFast.packedGroup 6 0x84c01680152e35084e09d862700a650dc0168327003a003434986711e5203f612780b480a700b409d875929121d5c18f801d001a19a421b943700a6121c3b98f6b10f603f20deca430169014e3da8661086e19a4205802d0c4e04ec3ab87590ea2007400681bd0fc21a24305871b0f6a02d4a448327003a40f478b9061277e014cb708bf1211e060c2429319043a084c83941bd805a10dc09d9437090619a43ac9489003a06f213ec27d05224064287921a852313dc27a8fe884fb406c9108503242d035606a8fc084cf00747b989cf2595089636d8fd4807700ec7ad41f3802a04ea0f7d6a50db1077683d91a9234a02fc7f341b58a3e16ca061cc6f1a2a33c468c8d211a36030c46340ad803a02b20d8c82d0cee35da0d6c01d0941069e29684f70ab6237447387df102e00041f841a58a3a160c06489c8833f02ec78e4195883e2a320c4c24d1c29010602081f882eb0054145818e82a300740064131833e216c133412b803a077208dcfb31d523f5a088c1c503922c0a080ce99058e3be207ed03d1d8e0b32079c01d2c65034696e81f8815f071c4d1409f825610f2015c0230d71007e13289e50322414200ac02b013e05446dc81ef002a075c00f801d23be5a4c1ed93cb286e003c20384892a81027e0158130810f3ecc1158fe4805700ac00fc09f002b005400e801f0236130a00ac02b003a005200fc0b5003a005400f405b931a333a00fc01d2126007c00e9093010e0074849848b00b5005e05780172131031648286ee8163534c922408f82ee2fdc04780c501620acc67f801d165a5c5cba5848b19a20c3c05a84b1094a42cc6a940c5811e2fdc00e82b3165a33fc0e280b10fa657d490a97172e96354c6a0848b19a21ad418796b11172221c1128ab710de2024a9c85491a9902c61598cff003a2cb40478bf71aa2355405881fb018a0f2c0538d4118e602f435d914110a5031600e8b2d038a354cbc280ab039601442a5926319ce32a46a6957119a102c66a8801d165a3b2c55b83050cd233446a98f7d251e02d45498c72811f2fdc68b808f00ca0074596408f9a2e02c46a880c5002e1f440478b2d056633fc0688537014e31ca068c2b319fe005c5968bf70aa2029c6a68c730a9223e4a82896f060a3342062cd511a2e354c24c82908163345c5fb801d2e2e0acc0ba8b2d19fe06fc0588d53097a194c56787cd18e653bc0fd88452e964bb2058c2b319fe00745968bf7014e17646398d4113160aa4668408f8916005c4b08bf2811b00747be408580561bcc00b800d097200ac15a86bd0d7e1ea2035c085011a122202dc6f30ffe04ec015c01f00b60c9c1598087005602c404786eb018a3b2c36086a10d3e0074006831f00d63974053950503e603349789614818b0db40888be481634d6c043801f0d421a7c193801d001a02c425c81d7026e4f2c8c78e5d014e065420188b71839023e01580b126d21f5c04740b1948a06d2047c05b064e0acc00e80b5015e2fac70f402b803e016c19382b3003a09f401587af0fae1bac05a89bd015e4fb4765950501a2121c1ae81ad034a280c17b8afc80570c9c00f83550d421a7c02d82b3003a003404786c12e821bdc245838900561df419e85af065644cc90290771fc60b1c56d408f811e1b8c17680b4811f007c13e805b003a0f54350869f0566003437b84b9071200ac3be845d03ae0074006918f2f0604dc8d8808e8057397439b401f803e1f5c270802b0dd202d2015c1d700b60acc9ad85d92796100c07880c4803f3b3c7d8801d00b602c4043832705660034a1b801f091602bc4de97331956116cb6897fd26d614a401581a6803f0c24079801f2e5d03ce43880fd01e65c14080904716dd016e04382b3064e062402d935b1d9e03a40e581b10dd61b8c25c80f12e522f9470f8ecb070e17fc51b92f109f106c600e8327039603a40c4805b26b63b3c05a848b015e26f49df8a371d95016e1778327031203a415986e9097211bc07484b9055201448c283871676044402d418981d2072c193829505de171437586e3097211bc23b81b1063e01ac8c28ecb177e2f949ad89f9035206240c891b305410bbe07480b50c8e132214ac0e905de02d44de864705290bbe34f85c50dc60d3c4d0806b074e283c1fd42eda91226f2088cee122a210cc8a64055841e015408842d3821e2d02002c00508890b3652a80b4858b0d041d2916082bb057405a40098c360024b6340238b2a008a12fc73f0e35065e3359505032d07a614581e9129d096e00b800d0ea2261a0c7c017031e19ac04382c904b6122c3348b51014e0c246258c1b15fe2e7c03281bf0176038435689011112097c62e927f18c1097e9a68c431e06318212dc669010e0b2412d93e70e21096e0438017031e02c433482c90cd6096c31383db0eae097a12dc0870cd20b2438841a3933a02d20c7c087014e19ac07481f7278e04a409581a304b61f4402c86692542063c16242c98e96491c13282c91f521b0c7f68017278e02c2164c2d3248d0a7631f8f0c8183453406091428523203c05a42818c36490a01ad38f006a5a9a139c4670ac63b4a059c0b3015509bea8d8c58839b05140e64269a48a535c1484261861214f20d9c219036504b642b8f41010604b40dd423d80d601643794235897e5a34261420794063b2a0fbc75705b507ae78b80b48153) (ReplayFast.packedGroup 6 0xc5da93ed22164fbc52e87af27190cce24585c92ee22ff2072c043045a0c44039829b04ca09f407987bb002a3f8c83b911923423bbc30d8a9d2b0244cc416928d1c0a267c8768329147e3aac99e840b0a4a51ba00ec01d01c9044600e8110862300746bc405b803a016a130c01d14a505460a8826080c70074031412d82a204b211ac01d04690c2e00e83968167007405942ab803a0aaa106c01d04190c1e00e837a860b007445242fb803a242a177c01d0fb10bb60a8846a85cb00744f742cd803a1f1a0c5c01d03150aee00e8bea82f700740bd42b5803a2532158c15114bd0abe00e8ae4855b00748484295803a2862148c01d28450a0e0a88f9e85030544460427d803a5d9a13cc01d2c8909ae00e8b2684c7007458a4253803a2bea10dc1510c15085600e8b04842700745924201803a2caa0f6c01d166507ae00e8b0a83c3007457141bd803a2cda0dac01d0379034613580d109a506bea96857e822707cc15a403f807e044c9568897070225748d241ab83e655a2060d1d9018242c20d3cbf103060b7498c41698cd605a40dc41a583e65c7c0f641a3901a603c95181b90a4a17bcb9b8b0681fb0acc678831f01fa02d40d184ab1a39068e0949393037103f6519839f0b8e25dc07e8d2105e2068c1888b5c834702d402c8d210b8e0e7c8238583034613740c041a38b7e411a061c0c30155068619a8c6e830f45943c2916682bb07ccaaa415b803a06aa0a9c1530f29055601782008267188484a83d281fb2fbc5eb90130dda502a012c523004a023a07bc04b01ee1f72075c5192b55039657f8c4b00ca2e7a06ac1f30de5033605d821b05762174172924481931ed40994081803a40f2035c63b2881015600680712f060074261800d02760c9c06693ad00e25e0c00e806b016a05741858fb503220154590406b801a04ec19380cd275a007482680fc801b03240358aeb02760c9c00a80cd275a01c4bc1801d001a50dc06a80431f3e0204bfc834d01ca1d5c07540d580e2032409d8327019a4eb4bc180d50eae110c40480e5864e007407240d580d604ec192801d01aa1cac075c13b003a0034038806b020604dc0648325019a5e0c1c48f6b01d602d41e881911416284a06ac071019204ec19380cd275a5e0c00e844310120392064c06b04ca04ec19280cd00e25e0c00e8435087604dc064971d2882040c0aa872b01d633940c880d482ab0074250826282070d4c61040d587a208a2064c13b00d604dc06a84350a92049476b80c90876099419280cd00e233940ce895f01920c940389783034a0c1a06ac435019210ec13280712f060a24672406b82760c9406680d5016a10d421d806b0192031c1c69069228a06748a88ee11c3e0652035c13b01aa02d421d80712f0600540668191141651040478435003a00341e884bf1f3e309c0358b0724c9035600e80712f060334521813b064a0c9c00e80712f0603340648757018e0e3470f819d212d0336038943724c60334977852508e2023a066d26308a501c6a1b805382b6004c038813b019a014c18f801d001a035408184530c0217cca208ed5231e16cc2d78263050604dc26183d108b25a7206ac0d502b6004c038813b019a014c1928015003a075c12b944102aa098c250836882ab007409d83250026005403881d7097e119c2618435081606840ad80cd00a60c7cb8e944106a2098c34684a1055a055490740d582b601c4245813b019a014c193831f064a00541848583056e0ae407f801b167217ec0eb8f6107120d8475980d50369056e09d80cd063e056a038c13b063e0334038815b80a20adc09293c681cb3b2c0f54071ae2e01c42d740d584ae0da416d407182760c7c066801300a60c9400a801d00e2128406a82ad06d24964157874b18bd0356b8b81ae8027035400996cd00a61f4409d8015067d03563e880cd00a604ec18f837d24560bec36085fd0109033600e800d0276068c06a80cd0fa2005402986f081ab1d5428f862d15b215dca5c860a819b03340e581d70426007414884a102760c9424580150b060ab40c880e4819b04ec193805303222efc7658213003a094c25f82911586068c0668b0709420d4c50c40cd82760c9c192831f00a65c741098137279a18bc2f78127034628943e1820f003a00541488ac304a612fc23381910916160c1848635177e130c20587e11e9a033406a87f3030e46ec0ad8e8b1d7e3adc0d38ebc82b7056c61341879fd23d0c79d81a71e55056e0fc882d0fbe078438387292b0613bc13e85a907be0edc1f5818902b620ac1bc8533042a1a443b482b081ab3cfc7518ec325ee3d24780903513110336233840b0fc2033411592f704f2013c1f788a7106e07e430f8280819b4d6c2c1801d001a035449483d11f3e03342d7818706aa0392148c2130346098c129c19104a5098e00e94371439094e09d832700a65c745df831f03ae1f4c9ad8aab1d95084e05a9717003a290a0dad1f7178d068e02994410a3e04ec0d187b50f5e31f4b6680c926b6004416a81b50b62160490a846083471ed43dc813b003a003436081a30bfa57d464682d52d9a2a5c008846083471b0402980850275014e09d8327063e005400e87590eae189c016948900a646e4109897f0c761af436181a3016a064415541a382aa068c131828704a658b2127c1cb13fe2962109c13b0ee6)) (q (ReplayFast.packedGroup 6 0x4c14743903f20ae2124837402583ce28e2010c21905360994079801522ca41ec81f84b7201208da004cfe715e214348cd4005961a000e14d826501e6000c010800900820014078801511aa06dc0fa8835113201ec043844120122d0421f8bbd021e316c5c9400580060a6c13280150042002446a8041036e07d441a8899004a09f407987bb2e5e02945238e270c96541440490a700ae01ec3248005088a146c8578571046a1edc2eb8298814b0994043c01511aa01fc04380919d223f241c28fe4810f40fc2868eed147e43aa03fcee3147e439203dc2e324922c4c62d8ee31fae0ce48b340539dea3bc405f8eec80830c4403e80530049002600180f3001206b402191b9086e00b405a82510cd20ab2004c0411e1a000c14d8265004200543ab9003036e07d441a889900110106001829b04ca008400a8757200606dc0fa8835113203cc3dd8041001301ec9248c5b1dc61d5c1328015200606dc0fa88351132492462d8b610012459203dc0151d223f9c3368fd6808300543ab900303ea20d444c80411d223f5c7f491f91fc1010600a8757200607d441688c90082012625a919c8083102cac4852b0eae554c020853f24925b2454e875924ce076c8954041a2ba4e54af040218006009413e87bb1f6600843ab907d008241ac024904928620484832859f0816015c75a4049a0d63ab40268049009710a483a40498eae41f429c892c80831d5c07987bb035a0c448dc8437005a03ac20580d110a1008614d8ead1f6600c413e90570006009404890790042010cb66907520fa0c649dc95d520924194992906c80433ab483582eb0042143483a4021a0d6005483d90790c1e19dc6ec858304ca0d54920907511361fe4448928d0b2e20ec03780070092012c0df81cd0491000e012829b04ca09f407987bb002a010483d8ead20ae3ecc018800320fa1d5cad78a7b1d9641e483a972f20d638148fd850d20ca224444a80f9251a2324491939b0fca0084837978b0c92408a010d32d059e206c964400380823ecc13e80f30f76000c7658021062241ac175859f1c0a4192010d0791d9601f40d982e105ee41947e7907480070a6c00a804120f6185c38e8ead1f6600c413e90570cee009413287bb00fe412403d8073010641bc0019073004203ec37f91b9086e1ec4836400387723ab4824804d1f6600c433b81e50536099404880eb20d60294001407b8536010475687bb04ca009413e90571f6601fc824804d0e3a00c400a907b0cee0794048831120d602941da8021010e41bc03d8003857e25740558891113a03dc3ee90752066042c214827b037e01e442484970005021eadb97d90d0a1dca010d06b076a1c7475680a52092005483d86170cee07947d9826520e61bfc043884f104e07fc4ac906f0042149c6394087a0d63ab4018960080ff193c00a907b0cee160c18481fb28620484bad822f051a41941708847120a2204432886111a249dc4ac8247048a41bca1d807309aa37cc2b690728083009414d826504fa03cc3dd807f00820c4408b80c51d224c640728086822f236c5f880e581d60342062c07d04ca251c416885f018a03ac06896e10efe43a410e8eea81a3189c02194310242442c1ab87b504bd031676581b305c20bdc06240418f7603cc14d8265004a01fc02040a5a63204fc28b8bf0808349240208ee303063b12020d249014a0054801822b01a2010441a934f05f206dc0729001027e045c09080f9225502967488fd701ca3f8203fc7572b5e5b3cb618ecb20024024377807f0a1a194203fc0e502da218a012c29b04ca09f407987bb06aa005403f8025035a0c44021807300fa08b4052814f0eae3f0c28e8ecb11aa06cc324900905c20bf421f82fb0dde00f41d582c703f220b442f8eaf2385053e00a9003015605947778ef31d22060c01e814e82cb0054801822b0066087406881651fce053c7f14165a006059c0a79119240a2c048bd81652345059e8d4911d20b645f4878816586fe3f120a7c1f9105a22740a787830b1e447cada917e829f07e441889232b7e05cc88940a5802a41ec83b8ead20ae3ecc837905f03ca00c41dc80ab011e05ac0b280a520fa185c3c181670d3a159448f928d113a03dc4cf82472066119c96286bb10b621f41858205066d0296018905703ca41d43ab851d1d9641e4324907320da03ec296814e804b005416281b7014a009483d90751d5a415c8358677085202ac963859503250096162802520021d5c08dc529011d009616280252d9e5b84762875702965d6a012c0e51d223b1401282c703063b743ab81d881cb08ac214886301a21d5c76590091b9503460d3906302420642052c2c5232e458483b8eef240a2c04214858b0eae5d6c09e886280ff0a6c132809100fe0b1486882c5023602ac5fb88c506ce06fc0b285290a461d5c1a28a7b2d862efc19980a501a241ac13f853081a31d5c53d8ea9147e2e4c38c90e4814b38247548dd880ff0a6c132827d002a06b4188804300fe08b407280ab17ee029428e857b17f6163c60040a5814a466c83a8fe1222e467433b803d0f0613ea052c0a520f63ab483e8fb320be185c3c18031066a4a02052d003014a060c77a8ef31da23a443c1803d01a10296801803303ea20b44188923066a3f9c7f480a51f990cd646281bf13b2277403e80730122059407b8333016a) (q (ReplayFast.packedGroup 6 0x26c407840b01a226e42e880af1d0a4aa447d94ad2616183c98d887526964914319804d00d903460e593c702764d6c094801f0336081c5ec40c59a0e180c682819f017f160c4dc8c2101060a7a052c145028609a204dc261016901b633b8075005e01b4ae487f10fea4a34415809b03c6267a050ca6907960b32046c17717b2323cba5978300e2075c055810f0276023427792491fae1d5c84f85b129723b2c2b88148811b02ac0878fe0810f1294b8b4083800604ea03fc1f30de101f60f9971e80f707cc0fe4037868e0d22005c037001501ce245865a80c7122c106405f8456065202bc1f303a1007e00f875700ae072c18f866900aa492402f8051039650dc1a980ff04aa055a02fc01f06c6095413287570cd2072c02a9249063e0144a1b80ff2075016e52e80b480af102c00f4053a4de447a00fc01f00270acc039805300261f440be80e90396015c2d281b9286e1b040318a5713fe122c09389f705421f442c1830903e6039c1d6939480af014c009807302fa160c159830901d2015c3ab9437278e152c127812500b602d437284ed24923c34073405b80ae4f1c08e805300e605f4a1b824f03960c7cbac805f0a96004c028835505660c24074848b00c60424155967528ea09ac670805b0f920a9c0a682f30745015e0f9963700a601cc0be81cb063e0c9c159805101d207cc33c8a0300261f442c18309278e152c0938a5b00ad01ce039805906c501ce07481b900c71f440f994370d824e0c243935b049d015e9308ecb2e05014e14f81cb00065b9a027c39505ce0ba4098404b8d9a59e2010c0211fc900e683e8f9123524b5401c8585106a459c3fb843522ea588c77a4027856e0ae400d8762804b1f440f98211063e21ca010d0ff01690026615904f182d000e004823d0006007c0048005000605e40c2817f004214a422084452a92297465283f707ea277c39882ec8043000c0c28005058a023a004c003000a1d5c0c29109023500160018179030a05fc02180050eae46e4ad58627005a10dc292821f0cd202d40da8081020e04b4977400580060614081800301d20014001817f00860ad4b4b8291052a08dc0128015001210d4ae280b527da0742004c00302fe0ad4148827902f225940c28015088600240318ac1044e5c7c0ef821680130c148ed4005804a00140018179030a005411e80270042013c1af80b5086a012c02982950b56018c00491a10f6a06bc19840538006010c0bf80a10505013e0018179030a05fc765896502063b2c021829505220ad403e82fd0365009e00180e9047a00940018185008608b40138435011a02d2013c003030a010c1168fc3249e17bc11e8025000a05e40bf801508862974013804b808605fc0418282804f4a5451b8ecb0012040c13740258086000c0bc818502fe177c010815b03721b040d18282804303a4001401f81d2056a002c003030a010c0bc817f0816603c95185df0a4a17bc07881a904da14fc2a080270561000e079827d0006001400f91b9254608dc2f98f470042014c07840218bbe285a00fc29b04ca00540258073003e41ec8d28ef31a7645ca00fc0030636012c0028003009e008400f8057046e08643dd82170bde17ec3178733193213bc5c983431b950086001804f009608dc07987bb0042015c012401f809e007c14d4073800a000c025823704fa014e18d8f5e809f5cbc025c29b000a000c132827d0f7600543ab804f1e1a086432681b7009607d441a8899105a227431f840508ce4924b64883f079e4564819910e809741ac0258eac809f000c14d80150eae1934119821904ca014c3ab804e80a73ecc835907d1d5a4124496804d0a71013e9248041a07e01fa002c0030cde0012019c7bf1f65007e924801e801307748cd40058816000c10c829b04ca09f407987bb002a00140d68311008601cc0048237004a00cc89b8fe720f6466c54e81dd2b5e08b2019c7bb01e609f414d8003035a0c440398009046e0094021840b0432099400a80330082014c82b90791d5a41bc83a906503ca00c41dc80f92772572483e804f2b5e3f0c28e906d045a41dc83982731275014e46a958080830c4403981ad0816086414d826504fa20c4491805300823b44889911b014a0b3c03d40539062248c41a87f720f23ab4837907510760b3c027808680830a6c132831100e620b4946899f065208640208443062a0e22020c043081610d4052805300823b72052c03d106a1fdc05f80a52bfa45c205fc03d12f244c40f8916c814b00f441a87f700860ce4b119175225a0106ad7822d153900ce0d68fb31f9a3f6c7f280411d220d6441a8033016a1fdc21a96231fb1010614d82651f663f947a58e90801308641328015051a00240208fb31d223f347f281b11e950106020905720f23ab483792230062213c94687f7123e588c1678087a0da01ee21a80b48083235401e81f5105a20d4418928d0fee248c9118ed12226446c16796232525002688e8fe720f645f446a803d23f900162058003043209f400a8005051a4fb411b804100ae459415e800880af0a3413e93ed0536000c11b8041036e0864132805700f6415c424906f1b2e385412e407b84fa0a6c13280030432482c02bca7b036e41ac8878ee303ea19dc416928d048e001c3c34041853606dc001821904ca09f407980211e8e1c648048601272a) (ReplayFast.packedGroup 6 0x226c3fc805a8023000409d8ef3218a00447ce90f0800304ec7f38ef3006241ec00991a511aa416c00082dd05ae0af48d491530e1e466c316873305aa13bc8c9812f25fa03ec8b9801707f2011c02690f105ee2a149d9804b10a9005e83d8fe700020b748d482d722a60af412b91a1027605bc0028f8e800341ec009905b234a3f9c779803100be250c8b98835269e1fdc00b91a9233610cc461806f000214248d095af109610d48d94017a0f63bcc7f38013234a0ce48cd4013802601c48d04013801e3f9c09d875723520b742c18013087602d4bb882588027003c7f3813b0eae46a428a82dd0c4e3bcc22490f1043a17b441a934f022a05bc8dc8f8e802301348069165062e14c2007c7d1001e005c4bb8013004a2e7a007c011002e022c0ae807d0e6e1b04022813b12ee004c184800f03e6499411f967b00320694159865c802f00440ae807d0e6e1b0409d8085002d004633480170c4e0f6c008801303e6003c01680c9016a1f4405383fd12c259ec9328056802f004c09d8035031e0acc4fd80350cd2007409d8757002e023c1598663014e01ec3e887b50d821b9416081692d925dc43a3942b0b42030a01ac0a700f61f444bb80d502ba5cbc03f875b091600d435786c10d7a0a04045844107c2541476588c517ea2ff425d8c01038e3e6202bc09b189500d606a848b014225dc5f280fd1d96032c8c280a4803b25dc009800f03e63bb4a95801c802f07cc4bb8013001e4fa400e82c31831004e132813b0612028400781f30da20acc011828b00260d547798ee71cf23ab433a80771456264c30d902f0d361dbc04c891f124e070444e889907421144bc3888b08ce02f40a0880b01c225744b8848b08d23b8c06a8ee5086e01ca009c2b302760c24007897703e60a1c11f8017015603a400983cb014e009432e401782760c2400781f305160d54159802303820e84441931b02c60a1c11f9087002e06f404683cb0bb218dc0f68035085e1a6200bc13b06120d5401181c10742220c98d816312ee028c02b80af176a09045fa85d9002e1a645fe40af801e01940d08c6f0bb202ec1478181043a2d2202bc13b06120d5401181c10742220c98d81630142003c1e595f503a61a642ca80571f161d5c4f185b30a3204e2051c977180231ec03282411a420f2c6a540a18276028c36080a10fa201fa050c0af005a028c23783cb0d82028400781f304b6029c78695ef050e312a057c0a30fa22582051c0a30275029608981b881470acc051932103e61fa4007828704aa521a051c2b303e61fa4007828701460e340ba40a3856625dc0f987e9001e0a1c05084470da2035424587d1055201fc0658ecb05de2e841838b9b172e1f9c10140a18142003c0f99264814309940538f5080b302e4070400f80b208f4334813b0006028411e89770146029ca189505001e0b2c85e40a3814e04ec11e81f30592028409d8977047a4dfc17b81970df202d43ab81f3031e07a40518a4528e9028e05191b902f602943c681871a225bda052d07b20d21e1483e40a1856604ec001813b047a291400f80b505763b840f982c920d245348a990e30c3610bc51f409f84ca0a6a04dcff10f25023610a8e9d040101b61c68153070d016e779907b0ad243c2015cc5f189612743c940238c06008c02d8d0102ee2f6407480ab038200ac678806500da336404f974b1a123314091809b0b42023c56e830319fa176423d808c8137008cb8b848b2e9600ac67886030fa601b407480ab0382075c0bb8bd900b6340c530809b19fa1764683847b2e6231b494a84cb054605840ea883d1411027ebc1802280db323c0368d070c0605dc5ec802b19e2019401180e9015607040eb805b1a0252ec5228cfd091602f41f19373100a201c45a893d08da1e643cf809b1a06063404782391a11026e0158cf100b634041f18603017a05dc5ec8065004603a405581c126e6201445a846d0f4e051c13b8123013d01b6050809b00da340a050cc8f02ee2f64011830d013f5d2c662406d805633c40bb8bd90ca61b443018065004603a405581c100b63404ba597171a1211ec6628ac51ece5cc40918c4318da53bc12681fb00da210c118409b82be00ac678817717b2194c368802301d202ac0e081d70c0611ec89f89212e6233f463680d329de25b40dd8a7912c645440c4838c8057008cafa847b1a12341c07480ab0382016c68086030fa65d2c90a8cc519fa0e4c091873d017a1ad401586e11a06051c17f408d932e323a036c147198a0e4c30188e904ee508405e844710ee33f202dd21f004500ae011808f01d20232011c05b17b2008c012802a80b7008c01596110355008e3018d050056028402d81770056027c6808d050c06028468387cb038e008c2e988ff10de01b4636813b063e323c66281230135008e01586031a0a028402d802b00da31b46828d070f96180c05081c701a6027c680854d011e323c1548cc5024602fc2e888ff10de026c011886b0331026e5ec873d061a0bd2011cc430c06341401580a1033602ac0118d088057056c67886031a12341424d81c703721b0404d80ab24fe240435681ab17b2019406e80e1016e02ec0158c6c8137004c09d402b8da2180c24d8a6d14e2025c621944519b200ac684407980f204d405d80a480db341c35b860301760a3468287cb04c2071c5368a71018a)))) (q (q (ReplayFast.packedGroup 6 0x1f3424e8653141a31ec50880ab25320dd4445888503de361c40f880b127a1a54348879f0d66018402c8093012a5e0c004858300be1e3a013cc6f004600ac63d802d01564a644448931111622f4023821503ae009c0438c70804f125c822802707c2193c02a8440805b03a4015c0470046085463d8c772f0a02ac24f946d208e16442c38c73009e31d2013c6b524f5003e09d800f087602d40078757005610dc21d8009004e07cc1458009005a064402b8063299e0da2016c28701c628ec034402b801e00b421d807f005500b6007843b2e2d003e032807f005a003c05a406584ea002416d8069005e1d443ac80150c4e01ac18e8065254628ea032c62700c901ae313806b237a076a034c191001101968de82b680c3019406e405fa8b61c7c9e04053858e3bfa026c42b08664042020d6fd13060892017c2d10013002401783b3191d00be020805f009a00243e9802f073e07ac0eb974b00aa48540bb913f18fe329c0558bbf0d6a0c3c6c394b110f10136026806900110136020839f03d60224634839f03e600bc026804100be02d402980ab29b64fb4642823f0eda505a026c0c7071a01cc059829b1f3500be074800983d60acc6478cad00820024bc28cb08013002401782b3191e32b402087cb16aa2d8c06f83c6801351b400482b3191e017c6569047009e0432017c02f021a00bc144804d009f283c041884c809b08a40174009801232a2017ccad00be00bc2b08c8e805f32c401789c1015600bca428cad00820a34004805f190a4d0c47e893d262e23ec43a81c70f965d1cc10835b10fe4a9c04a80f9244e2054427402f80e6022a004c04100fe32b4017800904a64d0c483888d009a0acc647811902b1013603f800904a602145a8802f008232b402683552582073c647404d809a5d3c647404d995a01fc004808516a2017c1cf8078801332b400482b3191e00bc02f9047009e502a004c0850566323c656802f00820784960835500122d540f9806080130024017c4ef04510026020808500be32b40268c8f0392411ca058009005e0784027c35502a100bebc088fb26361adc7bd8e950f96413c0cf930b269649140178271065a0cbc027831310723c6a004ccad0082017c64781c92f0223ec98d86b7051a3dec74a860f208e0c2403f8253023200240cf924502aa023a026c08500fe013412989c103c1013602086b7195a1f2c02f81c72686413c0cf930b11f63a147bd931b0c9e183c92281fb009a27040408b3c809b010435b931b248a01349a5867703ca21d4017807f0faa32b43e58b5113ea30b45cb832304e201d41d7829306aa090a042ccad0b2602141598cad0386010402f978102c601fc647940b05e20d541578a31145a047c56f4085856631a46478cad0082164c0b181f3010a098c6478cad0386010402f85932f02241c4469298810b4b041aa80c700c30234042405980c20162047c6b7016253aa046c24d050901e60288327167640a49c54075a48a013403a802f00f1022e0f9800080bf294402f4089991e32645678177177d013e35b80bb072a013c0664085ae8a0d8203fc07f010607cc1329247010a000409d94370116072c044819d00e5022e0f9809f0e95021613281f305b601cc0004081864608ea03fc26513aa07cc3a54017a5de005a034c1d700aa348490f8137024e0a82012c5c7004900ae03480b4801f003c015407d801e347a035c00f00d501560078054801b003c006407b801e2ffa03bc00f18bd018e007806280e7003c27f406f801e16aa034c00f05c9019e007818a80bf003c12c405d801e1a4a02dc00f2095015e007808080a7003c5624047801e31e2020c00f195d00f600a90ad1d96010201dc00f0276000c0568027002a000405484fe80730b7400240378da60002013c00305b5005e293808e8027259c44a89231136200c448928d0c2e3db401d8f712b3605cc06c93da800f00145b0818308523222002c005000e0b441a3801520fa0b6c0c89167233a492477a803711b615ac2c58012800f0b4400a907d05b606440029167233a492477a84b5000e162c0828013860204f46334007800a49248ce907d05a206449ab91671fd210a48fd856b112e069c471805d0e3245d42ad9194800b005c16d82d120fa0054009802d016a001c0028f90800f41f416d81911dea036c0038219034e052c01383290676014a003d2d50c7a20d400387f700cd005e8d3819105b60b4483e80150002467400281051f2200f405a8017081600e201ec015085a011a00bcef505a2005416d91a7233a00147c881051fd241f401e822b1e9610cc69d83e7105a43748478485113a179c561976d002e45fa025c4330c66013433286588073469c46d8038808f003c36980ed18be08647658045947600d617b8026804b003c0ad401d801e04aa00bc07729f50006779800122ca20bc008c13b0022469483d80010eae12dc8d491651de63f9c00b8f8f125a226c40b891105ba01a404b97bc802f04ec00891a520f63bcc7f3800122ca1d5c8d48a29043a43c4488826505ba19348cd83d30b3e058c89b952302410046000900d062e45947f38ef32ff6226c41b801123525f0483d40118c9e416c83d8001201a0c5c8b28fe72ff6226c41b813b1de600c4905894304ca0af43878011002e402485081630266466a00bcfe70002403418b91652ff6) (q (ReplayFast.packedGroup 5 0x160c4e4400b81e6010c0d68066800707cc09d800300260022001c0090002002c0378021056600a4001801c8053002c03d83090046000c143823f118a543c01380711842421a009c0390eae004c01486ef045605b200ec01d0051002e09d8009001600a600981910eae372a00ec07f036e3ccc41a88990c2a193c0098b9300025cbc2c2801d1cf1002e190800b00120086009819c8017000c03f8219001606dc7998835113200540048021006a00cc014842707b216142868e74804301fc10c800b036e3ccc41a88990012185400a8013009a00760098b93000225e48fd802c8017000c01e8219001200e403f8f4d1e6620b441a8831113a248c00582c70c9e005403f807700421854000843f1e9e10d4561801d04ce3f6a005c01300e2002a01ec003001200e43278237002a0a1c01e820b052e03ba01ec009007a0b1c748800900720b5432782370c9e005403f8001087e3d3c125843506e602d201ec0131dba01fc3278013150e34ec896400b80fe44c47bf8fd12266142400540398026064201ac013020100ce0098ea48053004c0298e9e803b01b463e4013856600a4019813b0006004c18f80090446014407a4013802618b409d8003213656bc0f98285063e1d543a780cf2f06281c04e86c9003900ce009803b0053004c01480390c5a07cc0194029802600a40f9825718420da2014c13b001200a403f8013001e00140c1906319120f9c242802b04a900ce84d851f02e100a6009800f12e5006e15b8ff70571004e009807f001204ec00a80410eae006c10c8ecb1c3e4c9416b843e803704ec00a80410eae42b4004807f002600cc00d8029007a2e749928440803700cc09d801500821d5c85680090036004c0468035007900ce09d80410eae002400d801304124bbc03f802901820b5c7f08fd7213e00ca020c01300730b6c004401b802604ec00481f7001204ec00a80010c36004c00d8039007b01fc014803d05ae02447eb403d80fe3b8451f90e2803705dc004813b0026006c3ab8779007a01fc55782d922ce2fc481f403d86e20b64024401b80fe05dc004813b00260b6c014803d1ec6006c8044029a3b20b5c014403989de002438c82f70442426c020401382ee01fc009813b0eae002438781f30eaa5cbc18f922b2b4225ac890801b10aa4db4504839d08f23b2c01e843f07060b4a009c083036e04ec00a804700fe013c022821900fe002400a82a5000200e400281831e9e004c98c8fcd067600d2027c00700110116022903e808f2d84004404581ae161425b402d8b0a3d3a015c0150089009e01381771769009e10c82b3005603a40238bb5042a009c0158023038a) (ReplayFast.packedGroup 4 0x1e0058005000e348403e871d008e000c02482b3004600240f9836f006e010409d83091b12221c434801d01f2003403882d50c5a4a8c02297831842004a006c047009a06dc28681930d3200fa003c00502ee002c003800f00ba016c312829d0435001e0018049086600f2002c00b0012001c002800d001e01340db9249191200940c9400d801205dc0028047032200bc0f980010c2e3224006803b005600b401e400d8012001c002800b005e011c03e81f303220c7c97780210a060c9464480230002185c132804d036e149c00689eb03265e141094007801600240f98007007604ec0c8831f14764bbc03885250035003696385eb0e4d002e09d800b0eae003c2059249001a0c7c3ab800f002d00360268035008e167c021400b856604ec20587ff0022000c3078049008e0c7c0048177007a50dc01688090886110400680710396075c022832b004e01445038033001606744d48019050e014c42a4027804e013a016c0031d96012c016404f809e0e241114027860a009a029c28d301101461468644809f51140134003800641e2026c00320d501260019074808f000c7d94045800641da021c00320c901060019068807b000c75640398006419a01ac00320f900ce146820e805b000c8244029800641b2010c00320e5007600182de8027))) (q (ReplayFast.packedGroup 2 0xa402a92fd039600144e28e1e800f05dc03f800f00720c7c01e80150002000c30780110046004cb58888710de011c0248433005a002c0fd88092a721524003401781d200240069125008100160028254802700140884011800a01da007c00502310036002838c80170014618400798a2001600382750009) (q (ReplayFast.packedGroup 1 0x5c0bb807f0012003c01c80230002007c4e2800d008100060bb803d001201fc0078039002a0004001860f00460c7c02380070062012401688090882) (ReplayFast.packedGroup 0 0x566)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35172 : (runProg 6 (evenMask 217) (s35172,get4 s35172 0) p35172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h68 h74 h76 h82 h88 h90 h102 h108 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,(R Z7118 u74 74),(R u1 Z3 1)⟩,⟨Z927,Z4282,(R Z7754 u108 108),Z927⟩,⟨Z1812,(R (R (R Z5284 u38 38) u102 102) u126 126),Z1812,Z1812⟩,⟨(R u113 Z2534 113),(R (R Z6351 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R Z7218 u82 82),(R u65 Z226 65)⟩,⟨Z1122,(R (R Z4556 u38 38) u102 102),Z1122,Z1122⟩,⟨Z2024,(R Z5521 u90 90),Z2024,Z2024⟩,⟨(R u113 Z2732 113),(R (R Z6726 u68 68) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3761,Z7356,(R u65 Z447 65)⟩,⟨Z1388,Z4791,Z1388,Z1388⟩,⟨Z2145,(R (R Z5719 u38 38) u102 102),Z2145,Z2145⟩,⟨(R u49 Z2921 49),(R Z6815 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z712,Z4002,(R (R Z7546 u24 24) u88 88),Z712⟩,⟨Z1529,(R Z5156 u126 126),Z1529,Z1529⟩,⟨Z2347,Z5857,Z2347,Z2347⟩,⟨Z3185,(R (R Z6948 u24 24) u88 88),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3458,(R Z7144 u74 74),(R u65 Z28 65)⟩,⟨Z978,(R Z4390 u90 90),(R Z7790 u108 108),Z978⟩,⟨Z1829,(R Z5328 u90 90),Z1829,Z1829⟩,⟨(R u49 Z2551 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z281,Z3645,(R Z7245 u82 82),Z281⟩,⟨(R Z1180 u88 88),(R (R Z4600 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2051 u38 38),(R Z5547 u90 90),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2792,(R (R Z6744 u68 68) u74 74),Z2792,Z2792⟩⟩,⟨⟨(R u15 Z530 15),Z3811,Z7442,(R u15 Z530 15)⟩,⟨(R u76 Z1437 76),(R Z4858 u126 126),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2183 u108 108),(R (R (R Z5760 u38 38) u102 102) u126 126),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2975,(R Z6846 u68 68),Z2975,Z2975⟩⟩,⟨⟨(R u79 Z742 79),(R Z4136 u90 90),(R (R Z7562 u24 24) u88 88),(R u79 Z742 79)⟩,⟨(R Z1627 u24 24),Z5200,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2375,(R Z6023 u68 68),Z2375,Z2375⟩,⟨(R u63 Z3239 63),Z6995,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R Z7170 u74 74),(R u1 Z45 1)⟩,⟨Z1025,Z4446,(R Z7847 u108 108),Z1025⟩,⟨(R (R Z1868 u68 68) u108 108),Z5363,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2624 113),Z6579,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3690,(R Z7277 u82 82),(R u15 Z318 15)⟩,⟨Z1293,Z4658,Z1293,Z1293⟩,⟨Z2081,Z5587,Z2081,Z2081⟩,⟨(R u127 Z2840 127),(R (R Z6760 u68 68) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z618,Z3849,(R (R Z7511 u24 24) u88 88),Z618⟩,⟨Z1482,Z5063,Z1482,Z1482⟩,⟨Z2230,(R (R Z5789 u38 38) u102 102),Z2230,Z2230⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6876 u68 68) u108 108),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4176,(R Z7626 u108 108),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5227 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6115 u24 24) u74 74) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),(R (R (R Z7048 u74 74) u82 82) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z147,Z3557,(R Z7195 u82 82),Z147⟩,⟨Z1074,Z4494,Z1074,Z1074⟩,⟨(R Z1920 u102 102),(R (R (R Z5389 u38 38) u102 102) u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u124 Z2681 124),(R Z6655 u108 108),(R u124 Z2681 124),(R u124 Z2681 124)⟩⟩,⟨⟨(R Z378 u24 24),Z3727,(R (R Z7308 u24 24) u88 88),(R Z378 u24 24)⟩,⟨Z1341,(R Z4726 u126 126),Z1341,Z1341⟩,⟨Z2121,(R (R Z5663 u38 38) u102 102),Z2121,Z2121⟩,⟨Z2886,(R (R (R Z6795 u24 24) u68 68) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z669,Z3885,(R (R Z7527 u24 24) u88 88),Z669⟩,⟨Z1506,(R Z5111 u90 90),Z1506,Z1506⟩,⟨Z2295,(R (R Z5808 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u124 (R Z3122 u108 108) 124),(R Z6904 u82 82),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4224,Z7697,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,Z5265,Z1765,Z1765⟩,⟨(R Z2505 u108 108),(R Z6195 u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3319,(R (R (R (R Z7090 u24 24) u74 74) u88 88) u108 108),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3395,(R Z7126 u74 74),(R u1 Z9 1)⟩,⟨Z948,(R Z4310 u126 126),(R Z7760 u108 108),Z948⟩,⟨Z1817,Z5295,Z1817,Z1817⟩,⟨(R u113 Z2538 113),(R (R Z6361 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3617,(R (R Z7222 u82 82) u108 108),(R u65 Z237 65)⟩,⟨(R Z1127 u82 82),Z4568,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2029,(R Z5528 u90 90),Z2029,Z2029⟩,⟨(R u113 Z2743 113),(R Z6730 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z455 u74 74),Z3765,Z7392,(R Z455 u74 74)⟩,⟨Z1394,(R Z4816 u90 90),Z1394,Z1394⟩,⟨Z2149,(R (R (R Z5724 u38 38) u102 102) u126 126),Z2149,Z2149⟩,⟨(R u113 Z2940 113),(R Z6828 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4016 u38 38) u102 102),(R (R Z7550 u24 24) u88 88),(R Z719 u74 74)⟩,⟨(R (R Z1549 u90 90) u126 126),(R (R Z5160 u38 38) u102 102),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨Z2352,(R (R Z5962 u68 68) u82 82),Z2352,Z2352⟩,⟨Z3197,(R (R (R Z6954 u24 24) u88 88) u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R (R Z7153 u74 74) u108 108),(R u65 Z32 65)⟩,⟨Z985,(R Z4406 u90 90),(R Z7811 u108 108),Z985⟩,⟨Z1833,(R Z5333 u90 90),Z1833,Z1833⟩,⟨(R u113 Z2572 113),Z6483,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z290,Z3661,(R Z7251 u82 82),Z290⟩,⟨Z1241,(R (R Z4608 u38 38) u102 102),Z1241,Z1241⟩,⟨Z2063,(R (R (R Z5552 u38 38) u90 90) u102 102),Z2063,Z2063⟩,⟨(R (R Z2803 u102 102) u126 126),(R (R Z6748 u68 68) u82 82),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3817,(R (R Z7490 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1447,Z4864,Z1447,Z1447⟩,⟨(R (R Z2188 u74 74) u108 108),Z5764,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R Z2987 u60 60),(R Z6854 u68 68),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u79 Z746 79),Z4146,(R (R Z7566 u24 24) u88 88),(R u79 Z746 79)⟩,⟨(R Z1631 u24 24),Z5204,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R Z6047 u24 24) u88 88),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u63 Z3247 63),(R Z7028 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u1 Z89 1)⟩,⟨Z1048,Z4454,Z1048,Z1048⟩,⟨Z1885,(R Z5372 u126 126),Z1885,Z1885⟩,⟨(R u113 Z2635 113),Z6595,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3697,(R (R Z7283 u82 82) u108 108),(R u79 Z335 79)⟩,⟨Z1297,Z4678,Z1297,Z1297⟩,⟨Z2099,(R (R Z5608 u38 38) u102 102),Z2099,Z2099⟩,⟨(R u127 Z2849 127),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z630 15),Z3868,(R (R Z7515 u24 24) u88 88),(R u15 Z630 15)⟩,⟨Z1492,(R Z5074 u90 90),Z1492,Z1492⟩,⟨(R Z2240 u108 108),(R (R Z5793 u38 38) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6882 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4198 u90 90),(R Z7647 u108 108),(R u15 Z768 15)⟩,⟨(R Z1734 u38 38),(R Z5232 u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2465,(R Z6139 u74 74),Z2465,Z2465⟩,⟨(R u63 Z3268 63),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3566,(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z163 u12 12)⟩,⟨Z1082,(R Z4510 u126 126),Z1082,Z1082⟩,⟨Z1978,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1978,Z1978⟩,⟨(R u124 Z2690 124),(R Z6675 u108 108),(R u124 Z2690 124),(R u124 Z2690 124)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3733,(R (R Z7314 u24 24) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1351,(R Z4767 u126 126),Z1351,Z1351⟩,⟨Z2133,(R (R Z5675 u38 38) u102 102),Z2133,Z2133⟩,⟨Z2897,(R (R (R Z6799 u24 24) u68 68) u88 88),Z2897,Z2897⟩⟩,⟨⟨Z682,Z3911,(R (R Z7532 u24 24) u88 88),Z682⟩,⟨Z1510,Z5128,Z1510,Z1510⟩,⟨Z2318,(R (R (R Z5815 u38 38) u102 102) u126 126),Z2318,Z2318⟩,⟨(R u63 Z3126 63),(R Z6910 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4238,Z7701,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1785,Z5270,Z1785,Z1785⟩,⟨(R u49 Z2515 49),(R Z6211 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R (R (R Z7094 u24 24) u74 74) u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,(R (R Z7132 u74 74) u108 108),(R u65 Z20 65)⟩,⟨Z965,(R (R Z4335 u38 38) u102 102),Z7766,Z965⟩,⟨Z1821,Z5304,Z1821,Z1821⟩,⟨(R u49 Z2543 49),(R (R Z6373 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z247,Z3632,(R Z7227 u82 82),Z247⟩,⟨(R Z1153 u24 24),(R Z4588 u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2037,(R Z5535 u90 90),Z2037,Z2037⟩,⟨Z2755,(R (R (R (R Z6734 u24 24) u68 68) u74 74) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R Z480 u12 12),Z3773,(R (R Z7402 u24 24) u88 88),(R Z480 u12 12)⟩,⟨Z1405,(R Z4822 u90 90),Z1405,Z1405⟩,⟨Z2153,(R Z5749 u126 126),Z2153,Z2153⟩,⟨(R u113 Z2952 113),(R Z6832 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z726 15),Z4026,(R (R Z7554 u24 24) u88 88),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5168,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2360,(R Z5991 u68 68),Z2360,Z2360⟩,⟨Z3201,(R (R Z6958 u24 24) u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R (R Z7158 u74 74) u108 108),(R u1 Z37 1)⟩,⟨(R Z995 u24 24),(R (R Z4419 u90 90) u126 126),(R Z7834 u108 108),(R Z995 u24 24)⟩,⟨Z1837,Z5342,Z1837,Z1837⟩,⟨(R u49 Z2597 49),Z6539,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3668,(R Z7256 u82 82),(R Z297 u102 102)⟩,⟨Z1260,(R (R (R Z4620 u38 38) u102 102) u126 126),Z1260,Z1260⟩,⟨Z2073,(R (R (R (R Z5558 u38 38) u90 90) u102 102) u126 126),Z2073,Z2073⟩,⟨(R u63 Z2808 63),(R (R Z6752 u68 68) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3829,(R (R (R Z7496 u24 24) u88 88) u108 108),(R u79 Z555 79)⟩,⟨Z1464,(R (R Z4871 u38 38) u102 102),Z1464,Z1464⟩,⟨Z2193,(R Z5773 u126 126),Z2193,Z2193⟩,⟨(R u124 Z3005 124),(R Z6866 u68 68),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4155 u38 38) u102 102),Z7587,(R u79 Z750 79)⟩,⟨(R Z1656 u88 88),Z5211,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2399 u102 102) u126 126),Z6075,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u127 Z3252 127),Z7036,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3525,(R Z7184 u82 82),(R u1 Z104 1)⟩,⟨Z1053,(R Z4468 u126 126),Z1053,Z1053⟩,⟨(R Z1894 u38 38),Z5376,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2653,Z6615,Z2653,Z2653⟩⟩,⟨⟨(R u79 Z344 79),Z3704,(R Z7287 u82 82),(R u79 Z344 79)⟩,⟨Z1302,Z4694,Z1302,Z1302⟩,⟨Z2107,(R (R Z5618 u38 38) u102 102),Z2107,Z2107⟩,⟨Z2859,(R (R (R Z6779 u24 24) u68 68) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z646 79),Z3876,(R (R Z7519 u24 24) u88 88),(R u79 Z646 79)⟩,⟨Z1497,(R (R Z5079 u38 38) u102 102),Z1497,Z1497⟩,⟨Z2247,(R (R Z5798 u38 38) u102 102),Z2247,Z2247⟩,⟨(R u124 Z3106 124),(R Z6892 u74 74),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z788 79),Z4206,Z7674,(R u79 Z788 79)⟩,⟨Z1753,Z5247,Z1753,Z1753⟩,⟨Z2478,(R Z6155 u74 74),Z2478,Z2478⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3579,(R (R (R Z7208 u24 24) u82 82) u88 88),(R Z167 u12 12)⟩,⟨Z1086,(R (R Z4519 u38 38) u102 102),Z1086,Z1086⟩,⟨Z2006,(R (R Z5473 u38 38) u102 102),Z2006,Z2006⟩,⟨Z2696,Z6695,Z2696,Z2696⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3745,(R (R Z7318 u24 24) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1361,Z4774,Z1361,Z1361⟩,⟨Z2137,(R (R Z5708 u38 38) u102 102),Z2137,Z2137⟩,⟨(R Z2907 u88 88),(R (R (R Z6803 u24 24) u68 68) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z690,(R (R Z3939 u38 38) u102 102),(R (R Z7536 u24 24) u88 88),Z690⟩,⟨Z1514,(R (R Z5139 u38 38) u102 102),Z1514,Z1514⟩,⟨Z2328,Z5824,Z2328,Z2328⟩,⟨(R u63 Z3137 63),(R Z6915 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z885,(R Z4250 u126 126),Z7722,Z885⟩,⟨Z1789,Z5274,Z1789,Z1789⟩,⟨(R u113 Z2526 113),(R Z6227 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,(R Z7100 u74 74),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,(R Z7139 u74 74),(R u65 Z24 65)⟩,⟨Z970,(R Z4378 u90 90),Z7784,Z970⟩,⟨Z1825,Z5317,Z1825,Z1825⟩,⟨(R u49 Z2547 49),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3639,(R Z7237 u82 82),(R Z270 u38 38)⟩,⟨Z1174,(R (R Z4594 u38 38) u102 102),Z1174,Z1174⟩,⟨Z2047,(R (R (R Z5542 u38 38) u90 90) u102 102),Z2047,Z2047⟩,⟨Z2771,(R (R Z6738 u68 68) u74 74),Z2771,Z2771⟩⟩,⟨⟨Z484,Z3797,(R (R Z7407 u24 24) u88 88),Z484⟩,⟨(R u124 Z1427 124),(R (R Z4829 u38 38) u102 102),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2167,(R (R Z5755 u38 38) u102 102),Z2167,Z2167⟩,⟨(R u113 Z2958 113),(R Z6837 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4046 u126 126),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5195,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2369 u38 38),(R Z6007 u68 68),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3234 63),Z6986,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R (R Z7163 u74 74) u108 108),(R u1 Z41 1)⟩,⟨(R (R Z1020 u68 68) u82 82),Z4430,(R Z7843 u108 108),(R (R Z1020 u68 68) u82 82)⟩,⟨Z1850,(R (R Z5354 u38 38) u102 102),Z1850,Z1850⟩,⟨(R u49 Z2610 49),Z6555,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3683,(R Z7263 u82 82),(R u15 Z305 15)⟩,⟨(R Z1283 u90 90),Z4636,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2077 u102 102),(R Z5569 u90 90),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u63 Z2824 63),(R (R Z6756 u68 68) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z3842,(R (R Z7500 u24 24) u88 88),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1471,Z4878,Z1471,Z1471⟩,⟨Z2212,Z5779,Z2212,Z2212⟩,⟨(R u63 Z3031 63),(R Z6871 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4168,Z7617,(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5222 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6095,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z7044 u74 74) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,(R Z7190 u82 82),(R u65 Z128 65)⟩,⟨Z1064,Z4482,Z1064,Z1064⟩,⟨Z1912,(R (R Z5383 u38 38) u102 102),Z1912,Z1912⟩,⟨(R Z2671 u60 60),(R Z6635 u108 108),(R Z2671 u60 60),(R Z2671 u60 60)⟩⟩,⟨⟨Z364,Z3719,(R (R Z7293 u24 24) u88 88),Z364⟩,⟨Z1306,(R Z4708 u126 126),Z1306,Z1306⟩,⟨Z2112,(R (R Z5654 u38 38) u102 102),Z2112,Z2112⟩,⟨(R Z2882 u24 24),(R Z6791 u68 68),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z657 79),Z3881,(R (R Z7523 u24 24) u88 88),(R u79 Z657 79)⟩,⟨Z1502,(R Z5103 u90 90),Z1502,Z1502⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R Z5803 u38 38) u102 102),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u124 Z3115 124),(R Z6900 u74 74),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4217 u38 38) u102 102),(R Z7692 u108 108),(R u79 Z792 79)⟩,⟨(R Z1760 u102 102),(R (R Z5259 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2501 u108 108),(R (R (R Z6177 u24 24) u82 82) u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3299 127),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3593,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u1 Z211 1)⟩,⟨Z1096,Z4534,Z1096,Z1096⟩,⟨Z2015,(R (R Z5478 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u49 Z2717 49),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3756,Z7332,(R u1 Z414 1)⟩,⟨Z1370,(R Z4783 u126 126),Z1370,Z1370⟩,⟨Z2141,Z5713,Z2141,Z2141⟩,⟨(R Z2911 u88 88),(R Z6808 u68 68),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z705,Z3984,(R (R (R Z7541 u24 24) u88 88) u108 108),Z705⟩,⟨Z1518,Z5149,Z1518,Z1518⟩,⟨Z2342,Z5839,Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z6935,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z889,Z4266,Z7732,Z889⟩,⟨Z1798,(R (R Z5279 u38 38) u102 102),Z1798,Z1798⟩,⟨(R u113 Z2530 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R Z7105 u74 74),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,(R Z7119 u74 74),(R u1 Z4 1)⟩,⟨Z936,Z4290,Z7755,Z936⟩,⟨Z1813,Z5292,Z1813,Z1813⟩,⟨(R u113 Z2535 113),(R (R Z6355 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3614,(R Z7219 u82 82),(R u65 Z227 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4560,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2025,(R Z5522 u90 90),Z2025,Z2025⟩,⟨(R u113 Z2733 113),(R Z6727 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3762,Z7375,(R u65 Z449 65)⟩,⟨Z1390,Z4795,Z1390,Z1390⟩,⟨Z2146,(R (R Z5720 u38 38) u102 102),Z2146,Z2146⟩,⟨(R u49 Z2926 49),(R Z6816 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z713,Z4006,(R (R (R Z7547 u24 24) u88 88) u108 108),Z713⟩,⟨Z1534,(R (R Z5157 u38 38) u102 102),Z1534,Z1534⟩,⟨Z2348,(R Z5955 u68 68),Z2348,Z2348⟩,⟨Z3194,(R (R Z6949 u24 24) u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,(R (R Z7147 u74 74) u108 108),(R u65 Z29 65)⟩,⟨Z979,(R Z4394 u90 90),Z7794,Z979⟩,⟨Z1830,(R Z5329 u90 90),Z1830,Z1830⟩,⟨(R u113 Z2568 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z284,Z3647,(R Z7246 u82 82),Z284⟩,⟨Z1181,(R (R Z4602 u38 38) u102 102),Z1181,Z1181⟩,⟨(R Z2053 u38 38),(R Z5548 u90 90),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R Z6745 u68 68) u74 74),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u15 Z531 15),Z3813,Z7462,(R u15 Z531 15)⟩,⟨(R u124 Z1438 124),(R (R Z4859 u38 38) u102 102),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R (R Z2184 u74 74) u108 108),Z5761,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2983,(R Z6848 u68 68),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z743 79),Z4138,(R (R Z7563 u24 24) u88 88),(R u79 Z743 79)⟩,⟨(R Z1628 u24 24),Z5201,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2378,(R Z6031 u74 74),Z2378,Z2378⟩,⟨(R u63 Z3241 63),Z7005,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3508,(R Z7171 u74 74),(R u65 Z68 65)⟩,⟨Z1038,Z4448,Z7852,Z1038⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5364 u38 38) u102 102),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2632 113),(R Z6583 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3691,(R (R Z7278 u82 82) u108 108),(R u15 Z320 15)⟩,⟨Z1294,Z4660,Z1294,Z1294⟩,⟨(R Z2082 u102 102),Z5598,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u127 Z2841 127),(R (R Z6761 u68 68) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z619 15),Z3854,(R (R Z7512 u24 24) u88 88),(R u15 Z619 15)⟩,⟨Z1483,(R (R Z5064 u38 38) u102 102),Z1483,Z1483⟩,⟨(R Z2236 u108 108),(R (R Z5790 u38 38) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6877 u68 68) u108 108),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4186 u126 126),Z7631,(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5228 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6119 u74 74),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,(R (R Z7050 u74 74) u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z148,Z3559,(R Z7201 u82 82),Z148⟩,⟨Z1075,Z4498,Z1075,Z1075⟩,⟨(R Z1922 u102 102),Z5393,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u124 Z2684 124),Z6659,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R Z379 u24 24),Z3729,(R (R Z7309 u24 24) u88 88),(R Z379 u24 24)⟩,⟨Z1343,(R Z4754 u90 90),Z1343,Z1343⟩,⟨Z2128,Z5665,Z2128,Z2128⟩,⟨Z2888,(R (R (R Z6796 u24 24) u68 68) u88 88),Z2888,Z2888⟩⟩,⟨⟨Z671,Z3886,(R (R Z7528 u24 24) u88 88),Z671⟩,⟨Z1507,(R (R Z5114 u90 90) u126 126),Z1507,Z1507⟩,⟨Z2300,(R (R (R Z5810 u38 38) u102 102) u126 126),Z2300,Z2300⟩,⟨(R u124 (R Z3123 u108 108) 124),(R Z6905 u82 82),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4226,Z7698,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1770,(R Z5267 u126 126),Z1770,Z1770⟩,⟨(R u49 Z2509 49),(R Z6199 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R (R (R Z7091 u24 24) u74 74) u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3397,(R Z7127 u74 74),(R u1 Z12 1)⟩,⟨Z950,Z4332,(R Z7761 u108 108),Z950⟩,⟨Z1818,(R Z5297 u126 126),Z1818,Z1818⟩,⟨(R u113 Z2540 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3618,(R Z7224 u82 82),(R u65 Z238 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4574,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2030,(R (R Z5531 u90 90) u126 126),Z2030,Z2030⟩,⟨(R u113 Z2744 113),(R (R (R Z6731 u68 68) u74 74) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z465,Z3767,Z7397,Z465⟩,⟨Z1395,(R (R (R Z4817 u38 38) u90 90) u102 102),Z1395,Z1395⟩,⟨Z2150,Z5732,Z2150,Z2150⟩,⟨(R u113 Z2943 113),(R Z6829 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z720 u74 74),Z4018,(R (R Z7551 u24 24) u88 88),(R Z720 u74 74)⟩,⟨(R (R Z1551 u90 90) u126 126),(R (R Z5161 u38 38) u102 102),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨Z2354,(R (R Z5963 u68 68) u82 82),Z2354,Z2354⟩,⟨Z3198,(R (R Z6955 u24 24) u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R Z7154 u74 74),(R u65 Z34 65)⟩,⟨Z986,(R Z4408 u90 90),(R Z7824 u108 108),Z986⟩,⟨Z1834,(R Z5336 u90 90),Z1834,Z1834⟩,⟨(R u113 Z2573 113),Z6507,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z294,Z3663,(R (R Z7252 u82 82) u108 108),Z294⟩,⟨Z1254,(R (R Z4610 u38 38) u102 102),Z1254,Z1254⟩,⟨Z2064,(R (R (R Z5554 u38 38) u90 90) u102 102),Z2064,Z2064⟩,⟨(R (R Z2804 u102 102) u126 126),(R (R Z6749 u68 68) u82 82),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3823,(R (R Z7491 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1452,(R (R Z4868 u38 38) u102 102),Z1452,Z1452⟩,⟨Z2189,Z5768,Z2189,Z2189⟩,⟨(R Z2989 u60 60),(R Z6855 u68 68),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u79 Z747 79),Z4152,Z7569,(R u79 Z747 79)⟩,⟨Z1644,Z5205,Z1644,Z1644⟩,⟨(R Z2396 u102 102),Z6063,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3248 127),(R Z7030 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3521,(R Z7175 u82 82),(R u1 Z90 1)⟩,⟨Z1049,Z4456,Z1049,Z1049⟩,⟨Z1886,(R (R Z5373 u38 38) u102 102),Z1886,Z1886⟩,⟨(R u113 Z2636 113),Z6603,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3699,(R (R Z7284 u82 82) u108 108),(R u79 Z340 79)⟩,⟨Z1298,Z4680,Z1298,Z1298⟩,⟨Z2102,Z5609,Z2102,Z2102⟩,⟨(R u127 Z2850 127),(R Z6768 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z631 15),Z3873,(R (R Z7516 u24 24) u88 88),(R u15 Z631 15)⟩,⟨Z1494,Z5076,Z1494,Z1494⟩,⟨Z2241,(R (R (R Z5795 u38 38) u102 102) u126 126),Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R Z6883 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4200 u90 90),Z7648,(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1735 u38 38),(R (R Z5234 u90 90) u126 126),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2468,(R Z6143 u74 74),Z2468,Z2468⟩,⟨(R u63 Z3272 63),(R Z7066 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z164,Z3572,(R (R (R Z7205 u24 24) u82 82) u88 88),Z164⟩,⟨Z1083,Z4516,Z1083,Z1083⟩,⟨Z2001,(R Z5424 u90 90),Z2001,Z2001⟩,⟨(R u124 Z2691 124),(R Z6679 u108 108),(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R Z401 u68 68),Z3735,(R (R (R Z7315 u24 24) u88 88) u108 108),(R Z401 u68 68)⟩,⟨Z1355,Z4768,Z1355,Z1355⟩,⟨Z2134,(R (R Z5676 u38 38) u102 102),Z2134,Z2134⟩,⟨Z2899,(R (R (R Z6800 u24 24) u68 68) u88 88),Z2899,Z2899⟩⟩,⟨⟨Z684,(R Z3919 u90 90),(R (R Z7533 u24 24) u88 88),Z684⟩,⟨Z1511,(R (R Z5129 u38 38) u102 102),Z1511,Z1511⟩,⟨Z2319,Z5819,Z2319,Z2319⟩,⟨(R u63 Z3127 63),(R Z6911 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4240,Z7702,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1786,Z5271,Z1786,Z1786⟩,⟨(R u49 Z2518 49),(R (R Z6215 u82 82) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R Z7097 u74 74),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R Z7133 u74 74),(R u65 Z21 65)⟩,⟨Z966,(R (R Z4336 u38 38) u102 102),Z7768,Z966⟩,⟨Z1822,Z5307,Z1822,Z1822⟩,⟨(R u49 Z2544 49),(R (R Z6374 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z249,Z3633,(R Z7229 u82 82),Z249⟩,⟨(R Z1154 u24 24),(R (R Z4590 u38 38) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2038,(R Z5538 u90 90),Z2038,Z2038⟩,⟨Z2762,(R (R Z6735 u68 68) u74 74),Z2762,Z2762⟩⟩,⟨⟨(R Z481 u12 12),Z3774,(R (R Z7403 u24 24) u88 88),(R Z481 u12 12)⟩,⟨(R (R Z1418 u12 12) u60 60),(R Z4823 u90 90),(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨Z2154,(R Z5751 u126 126),Z2154,Z2154⟩,⟨(R u113 Z2953 113),(R (R Z6834 u68 68) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z728 15),Z4030,(R (R Z7555 u24 24) u88 88),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5189 u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2361,(R Z5995 u68 68),Z2361,Z2361⟩,⟨Z3202,Z6970,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R Z7159 u74 74),(R u1 Z38 1)⟩,⟨Z1005,(R (R Z4420 u90 90) u126 126),(R Z7836 u108 108),Z1005⟩,⟨Z1838,Z5348,Z1838,Z1838⟩,⟨(R u49 Z2598 49),Z6543,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3670,(R Z7257 u82 82),(R Z298 u102 102)⟩,⟨Z1274,Z4626,Z1274,Z1274⟩,⟨Z2074,(R Z5562 u90 90),Z2074,Z2074⟩,⟨(R u63 Z2811 63),(R (R Z6753 u68 68) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3830,(R (R Z7497 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1465,(R (R Z4872 u38 38) u102 102),Z1465,Z1465⟩,⟨Z2197,Z5774,Z2197,Z2197⟩,⟨(R (R Z3016 u90 90) u126 126),(R Z6868 u68 68),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4156 u38 38) u102 102),(R Z7592 u108 108),(R u79 Z751 79)⟩,⟨(R Z1657 u88 88),Z5212,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2400 u102 102) u126 126),Z6079,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨(R u127 Z3253 127),(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z113,Z3536,(R Z7186 u82 82),Z113⟩,⟨Z1057,Z4470,Z1057,Z1057⟩,⟨(R Z1896 u38 38),Z5378,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2666,Z6619,Z2666,Z2666⟩⟩,⟨⟨(R u79 Z346 79),Z3706,(R Z7290 u82 82),(R u79 Z346 79)⟩,⟨Z1303,Z4696,Z1303,Z1303⟩,⟨Z2108,(R (R Z5621 u38 38) u102 102),Z2108,Z2108⟩,⟨Z2871,(R Z6780 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z647 79),Z3878,(R (R Z7520 u24 24) u88 88),(R u79 Z647 79)⟩,⟨Z1499,(R Z5087 u126 126),Z1499,Z1499⟩,⟨Z2253,(R (R Z5799 u38 38) u102 102),Z2253,Z2253⟩,⟨(R u124 Z3108 124),(R Z6895 u74 74),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4210,Z7687,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1754,Z5248,Z1754,Z1754⟩,⟨Z2479,(R Z6159 u74 74),Z2479,Z2479⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R (R Z7083 u24 24) u74 74) u88 88),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨Z194,Z3581,(R (R (R Z7209 u24 24) u82 82) u88 88),Z194⟩,⟨Z1093,(R (R Z4520 u38 38) u102 102),Z1093,Z1093⟩,⟨Z2007,(R (R Z5474 u38 38) u102 102),Z2007,Z2007⟩,⟨Z2700,Z6703,Z2700,Z2700⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3746,(R (R Z7319 u24 24) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1364,(R (R Z4775 u38 38) u102 102),Z1364,Z1364⟩,⟨Z2138,Z5710,Z2138,Z2138⟩,⟨(R Z2908 u88 88),(R (R (R Z6804 u24 24) u68 68) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z691,Z3943,(R (R Z7537 u24 24) u88 88),Z691⟩,⟨Z1515,Z5144,Z1515,Z1515⟩,⟨Z2329,Z5828,Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R Z6916 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z886,(R Z4258 u90 90),(R Z7724 u108 108),Z886⟩,⟨Z1791,(R Z5276 u126 126),Z1791,Z1791⟩,⟨(R u113 Z2527 113),(R (R Z6239 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R Z7101 u74 74),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R (R Z7140 u74 74) u108 108),(R u65 Z25 65)⟩,⟨Z972,(R Z4384 u90 90),Z7786,Z972⟩,⟨Z1826,(R (R Z5318 u38 38) u102 102),Z1826,Z1826⟩,⟨(R u49 Z2548 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3641,(R Z7239 u82 82),(R Z272 u38 38)⟩,⟨(R Z1176 u88 88),(R (R Z4596 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2048,(R Z5543 u90 90),Z2048,Z2048⟩,⟨(R Z2776 u38 38),(R (R Z6739 u68 68) u74 74),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z485 u12 12),Z3799,(R (R Z7408 u24 24) u88 88),(R Z485 u12 12)⟩,⟨(R u76 Z1428 76),Z4849,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2168,(R (R Z5756 u38 38) u102 102),Z2168,Z2168⟩,⟨Z2961,(R Z6838 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z735 15),Z4122,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5197,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2370 u38 38),(R (R Z6011 u68 68) u108 108),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3235 63),Z6990,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R (R Z7164 u74 74) u108 108),(R u1 Z42 1)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4432,(R Z7844 u108 108),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1856,Z5356,Z1856,Z1856⟩,⟨(R u113 Z2621 113),Z6559,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3684,(R Z7264 u82 82),(R u15 Z308 15)⟩,⟨(R Z1285 u90 90),Z4638,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2078 u102 102),(R Z5581 u90 90),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u63 Z2826 63),(R (R Z6757 u68 68) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108),Z3843,(R (R Z7505 u24 24) u88 88),(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108)⟩,⟨Z1478,Z4894,Z1478,Z1478⟩,⟨Z2214,Z5780,Z2214,Z2214⟩,⟨(R u63 Z3036 63),(R Z6873 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4170,(R Z7618 u108 108),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5224 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6103 u74 74) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z7045 u74 74) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3542,(R Z7191 u82 82),(R u65 Z129 65)⟩,⟨Z1070,Z4488,Z1070,Z1070⟩,⟨Z1917,(R (R Z5384 u38 38) u102 102),Z1917,Z1917⟩,⟨(R Z2672 u60 60),Z6639,(R Z2672 u60 60),(R Z2672 u60 60)⟩⟩,⟨⟨Z366,Z3724,Z7296,Z366⟩,⟨Z1307,Z4710,Z1307,Z1307⟩,⟨Z2113,Z5656,Z2113,Z2113⟩,⟨(R Z2883 u24 24),(R Z6792 u68 68),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z658 79),Z3882,(R (R Z7524 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1503,(R Z5104 u90 90),Z1503,Z1503⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z5804 u38 38) u102 102),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u124 (R Z3118 u108 108) 124),(R Z6901 u82 82),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4218 u38 38) u102 102),Z7694,(R u79 Z793 79)⟩,⟨(R Z1761 u102 102),Z5260,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2502 u108 108),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3300 127),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3594,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u1 Z213 1)⟩,⟨Z1110,Z4538,Z1110,Z1110⟩,⟨Z2016,(R (R (R Z5480 u38 38) u102 102) u126 126),Z2016,Z2016⟩,⟨(R u49 Z2719 49),(R Z6720 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3758,Z7350,(R u1 Z415 1)⟩,⟨Z1371,(R Z4785 u90 90),Z1371,Z1371⟩,⟨Z2142,(R Z5716 u126 126),Z2142,Z2142⟩,⟨Z2912,(R Z6810 u68 68),Z2912,Z2912⟩⟩,⟨⟨Z706,Z3986,(R (R Z7542 u24 24) u88 88),Z706⟩,⟨Z1519,Z5151,Z1519,Z1519⟩,⟨Z2343,Z5847,Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z6939,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z917,Z4270,(R Z7736 u108 108),Z917⟩,⟨Z1799,(R (R Z5280 u38 38) u102 102),Z1799,Z1799⟩,⟨(R u113 Z2531 113),Z6311,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,(R Z7106 u74 74),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3392,(R Z7122 u74 74),(R u1 Z5 1)⟩,⟨Z937,Z4294,Z7758,Z937⟩,⟨Z1814,Z5293,Z1814,Z1814⟩,⟨(R u113 Z2536 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3615,(R Z7220 u82 82),(R u65 Z232 65)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4562,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2027,(R (R (R Z5523 u38 38) u90 90) u102 102),Z2027,Z2027⟩,⟨(R u113 Z2738 113),(R Z6728 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3763,Z7384,(R u65 Z450 65)⟩,⟨Z1392,(R (R Z4804 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2147,(R (R Z5721 u38 38) u102 102),Z2147,Z2147⟩,⟨(R u49 Z2927 49),(R Z6817 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z717,Z4012,(R (R Z7548 u24 24) u88 88),Z717⟩,⟨Z1540,(R (R Z5158 u38 38) u102 102),Z1540,Z1540⟩,⟨Z2349,(R (R Z5959 u68 68) u74 74),Z2349,Z2349⟩,⟨Z3195,(R (R Z6950 u24 24) u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,(R Z7150 u74 74),(R u65 Z30 65)⟩,⟨Z980,(R Z4400 u90 90),Z7795,Z980⟩,⟨Z1831,(R Z5330 u90 90),Z1831,Z1831⟩,⟨(R u113 Z2569 113),Z6423,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z285,Z3649,(R Z7247 u82 82),Z285⟩,⟨Z1235,(R (R Z4604 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2061,(R (R Z5550 u90 90) u126 126),Z2061,Z2061⟩,⟨(R Z2801 u126 126),(R (R Z6746 u68 68) u74 74),(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3814,Z7488,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u124 (R u76 Z1439 76) 124),Z4861,(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R (R Z2185 u74 74) u108 108),Z5762,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2984,(R Z6850 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z744 79),Z4140,(R (R Z7564 u24 24) u88 88),(R u79 Z744 79)⟩,⟨Z1629,Z5202,Z1629,Z1629⟩,⟨Z2381,(R Z6035 u82 82),Z2381,Z2381⟩,⟨(R u63 Z3244 63),Z7006,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u82 82),Z3510,(R Z7172 u74 74),(R (R (R Z87 u68 68) u74 74) u82 82)⟩,⟨Z1045,Z4450,Z1045,Z1045⟩,⟨(R (R Z1870 u68 68) u108 108),Z5366,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2633 113),Z6587,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3692,(R Z7279 u82 82),(R u79 Z331 79)⟩,⟨Z1295,Z4664,Z1295,Z1295⟩,⟨Z2083,(R (R Z5599 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u127 Z2846 127),(R (R Z6762 u68 68) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z621 15),Z3861,(R (R Z7513 u24 24) u88 88),(R u15 Z621 15)⟩,⟨Z1490,Z5066,Z1490,Z1490⟩,⟨(R Z2237 u108 108),(R (R Z5791 u38 38) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6878 u68 68),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4188 u126 126),Z7632,(R u15 Z766 15)⟩,⟨Z1712,(R Z5229 u90 90),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6131 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7051 u74 74) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z160,Z3560,(R (R (R Z7202 u24 24) u82 82) u88 88),Z160⟩,⟨Z1076,Z4500,Z1076,Z1076⟩,⟨Z1923,Z5404,Z1923,Z1923⟩,⟨(R u124 Z2687 124),Z6663,(R u124 Z2687 124),(R u124 Z2687 124)⟩⟩,⟨⟨Z383,Z3730,(R (R Z7310 u24 24) u88 88),Z383⟩,⟨Z1349,Z4757,Z1349,Z1349⟩,⟨Z2130,(R Z5671 u126 126),Z2130,Z2130⟩,⟨Z2891,(R (R (R Z6797 u24 24) u68 68) u88 88),Z2891,Z2891⟩⟩,⟨⟨Z678,Z3895,(R (R Z7529 u24 24) u88 88),Z678⟩,⟨Z1508,(R (R Z5118 u38 38) u102 102),Z1508,Z1508⟩,⟨Z2303,(R (R Z5811 u38 38) u102 102),Z2303,Z2303⟩,⟨Z3124,(R Z6906 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4232,Z7699,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1773,(R (R Z5268 u38 38) u102 102),Z1773,Z1773⟩,⟨(R u49 Z2511 49),(R Z6203 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R (R (R Z7092 u24 24) u74 74) u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3399,(R Z7128 u74 74),(R u1 Z18 1)⟩,⟨Z961,(R (R Z4333 u38 38) u102 102),(R Z7762 u108 108),Z961⟩,⟨Z1819,Z5299,Z1819,Z1819⟩,⟨Z2541,(R (R Z6367 u24 24) u88 88),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z239 65),Z3619,(R Z7225 u82 82),(R u65 Z239 65)⟩,⟨Z1129,Z4576,Z1129,Z1129⟩,⟨Z2035,(R Z5532 u90 90),Z2035,Z2035⟩,⟨(R u113 Z2745 113),(R (R Z6732 u68 68) u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z476,Z3769,(R (R Z7400 u24 24) u88 88),Z476⟩,⟨Z1396,(R Z4818 u90 90),Z1396,Z1396⟩,⟨Z2151,Z5733,Z2151,Z2151⟩,⟨(R u113 Z2946 113),(R Z6830 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z722 u74 74),Z4022,(R (R (R Z7552 u24 24) u88 88) u108 108),(R Z722 u74 74)⟩,⟨(R (R Z1552 u90 90) u126 126),(R (R Z5162 u38 38) u102 102),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨Z2355,(R (R Z5964 u68 68) u82 82),Z2355,Z2355⟩,⟨Z3199,(R (R Z6956 u24 24) u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R Z7156 u74 74),Z35⟩,⟨Z990,(R (R Z4417 u90 90) u126 126),(R Z7826 u108 108),Z990⟩,⟨Z1835,(R (R Z5339 u90 90) u126 126),Z1835,Z1835⟩,⟨(R u113 Z2575 113),Z6518,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3665,(R Z7254 u82 82),(R Z295 u102 102)⟩,⟨Z1256,(R (R Z4612 u38 38) u102 102),Z1256,Z1256⟩,⟨Z2065,(R (R (R Z5555 u38 38) u90 90) u102 102),Z2065,Z2065⟩,⟨(R (R Z2805 u102 102) u126 126),(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z550 79),Z3826,(R (R Z7492 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1455,(R (R Z4869 u38 38) u102 102),Z1455,Z1455⟩,⟨Z2191,Z5769,Z2191,Z2191⟩,⟨Z2990,(R Z6862 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4153 u38 38) u102 102),Z7572,(R u79 Z748 79)⟩,⟨(R Z1653 u88 88),(R Z5207 u126 126),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2397 u126 126),Z6067,(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨(R u127 Z3249 127),Z7031,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3522,(R Z7177 u82 82),(R u1 Z91 1)⟩,⟨Z1051,Z4458,Z1051,Z1051⟩,⟨(R Z1892 u38 38),Z5374,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2645,Z6607,Z2645,Z2645⟩⟩,⟨⟨(R u79 Z341 79),Z3701,(R (R Z7285 u82 82) u108 108),(R u79 Z341 79)⟩,⟨Z1299,Z4682,Z1299,Z1299⟩,⟨Z2104,Z5610,Z2104,Z2104⟩,⟨(R u127 Z2852 127),(R Z6775 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z634 15),Z3874,(R (R (R Z7517 u24 24) u88 88) u108 108),(R u15 Z634 15)⟩,⟨Z1495,Z5077,Z1495,Z1495⟩,⟨Z2243,(R (R Z5796 u38 38) u102 102),Z2243,Z2243⟩,⟨(R u124 Z3099 124),(R (R Z6884 u74 74) u82 82),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z786 79),Z4202,Z7670,(R u79 Z786 79)⟩,⟨Z1736,Z5237,Z1736,Z1736⟩,⟨Z2469,(R Z6147 u74 74),Z2469,Z2469⟩,⟨(R u63 Z3273 63),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3574,(R (R (R Z7206 u24 24) u82 82) u88 88),(R Z165 u12 12)⟩,⟨Z1084,(R (R Z4517 u38 38) u102 102),Z1084,Z1084⟩,⟨Z2002,(R (R Z5455 u38 38) u102 102),Z2002,Z2002⟩,⟨Z2692,(R Z6683 u108 108),Z2692,Z2692⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3739,(R (R Z7316 u24 24) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1356,(R Z4770 u90 90),Z1356,Z1356⟩,⟨Z2135,(R (R (R Z5679 u38 38) u102 102) u126 126),Z2135,Z2135⟩,⟨Z2902,(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),Z2902,Z2902⟩⟩,⟨⟨Z688,Z3927,(R (R (R Z7534 u24 24) u88 88) u108 108),Z688⟩,⟨Z1512,(R Z5137 u126 126),Z1512,Z1512⟩,⟨Z2326,(R Z5822 u126 126),Z2326,Z2326⟩,⟨(R u63 Z3128 63),(R (R Z6912 u82 82) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4242,Z7706,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1787,Z5272,Z1787,Z1787⟩,⟨(R u49 Z2524 49),(R Z6219 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R Z7098 u74 74),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,(R Z7136 u74 74),(R u65 Z22 65)⟩,⟨Z967,Z4340,(R Z7777 u108 108),Z967⟩,⟨Z1823,(R Z5311 u126 126),Z1823,Z1823⟩,⟨(R u49 Z2545 49),(R (R Z6375 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z258,Z3635,(R Z7231 u82 82),Z258⟩,⟨Z1167,(R (R Z4592 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2039,(R Z5539 u90 90),Z2039,Z2039⟩,⟨Z2764,(R (R Z6736 u68 68) u74 74),Z2764,Z2764⟩⟩,⟨⟨(R Z482 u12 12),Z3793,(R (R Z7404 u24 24) u88 88),(R Z482 u12 12)⟩,⟨Z1425,(R (R Z4825 u90 90) u126 126),Z1425,Z1425⟩,⟨Z2155,(R (R Z5753 u38 38) u102 102),Z2155,Z2155⟩,⟨(R u113 Z2955 113),(R Z6835 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z730 15),Z4034,(R (R Z7556 u24 24) u88 88),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5193,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2364,(R Z5999 u68 68),Z2364,Z2364⟩,⟨Z3203,Z6981,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R Z7160 u74 74),(R u1 Z39 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4422,Z7839,(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1845,Z5352,Z1845,Z1845⟩,⟨(R u49 Z2608 49),Z6547,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3680,(R (R Z7260 u82 82) u108 108),(R Z299 u102 102)⟩,⟨Z1280,Z4630,Z1280,Z1280⟩,⟨Z2075,(R Z5563 u90 90),Z2075,Z2075⟩,⟨(R u63 Z2814 63),(R (R Z6754 u68 68) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z557 79),Z3831,(R (R Z7498 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1469,(R (R Z4873 u38 38) u102 102),Z1469,Z1469⟩,⟨Z2198,Z5775,Z2198,Z2198⟩,⟨Z3018,(R (R Z6869 u68 68) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z752 79),Z4158,Z7596,(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5213 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2401,(R Z6083 u108 108),Z2401,Z2401⟩,⟨(R u127 Z3254 127),(R (R Z7040 u74 74) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,(R Z7187 u82 82),(R u65 Z126 65)⟩,⟨Z1058,(R (R Z4478 u38 38) u102 102),Z1058,Z1058⟩,⟨Z1897,(R Z5381 u126 126),Z1897,Z1897⟩,⟨(R Z2668 u60 60),Z6623,(R Z2668 u60 60),(R Z2668 u60 60)⟩⟩,⟨⟨Z349,Z3716,(R Z7291 u82 82),Z349⟩,⟨Z1304,Z4698,Z1304,Z1304⟩,⟨Z2109,Z5639,Z2109,Z2109⟩,⟨Z2880,(R Z6785 u68 68),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z648 79),Z3879,(R (R Z7521 u24 24) u88 88),(R u79 Z648 79)⟩,⟨Z1500,(R Z5088 u90 90),Z1500,Z1500⟩,⟨(R Z2263 u60 60),(R (R (R Z5801 u38 38) u102 102) u126 126),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3110 124),(R (R Z6896 u74 74) u108 108),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4214,Z7688,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1758,(R (R Z5249 u38 38) u102 102),Z1758,Z1758⟩,⟨Z2494,(R Z6163 u74 74),Z2494,Z2494⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R (R Z7084 u24 24) u74 74) u88 88),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3589,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u1 Z200 1)⟩,⟨Z1094,Z4522,Z1094,Z1094⟩,⟨Z2009,(R (R Z5476 u38 38) u102 102),Z2009,Z2009⟩,⟨(R u49 Z2706 49),(R (R Z6713 u68 68) u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z406,Z3747,Z7321,Z406⟩,⟨Z1366,Z4777,Z1366,Z1366⟩,⟨Z2139,Z5711,Z2139,Z2139⟩,⟨(R Z2909 u88 88),(R (R (R Z6805 u24 24) u68 68) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z694,Z3978,(R (R Z7538 u24 24) u88 88),Z694⟩,⟨Z1516,(R Z5147 u126 126),Z1516,Z1516⟩,⟨Z2330,Z5832,Z2330,Z2330⟩,⟨(R u127 Z3162 127),Z6931,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z887,(R Z4259 u90 90),(R Z7726 u108 108),Z887⟩,⟨Z1796,(R (R Z5277 u38 38) u102 102),Z1796,Z1796⟩,⟨(R u113 Z2528 113),Z6283,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3353,(R (R Z7102 u74 74) u108 108),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3455,(R Z7142 u74 74),(R u65 Z26 65)⟩,⟨Z973,(R (R (R Z4386 u38 38) u90 90) u102 102),(R Z7788 u108 108),Z973⟩,⟨Z1827,Z5323,Z1827,Z1827⟩,⟨(R u49 Z2549 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z275,Z3642,(R (R Z7243 u82 82) u108 108),Z275⟩,⟨(R Z1177 u88 88),(R (R Z4597 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2049,(R Z5544 u90 90),Z2049,Z2049⟩,⟨(R Z2778 u38 38),(R (R Z6740 u68 68) u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z512,Z3800,(R (R Z7409 u24 24) u88 88),Z512⟩,⟨(R u124 Z1429 124),(R (R Z4850 u38 38) u102 102),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2170,(R (R Z5757 u38 38) u102 102),Z2170,Z2170⟩,⟨Z2965,(R Z6842 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z739 15),Z4126,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5198,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2371,(R Z6015 u68 68),Z2371,Z2371⟩,⟨(R u63 Z3237 63),Z6991,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R (R Z7165 u74 74) u108 108),(R u1 Z43 1)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R Z4436 u38 38) u102 102),(R Z7845 u108 108),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R Z1865 u108 108),Z5359,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2622 113),Z6563,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3686,(R Z7271 u82 82),(R u15 Z309 15)⟩,⟨(R Z1286 u90 90),(R Z4646 u126 126),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2079 u102 102),(R (R Z5583 u90 90) u126 126),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u127 Z2834 127),(R (R Z6758 u68 68) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z3847,(R (R (R Z7507 u24 24) u88 88) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1480,(R Z5059 u90 90),Z1480,Z1480⟩,⟨Z2215,Z5783,Z2215,Z2215⟩,⟨(R u63 Z3037 63),(R (R Z6874 u68 68) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z758,Z4172,Z7622,Z758⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5225 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6111 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R (R Z7046 u74 74) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3543,(R Z7193 u82 82),(R u65 Z130 65)⟩,⟨Z1071,Z4490,Z1071,Z1071⟩,⟨(R Z1918 u102 102),(R (R Z5386 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2673 u60 60),Z6643,(R Z2673 u60 60),(R Z2673 u60 60)⟩⟩,⟨⟨(R Z376 u24 24),Z3725,Z7305,(R Z376 u24 24)⟩,⟨Z1308,(R Z4718 u126 126),Z1308,Z1308⟩,⟨Z2115,Z5659,Z2115,Z2115⟩,⟨(R Z2884 u24 24),(R (R (R Z6793 u24 24) u68 68) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z659 79),Z3883,(R (R Z7525 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1504,(R Z5105 u90 90),Z1504,Z1504⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R (R Z5806 u38 38) u102 102) u126 126),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z6902 u82 82),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4219 u38 38) u102 102),Z7695,(R u79 Z794 79)⟩,⟨Z1762,Z5261,Z1762,Z1762⟩,⟨(R Z2503 u108 108),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3317,(R (R (R Z7088 u24 24) u74 74) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3595,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u65 Z221 65)⟩,⟨Z1111,(R Z4550 u126 126),Z1111,Z1111⟩,⟨Z2019,Z5495,Z2019,Z2019⟩,⟨(R u113 Z2727 113),(R Z6722 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3759,Z7351,(R u1 Z426 1)⟩,⟨Z1375,Z4789,Z1375,Z1375⟩,⟨Z2143,(R (R Z5717 u38 38) u102 102),Z2143,Z2143⟩,⟨(R u49 Z2914 49),(R Z6812 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z707,(R Z3994 u90 90),(R (R Z7544 u24 24) u88 88),Z707⟩,⟨Z1520,Z5152,Z1520,Z1520⟩,⟨Z2344,(R Z5849 u126 126),Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z6945,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z922,(R (R Z4278 u38 38) u102 102),Z7739,Z922⟩,⟨Z1800,(R (R Z5281 u38 38) u102 102),Z1800,Z1800⟩,⟨(R u113 Z2532 113),Z6315,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3373,(R Z7109 u74 74),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3393,(R (R Z7123 u74 74) u108 108),(R u1 Z8 1)⟩,⟨Z941,Z4298,(R Z7759 u108 108),Z941⟩,⟨Z1815,Z5294,Z1815,Z1815⟩,⟨(R u113 Z2537 113),(R (R Z6359 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3616,(R Z7221 u82 82),(R u65 Z233 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4564,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2028,(R Z5525 u90 90),Z2028,Z2028⟩,⟨(R u113 Z2739 113),(R Z6729 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3764,(R Z7388 u108 108),(R u65 Z452 65)⟩,⟨Z1393,(R Z4815 u90 90),Z1393,Z1393⟩,⟨Z2148,(R (R Z5722 u38 38) u102 102),Z2148,Z2148⟩,⟨(R u49 Z2932 49),(R Z6822 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4014 u38 38) u102 102),(R (R Z7549 u24 24) u88 88),(R Z718 u74 74)⟩,⟨(R (R Z1548 u90 90) u126 126),(R (R Z5159 u38 38) u102 102),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨Z2351,(R (R Z5960 u68 68) u74 74),Z2351,Z2351⟩,⟨Z3196,(R (R Z6952 u24 24) u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R Z7151 u74 74),(R u65 Z31 65)⟩,⟨Z984,(R Z4402 u90 90),(R Z7808 u108 108),Z984⟩,⟨Z1832,(R (R (R Z5331 u38 38) u90 90) u102 102),Z1832,Z1832⟩,⟨(R u113 Z2570 113),(R Z6475 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z287,Z3651,(R Z7248 u82 82),Z287⟩,⟨Z1236,(R (R Z4606 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2062,(R (R (R Z5551 u38 38) u90 90) u102 102),Z2062,Z2062⟩,⟨(R Z2802 u102 102),(R (R Z6747 u68 68) u74 74),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3816,(R (R Z7489 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u124 (R u76 Z1440 76) 124),Z4863,(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,⟨(R (R Z2186 u74 74) u108 108),Z5763,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R Z2986 u60 60),(R (R Z6851 u68 68) u108 108),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u79 Z745 79),Z4142,(R (R Z7565 u24 24) u88 88),(R u79 Z745 79)⟩,⟨(R Z1630 u24 24),Z5203,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2387,Z6043,Z2387,Z2387⟩,⟨(R u63 Z3245 63),(R Z7027 u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨Z88,Z3514,(R Z7173 u82 82),Z88⟩,⟨Z1046,Z4452,Z1046,Z1046⟩,⟨Z1871,Z5369,Z1871,Z1871⟩,⟨(R u113 Z2634 113),Z6591,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3694,(R Z7282 u82 82),(R u79 Z334 79)⟩,⟨Z1296,Z4676,Z1296,Z1296⟩,⟨Z2084,Z5601,Z2084,Z2084⟩,⟨(R u127 Z2847 127),(R (R Z6763 u68 68) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z622 15),Z3866,(R (R Z7514 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1491,(R Z5072 u126 126),Z1491,Z1491⟩,⟨(R Z2238 u108 108),(R (R Z5792 u38 38) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3056 127),(R Z6881 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4190,Z7646,(R u15 Z767 15)⟩,⟨(R Z1733 u38 38),(R Z5231 u90 90),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2454,(R Z6135 u74 74),Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R (R Z7052 u74 74) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3561,(R (R (R Z7203 u24 24) u82 82) u88 88),(R Z162 u12 12)⟩,⟨Z1081,Z4502,Z1081,Z1081⟩,⟨Z1977,(R Z5414 u126 126),Z1977,Z1977⟩,⟨(R u124 Z2688 124),Z6667,(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨Z394,Z3732,(R (R Z7313 u24 24) u88 88),Z394⟩,⟨Z1350,(R (R Z4759 u38 38) u102 102),Z1350,Z1350⟩,⟨Z2131,(R (R Z5673 u38 38) u102 102),Z2131,Z2131⟩,⟨Z2896,(R (R (R Z6798 u24 24) u68 68) u88 88),Z2896,Z2896⟩⟩,⟨⟨Z680,Z3907,(R (R Z7530 u24 24) u88 88),Z680⟩,⟨Z1509,Z5127,Z1509,Z1509⟩,⟨Z2304,(R (R (R Z5813 u38 38) u102 102) u126 126),Z2304,Z2304⟩,⟨(R u63 Z3125 63),(R Z6908 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4234,(R Z7700 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1774,Z5269,Z1774,Z1774⟩,⟨(R u49 Z2514 49),(R Z6207 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R (R (R Z7093 u24 24) u74 74) u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,(R Z7131 u74 74),(R u65 Z19 65)⟩,⟨Z964,(R (R Z4334 u38 38) u102 102),Z7765,Z964⟩,⟨Z1820,Z5300,Z1820,Z1820⟩,⟨(R u49 Z2542 49),(R (R Z6371 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z244,Z3620,(R Z7226 u82 82),Z244⟩,⟨(R Z1150 u24 24),Z4580,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2036,(R (R (R Z5533 u38 38) u90 90) u102 102),Z2036,Z2036⟩,⟨Z2753,(R (R Z6733 u68 68) u74 74),Z2753,Z2753⟩⟩,⟨⟨Z478,Z3771,(R (R Z7401 u24 24) u88 88),Z478⟩,⟨Z1399,(R Z4819 u90 90),Z1399,Z1399⟩,⟨Z2152,(R Z5737 u126 126),Z2152,Z2152⟩,⟨(R u113 Z2947 113),(R Z6831 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z723 u74 74),Z4024,(R (R Z7553 u24 24) u88 88),(R Z723 u74 74)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5164 u38 38) u102 102) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2358,(R (R (R Z5975 u24 24) u68 68) u88 88),Z2358,Z2358⟩,⟨Z3200,(R (R Z6957 u24 24) u88 88),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R Z7157 u74 74),(R u1 Z36 1)⟩,⟨(R Z992 u24 24),(R (R Z4418 u90 90) u126 126),(R Z7833 u108 108),(R Z992 u24 24)⟩,⟨Z1836,Z5341,Z1836,Z1836⟩,⟨Z2594,Z6535,Z2594,Z2594⟩⟩,⟨⟨(R Z296 u102 102),Z3666,(R Z7255 u82 82),(R Z296 u102 102)⟩,⟨Z1259,(R (R (R Z4618 u38 38) u102 102) u126 126),Z1259,Z1259⟩,⟨Z2066,(R (R (R Z5556 u38 38) u90 90) u102 102),Z2066,Z2066⟩,⟨Z2806,(R (R Z6751 u68 68) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z551 79),Z3827,(R (R Z7494 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1456,(R (R Z4870 u38 38) u102 102),Z1456,Z1456⟩,⟨Z2192,Z5770,Z2192,Z2192⟩,⟨(R u124 Z2994 124),(R (R Z6864 u68 68) u108 108),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4154 u38 38) u102 102),(R Z7583 u108 108),(R u79 Z749 79)⟩,⟨Z1655,(R Z5208 u90 90),Z1655,Z1655⟩,⟨(R (R Z2398 u102 102) u126 126),Z6071,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u127 Z3250 127),Z7035,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,(R Z7179 u82 82),(R u1 Z92 1)⟩,⟨Z1052,(R Z4466 u126 126),Z1052,Z1052⟩,⟨(R Z1893 u38 38),Z5375,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2647,(R Z6611 u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z343 79),Z3703,(R (R Z7286 u82 82) u108 108),(R u79 Z343 79)⟩,⟨Z1300,(R Z4692 u126 126),Z1300,Z1300⟩,⟨Z2105,Z5613,Z2105,Z2105⟩,⟨Z2855,(R Z6778 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z645 79),Z3875,(R (R Z7518 u24 24) u88 88),(R u79 Z645 79)⟩,⟨Z1496,Z5078,Z1496,Z1496⟩,⟨Z2244,(R (R Z5797 u38 38) u102 102),Z2244,Z2244⟩,⟨(R u124 Z3101 124),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z787 79),Z4204,(R Z7673 u108 108),(R u79 Z787 79)⟩,⟨(R Z1737 u38 38),(R (R Z5238 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2477,(R (R Z6151 u74 74) u108 108),Z2477,Z2477⟩,⟨(R u63 Z3274 63),(R Z7080 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3575,(R (R (R Z7207 u24 24) u82 82) u88 88),(R Z166 u12 12)⟩,⟨Z1085,(R (R Z4518 u38 38) u102 102),Z1085,Z1085⟩,⟨Z2004,(R (R Z5464 u38 38) u102 102),Z2004,Z2004⟩,⟨(R u124 Z2693 124),Z6691,(R u124 Z2693 124),(R u124 Z2693 124)⟩⟩,⟨⟨(R Z403 u88 88),Z3742,(R (R Z7317 u24 24) u88 88),(R Z403 u88 88)⟩,⟨Z1357,Z4773,Z1357,Z1357⟩,⟨Z2136,(R Z5704 u126 126),Z2136,Z2136⟩,⟨Z2906,(R (R (R Z6802 u24 24) u68 68) u88 88),Z2906,Z2906⟩⟩,⟨⟨Z689,Z3931,(R (R Z7535 u24 24) u88 88),Z689⟩,⟨Z1513,Z5138,Z1513,Z1513⟩,⟨Z2327,Z5823,Z2327,Z2327⟩,⟨(R u63 Z3136 63),(R Z6913 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z875,Z4244,Z7715,Z875⟩,⟨Z1788,Z5273,Z1788,Z1788⟩,⟨(R u113 Z2525 113),(R Z6223 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3342,(R Z7099 u74 74),Z3342,Z3342⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,(R Z7137 u74 74),(R u65 Z23 65)⟩,⟨Z969,(R Z4374 u90 90),(R Z7782 u108 108),Z969⟩,⟨Z1824,(R Z5313 u90 90),Z1824,Z1824⟩,⟨(R u49 Z2546 49),(R (R Z6379 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z261,Z3637,(R Z7236 u82 82),Z261⟩,⟨Z1168,(R (R Z4593 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2040,(R (R Z5541 u90 90) u126 126),Z2040,Z2040⟩,⟨Z2768,(R (R Z6737 u68 68) u74 74),Z2768,Z2768⟩⟩,⟨⟨(R Z483 u12 12),Z3794,(R (R (R Z7406 u24 24) u88 88) u108 108),(R Z483 u12 12)⟩,⟨(R u76 Z1426 76),Z4828,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2156,(R (R Z5754 u38 38) u102 102),Z2156,Z2156⟩,⟨(R u113 Z2956 113),(R Z6836 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z732 15),Z4038,(R (R (R Z7557 u24 24) u88 88) u108 108),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5194 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2367,(R Z6003 u68 68),Z2367,Z2367⟩,⟨(R u63 Z3232 63),Z6983,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R Z7162 u74 74),(R u1 Z40 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z4426,Z7841,(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1847,Z5353,Z1847,Z1847⟩,⟨(R u49 Z2609 49),(R Z6551 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z300,Z3682,(R Z7262 u82 82),Z300⟩,⟨(R Z1282 u90 90),Z4634,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2076,(R Z5568 u90 90),Z2076,Z2076⟩,⟨(R u63 Z2815 63),(R (R Z6755 u68 68) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108),Z3832,(R (R Z7499 u24 24) u88 88),(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108)⟩,⟨Z1470,(R (R (R Z4875 u38 38) u102 102) u126 126),Z1470,Z1470⟩,⟨Z2199,Z5776,Z2199,Z2199⟩,⟨(R u63 Z3030 63),(R Z6870 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4164,Z7604,(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5221 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6091,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z7043 u74 74) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3539,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u65 Z127 65)⟩,⟨Z1063,(R (R Z4480 u38 38) u102 102),Z1063,Z1063⟩,⟨Z1911,(R (R Z5382 u38 38) u102 102),Z1911,Z1911⟩,⟨Z2670,Z6631,Z2670,Z2670⟩⟩,⟨⟨Z353,Z3718,(R Z7292 u82 82),Z353⟩,⟨Z1305,(R Z4706 u126 126),Z1305,Z1305⟩,⟨Z2110,Z5653,Z2110,Z2110⟩,⟨(R Z2881 u24 24),(R Z6789 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z656 79),Z3880,(R (R Z7522 u24 24) u88 88),(R u79 Z656 79)⟩,⟨Z1501,(R (R Z5093 u38 38) u102 102),Z1501,Z1501⟩,⟨(R Z2264 u12 12),(R (R Z5802 u38 38) u102 102),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u124 Z3112 124),(R Z6898 u74 74),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4216,Z7691,(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1759 u102 102),Z5258,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2495,(R Z6175 u82 82),Z2495,Z2495⟩,⟨(R u127 Z3298 127),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3591,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u1 Z201 1)⟩,⟨Z1095,Z4526,Z1095,Z1095⟩,⟨Z2010,(R (R Z5477 u38 38) u102 102),Z2010,Z2010⟩,⟨(R u49 Z2707 49),(R (R Z6714 u68 68) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3749,Z7330,(R u1 Z408 1)⟩,⟨Z1369,Z4781,Z1369,Z1369⟩,⟨Z2140,Z5712,Z2140,Z2140⟩,⟨(R Z2910 u88 88),(R Z6807 u68 68),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z695,Z3982,(R (R Z7539 u24 24) u88 88),Z695⟩,⟨Z1517,(R (R Z5148 u38 38) u102 102),Z1517,Z1517⟩,⟨Z2338,(R Z5834 u126 126),Z2338,Z2338⟩,⟨(R u127 Z3163 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z888,Z4262,Z7727,Z888⟩,⟨Z1797,(R (R Z5278 u38 38) u102 102),Z1797,Z1797⟩,⟨(R u113 Z2529 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,(R Z7104 u74 74),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R Z7143 u74 74),(R u65 Z27 65)⟩,⟨Z974,(R (R (R Z4388 u38 38) u90 90) u102 102),(R Z7789 u108 108),Z974⟩,⟨Z1828,(R Z5327 u90 90),Z1828,Z1828⟩,⟨(R u49 Z2550 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z276,Z3644,(R Z7244 u82 82),Z276⟩,⟨(R Z1179 u88 88),(R (R Z4598 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2050,(R Z5545 u90 90),Z2050,Z2050⟩,⟨Z2783,(R (R (R Z6743 u68 68) u74 74) u108 108),Z2783,Z2783⟩⟩,⟨⟨(R u15 Z524 15),Z3810,(R (R Z7410 u24 24) u88 88),(R u15 Z524 15)⟩,⟨(R u124 (R u76 Z1430 76) 124),Z4855,(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨Z2179,(R (R Z5758 u38 38) u102 102),Z2179,Z2179⟩,⟨Z2972,(R (R Z6843 u68 68) u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u15 Z741 15),(R Z4134 u90 90),(R (R Z7561 u24 24) u88 88),(R u15 Z741 15)⟩,⟨Z1606,(R (R Z5199 u38 38) u102 102),Z1606,Z1606⟩,⟨(R Z2373 u38 38),(R Z6019 u68 68),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3238 63),Z6992,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R (R Z7166 u74 74) u108 108),(R u1 Z44 1)⟩,⟨Z1023,Z4438,(R Z7846 u108 108),Z1023⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5362 u126 126),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2623 113),Z6571,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3688,(R Z7275 u82 82),(R u15 Z317 15)⟩,⟨Z1287,Z4652,Z1287,Z1287⟩,⟨(R Z2080 u102 102),(R (R Z5585 u90 90) u126 126),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2837 127),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108),Z3848,(R (R Z7509 u24 24) u88 88),(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108)⟩,⟨Z1481,Z5062,Z1481,Z1481⟩,⟨Z2229,(R Z5785 u126 126),Z2229,Z2229⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z6875 u68 68) u108 108),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4174,(R Z7623 u108 108),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),(R (R Z7047 u74 74) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3553,(R Z7194 u82 82),(R Z139 u68 68)⟩,⟨Z1072,Z4492,Z1072,Z1072⟩,⟨(R Z1919 u102 102),(R (R Z5387 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u124 Z2678 124),Z6647,(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨(R Z377 u24 24),Z3726,(R (R Z7307 u24 24) u88 88),(R Z377 u24 24)⟩,⟨Z1310,(R Z4720 u126 126),Z1310,Z1310⟩,⟨Z2116,(R Z5662 u126 126),Z2116,Z2116⟩,⟨(R Z2885 u24 24),(R (R (R Z6794 u24 24) u68 68) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z660 79),Z3884,(R (R (R Z7526 u24 24) u88 88) u108 108),(R u79 Z660 79)⟩,⟨Z1505,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1505,Z1505⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z5807 u38 38) u102 102),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u124 (R Z3121 u108 108) 124),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨Z811,(R (R Z4220 u38 38) u102 102),Z7696,Z811⟩,⟨(R Z1763 u102 102),Z5264,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2504,(R Z6191 u82 82),Z2504,Z2504⟩,⟨Z3318,(R (R (R Z7089 u24 24) u74 74) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3596,(R Z7217 u82 82),(R u65 Z225 65)⟩,⟨Z1112,(R (R Z4554 u38 38) u102 102),Z1112,Z1112⟩,⟨Z2022,(R (R (R Z5512 u38 38) u90 90) u102 102),Z2022,Z2022⟩,⟨(R u113 Z2731 113),(R Z6723 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3760,Z7352,(R u65 Z446 65)⟩,⟨Z1376,(R (R Z4790 u38 38) u102 102),Z1376,Z1376⟩,⟨Z2144,(R (R Z5718 u38 38) u102 102),Z2144,Z2144⟩,⟨(R u49 Z2920 49),(R (R Z6813 u68 68) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z711,Z3998,(R (R Z7545 u24 24) u88 88),Z711⟩,⟨Z1528,Z5153,Z1528,Z1528⟩,⟨Z2345,Z5853,Z2345,Z2345⟩,⟨(R Z3175 u126 126),(R (R Z6946 u24 24) u88 88),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z924,(R (R Z4280 u38 38) u102 102),(R Z7749 u108 108),Z924⟩,⟨Z1808,(R (R Z5282 u38 38) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2533 113),Z6323,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3375,(R Z7112 u74 74),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35172 ok35172)
