import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s33507 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 891820483057057830) (lf 57349)) (node (lf 1319057) (lf 113260167282716) (lf 1319057) (lf 1319057)) (node (lf 99740291233317385788735498) (lf 1004418175020449804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 107756703383560) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 864780749122306076) (lf 945853783786258482) (lf 13624270987)) (node (lf 16174817425) (lf 14630469676) (lf 16174817425) (lf 16174817425)) (node (lf 1071978770998050958) (lf 105014769303590) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136355885383860) (lf 1062926485121449996) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 3422773267) (lf 13087752250) (lf 7969885260326791331908) (lf 3422773267)) (node (lf 94905178124558541550665754) (lf 109963645616186) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 105015977574460) (lf 1777753) (lf 1777753)) (node (lf 2056439) (lf 134150350995476) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 79170474704912) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 14630469716) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 990907379560972370) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 97861903990820) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335431) (lf 3342691) (lf 801734197529428010) (lf 1335431)) (node (lf 56628003266567) (lf 900818886352863276) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535388921925) (lf 1004400583371014164) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307833233612) (lf 107757508788232) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 81000834017453136398098442) (lf 100066497314860) (lf 909834881834975288) (lf 81000834017453136398098442)) (node (lf 6863008549520194945170) (lf 11677958190) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 50033618231379) (lf 882810541734133802) (lf 50033618231379) (lf 50033618231379)) (node (lf 1693423836756623448) (lf 909804095509299212) (lf 1693423836756623448) (lf 1693423836756623448))) (node (node (lf 10182981046450943836164) (lf 109962102538312) (lf 8707836088069808390212) (lf 10182981046450943836164)) (node (lf 1548349) (lf 900825486912454720) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961242) (lf 945863680263340100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657969217) (lf 81369229623316) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386186381) (lf 9150449830861283524624) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907840344261) (lf 105015306608690) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 134155184103516) (lf 7315693637) (lf 7315693637)) (node (lf 3195187) (lf 990895278289027108) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 882798990822244394) (lf 4630683653)) (node (lf 1053944578863022218) (lf 900822184887795756) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625468997) (lf 134153237594132) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577380161132323242064) (lf 16375218184) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1140973579) (lf 131952334995500) (lf 120952453726264) (lf 1140973579)) (node (lf 134702859460787) (lf 900818889842688052) (lf 134702859460787) (lf 134702859460787)) (node (lf 51133264076883) (lf 882810542271004722) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389615675) (lf 8117450174931155845132) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237127) (lf 119859854393428) (lf 1062960569982255178) (lf 1237127)) (node (lf 33538661785629) (lf 113263120072776) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718605909) (lf 972886377539240006) (lf 68725718605909) (lf 68725718605909)) (node (lf 3178761) (lf 891794095449096212) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615890572) (lf 900805692213264412) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 113812943986823) (lf 107758515421192) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911047) (lf 81367618715656) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 990902974870536228) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133315338245) (lf 3539327) (lf 1099008062859870250) (lf 40133315338245)) (node (lf 11142328850567594852366) (lf 13422362668) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062962225558880396) (lf 111063492804644) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846332147) (lf 765688905285795852) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600842263877932630150) (lf 864791194952532022) (lf 891816085681651772) (lf 7600842263877932630150)) (node (lf 135801968418967) (lf 7527172402059630149686) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151174) (lf 111063492804664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1056891) (lf 1098993767195230220) (lf 1056891) (lf 1056891))) (node (node (lf 1269787) (lf 16107462768) (lf 8117540285406610391122) (lf 1269787)) (node (lf 516151) (lf 1080976068271833164) (lf 516151) (lf 516151)) (node (lf 14832730268) (lf 134155385520202) (lf 14832730268) (lf 14832730268)) (node (lf 3277077) (lf 108856349081636) (lf 3277077) (lf 3277077))) (node (node (lf 1269911) (lf 7084387479601361141788) (lf 1269911) (lf 1269911)) (node (lf 48933166964745) (lf 860268902083624972) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040009) (lf 129749620129800) (lf 2040009) (lf 2040009)) (node (lf 3244363) (lf 134155183292452) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548869) (lf 3359067) (lf 134153572483110) (lf 548869)) (node (lf 319523) (lf 119857237147676) (lf 319523) (lf 319523)) (node (lf 129207314784459) (lf 1004423672578670604) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930637) (lf 115454224302088) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7453250302387237781643) (lf 981874339434151964) (lf 134152364621874) (lf 7453250302387237781643)) (node (lf 63225610018867) (lf 810743596075876398) (lf 63225610018867) (lf 63225610018867)) (node (lf 62127843434573) (lf 111063492804646) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986667575) (lf 7231889365801174908940) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 107214866972730) (lf 7969903274725300846660) (lf 12013707411)) (node (lf 138001394393267) (lf 113262180548666) (lf 138001394393267) (lf 138001394393267)) (node (lf 66526426865737) (lf 990895278490615868) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023663) (lf 765693304271880212) (lf 2023663) (lf 2023663))) (node (node (lf 51129237020685) (lf 79173159059472) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 131949717749844) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1062972121699680338) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 103358120001572) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3375473) (lf 93463857528874) (lf 1335443)) (node (lf 1400875) (lf 963869282075574316) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 846758100181942292) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584210991) (lf 134153572483080) (lf 7584210991) (lf 7584210991))) (node (node (lf 112709673787531) (lf 105564055535660) (lf 1062957271447273528) (lf 112709673787531)) (node (lf 8929061901273685835922) (lf 7379517383576880857140) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438002440724053245970) (lf 945860936517435434) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259286072) (lf 1062926485121597452) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12147925139) (lf 13691805772) (lf 1099008064604700740) (lf 12147925139)) (node (lf 68723839311931) (lf 12885590080) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003542139083) (lf 1004421477313478724) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303889133760) (lf 7231970434992514236436) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 121506840682645) (lf 112159850332176) (lf 121506840682645) (lf 121506840682645)) (node (lf 8412634141899923931268) (lf 115461539487826) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2007269) (lf 134156258107500) (lf 2007269) (lf 2007269)) (node (lf 3277113) (lf 909834881834975268) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 1098986072626987050) (lf 13221666949)) (node (lf 59926403964965) (lf 12482723884) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793849541) (lf 105014769303588) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657395039200723024) (lf 134154914824200) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 3154239499) (lf 918841538044854318) (lf 1062968266563715128) (lf 3154239499)) (node (lf 134153036538034) (lf 12080283700) (lf 134153036538034) (lf 134153036538034)) (node (lf 51132995624981) (lf 105015306485810) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250203) (lf 8707754992490189996044) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 1597524) (lf 8707854105766852788298) (lf 14429642899)) (node (lf 106115557187765) (lf 117661166649416) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725718605853) (lf 134153706717247) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326217) (lf 1062930883168305172) (lf 3326217) (lf 3326217))) (node (node (lf 221207) (lf 85770228826140) (lf 221207) (lf 221207)) (node (lf 118211393151111) (lf 12818448392) (lf 118211393151111) (lf 118211393151111)) (node (lf 1974503) (lf 81369229328392) (lf 1974503) (lf 1974503)) (node (lf 3227973) (lf 118753162035236) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188989884648439812) (lf 837759150552727568) (lf 1062947375842525234) (lf 1188989884648439812)) (node (lf 16040452239) (lf 112155823800364) (lf 16040452239) (lf 16040452239)) (node (lf 1695823) (lf 115461539381284) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 891789696731217932) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 1080963977066709046) (lf 972880879511273532) (lf 44531361882121)) (node (lf 135252682399894) (lf 9150485880549023481910) (lf 135252682399894) (lf 135252682399894)) (node (lf 135804250415315) (lf 122609640030264) (lf 135804250415315) (lf 135804250415315)) (node (lf 1007735) (lf 8707854071681992327180) (lf 1007735) (lf 1007735))) (node (node (lf 3959644171) (lf 16644595832) (lf 1099008065544224850) (lf 3959644171)) (node (lf 1564855) (lf 119860458373196) (lf 1564855) (lf 1564855)) (node (lf 778319) (lf 118753631862864) (lf 778319) (lf 778319)) (node (lf 3440925) (lf 16374874148) (lf 3440925) (lf 3440925))) (node (node (lf 1237135) (lf 837755300919853084) (lf 1237135) (lf 1237135)) (node (lf 48933703852041) (lf 1004396184787566604) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742763) (lf 118753161691144) (lf 7315742763) (lf 7315742763)) (node (lf 3490127) (lf 1062942977795899430) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195229) (lf 129749620490278) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 810743593928343596) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 134155385012236) (lf 120410416439435) (lf 120410416439435)) (node (lf 68726792233005) (lf 16375021576) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740152582149) (lf 10469531676) (lf 1098999267303587890) (lf 24740152582149)) (node (lf 92487031319405306755432466) (lf 102266258800686) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62127843434513) (lf 120959097602086) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130743) (lf 8117333081340843999244) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 13087801408) (lf 945863679390908484) (lf 12013756563)) (node (lf 102816351084699) (lf 131953878499386) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384969) (lf 1004411581708681284) (lf 14564384969) (lf 14564384969)) (node (lf 1958079) (lf 6936777493816350752788) (lf 1958079) (lf 1958079))) (node (node (lf 85837127537679366701088780) (lf 98965710602256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1613893) (lf 14362312790) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 990910678095855704) (lf 1892515) (lf 1892515)) (node (lf 3375405) (lf 5369167908) (lf 3375405) (lf 3375405)))) (node (node (node (lf 872488965) (lf 3482023) (lf 134151827554346) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 837769590141796396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688525) (lf 81370236452884) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194319) (lf 134153706717192) (lf 16175194319) (lf 16175194319))) (node (node (lf 112710479126669) (lf 112163272884268) (lf 990900775847247928) (lf 112710479126669)) (node (lf 31339638579221) (lf 7379535397975390371892) (lf 31339638579221) (lf 31339638579221)) (node (lf 120410953375891) (lf 1062954526829281322) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130777) (lf 7969840193544191967244) (lf 16712130777) (lf 16712130777))) (node (node (lf 12147925125) (lf 963883583041880142) (lf 134153706799174) (lf 12147925125)) (node (lf 68723570860077) (lf 131954281152576) (lf 68723570860077) (lf 68723570860077)) (node (lf 138003407790235) (lf 1062957271447494724) (lf 138003407790235) (lf 138003407790235)) (node (lf 3219847) (lf 7748479269057321205780) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 117657408552976) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834058006599) (lf 105013292728328) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 846753699786227720) (lf 16443547845) (lf 16443547845)) (node (lf 3473723) (lf 990899676335603748) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 990885382684540970) (lf 2617319431)) (node (lf 33538124849165) (lf 918839882200645676) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849485) (lf 122607492284452) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248952557) (lf 666609713080860684) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956871) (lf 918833290969448500) (lf 134156257165368) (lf 9731956871)) (node (lf 1499191) (lf 136351522422836) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 1004421476105519154) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926889492573) (lf 8707773006888699510796) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14563860629) (lf 981902379597906006) (lf 1062964968028782672) (lf 14563860629)) (node (lf 864795044787683484) (lf 13422788680) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 68725718491165) (lf 122609103142986) (lf 68725718491165) (lf 68725718491165)) (node (lf 3260685) (lf 8707836061681529323540) (lf 3260685) (lf 3260685))) (node (node (lf 516111) (lf 7084360458003596869660) (lf 516111) (lf 516111)) (node (lf 8486466154191170060422) (lf 118753631862792) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712081637) (lf 97859890610184) (lf 16712081637) (lf 16712081637)) (node (lf 3162439) (lf 972892974139195428) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2885787659) (lf 9663963152) (lf 1098981675117281330) (lf 2885787659)) (node (lf 1433745) (lf 113255335444524) (lf 1433745) (lf 1433745)) (node (lf 100949364644900102929465358) (lf 120952655151140) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224480056519836713138) (lf 990868890009763852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389081661512728584) (lf 900822190994817082) (lf 1098993770416455740) (lf 10035389081661512728584)) (node (lf 66524816023605) (lf 117659958689846) (lf 66524816023605) (lf 66524816023605)) (node (lf 118211661586583) (lf 122610311200824) (lf 118211661586583) (lf 118211661586583)) (node (lf 974943) (lf 81367618846740) (lf 974943) (lf 974943))) (node (node (lf 12550643867) (lf 7379400270195359711248) (lf 1099008066215313500) (lf 12550643867)) (node (lf 11806492703664705601592) (lf 981897974504915022) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 843877) (lf 129755190755408) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 891806189405683748) (lf 3359007) (lf 3359007))) (node (node (lf 1826959) (lf 105563585773596) (lf 1826959) (lf 1826959)) (node (lf 14564270277) (lf 882810539720867852) (lf 14564270277) (lf 14564270277)) (node (lf 15906726091) (lf 93463857414152) (lf 15906726091) (lf 15906726091)) (node (lf 3162451) (lf 5369167910) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1062968266563715110) (lf 1335429)) (node (lf 10773348927598900822020) (lf 11677319212) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8634004080183119200394) (lf 105013292875796) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080994218402152652) (lf 990895278289027080) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 24740957888517) (lf 107212853706780) (lf 972880879511109688) (lf 24740957888517)) (node (lf 133603213615283) (lf 11677630510) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843385361) (lf 16375341094) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577781943) (lf 801717704855011340) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 918844286085726280) (lf 134153572581444) (lf 1220629)) (node (lf 9224227824150620029098) (lf 900825484228100160) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 107764957970500) (lf 1794139) (lf 1794139)) (node (lf 8658067569) (lf 846758097833099284) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736230924) (lf 9150404794865009737744) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 97926090784102505085681668) (lf 136355548954736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 134154914881624) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 16375021604) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 7748479281151949111338) (lf 1409392645)) (node (lf 129204361715851) (lf 100061195714604) (lf 129204361715851) (lf 129204361715851)) (node (lf 44535388872717) (lf 990873288258060308) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 115454224498696) (lf 16040911023) (lf 16040911023))) (node (node (lf 918813498284261508) (lf 119857706909740) (lf 990902974870536248) (lf 918813498284261508)) (node (lf 33538930286613) (lf 864790090139303988) (lf 33538930286613) (lf 33538930286613)) (node (lf 981902380672499858) (lf 122607492333618) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17249018073) (lf 7305793435686459179020) (lf 17249018073) (lf 17249018073))) (node (node (lf 5838659603) (lf 13825065027) (lf 8707854103567829532742) (lf 5838659603)) (node (lf 68723839311925) (lf 112163608428616) (lf 68723839311925) (lf 68723839311925)) (node (lf 9224371956933029609626) (lf 134155385471044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 1098981673104015380) (lf 3318163) (lf 3318163))) (node (node (lf 8117288054694580748428) (lf 9664692240) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217785703672605851654) (lf 12818251784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 990868890009567240) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 972886377069330468) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 8117540263416377835562) (lf 13355835527)) (node (lf 11068532865973856059404) (lf 105561438289964) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886822541) (lf 103360468844580) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 7231790286609372577804) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 13087703092) (lf 7969876248729490063420) (lf 13892706443)) (node (lf 65424633258023) (lf 837769594571014198) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544200349672429731860) (lf 134153237839922) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 14020102025499227422780) (lf 990868890010124300) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 118757994446996) (lf 14631329882) (lf 134154914824272) (lf 118757994446996)) (node (lf 103916332548252) (lf 113263388508236) (lf 103916332548252) (lf 103916332548252)) (node (lf 14832845004) (lf 1004423676739420234) (lf 14832845004) (lf 14832845004)) (node (lf 3408145) (lf 93461307244580) (lf 3408145) (lf 3408145))) (node (node (lf 1319063) (lf 7084369465202851627036) (lf 1319063) (lf 1319063)) (node (lf 48933166964805) (lf 16375078920) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876169) (lf 108856349065224) (lf 1876169) (lf 1876169)) (node (lf 3293511) (lf 990910671452045348) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10403029131) (lf 89619862355984) (lf 891810588123512882) (lf 10403029131)) (node (lf 16174669969) (lf 131948912214060) (lf 16174669969) (lf 16174669969)) (node (lf 131405532717199) (lf 129757338239012) (lf 131405532717199) (lf 131405532717199)) (node (lf 1117027414004498612) (lf 846753699786440716) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 87970662170764) (lf 107214866645050) (lf 8707854098070271393852) (lf 87970662170764)) (node (lf 33539064487979) (lf 7527136375461634375738) (lf 33539064487979) (lf 33539064487979)) (node (lf 8191327264458147414166) (lf 16376389688) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105591) (lf 945837291111481364) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 864770297587662864) (lf 12550627467) (lf 12550627467)) (node (lf 12953559201) (lf 131955220676686) (lf 12953559201) (lf 12953559201)) (node (lf 876647) (lf 16375341136) (lf 876647) (lf 876647)) (node (lf 3195173) (lf 990885382684229668) (lf 3195173) (lf 3195173))) (node (node (lf 4362346513) (lf 109961632350236) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385855918146) (lf 105012756348940) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250187) (lf 882803388063301640) (lf 16846250187) (lf 16846250187)) (node (lf 3375445) (lf 103359462211622) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 90117) (lf 3178841) (lf 107757508788262) (lf 90117)) (node (lf 1581217) (lf 10469670940) (lf 1581217) (lf 1581217)) (node (lf 120410416455883) (lf 972854491702034444) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930667) (lf 108856349229064) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476885643) (lf 918823944650850332) (lf 972875381953134642) (lf 11476885643)) (node (lf 131954281660560) (lf 16107044908) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998018190) (lf 105015977410598) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023543) (lf 134149814140940) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 1080966176089964602) (lf 8707755023276515573828) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 900822188377571386) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106603593) (lf 103360469008444) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056431) (lf 81367618863124) (lf 2056431) (lf 2056431))) (node (node (lf 15944730714125) (lf 981863889644126224) (lf 15944730714125) (lf 15944730714125)) (node (lf 581699) (lf 16107044948) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 990907373118521426) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 972875381952888868) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3244397) (lf 1098976177022189610) (lf 1204363)) (node (lf 10846928735012479320070) (lf 918833285130780716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 51132727140427) (lf 105013293023252) (lf 51132727140427) (lf 51132727140427)) (node (lf 131957302001868) (lf 972885277557686280) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 81000834017453136196747268) (lf 100060054863916) (lf 107757508788280) (lf 81000834017453136196747268)) (node (lf 8929061901273753084066) (lf 1080959576402952238) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 47834460741651) (lf 882798991828877354) (lf 47834460741651) (lf 47834460741651)) (node (lf 1693423836756623416) (lf 76971183112204) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10182981059645083369476) (lf 112163272949836) (lf 1098997069488259140) (lf 10182981059645083369476)) (node (lf 35738222026805) (lf 112163071557696) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584825608357357895706) (lf 1004418178778546244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018097) (lf 972858889278521364) (lf 17249018097) (lf 17249018097))) (node (node (lf 121508719730843) (lf 7527172381168909221904) (lf 121508719730843) (lf 121508719730843)) (node (lf 112713432342661) (lf 12818571320) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 134155183317084) (lf 7315693605) (lf 7315693605)) (node (lf 3227955) (lf 1062952873400696868) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 7969876238833885413418) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 918836583665713196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132458639373) (lf 134150351478804) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200723052) (lf 990907372917112840) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1140973575) (lf 136350381572140) (lf 129749620490296) (lf 1140973575)) (node (lf 134702322573461) (lf 112162266251316) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972369477) (lf 882803389875388466) (lf 48933972369477) (lf 48933972369477)) (node (lf 8255135803) (lf 8707745985290935238668) (lf 8255135803) (lf 8255135803))) (node (node (lf 1499287) (lf 688163) (lf 134153975234634) (lf 1499287)) (node (lf 68723570810925) (lf 963880277192114248) (lf 68723570810925) (lf 68723570810925)) (node (lf 51133398294557) (lf 1004421477447696454) (lf 51133398294557) (lf 51133398294557)) (node (lf 3211529) (lf 1098987170662236180) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 918820090991181852) (lf 270363) (lf 270363)) (node (lf 127008023060679) (lf 108864469516296) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 846758097832804360) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 1062960569982205988) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188959098322862084) (lf 1335363) (lf 846774590507515954) (lf 1188959098322862084)) (node (lf 11142328850567594819598) (lf 1080973869248479276) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1062970472097464460) (lf 122609103093796) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662547) (lf 76969572335628) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 107214598209590) (lf 909830484191166524) (lf 1187857)) (node (lf 104465887019158) (lf 900819986669961270) (lf 104465887019158) (lf 104465887019158)) (node (lf 103367511432038939215151126) (lf 12818448440) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056887) (lf 8117540246923703418892) (lf 1056887) (lf 1056887))) (node (node (lf 1946378251) (lf 16107044931) (lf 8707836095766389784658) (lf 1946378251)) (node (lf 516143) (lf 1117004865827668044) (lf 516143) (lf 516143)) (node (lf 1826911) (lf 115461539381328) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 5369020452) (lf 3293461) (lf 3293461))) (node (node (lf 1269903) (lf 7379535384781250838556) (lf 1269903) (lf 1269903)) (node (lf 48933703852101) (lf 105012755988492) (lf 48933703852101) (lf 48933703852101)) (node (lf 1117024664420122824) (lf 16374857736) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3260747) (lf 134156257165348) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 90119) (lf 3391835) (lf 108857020432422) (lf 90119)) (node (lf 352291) (lf 131951865233436) (lf 352291) (lf 352291)) (node (lf 120410282221707) (lf 1062926485121916940) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930605) (lf 118753161838600) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 981891931620196380) (lf 1098993769745367090) (lf 1155085)) (node (lf 32439284424723) (lf 98967723868206) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535523155985) (lf 12818448422) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712130803) (lf 7305676342096147333132) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 927847087293972544) (lf 8117477227315245695044) (lf 14161191059)) (node (lf 103916399583387) (lf 12482936890) (lf 103916399583387) (lf 103916399583387)) (node (lf 1549287205854937160) (lf 1004423675799896124) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2023647) (lf 6936741465019331723284) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569877) (lf 95667175669776) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 119861129461846) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 134154513014866) (lf 1925351) (lf 1925351)) (node (lf 3162411) (lf 107756703383588) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3408241) (lf 972870983906426922) (lf 1597587)) (node (lf 32438747504683) (lf 12080021548) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551710789) (lf 882810540257738772) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449731119) (lf 108857020432392) (lf 7449731119) (lf 7449731119))) (node (node (lf 112710479093899) (lf 109962102112300) (lf 134153572483128) (lf 112710479093899)) (node (lf 1482805) (lf 819754093865517108) (lf 1482805) (lf 1482805)) (node (lf 102158438020455122562727954) (lf 1004418177033715754) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1693423836756377656) (lf 134149814288396) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 99516339626131) (lf 1080976071694614604) (lf 1098989373040967750) (lf 99516339626131)) (node (lf 33539064504349) (lf 105561438453824) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733373595) (lf 990899676537126980) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 7305757411287486660628) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 113259361976336) (lf 103914654638221) (lf 103914654638221)) (node (lf 1026930679425286276) (lf 120959097626716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876165) (lf 76968229961736) (lf 1876165) (lf 1876165)) (node (lf 3309881) (lf 107757508788260) (lf 3309881) (lf 3309881)))) (node (node (node (lf 107762072780933) (lf 3416479) (lf 891806190077001770) (lf 107762072780933)) (node (lf 33538124898317) (lf 1116994970222805036) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886871749) (lf 93464864047140) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657395039200706640) (lf 1062970465587003400) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 3154239495) (lf 107214061338670) (lf 134154914824248) (lf 3154239495)) (node (lf 1098981675319574676) (lf 117659824472116) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 46734814781461) (lf 97862910869554) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250171) (lf 1098987170125365260) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 131954482479188) (lf 1098999268914200650) (lf 12282159239)) (node (lf 106115557187741) (lf 119860189937736) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718556749) (lf 134153706922054) (lf 68725718556749) (lf 68725718556749)) (node (lf 3178765) (lf 134150351355924) (lf 3178765) (lf 3178765))) (node (node (lf 221199) (lf 95667980976156) (lf 221199) (lf 221199)) (node (lf 8486466157489772093634) (lf 6375997448) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16711999689) (lf 134150350864392) (lf 16711999689) (lf 16711999689)) (node (lf 3260741) (lf 120952453726244) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1188989885118226438) (lf 864780748316999696) (lf 134152364425266) (lf 1188989885118226438)) (node (lf 131403384971407) (lf 13690830892) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523139655) (lf 122609640030244) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 76971182948364) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035172900632860393480) (lf 1116992774085738550) (lf 990895278289190972) (lf 10035172900632860393480)) (node (lf 35737953558581) (lf 112162400469046) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 118760074313784) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007727) (lf 1098999264753451020) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 1335420) (lf 8707854113463434182744) (lf 6107389979)) (node (lf 1564847) (lf 131955086458956) (lf 1564847) (lf 1564847)) (node (lf 1827035) (lf 122610042732624) (lf 1827035) (lf 1827035)) (node (lf 3473693) (lf 93462246801444) (lf 3473693) (lf 3473693))) (node (node (lf 1564823) (lf 7379562406379015110684) (lf 1564823) (lf 1564823)) (node (lf 119310502125765) (lf 860285394758287372) (lf 119310502125765) (lf 119310502125765)) (node (lf 7181262891) (lf 93462246801416) (lf 7181262891) (lf 7181262891)) (node (lf 3178833) (lf 134152364376102) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1106053) (lf 3244381) (lf 16375218214) (lf 1106053)) (node (lf 10773132750418740527108) (lf 819750793317302316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129206509461643) (lf 105013292859412) (lf 129206509461643) (lf 129206509461643)) (node (lf 110016382146554406048989228) (lf 882808885621522440) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740957921293) (lf 13087506460) (lf 1099008063396741170) (lf 24740957921293)) (node (lf 102816619602099) (lf 105564793733166) (lf 102816619602099) (lf 102816619602099)) (node (lf 62127843418185) (lf 122610311200806) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577880279) (lf 8707628891700623392780) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 1080969474624847936) (lf 972885277557784644) (lf 14161240211)) (node (lf 138001260109995) (lf 136351925076026) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711885015) (lf 909834889686761540) (lf 16711885015) (lf 16711885015)) (node (lf 9445859000902036996286) (lf 801722102901522452) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736280084) (lf 7084369458605781860368) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 46734412161093) (lf 131956025983066) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 990910671653404760) (lf 1990891) (lf 1990891)) (node (lf 3457325) (lf 118753161838628) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3506545) (lf 7231970447087142141994) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 864791188308672556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928551710733) (lf 945860935041040404) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943823) (lf 111056043720712) (lf 16040943823) (lf 16040943823))) (node (node (lf 112710479093893) (lf 113260637044780) (lf 134153706717240) (lf 112710479093893)) (node (lf 33538661834789) (lf 837768492375031860) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605092909203) (lf 1062972119015325738) (lf 133605092909203) (lf 133605092909203)) (node (lf 17249018101) (lf 8117414146134136815628) (lf 17249018101) (lf 17249018101))) (node (node (lf 99516339626117) (lf 981897981551394894) (lf 1098993771087544390) (lf 99516339626117)) (node (lf 68723570860061) (lf 136352327729216) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029675210) (lf 1062972120760156228) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 7969840197942238478356) (lf 3227907) (lf 3227907))) (node (node (lf 121508719730837) (lf 119856431841296) (lf 121508719730837) (lf 121508719730837)) (node (lf 56630687883271) (lf 12818087944) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892455) (lf 882782497342062600) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 1062957271447273508) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 1062942977796210730) (lf 4764803079)) (node (lf 59927477723173) (lf 105558753935404) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886871693) (lf 12818251812) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974509) (lf 6272559594774731063308) (lf 1974509) (lf 1974509))) (node (node (lf 11745239183) (lf 98966985932852) (lf 7305793462074738245692) (lf 11745239183)) (node (lf 31339772796967) (lf 12080611380) (lf 31339772796967) (lf 31339772796967)) (node (lf 51132995510293) (lf 990896933328093234) (lf 51132995510293) (lf 51132995510293)) (node (lf 68726792364093) (lf 1098989369148653580) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14563942549) (lf 14362632278) (lf 134154512121936) (lf 14563942549)) (node (lf 105565801365684) (lf 9150666034429723279432) (lf 105565801365684) (lf 105565801365684)) (node (lf 12839352759550854397980) (lf 1004418179181199434) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3293453) (lf 1098997066267033620) (lf 3293453) (lf 3293453))) (node (node (lf 778255) (lf 7379508363183486566428) (lf 778255) (lf 778255)) (node (lf 8486466157489704943750) (lf 122610042732552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974501) (lf 3758391304) (lf 1974501) (lf 1974501)) (node (lf 3211591) (lf 990907372917112868) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5033271307) (lf 10939924496) (lf 882803388868755506) (lf 5033271307)) (node (lf 1974447) (lf 13825065004) (lf 1974447) (lf 1974447)) (node (lf 100949364644900102929432590) (lf 122610311200804) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641320629) (lf 1062926485121433612) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10035389081661512712200) (lf 918836589504331834) (lf 8117540273311982485564) (lf 10035389081661512712200)) (node (lf 1405158271937331252) (lf 119858981978166) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 135804116164759) (lf 129755190755384) (lf 135804116164759) (lf 135804116164759)) (node (lf 909407) (lf 846758097832935444) (lf 909407) (lf 909407))) (node (node (lf 14698127515) (lf 702640712344371216) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268288241696) (lf 13825114190) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876645) (lf 129749620613200) (lf 876645) (lf 876645)) (node (lf 3473695) (lf 93463857414180) (lf 3473695) (lf 3473695))) (node (node (lf 8191210140627507527822) (lf 9150449837458353291292) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118760746303684) (lf 882782499154460684) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906726059) (lf 972870983906312200) (lf 15906726059) (lf 15906726059)) (node (lf 3227987) (lf 118753161838630) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 134155183292454) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 819754091852234796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8634058123378647646346) (lf 860280997248581652) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131957302051044) (lf 1062952873400696840) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 42334217805837) (lf 98966985670700) (lf 1062952873400696888) (lf 42334217805837)) (node (lf 133602810945683) (lf 117659421818926) (lf 133602810945683) (lf 133602810945683)) (node (lf 12396716465226540220488) (lf 860285396771553322) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16577650871) (lf 7969795157547918180364) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190509573) (lf 927851487487967304) (lf 8707809066472044118084) (lf 46731190509573)) (node (lf 9224227824150620029082) (lf 109964048269376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398278219) (lf 107758515519556) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067521) (lf 882786895388934164) (lf 8658067521) (lf 8658067521))) (node (node (lf 86322065875085) (lf 102264245534736) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 16107143280) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 134155385634904) (lf 1990819) (lf 1990819)) (node (lf 3506479) (lf 882808885621522468) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 7969840210036866383914) (lf 2483134469)) (node (lf 837765199679471754) (lf 12214255660) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59929625501773) (lf 1004423673115541524) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040714415) (lf 118753162035208) (lf 16040714415) (lf 16040714415))) (node (node (lf 918820095555379338) (lf 1335340) (lf 1062960569982206008) (lf 918820095555379338)) (node (lf 31339638464533) (lf 105565196386356) (lf 31339638464533) (lf 31339638464533)) (node (lf 1089988771729391762) (lf 860290894866645042) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153058410315284696) (lf 7453367388276404027404) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5838659591) (lf 13826023502) (lf 1098999268645765190) (lf 5838659591)) (node (lf 35738221912093) (lf 8855355999663247949896) (lf 35738221912093) (lf 35738221912093)) (node (lf 9224371956382669815962) (lf 108864469598278) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326211) (lf 882786896194338836) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615939732) (lf 810733698323677212) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217821732469624815622) (lf 105015977410568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958119) (lf 1062926485121237000) (lf 1958119) (lf 1958119)) (node (lf 3440961) (lf 1062958370958917668) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 8707836073776157229098) (lf 13355901063)) (node (lf 11068532865973856010252) (lf 918844280247222316) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130306960629901) (lf 122608163455012) (lf 130306960629901) (lf 130306960629901)) (node (lf 7986896947) (lf 666609716033650700) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222791) (lf 1080962877555081268) (lf 8117450201319434911804) (lf 11745222791)) (node (lf 65424633258007) (lf 7379562420672666271798) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544200348022960848916) (lf 105015977410616) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 114852675792889672121417788) (lf 1062926485121794060) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14496743572) (lf 119857707188314) (lf 1062970465587003472) (lf 14496743572)) (node (lf 105565801316508) (lf 963882476215369804) (lf 105565801316508) (lf 105565801316508)) (node (lf 121510666272924) (lf 1062960569982378058) (lf 121510666272924) (lf 121510666272924)) (node (lf 3490065) (lf 3758407716) (lf 3490065) (lf 3490065))) (node (node (lf 1319055) (lf 819740899725983772) (lf 1319055) (lf 1319055)) (node (lf 40136939708425) (lf 16376127496) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081609) (lf 5369004040) (lf 16712081609) (lf 16712081609)) (node (lf 3342663) (lf 1062968266563715108) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11476770955) (lf 89620667007004) (lf 1098987172675502130) (lf 11476770955)) (node (lf 1581201) (lf 136347495596076) (lf 1581201) (lf 1581201)) (node (lf 131405532684431) (lf 16376127524) (lf 131405532684431) (lf 131405532684431)) (node (lf 136355885498548) (lf 882782497342275596) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 1204243) (lf 981886984287633466) (lf 1098999267974676540) (lf 1204243)) (node (lf 32439015923739) (lf 864793388674187322) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798002144061571222) (lf 882810542942093372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105583) (lf 972858889278357524) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 900799095143497744) (lf 14698111115) (lf 14698111115)) (node (lf 17248559293) (lf 136353267253326) (lf 17248559293) (lf 17248559293)) (node (lf 942183) (lf 16376389712) (lf 942183) (lf 942183)) (node (lf 3227941) (lf 1062942977795899428) (lf 3227941) (lf 3227941))) (node (node (lf 1319069) (lf 900805695703154716) (lf 1319069) (lf 1319069)) (node (lf 99739700883462732043010058) (lf 76972189941772) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250155) (lf 97861903990792) (lf 16846250155) (lf 16846250155)) (node (lf 3424597) (lf 990895278289027110) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3211609) (lf 972885277557686310) (lf 155653)) (node (lf 1335331) (lf 85770229153820) (lf 1335331) (lf 1335331)) (node (lf 129206509478091) (lf 1004421473555382284) (lf 129206509478091) (lf 129206509478091)) (node (lf 68726792478765) (lf 111055640920072) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624369291) (lf 927831143905607708) (lf 990889780731052082) (lf 13624369291)) (node (lf 1466419) (lf 16643981356) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 107764957872166) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 765688906225369100) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 1116994973108994106) (lf 1098987173883461700) (lf 10134659219)) (node (lf 103916399648939) (lf 112162668904506) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426882133) (lf 122608163618876) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056415) (lf 846758097832951828) (lf 2056415) (lf 2056415))) (node (node (lf 18143888187405) (lf 9664036880) (lf 18143888187405) (lf 18143888187405)) (node (lf 614467) (lf 16643981396) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1004423677276291154) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 1062947375842476068) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3342701) (lf 846770192461004842) (lf 1335435)) (node (lf 10847144907794593103878) (lf 927840484519739436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928820162635) (lf 122605479067668) (lf 59928820162635) (lf 59928820162635)) (node (lf 1957999) (lf 990899676335603720) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136398098436) (lf 102265520603180) (lf 972885277557686328) (lf 81000834017453136398098436)) (node (lf 8929043885775664726162) (lf 6863008549512073887796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102158438020456222141603906) (lf 105014769614890) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259286072) (lf 972854491232010252) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 83418980840616371454885892) (lf 981896882039767116) (lf 8707854102468317904964) (lf 83418980840616371454885892)) (node (lf 35738222026797) (lf 918839885421969472) (lf 35738222026797) (lf 35738222026797)) (node (lf 121510733439179) (lf 972885284470063172) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018049) (lf 1062930883168108564) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223348365) (lf 109960827043856) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878649893058) (lf 105015977697340) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6778560549) (lf 134155385667676) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 134153035546660) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 8117450191423830261802) (lf 10000375941)) (node (lf 33538124898341) (lf 102260219002924) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551661581) (lf 134155385077780) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657386792662171728) (lf 134154512121864) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3154255887) (lf 136352529055788) (lf 16375218232) (lf 3154255887)) (node (lf 134702859460757) (lf 918833288352202804) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972369429) (lf 909832140035276850) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315739) (lf 1098986070613721100) (lf 16846315739) (lf 16846315739))) (node (node (lf 1761431) (lf 1335380) (lf 1098993771355979850) (lf 1761431)) (node (lf 68723570810909) (lf 13422461000) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718605901) (lf 1004423676470984774) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227913) (lf 1098989369685524500) (lf 3227913) (lf 3227913))) (node (node (lf 270351) (lf 85767544471580) (lf 270351) (lf 270351)) (node (lf 118210990497927) (lf 108858027065352) (lf 118210990497927) (lf 118210990497927)) (node (lf 16712081639) (lf 882786895388639240) (lf 16712081639) (lf 16712081639)) (node (lf 3178821) (lf 134153975185444) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205138888510980100) (lf 734172510832263184) (lf 97861904039986) (lf 9740205138888510980100)) (node (lf 11745452175) (lf 1117002666804314156) (lf 11745452175) (lf 11745452175)) (node (lf 8707854107422429315212) (lf 12818448420) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662515) (lf 846753699786424332) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898505) (lf 12215148598) (lf 8117477222917199183932) (lf 44531361898505)) (node (lf 135252682399922) (lf 109963377180726) (lf 135252682399922) (lf 135252682399922)) (node (lf 103367511432038939215052822) (lf 6375997496) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056879) (lf 8707836057283482812428) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 16107724912) (lf 1098997070427783250) (lf 3959660571)) (node (lf 1581247) (lf 112158508220492) (lf 1581247) (lf 1581247)) (node (lf 778331) (lf 115455096930384) (lf 778331) (lf 778331)) (node (lf 3326229) (lf 118753161691172) (lf 3326229) (lf 3326229))) (node (node (lf 1564827) (lf 7527109337371195686940) (lf 1564827) (lf 1564827)) (node (lf 44535120437257) (lf 122604942032908) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 3758407688) (lf 1925227) (lf 1925227)) (node (lf 3342667) (lf 846770192460890150) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155655) (lf 3490139) (lf 118753162035238) (lf 155655)) (node (lf 417827) (lf 136349911810076) (lf 417827) (lf 417827)) (node (lf 129206375243915) (lf 1062972117002059788) (lf 129206375243915) (lf 129206375243915)) (node (lf 62129722466349) (lf 120952453529608) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 24740152582155) (lf 10469269532) (lf 8707836078174203740210) (lf 24740152582155)) (node (lf 63225878470707) (lf 819750795330633774) (lf 63225878470707) (lf 63225878470707)) (node (lf 62127843434569) (lf 115461539381286) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130791) (lf 765688907835981836) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 981890282822516800) (lf 8707773037675025088580) (lf 12013723795)) (node (lf 138001394393259) (lf 117660227125306) (lf 138001394393259) (lf 138001394393259)) (node (lf 1549304248486510676) (lf 134153237921852) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2023615) (lf 8707628896098669903892) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569869) (lf 6715425569931664982032) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 131955757547606) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 134154512228434) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 108856349229092) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 990885382684344362) (lf 7158066364012550996100)) (node (lf 32438747488267) (lf 1080962874132037676) (lf 32438747488267) (lf 32438747488267)) (node (lf 42336231399437) (lf 909832138022010900) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194347) (lf 972886377069330440) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720901) (lf 109964249595948) (lf 108857020432440) (lf 86321394720901)) (node (lf 33538930286643) (lf 100067638165556) (lf 33538930286643) (lf 33538930286643)) (node (lf 102158438020456222074355730) (lf 990885382885965866) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130805) (lf 7231970430594467725324) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537312389) (lf 112163273277516) (lf 972886377069412422) (lf 10537312389)) (node (lf 68723570860085) (lf 117660629778496) (lf 68723570860085) (lf 68723570860085)) (node (lf 138003407855819) (lf 1004423676336767044) (lf 138003407855819) (lf 138003407855819)) (node (lf 3187075) (lf 7453331363877431509012) (lf 3187075) (lf 3187075))) (node (node (lf 121508719763613) (lf 9664364560) (lf 121508719763613) (lf 121508719763613)) (node (lf 1026932878448541828) (lf 129755190755423) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443613413) (lf 765688905285599240) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 945863679390810148) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3441021) (lf 8707755008982864412714) (lf 1105927)) (node (lf 59927477723179) (lf 102262903357484) (lf 59927477723179) (lf 59927477723179)) (node (lf 112713566560397) (lf 122606955348004) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194349) (lf 134155183292424) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301985295) (lf 11678277678) (lf 1062970465587003448) (lf 5301985295)) (node (lf 134152566751380) (lf 119858847760436) (lf 134152566751380) (lf 134152566751380)) (node (lf 51133264076869) (lf 1004418177570586674) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846119099) (lf 909804095912099852) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 10939760724) (lf 1099008065007353930) (lf 14429642887)) (node (lf 103916399665309) (lf 131954818023496) (lf 103916399665309) (lf 103916399665309)) (node (lf 51132995575837) (lf 134155385487430) (lf 51132995575837) (lf 51132995575837)) (node (lf 3195149) (lf 8707809040083765051412) (lf 3195149) (lf 3195149))) (node (node (lf 778267) (lf 6715425576528734748700) (lf 778267) (lf 778267)) (node (lf 7896134315035445444742) (lf 14965932040) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2040039) (lf 2550431752) (lf 2040039) (lf 2040039)) (node (lf 3293509) (lf 129749620490276) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188989885118226436) (lf 107212048072720) (lf 846774591849726002) (lf 1188989885118226436)) (node (lf 1071961176664260750) (lf 1117004865827602476) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028331806795) (lf 122610042732580) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846315699) (lf 945832893064970252) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389073414974177288) (lf 100066497888310) (lf 1062952873400860732) (lf 10035389073414974177288)) (node (lf 66524279136309) (lf 113261912113206) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441649815) (lf 122610042732600) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007711) (lf 1099008060846604300) (lf 1007711) (lf 1007711))) (node (node (lf 10537361555) (lf 1597564) (lf 1098999269853724760) (lf 10537361555)) (node (lf 1581121) (lf 136353133035596) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 120952655151184) (lf 1827031) (lf 1827031)) (node (lf 3490077) (lf 846770192460890148) (lf 3490077) (lf 3490077))) (node (node (lf 1826967) (lf 7527136358968959959068) (lf 1826967) (lf 1826967)) (node (lf 13490512069) (lf 105012756152332) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 846770192460890120) (lf 16040960235) (lf 16040960235)) (node (lf 3211601) (lf 103358120001574) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138821) (lf 3277149) (lf 134154512121894) (lf 1138821)) (node (lf 10773348927599370608674) (lf 837765192095219756) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8634058124478226456770) (lf 81370236092436) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016824868412175078228012) (lf 891816085010481160) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42333143965709) (lf 1080953531236483100) (lf 882808885621522488) (lf 42333143965709)) (node (lf 133602945179827) (lf 109962840309806) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535388905489) (lf 129755190755366) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880247) (lf 1098971776962347020) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 1116998271643877440) (lf 990899676335702084) (lf 14161436819)) (node (lf 138001260109979) (lf 12483264570) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885001) (lf 909834883244310596) (lf 16711885001) (lf 16711885001)) (node (lf 2105473) (lf 8707664924895688933396) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736280076) (lf 819734302656217104) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55531042086981) (lf 136354072559706) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 1062968266563772504) (lf 1925315) (lf 1925315)) (node (lf 3359023) (lf 120952453529636) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483101701) (lf 3539313) (lf 7453331375972059414570) (lf 2483101701)) (node (lf 102816082649227) (lf 900819985864507436) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132727140421) (lf 972882532805312532) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943791) (lf 1062960569982205960) (lf 16040943791) (lf 16040943791))) (node (node (lf 702640716170477700) (lf 10939433004) (lf 111056043720760) (lf 702640716170477700)) (node (lf 29140480991253) (lf 102266661453876) (lf 29140480991253) (lf 29140480991253)) (node (lf 133605361344659) (lf 134153237774378) (lf 133605361344659) (lf 133605361344659)) (node (lf 141303956283609) (lf 8707709956493916209164) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 810733704834072708) (lf 13825064995) (lf 8117540278809540624454) (lf 810733704834072708)) (node (lf 35738221977645) (lf 12885917760) (lf 35738221977645) (lf 35738221977645)) (node (lf 8191345281055680184474) (lf 134153573490756) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3285391) (lf 8117414150532183326740) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730829) (lf 131951059927056) (lf 121508719730829) (lf 121508719730829)) (node (lf 98531217821735768226848834) (lf 12818104328) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927719) (lf 76971182751752) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 134153572483108) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 134151827750954) (lf 4765048839)) (node (lf 59926403915789) (lf 12885426220) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 14965735460) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248952557) (lf 666609714423037964) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892722831) (lf 981883685752750132) (lf 7453367414664683094076) (lf 13892722831)) (node (lf 65424767508519) (lf 7084387493895012302902) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544200349672429731908) (lf 1004423675128807474) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 14020102025499227553884) (lf 945832893065330700) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10738647188) (lf 14362894422) (lf 990910671452045392) (lf 10738647188)) (node (lf 864795044787683484) (lf 1080973870054113352) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 12839492372788972978204) (lf 1004421477716131914) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3326221) (lf 1098999265290321940) (lf 3326221) (lf 3326221))) (node (node (lf 86441664369572614215221262) (lf 98966515908636) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1646665) (lf 122610311200776) (lf 1646665) (lf 1646665)) (node (lf 16711983305) (lf 103358119837704) (lf 16711983305) (lf 16711983305)) (node (lf 3227975) (lf 1062964968028782628) (lf 3227975) (lf 3227975)))) (node (node (node (lf 5033517067) (lf 9664225296) (lf 8707746006181656166450) (lf 5033517067)) (node (lf 12953444497) (lf 119852807913516) (lf 12953444497) (lf 12953444497)) (node (lf 131405532717255) (lf 129755190755364) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905641205941) (lf 134149814124556) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956877) (lf 918841538850160698) (lf 8707836083671761879100) (lf 9731956877)) (node (lf 1405189058262908980) (lf 136351656640566) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 135804116066455) (lf 16376127544) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457138689183988937637950) (lf 882786895388770324) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627475) (lf 85771570872336) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601568) (lf 117661569302606) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942181) (lf 129757338239056) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 945849385739436068) (lf 3490079) (lf 3490079))) (node (node (lf 2214830097) (lf 864776898684125212) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 1004410478438940684) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1062942977795899400) (lf 16040943819) (lf 16040943819)) (node (lf 3277139) (lf 120952453529638) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 134156257165350) (lf 1138823)) (node (lf 30239724199943) (lf 837768490630152236) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058124478159274122) (lf 765693306889125908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080994218402152652) (lf 134153035546632) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 81000833945388945089052676) (lf 98960543219756) (lf 134153035546680) (lf 81000833945388945089052676)) (node (lf 133603213631667) (lf 131953073193006) (lf 133603213631667) (lf 133603213631667)) (node (lf 12396576851988690042896) (lf 105014769418282) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9150697582724241866934) (lf 1098976175008923660) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46732801187861) (lf 13423108168) (lf 1098993770953326660) (lf 46732801187861)) (node (lf 9224227824150619963546) (lf 8855337980866691924032) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398212635) (lf 122608700489796) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658034801) (lf 891794094777892884) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386186389) (lf 864770298930003984) (lf 103914386186389) (lf 103914386186389)) (node (lf 97926681115941660810297348) (lf 16644014200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 1062970465587028060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522863) (lf 103359462211620) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 8117414162626811232298) (lf 4630618117)) (node (lf 1053944579064422562) (lf 1116992771199516716) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132727140365) (lf 1062954525352886292) (lf 51132727140365) (lf 51132727140365)) (node (lf 8855513644349823500462) (lf 120952453726216) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918820095354028164) (lf 548908) (lf 115454224498744) (lf 918820095354028164)) (node (lf 33538661720085) (lf 864790092823658548) (lf 33538661720085) (lf 33538661720085)) (node (lf 1089990970752647314) (lf 846774592856358962) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056315) (lf 882782498147827724) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 113262784905294) (lf 972888576092667978) (lf 5838921751)) (node (lf 68723839311917) (lf 9150503904843137646664) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810525) (lf 108858027147334) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 8707745989688981749780) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 837755296490553372) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 118211393167559) (lf 103360468844552) (lf 118211393167559) (lf 118211393167559)) (node (lf 2023655) (lf 134149813927944) (lf 2023655) (lf 2023655)) (node (lf 3473729) (lf 134153706717220) (lf 3473729) (lf 3473729)))) (node (node (node (lf 108861718642823) (lf 3473791) (lf 8707854088174666743850) (lf 108861718642823)) (node (lf 1433647) (lf 927851479636181036) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 107764957872164) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7718199347) (lf 8707529812508821061644) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 98966986260532) (lf 8707746011679214305340) (lf 13892706439)) (node (lf 65424633159703) (lf 864791189650931766) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200349672429617172) (lf 122608163455032) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 14020088513050138345532) (lf 134149814485004) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14496825494) (lf 119859854671962) (lf 134155183292496) (lf 14496825494)) (node (lf 532543) (lf 981896874993287244) (lf 532543) (lf 532543)) (node (lf 14832844956) (lf 1062972121162809418) (lf 14832844956) (lf 14832844956)) (node (lf 3522833) (lf 103358119854116) (lf 3522833) (lf 3522833))) (node (node (lf 1564833) (lf 100066027552796) (lf 1564833) (lf 1564833)) (node (lf 48933703852103) (lf 16375341064) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040049) (lf 118753161674760) (lf 2040049) (lf 2040049)) (node (lf 3162443) (lf 134154914824228) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13624254603) (lf 810737553593761820) (lf 909824986633027634) (lf 13624254603)) (node (lf 1974465) (lf 8322187308) (lf 1974465) (lf 1974465)) (node (lf 1071978770998051014) (lf 16375341092) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1117027414004498612) (lf 76971182964748) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3422724115) (lf 981891933633462330) (lf 1099008064067829820) (lf 3422724115)) (node (lf 67623924949035) (lf 105565599039546) (lf 67623924949035) (lf 67623924949035)) (node (lf 9076798002144061472918) (lf 882808887433527356) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105567) (lf 990873288056274964) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 918813493921415184) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231151776) (lf 13825441870) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942187) (lf 972892981051457618) (lf 942187) (lf 942187)) (node (lf 3260709) (lf 134151827439652) (lf 3260709) (lf 3260709))) (node (node (lf 10805813393) (lf 918820091528314908) (lf 10805813393) (lf 10805813393)) (node (lf 99740291179273090748661770) (lf 122604942393356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 134152364376072) (lf 15772246187) (lf 15772246187)) (node (lf 3359063) (lf 1062952873400696870) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 1062957271447273510) (lf 286725)) (node (lf 303139) (lf 117658213859356) (lf 303139) (lf 303139)) (node (lf 113813212455051) (lf 990868890211549196) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129722662957) (lf 5369167880) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 13624500363) (lf 107212853379100) (lf 1062947375842721842) (lf 13624500363)) (node (lf 32439284441139) (lf 1015852) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523156041) (lf 108864469516326) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121147447) (lf 6936741460621285212172) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 102265521143866) (lf 909834882237677636) (lf 10403094675)) (node (lf 103916399648923) (lf 918836586887086138) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426882121) (lf 1004418178241675324) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056383) (lf 134150351011860) (lf 2056383) (lf 2056383))) (node (node (lf 33537050976269) (lf 1116971880478507024) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 1015892) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 1062964968028889170) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 134152364376100) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3285391) (lf 882798990016839722) (lf 1597579)) (node (lf 10847144912192639614982) (lf 98961684070444) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921869) (lf 860290892853379092) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 1062957271447273480) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720907) (lf 102259078152236) (lf 990899676335603768) (lf 86321394720907)) (node (lf 8929061900174174208146) (lf 7084369478396991160372) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102157552558725185994768402) (lf 93464864358442) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1693419988264353848) (lf 990868890009927692) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 10537312403) (lf 13691543628) (lf 1098999268511547460) (lf 10537312403)) (node (lf 35738222026781) (lf 113262583201856) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003542139091) (lf 972885278027612228) (lf 138003542139091) (lf 138003542139091)) (node (lf 17248952513) (lf 134150351159316) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914654638229) (lf 918813494458548240) (lf 103914654638229) (lf 103914654638229)) (node (lf 918844288368394372) (lf 107764958093380) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941733) (lf 134156257165407) (lf 1941733) (lf 1941733)) (node (lf 3178809) (lf 891820483057057828) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 8707746001783609655338) (lf 13221601413)) (node (lf 24741897609229) (lf 963872580610506796) (lf 24741897609229) (lf 24741897609229)) (node (lf 59929625468941) (lf 12818104356) (lf 59929625468941) (lf 59929625468941)) (node (lf 13577380161132323242064) (lf 1062968266563715080) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5301739535) (lf 10939760684) (lf 134154512121912) (lf 5301739535)) (node (lf 103366241173652) (lf 113261777895476) (lf 103366241173652) (lf 103366241173652)) (node (lf 51132995625029) (lf 1004413779524010034) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315707) (lf 891789697402585100) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159251) (lf 688195) (lf 8117540281008563880010) (lf 12282159251)) (node (lf 68723570745373) (lf 1117002666804412488) (lf 68723570745373) (lf 68723570745373)) (node (lf 51133398229021) (lf 1062958370959122502) (lf 51133398229021) (lf 51133398229021)) (node (lf 3293449) (lf 990873288056635412) (lf 3293449) (lf 3293449))) (node (node (lf 778273) (lf 10469343260) (lf 778273) (lf 778273)) (node (lf 127008023109831) (lf 111063492804616) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175128777) (lf 891794094777597960) (lf 16175128777) (lf 16175128777)) (node (lf 3195205) (lf 115454224498724) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205138888510980100) (lf 89619861700624) (lf 972875381952938034) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 109959484866604) (lf 16040452267) (lf 16040452267)) (node (lf 1062970472097415308) (lf 6375997476) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577880275) (lf 882782497342259212) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082815497) (lf 13087719478) (lf 8707773033276978577468) (lf 18143082815497)) (node (lf 1107989974220161174) (lf 8855337975369133785142) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 119311441748167) (lf 115461539381304) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056863) (lf 1098997065730162700) (lf 1056863) (lf 1056863))) (node (node (lf 6107144219) (lf 16644333688) (lf 1098999269451071570) (lf 6107144219)) (node (lf 1564859) (lf 117661435084876) (lf 1564859) (lf 1564859)) (node (lf 778327) (lf 122609640030288) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 129749620146212) (lf 3391773) (lf 3391773))) (node (node (lf 1826971) (lf 102265050841116) (lf 1826971) (lf 1826971)) (node (lf 48933166948361) (lf 105012756004876) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742795) (lf 107756703236104) (lf 7315742795) (lf 7315742795)) (node (lf 3440975) (lf 882798990016725030) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 155659) (lf 3178845) (lf 120952453726246) (lf 155659)) (node (lf 1400995) (lf 10469998620) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 134149814607884) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792429613) (lf 129749620293640) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 24740957888523) (lf 10940022812) (lf 1098997068280299570) (lf 24740957888523)) (node (lf 92487031301390908245950482) (lf 100067235512366) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523123217) (lf 118760074313766) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130775) (lf 7969759128750899150860) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 12886237248) (lf 1098989372906750020) (lf 14161207443)) (node (lf 138001394393243) (lf 119859250413626) (lf 138001394393243) (lf 138001394393243)) (node (lf 136903762043081) (lf 134155385405500) (lf 136903762043081) (lf 136903762043081)) (node (lf 1958111) (lf 1098971777499217940) (lf 1958111) (lf 1958111))) (node (node (lf 85835946946058649289785356) (lf 7084360451406527102992) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 136353804124246) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 134155385585746) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 111055640920100) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3457393) (lf 1062942977796014122) (lf 1089541)) (node (lf 58827831894059) (lf 98964368425004) (lf 58827831894059) (lf 58827831894059)) (node (lf 59929625469003) (lf 105013293219860) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194343) (lf 1062958370958917640) (lf 16175194343) (lf 16175194343))) (node (node (lf 112709673787525) (lf 112161125400620) (lf 972886377069330488) (lf 112709673787525)) (node (lf 31339638579237) (lf 7084387492795500675124) (lf 31339638579237) (lf 31339638579237)) (node (lf 133605361377491) (lf 1004423674591936554) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554777) (lf 846753701128798220) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12147990677) (lf 113262784577614) (lf 1062958370958999622) (lf 12147990677)) (node (lf 33539064438813) (lf 119859653066816) (lf 33539064438813) (lf 33539064438813)) (node (lf 138003407855771) (lf 1062957277017636932) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195139) (lf 846758099175309332) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 1116971880478834704) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 105012755791880) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 76969572139016) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 972885277557686308) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543577607) (lf 3473789) (lf 972870983906623530) (lf 1543577607)) (node (lf 59926403964941) (lf 900825483422728236) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629963) (lf 105015306240036) (lf 130306960629963) (lf 130306960629963)) (node (lf 1974511) (lf 134156257165320) (lf 1974511) (lf 1974511))) (node (node (lf 9731956875) (lf 13087653934) (lf 134155183292472) (lf 9731956875)) (node (lf 134153036538004) (lf 131953475846196) (lf 134153036538004) (lf 134153036538004)) (node (lf 51133264076821) (lf 972882534818578482) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727732019261) (lf 8117477196528920117260) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429905047) (lf 13087244372) (lf 972892974139195472) (lf 14429905047)) (node (lf 106115557138589) (lf 136352864600136) (lf 106115557138589) (lf 106115557138589)) (node (lf 68725718556701) (lf 111057050402890) (lf 68725718556701) (lf 68725718556701)) (node (lf 3244301) (lf 1098993767732101140) (lf 3244301) (lf 3244301))) (node (node (lf 188431) (lf 6862999529118679597084) (lf 188431) (lf 188431)) (node (lf 8486430125394151096454) (lf 115461539381256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892553) (lf 93461307228168) (lf 1892553) (lf 1892553)) (node (lf 3342661) (lf 16375218212) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1138699) (lf 981874338628845584) (lf 7969840214434912895026) (lf 1138699)) (node (lf 1581231) (lf 112158508154924) (lf 1581231) (lf 1581231)) (node (lf 61028197556295) (lf 120959097602084) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 972854491231846412) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389081661512728588) (lf 864793393975787578) (lf 134153035710524) (lf 10035389081661512728588)) (node (lf 66524816023607) (lf 12214501430) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164807) (lf 120959097602104) (lf 135804116164807) (lf 135804116164807)) (node (lf 974959) (lf 765693303332306964) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 131952335093872) (lf 1099008065946878040) (lf 10537361547)) (node (lf 11806208975238779568160) (lf 13691224140) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1827023) (lf 122610311200848) (lf 1827023) (lf 1827023)) (node (lf 3522845) (lf 882798990016725028) (lf 3522845) (lf 3522845))) (node (node (lf 1564815) (lf 864776895999770652) (lf 1564815) (lf 1564815)) (node (lf 14564270279) (lf 846753702135431180) (lf 14564270279) (lf 14564270279)) (node (lf 16846266603) (lf 882798990016725000) (lf 16846266603) (lf 16846266603)) (node (lf 3342673) (lf 107756703383590) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 990910671452045350) (lf 1204357)) (node (lf 10773348923200854310916) (lf 95663149137964) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8043708269824413548682) (lf 122605478903828) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507057873101) (lf 103359462211592) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 42334217707533) (lf 89620667662364) (lf 103359462211640) (lf 42334217707533)) (node (lf 102816485367955) (lf 113261375242286) (lf 102816485367955) (lf 102816485367955)) (node (lf 62127843418129) (lf 16376127526) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577781975) (lf 7231925394598193938444) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 105564056027200) (lf 1062957271447371844) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 7527172407557188288576) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 136354006221000) (lf 1004413780731969604) (lf 136354006221000) (lf 136354006221000)) (node (lf 8658067577) (lf 1098976175545794580) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663780156267462668) (lf 100065222246416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 46734412128261) (lf 14630748250) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 1062972122102333528) (lf 1925283) (lf 1925283)) (node (lf 3408175) (lf 129749620293668) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 846770193803214890) (lf 4630585349)) (node (lf 129205167055019) (lf 918834384642424876) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928820162629) (lf 990896931314827284) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911055) (lf 134153975185416) (lf 16040911055) (lf 16040911055))) (node (node (lf 7526974222789667537028) (lf 13086916652) (lf 972888576092618808) (lf 7526974222789667537028)) (node (lf 33538930286629) (lf 7379562419573154644020) (lf 33538930286629) (lf 33538930286629)) (node (lf 1089990970954113218) (lf 105015306289202) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712114393) (lf 1098981672567144460) (lf 16712114393) (lf 16712114393))) (node (node (lf 1237015) (lf 13825761358) (lf 8707836089169320017990) (lf 1237015)) (node (lf 35738221977629) (lf 918844280784126024) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956933029675162) (lf 134153572704324) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 8707709960891962720276) (lf 3293443) (lf 3293443))) (node (node (lf 6936696433977169445004) (lf 136349106503696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98530627489893313900199942) (lf 105014769303560) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798631) (lf 972854491231649800) (lf 7986798631) (lf 7986798631)) (node (lf 3375425) (lf 108857020432420) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79187223900077411688054791) (lf 3383707) (lf 8707809052178392956970) (lf 79187223900077411688054791)) (node (lf 59927477723149) (lf 1116998268757737516) (lf 59927477723149) (lf 59927477723149)) (node (lf 121509793800333) (lf 105015977410596) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105585) (lf 6936642381429482881036) (lf 2105585) (lf 2105585))) (node (node (lf 11745222795) (lf 12080930868) (lf 882808886426894396) (lf 11745222795)) (node (lf 30239992635415) (lf 837769591886659638) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762089264516544363790356) (lf 1062954527366152242) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 14020102025499227553852) (lf 972854491232206860) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 118757994446996) (lf 14631067738) (lf 1062968266563715152) (lf 118757994446996)) (node (lf 105565801365660) (lf 927853679062138956) (lf 105565801365660) (lf 105565801365660)) (node (lf 121510733389981) (lf 990902975072010314) (lf 121510733389981) (lf 121510733389981)) (node (lf 3375377) (lf 1099008061383475220) (lf 3375377) (lf 3375377))) (node (node (lf 1319067) (lf 810733703155580956) (lf 1319067) (lf 1319067)) (node (lf 44535120453701) (lf 129749620613128) (lf 44535120453701) (lf 44535120453701)) (node (lf 2040037) (lf 107756703219720) (lf 2040037) (lf 2040037)) (node (lf 3260743) (lf 134154512121892) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597722763) (lf 13087408144) (lf 1098986073163857970) (lf 9597722763)) (node (lf 16174817455) (lf 688172) (lf 16174817455) (lf 16174817455)) (node (lf 113813078204559) (lf 129749620613156) (lf 113813078204559) (lf 113813078204559)) (node (lf 136355885498596) (lf 76969572352012) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10805715085) (lf 927848738104918074) (lf 1098997068951388220) (lf 10805715085)) (node (lf 1531963) (lf 12214829110) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 16375341112) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105595) (lf 81369229459476) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 810727101253910544) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705568800) (lf 119860592590926) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 827459) (lf 16376127568) (lf 827459) (lf 827459)) (node (lf 3178789) (lf 972870983906312228) (lf 3178789) (lf 3178789))) (node (node (lf 4362346525) (lf 7527172387765978988572) (lf 4362346525) (lf 4362346525)) (node (lf 50033081294923) (lf 1004413776973873164) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943787) (lf 134151827439624) (lf 16040943787) (lf 16040943787)) (node (lf 3342675) (lf 16375021606) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 6936777505910978658346) (lf 1204359)) (node (lf 56628540203047) (lf 864790088797028396) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 860285395295158292) (lf 1679437) (lf 1679437)) (node (lf 131957302051020) (lf 891820483057057800) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 81000834017446539126980612) (lf 107214463729708) (lf 891820483057057848) (lf 81000834017446539126980612)) (node (lf 133602945163411) (lf 136351119769646) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728595) (lf 846770194809847850) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 882782497342423052) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931262867980292) (lf 13423370312) (lf 8117540277710028996676) (lf 10182836931262867980292)) (node (lf 9224227823600260169882) (lf 9150485886046581620800) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626072694859) (lf 945863686705791044) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658034753) (lf 909808493555810324) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506572230805) (lf 105562780467216) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115943859833552900) (lf 105013293342740) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 1062972122370768988) (lf 1876069) (lf 1876069)) (node (lf 3162419) (lf 972880879511109668) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 8707709972986590625834) (lf 2483200005)) (node (lf 1053937981793255562) (lf 864793387331960876) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928820162573) (lf 1062930883168428052) (lf 59928820162573) (lf 59928820162573)) (node (lf 1974385) (lf 129749620490248) (lf 1974385) (lf 1974385))) (node (node (lf 918820095555379332) (lf 1597484) (lf 118753162035256) (lf 918820095555379332)) (node (lf 103915996995733) (lf 109963242962996) (lf 103915996995733) (lf 103915996995733)) (node (lf 8929206034056095482002) (lf 1004406082942500914) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 7969876222341210996748) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237139) (lf 117660831105108) (lf 990902974870585418) (lf 1237139)) (node (lf 68723839311901) (lf 918844283468480584) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398294605) (lf 1004418178912763974) (lf 51133398294605) (lf 51133398294605)) (node (lf 3457287) (lf 1098986071150592020) (lf 3457287) (lf 3457287))) (node (node (lf 8117414155484147122316) (lf 864776894657429532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007486189767) (lf 107764957872136) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892551) (lf 81366276538376) (lf 1892551) (lf 1892551)) (node (lf 3506497) (lf 972888576092618788) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133315338247) (lf 3506559) (lf 1098999266766716970) (lf 40133315338247)) (node (lf 25841409253391) (lf 109956800512044) (lf 25841409253391) (lf 25841409253391)) (node (lf 990904631520952460) (lf 107758515421220) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577896691) (lf 1098959682334261260) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892968591) (lf 837769597188259894) (lf 1098986073834946620) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 105565330604086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 107764957872184) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025498287898684) (lf 8117513225325939146764) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 14496825492) (lf 16107044899) (lf 134156257165392) (lf 14496825492)) (node (lf 516155) (lf 13690896460) (lf 516155) (lf 516155)) (node (lf 121510666272924) (lf 134153975357514) (lf 121510666272924) (lf 121510666272924)) (node (lf 3178773) (lf 107756703236132) (lf 3178773) (lf 3178773))) (node (node (lf 1826977) (lf 9150404801462079504412) (lf 1826977) (lf 1826977)) (node (lf 44535120453641) (lf 16376389640) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974473) (lf 120952453365768) (lf 1974473) (lf 1974473)) (node (lf 3195211) (lf 1062970465587003428) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11476787339) (lf 837759151358033948) (lf 1098989371698790450) (lf 11476787339)) (node (lf 1974417) (lf 14362001452) (lf 1974417) (lf 1974417)) (node (lf 999912930287337614) (lf 16376389668) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 134706416615604) (lf 972854491231862796) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 5570207763) (lf 12483584058) (lf 891820483728162884) (lf 5570207763)) (node (lf 94902964506261946789871642) (lf 864793391358541882) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9076798001593970114710) (lf 1004413780195098684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105535) (lf 1062930883167944724) (lf 2105535) (lf 2105535))) (node (node (lf 8043618171440365453450) (lf 927820693310373904) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 14362001492) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 1004421478253002834) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 882803388063301668) (lf 3309861) (lf 3309861))) (node (node (lf 12953329821) (lf 112160655638556) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233316286277107722) (lf 945860934504169484) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9224444023324234301610) (lf 103358120001544) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424599) (lf 134153035546662) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p33507 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90a1e9c38b07a50f3e1c583ce87970e2c1e543cd87160f3220cc38d0831106e1c6841a897b0e3c25e44f78ada13da27cc56d09f10df61b2837ca52b18c48c5453b8ad614ea29bc56b0a6d14d62b585348a7315ac29c5183871a460a944c511251149ae1c7926aa4bf083c92f51e1842247828dfc369237d4a4e0249198a52316a433c5225851e4894092480190362002947c26500fe08fa3e9c5af0fa54a3606d80d700590e761c0839ca5170da4348814305cd12ee1c784baa513051480a528782ca064a3b7c7c30edd4a160b586c30942148277ec20102a918be77e8fad1dea13247d8462d8c5e18b42ce528386d2050c171483d907e20f2940c42b088a3b4a93fcf3f2246131488e527d9eaa449c2659166a47b0e040208123247a0e7225dc66f097540562b68697078613f2804cf07202a132c804527b9e7243c426590de8977045425d5279871a17f42ce5277808a46c21d6c04707590c6e1b3831aa4eb075c0f08154a4e7077c0f68154a4e349a40fd81e1037549be08584bca4db49b426384c11f5d49b67e884cd1f5931b66398c6b098231b2935c56b0ada12da147c20d051d49a60fd81549fa70e3c08584ba9dfb3f4c77c84c71df93f4e26984cb1fa5499e1c784ba8e8f20643a3526584020572931c38b07de16fc1e751aba20a443c23591188f2b46ac3ca4821818a098a32dc5b70cb60b642bf82270012208218ec367063949860b881bca4bf17f40438240a4bb1c5c36c525b8c7218d42ce439987020e624fbc20b00e208ca4d1c9a313ee024c52d5259936e024c5065257a4ae4964760842b1dd1496692b925908523b0a92cc42f24af3b4476784411d75495621e8439084e442a929c7190db149460a284faa49f0d9c3308665063d4936218842d2249492e01e9244a49307840ab5247841601d411952458b420e7a3e6c8190f99490e0eb81e102b949068dc81228ec720643b1523f8cae193c389523d8f9e1d963da8764a47739342648e44a47304740c947078e0e1c0c1365237906220bc32452358c520d8c0628260a4672124425882aa46318a43058646a45f1c6c1b9522d870210dc2d0839aa45701c48e852298b4617a41058071239608c4913c78b0eed48963cf875ea44701d4118479f90861e7a910d2210c1618345b7522194d6487e3048a86a43b080490dc0d501f112fe7da85a32251057e8af85a12231056e0ad81d902bd0d8608a84be85bf0d8416f5219806e0e6c90bc065242b1d0c3e35213806e00c475e5211806e0e6a907c20b041a408214fc02d23220a7c173520da226111476b520b80fa105a904c17302de105a5b8c4b116e1481e42b8794a40b07740f780f88ecf212c3b35203840648060a2815c817f17d431e40bb8176005405f51ff80fa10628fcd1ff222e47e488351ffa3fe10b42158edaa3ff45042228ecca3fb388471f842b1c6547ee0e580eea3f310cc2158ebc890315bc06f8480a3ef01f420d51f59c4238fc2228db4a3e747cc88b84431db547ce22084471d7947c676c915b088a44528f7c5a723db17c430e51eb808a018401651e98286479e101815ca3cb0d9c365862d0e25478e2b583670d9a1c4a8f0c66f022a0a920e0c65f0b3a1a3433e41bf837e075c0e043bb8b7201541dd51df842e477603391db8ef21d0e4228742a3b301140d78134a3af16a486551d580a601a28e9c8230ef54746018843f01d2027a8e7c72d0f89473621090bea397081c01d8255043547262f4824f0c25471e0fd8158a38b02d40cd81a503e5208e41b8822a38707ec10183508e731f3439c91c18efe085a8dfc69b029e0b9a3eec7dd10861f121d5c027002a0eaa1d6c45707591946328864d0e2546f633686cd054d46ee09291b98efa1d864138760a36f1f74421874aa36b1ab43598712a367011c1d451b180f602d28cfc6b10d721c4a082c38d0209041e2f3842f0c2904162fe8087083103961c483f107550186083810503e5001e06280e500c2031c00344818c7612028cdc24d1ef10e9e1c483a6800f467c01a8f630b560e2401780072335462610882c3231146be0a181548f1315bc240473da31e07ca004c73d0f11001e0048007000216e411283b90fb31e1c40c87d8a35b1bd432488552357215c41451a990861f723e8c38907591cb639687d0a3330e248cc478b90861e2a8d3c0230269469639887de8feb05140f947358e6a1fd23e9c45507591cc639887d2a3471f8441b87f2a3430e241d5519f806e00d47d5519d8e3219223c2c8450f09466e7db83ed075546662d883aca32f00d40188e6aa32b042409a478390861e0a3d3c78310861e9a3d1c7a30f1b20dc3c65193821604d2311c149029a00b230fc6230b06187a8c8c14b028e00b28c7c141027e00b28c6c0c501e1462e2b58403090107460e881cb0d820c0c36d86818f5a215c423437586ba0dd233dc6810b0a19ea8c4c1090cca0a928c2c1fb028605728c1c16f02e6106a8bdc1db03c606f210bc207042d41c68c19071230941b68bd906d055a0adc7c0506da0da0abc7ce50719f4a0abc8385183a3060ab415b8f86a30f1bfc37b81710635461684e91839f320acc8355181891a2d628bfc495090e26aa8bec49309122d028bdd0651f220acc84b5173808e45ca8bcc045026945de1c084d1073145d68ba8ee5088645aa8bac44508823b8a8b9c44d0759) (ReplayFast.packedGroup 6 0x150c91c536583ea1c6404a931ea62f1dcc98b51fb83ea1d6c3b691faa6c7014411353618bf609029afc6bf0db546f615391bd0cde14da9aec701237a0b9a9adc10905414d660a284fc83a308ac0e85357871e0e3429a5355845648d49a28302a6a708ac91a534f88064d3a9a8c71903ea182c976c09323e11f9e97687e6a69f1bdc37d934d8a724d2e0f18788a6931dbc0ca53478eda1eca9a2c7af0f2d4b4e0b286c125a606529a1c04501694d060a291c4a67f078c29c47558eaa1f3a3c7c7370f1d4cf637586daa67707f490d530f86ce4c3a99cc5fd0f114cde2e183d0a66b0f0423f53338b06164c33e533184fe187a915d22b10ad4cbe0fd81baa65b0f04241532b849240da994c22906394c9e229861ea64b0dd40ca93238eda1efa990d2e507394c7e3049302a63b051427f52f982ca4be298dc16d02de00b297cc33325f14c663318fd2a62f20a432352f18e360cf497853158e360ca494e53138d261c4a988c62b08e14c3e363831b0cd319a4389530d8c560982985c1ff24c14c2601e80a2a60f1b2c18e5305868e3ad2981c0c50c5247c295ec33f25794c0606280eea5ff1c2413652fd845248d297dc16525f31b0418152f78be608f23fac56d0fe94bd638d92f386ea1b6c41387b8a5e307e404b929ca59704b496552ef84560c0a976c7ff09c94ace0b992b2a5d71ef43aec82f0eb94ba602383a6a5cf0864972c7810f9d4b8e062822b01de48d4970d2070ead4b7e0f48154a5bb464417452db819a11ca96cc6cd0a754b5e2b08538a5ab031494e40b7808a02da94ec375253a03ba969c6db0edf1dbc42952d181160954123846324be414a967c2551d191b0e0b586c306054b36747825520b54b2e093802ca593076c0f48156a58f050c17452c5877e1672961c4030a6947ee8fd8194a58316bc1d252bfa53a0dd295ec71b06e94aee0b98538a573078c07c52b782ce152495ac6bf0a454ace2018538a563168c957c25523964ab68e98614a557100c24052a98d82215c314822b249b20a490387ad249a09820e8c6c10db60744423920704c14a9e20192a582fa1b3429c464b877a11fa322c64b0dca1912951c1f725431c841ba529f8db61bac323529d8eb61efa94dc01d04814a1603e80bc906b1f0441a524d83960c0a290c1670d7e1284290475d8c4e1922078c75d01e1492e3158262a48b1d7432452318e6a1f2a917c6bf0a4148ae91986daa45307a40ae522388ce118490cc4030ab9484603f80870f111dc639b8770a3e7075440e51f181de191c3aec75d1069477e3188482a38b0ef427e5177818e03c2430c1150cde0a9a42fc013003e04d242ec04523890a7e1b4829e8cb7082432d485b8702486242cc03523bd215e38c9230909747cc8f848498aca4a12422c4332499210e222924a90430d8c410483f86ba48ba41bc381248920c612a922890370e0490848198bd6488a406c24f2455084e103821286ef0d741bb426186c60982119c20b046508c6105823088030e1420043fd83f246321dac3830769089e1048226844b082411242238412088a131c36304c50a461c283fc8433081c10c4215840e085210dc20704350836106829086e70d741b9437186ba0dc21b7c35d06dd0e6e1c0839a8f8701048bb439f87020e7a254c38709510ede1c183b687730e0c1dc44a5870e1292256c3870959129e1c384a68a47159429144718ad211c23e0c7c30f811e763e1879c8ebb1f0c3ae41d5903607523b6c81b0ed91fa640d87e88f6b206c406475b90361d6a008c7b500211e063da87808eab1ed43aa47498f6a1d2239bc8190e6d1d4e40c875280af20c402b482f906220ba3ccc8310f311e4e41887928ff720fc3fd47ff907e1ffa413c84b1091202e425880a8f5f212c3d7477390ae1dca39dc8570e75202642b88088ffb215c3fe47ad90ae1eb23d2c8570f4920564138814900f209c40347a9904e1ea2409c83710251f8641b87e08e9f20dc3a74805908a20123f6c8450fd915fe421857e8e57210c39547f190861fc237ac85d0de9215643086f4903f216437a481d90be1bd23bac85b0de91dce42a86f48aff20742bf4771903e15fa0eac77503a91cfe3b981d48e771dc40ea40578e7e015a008c73b00211cde39b80108e671ccc008472f8e5e0042395c72b00214a6602487d085ff0d7c17f430186be0c02181c35f060514862b2852089c3159c27044e38ace138a272c56709c911ce2b48472a303124c8c043fb870a0fea1ffc38507fd0fe61c283f889570e1c255528f841e4a3a3e9c3890fa50eb61c483aca4a315b49285279841e49e2937c38f24dd491e2f592468e0f036c3835209871a4822905c38d24150d863378360a3ef0e348fb51cb8b46472a8dec211237947fe1c691fe87770e0c1dd51b3871246ca94bc5ab01c909b61b5826c890b15bc242423b841e08ea11fc20f047d08f6107823ca2e70e348b943a987120ea2299c56b0a650e961c483a4883b0e3420e4417871a105a20ac38d082911fe2b7847e88fb15bc23e44838ade120a172c36905c90ba61b482e8896f0e3c25b431f86ce0c7a18cc36706310c5e1b383168483083c12042a184220a82152c211054912e61c784b887a30e2c1e844ff8ada13fa27ec56d09f913ee2b684fa85c70da417142e786d20b9a154c21105510a8e10882a2854f08441534243841e)) (q (ReplayFast.packedGroup 6 0xb041514bb19a3235dc5dc8c4127ea30cc3328bb10b52130c6178c349773041c5dc80e31a32010c9fa82bb04321dfc3a3943919ce2f6c2658bce97b7041c02180e3057608643bf874728721f343b18bdb073d507e07d941e97b7107c15d804327ea0d9c1b48bcf17b603fc33281250552060400b943b804602f2673c1070086038c15d82190efe1d1ca1c8bae977334646bb80e327ea308c0838ce71772132c028921707ca338a617c6b70ced2ec60718107176230bca1bc05107ca485a68ccd77050a2fc461594371a32038c1429437007e041c10c877f0e8e2efca1cc05100c550de1558c909a3350d4697803f020e0dac1b293e7050632845df863f049217a402882191a3250543bf93210e8e1254031543586d60d9432982829aef0da48c48d771a69087e10f822f0afd4f6e2c293da9aef0da41b3935b0556010c10c877f0e8e4624a1a8bdb07ca35daa1ac3692312041c5ed943380a201a23e9c4530fa5323e1b3836b0be6323aa18c255042d50be28d83fe9913474c30948258c263224412542d97e2091c650542b806a085a119c2f9046546968d28290a8531d4c9ee54278cc6499a072c5a901c9509610c92e50735508e1ed83e51a75508635b85e2a83f03fc1b3836927ea0aa43328d8aa83b01c40398ca1190e344a90bc037242e0e72641c0371905506e2c58620a8331d1c8ea54138b5a19dc2c98618a81b042415453ed806e47529f2c5f123fd4f6e2c98620a79716b433b53bd8a4a12da990c03f2741325e02993a0992b4c8410c4c9186ce0da469a93df1981323e03d8242991b306410b4c8b80e2027a644c781042d321e1b3836b190b17f4043824299071f3c3a48068990317ac1484c478e561ddc10c4c19a3b601a25f3d1db042d1cde39b877e976b45fc5a0848b13491f4e2f891f6820f503460c8c83190a041c02487d1190616ac6424107988e4fb420f8c83190a041c64a845908962f9c6448bb517ce1f4c62393cb0556084a5dac7d300e6322c3bf8753013e03a45da47d3988e4ef41238c80820f107c6418c850fa6324462393cb055632345f3844d1912321c08393bd04923202083c5a30436474c0834c878fa63244a068c19190e4f2a646d3db188e168c3e98c91281a30649e582ab04aa472c3bd88230c2a321e369941a99071f4c6488c83086a322a641cc47008616943e98c91281a30649e582ab282613342638c8f191a325c162866319064f1c9f28c8704361dfc3e6839b07b62ed2a09cc47008616949e582ab28134b9c1cf47d3988e4f2c15594091916506464285a50086086c3bf87cd0fa6504aa0dcc83058a325a3e9d419190a1f4c645940d183210e42108be7191201140d89284a8331f4ca0694111831505630988250f0208523e9cc8b2812503460c8c4727960aac20f9415190a01243e9844908ae32546448be70b464f6c01d91cb00e6505e3bb877f0ef646a43a988230522027c2488612a82b107c6459409188e4f2c15585a50086086c3bf87cd28270e6c1f28bb4a82316ac94c540f8a4a47daa06c11927d1502e03a85eb07fd5026623836706ca4f949de8c831902091c5f39407836a0d5aa02c6530c3d500e0da836706ca0d5aa00c5b107594ffe22c87d0a77b311c9f393e327794ff61f883a4a7f7198c33b53f987e24fde2d583a4a7eb0d9c1b493f3822a19bc15453f18b564fbe02387d0a7db00d45da529780924a5a9f5c2ab04294f6e2f493db19014f6610993d9013d1e8e22c83a88467000c00282330f4608329f2cc4704a609149f253e983d607740aa53e786ce0dac9e853e5992a32049f1c36706d64bda9f0c1af06a14f7e33282a2a7bb01c405153db86ce0dac2f285e70486021c64453d98e9e1dea9ebc1b122f14f56331867ea7a727444e7832913ad4f4603d823aa79f16bc22a83a4a77707ac0ee93bb07e205728dcd1b904314eee2d581eb03ba4eea9e6c36b06ca0a0a9e5d3c1192e4f2635b867aa78f139c7e953c589ce0fbc9e1c5bf07a14f060f581dd02b94efe9208218a77b325412a8be6a77746840248154a773198c93753b786be1b043b953b5865204f4344828705d60b7c41f87a50f6d4a763908ac183f24a72558cb4d168212444d249d393a62b041998ab0896712cc27f46698cda19a29d9c6c10db54ec601f8212a75f1a1428386a0a75b18a424c8648a757076c3c453a983c214ea988c0cd26214b163c48483081e4b129d3c14502ad4e96040807708c14e8e05881fd03794e86034939fa3b608629cec051006e01a490a8398a73705f43668536a733033c068802ca72f05949cac6c106014bee1a3822b25f54e4e2d2839ca5a70ccc969538f905e1daa8f5c07b041e47aa910d38f24422a0a9c8c5490a862e1a9c7d221173618445b5538d8c161b7a9c5c14f09fd442e92b8845221611148a441138226043c0f95175a2ea447a9c4c171069a06da9c3c71b0d7e1514979538586ce05c40f9532d81ba18c4996538382e20c729c0c173081214e29bfc1fb24014df62d4859ca6f709041365339847e18cc99c5379973226dc2488b7aa6ef18ec06f84828d870c9411586c2a6eb120406f863b24be09b29b9c2ab26b641c29b8c30306ea4dbe3d787b8a6db01ec9b5c5f3047d1b96115832504b21e443c992070f7a09843728374a6d326dc5cc849716d926661758998a6cf199433e523982ce) (ReplayFast.packedGroup 6 0x38c4262843f09be308e6118b5a987b10fc07480a4986f01cc219809e986b15640b98560986705cc29d4c2f80e6179c61749f78bd2093c4fb4c2d84aa0aac15a82bd1bfa387415382f7060a30b46fb4c2f88660a42616c5e9042e489c4fb4c27a482472a611c14509f1307e34d938a9837010c10d4be3807600d46d9420d82060acc1068be304352fb6161936697d70114a1d8134951b198c292926e939b169402182188af71c7c1b98bcf0d49087e091857706ce0d944e6821f19822fc4615803f056a03f45468d2517c234d42bd87770432168c69786b70ca650d41ab80b1282515ee08387830f3e0a3c2bd822700a22efa5f1c79f0eed2f862bb8bdb9982041c5d7c2d319bd2a3628081eb03ba056210fc9cd024615dc08380430b4a087c5f58be1056a03f45468bec8e774af439d87b6951b0b4c10c87770f061e7c147857b044e01445d7421f843e2a3426984c7099a31046198ad718692a3610f8a8d09961344a018da11b02364456bc5a91567198c6174a8da80630da116c1f72649087e9f3821f18364f9c5f18c9a843f087c66c821f045a2acc2d2804317b508b65598c1f185a08b41248c3d08a6285e32991ee845b2a34083836706d6291450b828b045a2b5a60fc5a500860d9c1b28c1f073e10a4a038c36983f169402192e695670ad4620421f843e2acc60f8107151a0b4c6114ab38b4a010c083836706ca2acc15a80fd151a0b4c1ab8181036a0494677876108521f2c1cf4ad78b4a010c1c08209043a311a546c36706d20dac56b8a8d045628e2559c5a500860d9c1b2835306ae0aac0da8cd30852502210fc21f198a30b415a80fd0b4a010c1b383651565087e10f8ab9187a335c5f1c5a500860ad45edc21901fa4902559c35703022a9e8dc8124843f16940218249043e307c1aa87770efe1fc43e6839f083e110461b81b50abe14642928c331513040c54443558b4a010c10b421f849216940218381154e0d5455982b50436087c3bb4ab38b4a010c669844115571ce41cf435586ce0d940da8354954f09242d280430556086c3bb877f0fe21f341cf841f086e1104553810706d2334c67782d314712a9e0da855f0a3214946b180ff19922a2632e84aa939b048c2bb89cd19f6309c65d82c71a1a010c2d282b504321df43d481070cf61a7c6098cda851b16b433f421f820e08241b3836906d62aac5598a89051a087a4e6c1230aee07740f28aa717d606dc15982c7020e27341698bec954f048c2bb8aa7058e2f6c1228be297b715dc66082b306ce4f9c5ed8ca098270b4c17a4be3a7ce3282553c2c7154d2ae62d684530be21882553c367154e2ae460f82b315660be46094ab986ce0d9415e8ab315720c945134aa7954e307c66c84d12792333a553c10706ce0da41b282b317c6304c2658c5705a62a9a62bcc610b4a010c1b3836518ae33cc12985e70856086c3bd88230c2a2874634c329143d31866478cb5195216b49ea4c57993a321c6704c13a7ce306a5f1c2b306ce09145edc2f914392f3e3e08840824715dc62e812318a52ee6228940e95b31c7c1bb41218f9e1d940904ad5888220da091cbe302462b541b3836515b2304c2698bda95b30d9c1b281af06ad2b56627810705a60d9c1b4836518ae4f9c62482f915aa2b6419e8a30954f2a94553832514352ece2c18afb8b2619da4e6c36706d20d945528aa7064e27324edc5a90ced048e627810705a62f8c09185750b4231d463d89db05622bec60949db991e31241b3836513b60be462b835306ae0b140c08c1301fa010491249db86ce0da456b4123989e2f8c0918c1313b62bee1b3836505560ab49f08c5693b7304c08382d313b631ea56ec1f92629276e1b3836906ca2aac56e8ad7058a04bc62b832713b5048e627810705a603f402082b115f6048c91e87610f960e7c6328369092a265257dcbb318c91d8e2bd828e8aef0d9c1b493f50ec615dc62e8be318d22f3c1558c7b058619941608c130552507c265801700462bec63280b51767041c071943717652bee57d85ad182601040ee81e5030206ec092845b0ec21f2c1cf862118ca17c42108c6095f7304c62b93e7189231d42f4824d177201041b38365073e1f3c3e487651046049430a833f06662bea5ffc41f01792f6ea038c6e979f0d9c1b482a30cca31ea5dcc43718c92ec63c182248aef1d8c9fa836706d2317463d866505520a8c16180fb18d2304c26580410b4215d42bb810704120d9c1b4866505460aac5f18c75191e3124091875f0fe212ac28c87d318c201d4395805117651d8e9fa82851762167c2d285a317e2347c6488d351a5e0aac16082c30cca323c67d8c2b194200fca0f824527621dfc3b18123098a30bc6924bb1a7ea35dc68c804317622ee45ff8be101fe132c5e74bb997b62ee25e7cbcf277d2f6e5ed8d8b1afa107c1b3836905560a84a1ec017004602e26bed3f51afa507c02193be9b17010c9fa8d7d073e1f3c3c08d8aa87317a43094d8b80862f3c10c4d7d89a2132c6be86b71b152f6e9fa8bdb0996362c2d48cf58cca19da673c01d01712f6e021941f179e08643bf87630f9a04941cf8181083e02ea5e7c36706d20aac15d82a30cca33d25dccc231772310461382b706ce0da433282a9184e50d461e82530046005c1b5836527ce0a0c05c8c1b0c7e107c2f4941497730d9c1b48c410cca))) (q (q (ReplayFast.packedGroup 6 0x374aa54c1a10169529e215881aa94b378c1ed8fbca9470f6c7db521780a6485aa50c3db1f19527e0198dd6a93b0c2c120549b85da0bc45195499945e1824511549782120a92a4ac1b501753f0601180b4814b1a1c35440a181423ec42178fa8814310ac2208fc08007029400180a0a92705c418d549188a247faa47c83d10595236178909c949b523419c83231499523651f832d14b1522e03d80b8a91306c45f55487a25245342168eeca90b04341524be7806a2f9a975c49925d550562d19414841b19741064c278076309a092c42502490a7e2cc829ea8e31a4ca384c3d806230f2990c2bb26414e3638c938ca6cb125c9b252a986624aa296ac1f925a9517e2dd945ea86300eca185409807e5022a41c5ad0c35338601e8ce08a43150c290547d8b4a51f2a3ac24f28e952060a582e8a8ff0cec9514be380862f8a259c69309654e5e1999396a703155c9c052bd83ee4af2959c5572565210e1c08842a8fb010c1cd547b86a60d6ca3cc171063d51de023844d2509336e2d284d319b551d603885e9046151ce292841aa8e3166c2cc8623005a0f1427e546f80c204d2a36c40701b211faa35c5bb0b7a1c4a609c2af18250b7e34382dea8cf519c5a54ab1a8c22ac2a34c1730a6d519e4d9848f16ed519615d8de29c5b38b41f283df220138b671683d71c45518e0f081d903715186a30848f09322de2a30c9ab091a26d2a2fc5ed0b4e1672a2ec5570979516e02c81f2a2ff45fc4d4848f16b15166a2c89b5092626a2a2cc499092a2daaa2bcb27091e2c6aa2acaed091e2b92a29c1fd01a207ca418cdf11b6a38fc4188ddaa8a33d2c15a9088a89f41ec15a8f4297cf2f9c031544d8cd20a9aa25c56f01aa07caa24c567171d511e54f80c5136d5116319859ca8871c0c3c454418c161c64323543f818e1244313847299b7010c66d543b80f60902a1bc1ff06f950d62558d9f087e35ba553c03f154d50be0d79276a83f1d2403354178a2a19f2a07c5ad1b21502615d8218a80f0c141ac5403802e46829ffc03323a94fd60d79342a77f0f548d053b1807e03fc9df53a18f061d0264ac04319294e2e03d823e997f4e2c15782b7197d4e2e66e82b31971321e2638429190d4d9e01a805127411e8e2d780470f454c9602391a0a62b15ac2b7844d24152fa65f48cd317ed4c366d48da50da6343a979c0511907320c40d52e7854a0c7a95ccd5d0a363622935c27f0c3549062a48b80a47b12845b9523b80a22162659c255048e32ca91bc5ad18ad489e2358d62a44b15ac2be51c18ad615628ddc66505860a323aac755073546e608482a69b43022c22f4d918be6186a6c5c5150cf5360601d82169afb00ec10d4d778cca042416182a69837169460d47758d4220f43ba4d6380aa16e41dc4d25808e16bc9ff4d198ad6115c2ac4c978b4600d41578c969a1b11649494cf388aa33be2d7929899c310b41cf4cdb873e4b9460d4cd7858a19fa669c56b0ade333e04385fd083933162248c9c996b007405a4c9d8ad615bc20b8415002a160c3e843618ada15ac1b04c9b860a0d42555c0431555315e332867e985b033498647c78a1620143e34c2396ea12444d8406580ca02743a7874497b31d841bb481980a2216a3b0d2370f791d7e2b6856b0e951d46331926a8e97042c25c4361871e0d822bec1b30ab912ae2b5856f0be21052254c6cd02fa0c721d9c71b0d7e4bca112c1d72571088602a8224830701cc218942e8277091c6fa4057805e127c611841f1936378c02b923b08aa11247208e4f1c6e09542d18217024b01cc2f3941680af378c64d80ff1846107c0178017002a015c2ba86590cba37f409d8e1d0306049471b844b0892393c7268189196a32743a582ab0f160a9c17b83050441060e12a82471c9e37dc2f98c8e824b01cc0178c9b1bc6015c2ba86590afa308c20f8017024a062472684551c82393c6168182830b16fc1e7412580e60fd40178c9b01fe378c02b85750276387432e8dfd0cb215f4611841f002e028c3a587510f1646a43b083ff024a146c1558e4d054e11540c282f71c9e08864fb8df68277094462b40579bc6326c07f8c23083e00bc6628e3700e6015c70e82bd04a2061c05181250ec21d4202bc0571bee331471b8de3193603fc611802f002e005411082551c9e115409d8e4d0312146c3af81248443015c6fb8cc51c6e01cc64d80ff1846107c01781851c9a062428d84ab0145061671b80731bc6107c0178017002a11547208e4f0b46179c09d8183a82e472a09dc2ab056a37f418282a70197164c1204057998a38dc5ec8bdd1bc6326c611841f005e091c6678e4d08aa393c40c85a30bd6091c039820701fe0e1c8e58c9d10621ddc0c281830fe21cac2bf8221095204ec06583b300ae1cfa667c0ff0312146c9ee84ab89561fc43a5481985763842110c5eb0f161cac2bf8221103133166f18c9b01fe308c20f802f089611247278e4d04aa168c0c48c571c3a327415a8dfd196a32ee3a991c0996b06249ee8df719530c1492f4c9da376472a3afc4ab0fe21d7a64dc0491b95308e0248c231b95323e1828240990f146c5ae4c7b8ca631be2f9861c98c31a5c2ce4c57857a061c8dd821a988f17c420c4c23988e16ac1d2849f07e20fb47248e411c62131426f8c23084e38dc2ef91ee988f16ac1d2849f07e20fb47278e491c82) (ReplayFast.packedGroup 6 0x414c967d5c504924b3aae2ce6b049e3dcaae1cf971d52091c8175569849e095c7b64dadaad236b2966d2cd1eee093c73755c1849e09547b95569849e09546e75547a0b63b941238fda906b55a4aa34647a54220d43234c8180ea3202adfc4c5099e459aadeceb11f3e091c81d55bb898e39123b8c0550ee156e68c78efcab6f130c7eb4f6180a2014c7b051fd98364b94a3e4aa789962a9a71ad1fd084210dc71a55b589e214eaad9d0ab0996431aad8c055041201d43b855af9b9638a42658e44ab5b132c7eb5531886e54c2ad5c50516912f9e0288be6ab534c7428b558b864e562a8bed17d1671569e493849312c136b66d682491b5504ee6dd813b1bc1569602891dca59b092496651dd806a477410c55a388ea02faad0cfb3208e091486e559fa31e0572acec4c31c8952c640d80372961566e12290f4ab3344a48b784c322d104563378114a7b301c412393d89b8b00fc6e255978b460862acac5a1097d564e6f582491ba5564681382491f15563e029805120151d8639087612545412e8258b1d0492528aac6c5112401562e0b2822cab1307dcaa9558782aa056c0a28516ab0b3ad481f82471f451a9e193833b14850dde38f86a706ed560e1978af8ab03044c25c557f8032009405e517da2fa2d32a69cb1b29a62cc2abec5a5103155ee3908376aa671a14a9955798b4a5302323c7210c8d55de09782cea2c3166c25b896712a6251444789570a0a150c2509160aaeb20bc32155738e42190aab8c40308fd32ee1238cbaaadf07640f480f8aadb17b487244e18d0a1382872c5a70c394356872843508464352872d0e50842436aab5c38b07120fcaab4d56906520cfc4f35569962a0c9c50741938d8205940c986daaacf2e645bd848d169d495e21690b4a21707840f48089231d0b7e16f81c90601211692b910b108a111c221910c8d4f2f3c353422780aa089aa8cd51925f1559680a859caac70cac19689f4aac30a1c586555f818e031454b555d89162de2aadc2bd1e95556678c9063056a3e229a0c5112681045608a84bc934338441ed90aa933344644c7d13107b639024c6c98d131e26824c6c99905e20bbc4c6499993322b42aabc12f24d155562ae845caaa71a1c177857aaaa30f2402e5457a8ae267aaa7c3c100b9553619689e2aa9717a4a0a54e98e061c24a7455498b22165c31e43738e3e0dcaaa3c9f115fa0ccc59a55458cca0a92aa1c0d508fd550638f8b30a25b034402e4e3b8b464c82001c189000538b67168e3b22260f6c896553f8b525402a9ec5ab2a0154ee2e083caaa73008400e80132322017214fd481053d1aaea7a86aaaa6f0c8c19b833913d12ba61788ae8990f44f4889914f190e4552a9acb31164e122459155338d0e2bc2a98c5a110b552364b688d906725232991d323031d54be2fa84188e1f1c44387952d80f201dc0f9552b808e02d2a94c013002a0382183c111060e0a82a93c059079d532e34283b129961392a92c5f7047d548e04181f2aa4314449ac550fa31e543c01655038d0a540aa8fc12f24e154760cd80bcaa37004c00e80bcaa331a049d95517803a0f3aa8ac38f27362572a89c5f704792b16305860d1589524e1a68299292554463f487beaa1f04a40aa483f83ee0cfc41f8bcf0d4954362c685930c7926f64de89bb064e28724dec337064626f2a85c67920e15426a8482e68edf153c3b7550983c20c7aa83c5ed0c35541610882e4aa074edc3608333103f211c36c480b8ace148435f880b103d54062dd85e2a9ff17b430e54458c6e5112a7ec29906351a9638b86a49e9b3d342618f3ca9f7006c01380bc937f0d144df54f982fa0d5aa7bc4fb09ee05341e754f5871e0e2c27b48c5918623142ce48bf917622fc2ce40a585de029214ac29505c91b8e542850714fd11ce24780c708e51aae31184fc8d4f1aac37186a6a9e70ca436086d8a9e303840f954ef888e3afaa76c07f047d53ae933853aa9d314ec0f084fe88e704f423954e78d7e059c3b7c6d903271dbc0c9447387621a2423954e5867e271aa71c1730aae14e2a70c3050479537e04a89c0a9bb008c00f80e0a9b704f42715451a8a23f3aa5ed4bd1bc51f9e1a482a9059911ce3f38472a9b3078417354d780ce1cbe3a1872ea9ab14e4299817724cd20ee413883aa89f513c7de54cb839e11ca9cfd39f00c52d4e021839e963b532c71f4ae795ce2c741778b52a9a7123459354d182fa05d425e54cf8f0608820a7c14f05d153365d887769be301ec6f854c180865302a65d11707b644ba110c5b9044153260979342a98f1264246897ea98b428c70383db2159412e820904b07b637c2a4dc1112935530e40587b8a9831ce4a3e4cbb807632ec6454003807632ec00154bf82ce4d249af5137a26e391c71783d91c4d44de89b910307c2448289bc3db07ce44daa5ecdcb056a37f2a5dd4ad0a71066618282cc832f065c0e18198a97314ec2ae4993860a0d5a4c7c99305da263aa5bcf8b1ba60f947c854a980f252a25b2cb610c162d9259fc60b0c1a2cfaa5ad4b5296e0fa41f18dd6a96f3eac1f38ddaa96b37747e483e51f5d52ce0be831e814302847e18fb308523f7aa58d21500d952be1f28de2a947376ca518faaa95b05f40b98358a957016c27683d0a9370c1c1534cb58e82019a52bc013196928f6a4d8a3d05d6295aa50cf8b2942)) (q (ReplayFast.packedGroup 6 0x15a42b280330002126c24e863f01d2303c63e82bb16861f941fd87430ef25024acb85731b4e0fe4b188d5e87f700cc0348051193100063f787490fd646a42578c4300660e6469b81830ad215949ff800100d2352c074800b07da303c1fd92e9089a357a5a1c7810e9200cc15d959727fe369c6a583ed0f451f7e03b807d0f111f0e2b485650bce0fe21ccc4af1886060c3e18d990732060c2b4856707de352c5ee8053076e1cb43e2947d18f90e663ef83991b311f7e0c184af18861f0e2b384d10f8e1f0a1ccc4af1886060c61b8d8d00821f7c6d184d307321f1439685672462352c2738b428fbf12bc6218183186e36342b387df0f8a1cb49188d4b09ce2d22918c567077632623f6c07307f51f7e2578c43030601042b48565245a0e6c6d385731672113c22d8d5f181e0fe43ef87ed093a03a45ee4c378082132c1cc92310e61060e0c18d3707ca2f720c1c3d5095e310c2b48bdd07be0fa40198d4b1b3216ac2df91a10026011c1e88c0f18fa139c0748d8d03061cc426493f71b4611542248da71abe095461b4183895e310c2d591a118fa011c60787f70fe61e043f0869b19ee4fdc6d3940908aa112c2b98da30306357a5ffc1890aa51cc62b2856701fe129a257d4891a6e01242d593bf291234dc5ff84af1abe58dc3f58569093a1cc46d394891a6e34945ee80e9181d1cc6a448d370b5612bc6af8bff009215a42b285670bce0fe43ef87312c8a59048d05645a91234dcb1ac5ab2c69590e22c80baac6f15a42b291a907f20fec2f380731b4e3494607563580924efa257d4891a6e01242578cf30892369c1d3964318fa1de434d9637181d12bea448d37009212bca38c5ab0fa112be6d194891a6e01241c485690ace51c42058409080624dc5b98b750c4658d46cc84c11b1a12bcb01956587120e84ab256358ace15a45ba81532b1a2f74b1a8b40a8e3368ca448d370ad215942b38b8b16ee2e042039297009236642608d8d021649bc2c294712341590e1ea94891a6e15a42b387312c830fb45ee8d4b2c7f014c1db4cef809216bc22587d097ff33bc5ff8d5e99df522469b8425084633ba5ffd63f17fe303ab1fd4891a6e10fc21e8cef9b4e33cc6d14bff883e522469b807d17fe06c46d1843b19de369a5ffd4891a6e01245ff548998fa2f74a448c98ac7b0114b1b563b8cba12b2b1bc1b11d115226028948901c603a460796352c72107c21a9637017558e62d28c82ac6f06c46d154898b4a58d402895a510b60aac20f8439086a303ca448da2ac6b0f941f48d37252e3662147c65d051d0ffe2f383feac6700c40335631889647bab17c78326c558b628984b4ac5712445634bb5976a2ce22e8d513190a1e222e2c5d10b8a1672b14c019004a02e2a6fc09729bd589e34b84fca6c30c349b056258cd20a8ab11c45527f9588633586670e25587e34987130cd613fa340c6810605587638b86c125f21a0436c561b8cc2197c389561983ea0d1c0498194ac2f1afc2a086d4a5db07e419e8374a49707d49764ced97220ca458640cd819a492a675cced19d607cab0ac5a70bc51a36346868b0b39584e2f9943aac231c949b851b7877a47140f48482986f30dc8db8c2eac1f1a44963560da6ea0a0ab05c3bd26ed582637786489963091c65844b58d1e13f2036c33f045901ae25a853a800301b4000806aac0f0d349c15605808e580e2d591a0ac0317c420e55ff8b861c4aafec46308be42ce2d791a09343268485954cb8a0e532aafdc12d024e0dac94681f302de4b2aafcd08f055e3f72afbc0590799523e0fc8374a75f18a4a4793aea5d707e439092eb06e91e5631482630f2a57d638e8648abe715042509166a997189c38e8649105a20cc3ff94caabe307e41bb55ef8b2216242f154cb8fd2532a95fc1f9257e03aa57dc5ad15f6186aaf6c38d071216542c3861b08b95786af0847cabd716342f148ad915622b401655e98b02162c30d55e789224a72af2d5410c91523ea47864888e7189c23955e3879657861e880590f1131a650e8c69145d52fe0fa8347012652fa1d3c049074d577e2fc8414abbb17bc30d5371869e50da3d7c32504561c84314879704c207140e593708f2f1e5c90387af0f6e0c0c0e192a0a763169426593b0942f112c50b55db840e014439bc73704255766058885c88e3072c23855d78b7650828fcc38b23f156565c98b9b0a92282aaa0d48f0d41524e3009594a8631c74aa052db8c564b6a34dc5a328610a5634a829489671b1ca49414f8d36053a0a4c14909654e063649380a63f125c98f5285a50a2d3a8fcc5c10b393a1e8fc8e87086e10fc2128eba9d533aa4aead5d5086e10fc74f55d59d4611148514ea9a18642a421c8ea8aba709547b555c5884a4282ad5c03b27b1561622184351d454b3e7309584a50b56ac5a24ed1a59e571476d82471f993a2622892849ccb399412a824f1edd399674482491ccd39867308e648d4f294435389c29d0f3a1c213843922193a1e76184211da1398612b824d04a63982732d5691cca0924743556984aa55a2ae8c083062204440bf55cf8b7618f2ae6d27f09a2130c7a75181a4be117a243d18116d646042438b78ab971c0c38484ff03c214daae4c8130f913b362148ecc8a8f151c5c055c7848e40daa12c5a500865092ad6d5ad1e01551e03e845301794b369669546ab8b) (q (ReplayFast.packedGroup 6 0x152c3008b6708064acc23e845d08c64b0402383bf234111ee2b38b91067a29fa23ac47503d2035423d849509ed2e9e318965289ef15944d98b9509ee2d2c24c85dd172513de347850f238912562b2800108ea11ec24a8b4b077a076c28884f727724e9a24ac47b08ea00042d481ef0ac600042b280d5136612645c986312c361a7c33b447b88ea11ec5d383c7092a13a427f847d0a4a103c34b868f03de158c000961b1a4e16a4b2c4d278002356c1c680012b96510a601c0011b2610d421e8d27180616c48b9449588f611d45d383c709fe11f4207838d0d2e07bc2b180012c36035427b8511000212549be51f99672269424b8b4c89ff1c04277964a878f03540f781e90ac61c4c27f838b078e0ef400084950b524b0227fc4ff0a5a11f224ac927123a12544394ba788ea07bc2b1800108f6586c06a81e9080611f41c583bd078e2e7c289868f0e2613ec36485272cb611742d6859d123a21cc24c85dd12c12e7e4ed800088f711d40f4870908f613f4289870908ea07a423d84ff0002198c4ed447588ea14445d391f908ea0004b2e838b09ce13ac1e4953f0f12100c20886b723c62c140009647124e19ecb2f817303f64b2c3fa9669173d597e5b789ff0ac2153c1998d831a56342426582c5187154fe00086312a7e144c23a565d8002120c35b965eab97303c2d88ba8974f107c8fc847500022e9c28783bd0cf64ddc23f91df0906504c6ad965d0b6245cc94986770cc6572c69b852b0ac20764ab781b72ccb0d3c141565d88220e3420f8ba90a4a34dc31192211815356e2c4859b0ced2ea6b328ba8974f11d400086b7174d2ea669584371b392e9e20f80012c8e59748fc841f1ab610441c684750002158c24184e70792599c2d686770b361984b0d81e517522e9c29b84cb0ac24b2c5cf56699752132c5d35667acc62eb65d384371759302e6c38d31099610e461f80451815356e3c4964f2caa18c4a7f8d5a907720ec3505665886a10ec69856638002158cb29d61b13b5591e2d883a4a3f3591cb29878923f211fab2dc5b1234200642ce51f98c6600042b289570b5247e2b29c38d2c8e11d4000965b097a139c01496530905598631b83c70905597e000965d8c6254fab2dc4750a2614042b281c7172a596c1b28369165e2bcc1778376acb70004b23856512ae051469b8483078e11d4275838d0ac61c4c2fc937cac8f591c00086630cca15942b181451a6e586c1b4810717422bcc5d1c2d31745591e23a878908fe18c41de80010b0a575a9f5c5650ace34546908bf3020612b48d1839888eb000423a93eb0e12591c3319250ac8f1c24a7a80012c8e594e2d49444a7d711d400085630f12120cb2983bd078e00049f5856517822d2ab23c56512ad4fae1c685b123420e9400c9646981f0e342d68c0e88eb00042b184750f12120c1c68403081e0ef41e39657074a4facada96530b3a194c64c5653ac36198cb2d53eb88ea595cb298001086e4faab29c483078e1e242078403071a00042b19659124e1674b29965b8cbe07ac27d5659871a198c493859ca7d71e242018483077a0e941e3838d0ac62e9c693961b2ca649e41088ca318be330c12485a327d63484277852d0e254fae2b18ba72c3615942b384c10cba040c69584ad0a521fdc38987810d1e4fac33e56578b520002adacd311b2a130c2668d870a4a367223ac0010b52000423a86630e1253d431986372b6a1672b2ac0010b5a16c4b278d5b9ab6108469844758e1211d427b55b5803256d420f87d1083e18c464c83bd07e556d6381965503c2249c20195b508fd595600c8709238a46845e0891caca74b0438987890d26103c2ce565187da0e92b27c425086e34528dbc6fb0df246dab26c58d0b220f1ca214d41877a4d04384847c97a305dc0164bc597a20f741f48bc497a335041ef8bd0a5fb481c97e5443a88a11f4241840f03d2589c2ce4bc19782349c1f28bd097830fa41f18bc0a75307840f494430a7511d63818475275213eab25c1e308ee14ea27bc4f909ee07a43848482ac930efc31b8482ac8f10142ce564588fa11fc384964183d213fa99fc47d08fe1c0c99f534b8a6614d4381934aac6f04948e552d982fa4b62b11c5651701569e2b38b7e9aaf345421a8d56a9d310842118d2aa913193ca8053f188fa1e2427383c703c64b0429d53bfa9d211f2960c6c50d921672918c6310f11369e3048d9c9b470fc49604d99abd258526c6c0492341357e2df83ca9a9754042f185bf090534de384847509fd33de276847703e53266ad3891c98fb2fcc21f8c618c4234c25ebc3e517ad310e273852528e6164c25b4c07883e10ec21f87d1008e301a61bc8150aa5303e2f8859c97bb10f46054bb98ad2159403a85eb08012d0e2b485650ace2e2c1de8b768fdf1a4c63047ed88ee549a3f5c555102e15ce3c0869a895f15942ab8b4a894f01f405c449d855650921ccc5690aca1fb20c1c01f24cd00060c18001095e310c2b28567073234dc0208439086a10dc2108c0f1b46369c6af85f11772363407f84cb094e1cd43e5839d0b4a31f21ccc001083e12bc62185ab27e2303c21f843d0732369c6d18d8d2c460fe46cc449b8e5a0eda1fdc0e92c650fe62b384c50a161cc43f888028733000420f843f084e10f46d38d5f1b4617c4a3980150fa100065ee8cf7073234dc0c184af1886) (ReplayFast.packedGroup 6 0x64c2b4856516ee11ec0b99657127624dc2b38b75038e074c20f9381015602cc2ce8a73052a114c95d8535254a12c458482410cee19fc01696110e0e2c9c3728a96852b064c6988bd70b66159c2b48b75168251f41e187c51a8e1cb41da41fda6921b620c9d657052a064c37c83c729ea46dc1b981fd0df65934278847919321674207878901aa13fea2c91f888f3064c0fe8479000113c614a8193078e46dc1b981fd0df61bdc0008403256611f43c48b0d0cee19fc23c84f103c6076c06a87250caa13fc5cd8b51093226e232acb45170612644d644ff852a064c1e391b709fe1bdc00086ed039a071c373865502320b0c162876f063620d232ac29502b113fe4fc8495941612644ba43c7852a0dcc0c986fb0dee00041e384030f122c340ed81e9263205621e3c3c70ace254c4aa837303fa064c37d800116ce11e45c68497092626c45a480d5258911e63918676878f159c0c980010b5a16c437381c7039a1bb41b9829508f22d9c5c8965516fe0f1cada44798dee4d3c20192b30a7a11845038b9101162a6c5c6872700da2cb214ac00103261ad40fe8294878f184453f437386e61a7c0fe8b9e86e7064c37f86fb0dee00042b28563236a2e5214ad6570ced07f60fe80010cc6064c37c85650ace2e2c92881fd0aca064c37c86fb0002198c2b38b8b09fe0ef437881c70d6a104435a8727165e2e5c5ca85010cf60a5457981c105de282435284b310822c3c3e0832906e507f6000866303261bec37b86f90ace2c3420181fd0a6e51a40f08495078e13ec6018b7f140e15346c184c5098630e49498d2a878f12540c986f70df600043318b0d080607f429b81e30906164c1e38ba90caa11e224ac1930dee1bec0008663161a100c0fe939b28d214dc0f081e309061be42b38b6716be2c1427d86b5078e597c33d44118b0a57aa1e3c3eb2c8d07f60c980010dee1bec3318b0d080610442cd85990dda071c3738567078e2d9c2b08ba1090612545c68af1092e124c35a867b13622d240fe921d078202b4a87449597222dfc2c286fb09292e8606a83c70326000437b86fb0cc62c3420185850dda071c373856716fe2e445b385611362125c5c684958e461c9c33d8b2d096633b424a4b0d88fa592c3c44af18ace2e345c88b7f0cc616142c98b67186a1864304853b107f56d46ca8d872526131461f43c78326000433186fb0dee1be42b184ff2c961e24295840324a21bfc1e3856089ff590424143c783f633da0c9c001032620fc1e385850cc2198c32f84ff2c8a0ef4b1193a92c9613ec3c486312bad13fe00083c70cc620fc0c984ff028a34da27fc6650ac6586c1b4810717422e8c57743c7907e064c5788b0d09fe2514b2b944527e2103c201859d0d2e0f1cb3044ff800216a441f8af1161a064c2b1894509fd2c361c7838d07164efa27fd4452c9a510c960859d081e1e240f784ff0e252bc60c99622907f064cad344798b5a186223ac83d0d490706177883e8327070434f8475000215942b38b8b032611e4503847b0cee16c42d68ba916ce100c22e447b8cc2198ca3444798ace2e442b1854f17562e9c2b38b910aca2e2c37681cd038e2e3423c8b672826369a23ccb9108064a9c9a58b0d0cc60ccc33b847b0b6236820c9c4750ace2e442b28b8b03821a7c00086f10dda071c373853d08f218049e586d50cb2198c4268847107a1eb45788a070ac2107c201845508b64b64586833303264e5c9f584d10d412bc633085930b5a15942b38b8b2566188223cc0010b5211e254dc53d0806155c2308a07011611ec1908333161a1cf60be92d90976478a23dd34924a511e629e81c10d3e000423a8567172215945c586770cc611e45b384032556155c96c8a9b140e2c34199961d045629fa23cc00103821a7c33b86630cc215942b384751716158c20f8561186a30cc23c9173267626c424b8b8d0c62586cb2881ef090511e62b2856708ea2e2c00086630cc230cc2088b9112a625540e0869f0ac62eb4b31863108f22e3424b86091362302c0fe873c84eb301c5ee8d9c838311d437681cd038e1b9c2b381c1140e09d4565811d08f60c843b78b9088f7159c23a81c1140e09d4565811d289215945c580010ac611ec5d28c2926322bc494591c5021208048bc89b1177a03a45f74af18aca159c5c58af1231232f41438b0d26fb05f48f1c6cd06354716348928b028619948dc817d25b2478c23c81f288f70cdc8e242758ace11d40e08a071722153c13a847b067e47165968d9384060df223dc4752892159c0e08a0700022e442a7827512aa19cc4a98675288a15945c586ed0dce1b6468488530ac21f04201878903b603541be89b1291e2cb213ac56717221bb40e686e706421b64428884710a61db43d687c1257a2cb41a48a7f161a586497d89b104ea2a6a0e0c4750ace51244a989550aca2e2c00086ed038e1b9c5c881c10cea19ccb089445165a11ec24ac4951a4f214c3e08374838311d42b380010aca2e2ca248b9102e62b2c0e08d272cae19fa693c5670cca1984945831b15e22c3419682871979070600096570cfe19842b38475289200042b18565171625544a98d272cae19fc332928b15e22b2c9598c3328d22d9c20781b50382364c5c686312c36478cab08ba09b27159c24b921d1361349e000866309ef16a433f449592a6255436c86d70a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x287415a8c908dff1bc462e836706d21d4437f935b143a1c1c66046ff98ba1dc401d941d020e1bc41b583670ea2285410e8365147e229c10486ff06d21c3415582130eee1cac66f82d305de330452593f305861aec68f8a450a26128c523477197c21bc23a8c1070e6615dc5d78cc08de30d9c1b48a310e6615dc10f86f119811cce62e808b04aa50b49f18d2e8de30da41b38a310de233ec379836906ce31745528707855e337a379c2c51a691bc662e8253048a34bc9f18ca08dab168c644869a8cab0d9c92f93e71a2610cc5f84615946e29441778a6c8b670e444258439086a3ba22b1c5631ea2448426591628ac73d3426884c5223513c62f4861486c30d8463944b1841601c4395447984121dc21b0c4791a5a11ec1b08d4488f715b42b783ed1abd0d861b084791a5a4c546ac8d6f08d611ec2b78a7288f30d8425884791add12c62788bd488f315ac2b7841f0842482c6ac4385904650e21b0cbd51b4a12c46048361070a35642138d6e870b107ca1a436198120e146ac8cd3195e01c42788d2d0b621d446c283870b660d84081847918750e16604847b070a01cc2788d2d0b660d842b1447999aa199423c45b3807611ec10387330e9e027c0748d6e8ac716c460481f103be15bc61d804923420fb46b780f91a8a03a4235897e89e311ec2d284f1298112c60288c9288f7158c6ac8bd508f612c469685a5008635bc210881b0f9e1d24a198c928ac736946698caf0492091c6cf8ab9181111ee258847b1a5913c61ea856d0ade0f6c6af8d4488f711ec6b744b19b4a16c427883d509624c9460444b19b4a095412384b11b3d13c66d284f11b3e095460485631a8a011c2d883ed2341158e6d284f11b3e094c685825518122f5402385a30ac630ec0d782c5026a042466a8c9719e1158e5ea8053264233c2278cda51a4a302412384b1995e17cc329948288f70f945ea440f8b4e194c30d436181fe03f466a83611b090ed678b84cb21150dce2d283e729810b7ea668216852b0bb414386870d821c5c14a88390d450a563d287ad05bd074e36b86eb0c85064e2a0884880db0dac31c8712800315a40c980012cae0dcc2b38b75052a0fbc0a2806d09f6197c347867680db159c2b4819316ea0004b2b8373052a0f0c49d89370cc6167433b85670ad2064c5ba80012cae074c1b9829507860fbc1f68a01028a15945bb893b126e4b042b181cd0dce176c5bc9265240656344d58b2703ba125c8da8b590bea17b422e846116fa14f4045806c82f705ec5e84373852a159c2b4819316ea2d041b98bc109d614040e98a012cae000437886b70b7e2dec2f192c704fa2bb459381c116f90dce0c982952cae46840098184852b15a40c9829516822f142b4819300020dccb2b856709622dd21b9c5690ace2dd4331865f26390a560c985690ace2dd400082950cbe548214ac1930ad2595c2b38b7500020a540a284b50ced0a562b385690769074e2b3856903262dd414a840f17822d040e9858d078611ea0e9c4f1081e0a542b481930aca2ddc0e9855716b22dccb2b893b126e0004960859d0cc630cc8ff83730c4220fa278c1930ad20a542078bc1168215945bb81d30aae2d645be853d2cae000437986ed0dce164c33b867f2c222c9c2ed8b790c121b54919957288f715a40c980012cae19dc2b38b750d1e0a542078bc12a422d02207c2950ad2064c2b28b7703a6155c5ac8b732cae159c5ba8001081e2d041c9847b0b2612c6289867688f7064c63e94912c9e3182207c5690326159c1dac51116e90dce21f843717e50a560c985690aca2ddc0e985572cae159c5ba80012c8e1f4400a82950a1e19dc2c986610cc610646194295832615a42b28b7703a6155c00092930ace2dd413ac145238d074e00081930ad215945bb856716ea24dc49d965703a609d41b98173076a46840248294876b24dc23d893b27024a242ce4373a70211ec02380ab0c46468433b850f2ac909d60e9965727de00040e9856903262d642b28b772cae09d423d8173127624dc1b941d38002064c2b4856516ee11ec0b99657127624dc0e98b5917520dcea0d837283a7074c00081930ad215945bb847b2cae119c2078b09076a13c40df43b58d9a11ec0b983b5063611e6161867e881f15a40c980010aca2ddcb2b860102e60a541da81bd03fe2c9c5be86ed038e1b9c19483c79a4e1b5a1dac47b19ad0a560fd81b883a700040c985690aca2ddc23d81730302595c37681cd038e074c04583b5083e02c453989ab052a180422e83c70b460924129840f1612497c1818cad1946327c3d981af0eb6307407584d307ca206cae48552881f159c2b48b75127624dc05580b30c4615945bb938108f6158c366939b09622dcc207847909e30d3433f44799a1233f42698c28878f159c2b48b75126e15945bb893b270202ac0598623083e158c1e386cd273612c45b9840f18e2317c2698c14881f0d9c05980ab2bb206bc94694ed27050f1e2b48a730302159492f8c7118be312c1268c59035e305426980410aa6572441b42958ad2064c000856516ee11ec0b983b5052a15a453980b3015615945bb938102e624ec49b856716ea31dc22992bb0a6a4a942588b09048200b4625870704562a5a1dad6570ad2064c49d89370aca2ddc0008b59175253a41b9858b23fe355a1b9d2c1181e14e214ac08b0002) (ReplayFast.packedGroup 6 0x24b42a789228f8325a4644892d0e2e0ccc36c884710a61eb43e092bd18c2232497d88b0991306046444d878ace540a397c72f00d1207e4b4838b071e207a6c2c4a129b5207e3428687103d360e1c6838f0a7630d42994d6f8e3a4eba693c38d071e1dcc9db86bf1a4d35669c186f7286d284e62f85990b0e16542c788bf10ee284c4494d5798ee34ac6158c330ee9351e488872726e131de1c5838f0d0a1a1c63b44718fd21ed424483f708e24ad24a8c5670aca2542644c41f0b0e16541c4838d0c4232226a2c333250d34de96c89089a6b09f430d4cad985632b2698c71b12d9287619f8a1c9a5f42ac26190c69a5b07ec92481b69a570d741b18c61119d349e4ac8d1fa5b22402615c50107120e2c61583f3123d30ae61589489867189c314893b1866233a44ec38d1139344e87884c321bd342e19e88b69a131a4435d4cfd9f3240c41238eaa99f71afc38d86d899ef4dbc9cb4cf1812608b2676c1e70e25337e12a8f9e977f2efc75f47a184aa3a923c2c2c506b50a3e169828f0f421e141134cd782e20c5a66ac2b7183510062b385650959004600887e508012aae2d28aaa99834b642af4cbd97424292412c0350b462092656c389071638b46564caf835e02d2656d56b123d32862d094a6993f1c0437b86ba9933146ca0542278b72089a64bcf530996459264ac27d1221324e28095cc992318847434c89a9f63a1a63ec38b071a238a62fcc5f12d9284e4b2896d12b21c645094c7791ce307c4aa4c738c164eca638c42b227d3186137891098bf224c2a4895898bb224c2a78948989702545474c3f85260b22251c11d0edd04e609c84a309c530ee1c5838f1873051428884f8986718ec1c5838d01be1212615c38f0a12140c4b48b4112a930a661490f9207a09247d04c299852466c7ef4c29848a094c82e4c278d6e4a4260ec17326ad24fe2a5853f12b9238e318847c903f238c60f893e8a431afc29087171012207a60ad2e9074e06e2607c1ff069e06ea0ccc199059d302e0fd93849813153c4ff4c07a18a3f3c15b90ee98070514289815897e73ed485582bb1e7d14b6389852d09792fc688c8bef9e96132c8a94be186524eca5eec08508392f6e2f685ef0e252f5ea9694f08e73169439c4bd5856e43da5e8c42b21692f167d78fd109963bea209c0d908251ce6021873907392f067ab84d122dd2efe3868ee6975f08fc11d85fb06352eb621c803d07352eae21f8e7a89f71a3c27d4ba988a64f925d3c073013d2e9667a82c6974701041cd4ba1a17e10dc8644b9f9fba3e7c1628efa8827104c3c44b95889e47b25c4c5a519292d2606a923096830514347851309f52cb691986428e571cac7da4b0f8a4a0452586c203235d03fe222843f01fe41ca583d4df12f52c1604385fd047d12f6b1084bc81ff03fc21f841f28223c4a07fc41f01fe005ca3840ff960e10fc5828f81210203fc61382bb20c92c165868b05087e10cc5874b0d887e111c8424b07961a107c21f8b070b624222586cb05087e10cc22384c5161a4214587caed20f92c3621f9080960b1614582843f083e2c1e9fe9082960b0464280815a95e3198c576c52509792ae628a815a954b132427146a98a0a1aa254dc3450dbd2a5e19392a2951f0594199819494df18c41e4848294971c946c945d1847603642e84a478b06164c33f4a43a7a654dcab189e0947f115c94c4a3786ce0d949f04a33850e418a323c56d26250bfe33482a8838b124432340f382ca0bfa076c0ed038a03ca518c71d0f761ef441e882f2c121aa250ec71b02ce15241164a15818e579a509c60b297d25fe36394fc852b0cb414a48a7847601fca9146ff8b461bfa451d5b31e4d21064208eed1d8a10dc76e489d883e0e243788e86909310f421d8ec2851f040c1474841907e10e4222915e907f44a421f9118906f17342eb859c8f4b165c2c486208f2f1e5c74f8ea308423a823cbc7972146109c85047978872495a3b8ce73048a3a4a3a8c45f2c02119a39bc2111ab60b222d9c4370b651cce3998a6f0652290a399c33d064a2c1a395d077056a3cfa386c4c31dc11c1e906843f086e3afa37fc03b04aa58da379c60d0c222e22378c5950b0e186232ac58b0b06178a309c20f04d90ffe73290471f66091c761428b93ee1e2c3bb869a843b3174378861307fe1954a0e803b051630ac648810706d20ad4379821d14350a2e62e86550076507430983ff0de2041c1b3836926b63304379821d0e0e286a10ec20905160a1c10e889d0e6d1bce1b4836b14220a1c50946558c260ffc378836706ca2fc42bb821f27ce330465082f927c233ea309c6f106d20dac3998bf127ce1d44650822b151d0ffe378870d19820ffc5f8821f27ce1bcc65043ff8556317401d8213283a0d941b4872b14660dac509870d19820aac3788c5d06ce1ddc3bd91a910461bfc07e8c2b0ee2328492f93e3047a344c69785e50caa168c61792af07fe184c61683290d7e1e5a3b8c70d19821bc4379c2f90de633ea37fcc5d007650741b4872b11460aac37f81068e572f6c386c70d18560b0c69a470d86d20d9c9f98d1f070e31742bb803b283a0aac08380ff0dff576c5df46f198ba041c104836706d20dac37886ff1856087c01f941d0e662854453821d0e1a0aac10987770e5603f407f8cc127e6347a386c6ff043e1ccc6158c5d06ce)) (q (ReplayFast.packedGroup 6 0x4b644ac96172262211c693846f2285009e1c68389041614f430089490a821174013420b848625a438b802b0ad2064c615838d071e24046958c7725b2256435f86d9109a211c41e8d270d4a18ac4678c6105e20bbc46c820b11cd090e3678cad0486239c19085990b0e16542c7827912220cf445f4279871e0e340c9890125b225644b48c771a561c5c0158569129230ac1c5836d04063184467862b103a20046c2895506fa30ec37c95a884870e2c1c78c1f1292006c2cc85870cee064c1c6890112aa4b64140895884170a4c9414027804e064c1c6838f11ea4b6449240658942138c0e4922e8057252400d85990b0e19dc1c4838f2232454c26384cb22ba3d2c49d85990b0e19dc4b4838b071a0e3c23f847d03c607a437d87030a761574aab81b3286e5234488401b9292006c0328278803701942cc85870cee00ac1c7801b22cd00ae0c9838d071e317c62e8d3680370dfc03285990b0e19dc10583d700560e2400d838f098e49f409a82ab004e50947f0420b87160e3c89984c722750196013806512da30741bf820b0b32161c33b896907120e2c1c6838f125234ac4ac845d0a8257cc300916712aa0e54b228475094224ca032c2430ab20dfc10585990b0e19dc013839708da010408c838f030239141c5838f22660f5c235838900a60194770845b22d248b43e2872d1ac64022032c07301d20192236c37f071616642c38677071e0e5c89983d70302082c0138f4f03623b84039803d1c8a03a40298064872f090c2ac837f041616642c3867712d2132c236839688eb0e2c4988c3b123611c61eb83e51c6111b61c4838b071a11ac6a48f43036211843008959072b11b428f896d00021c5cb0b884718ee1dca121c02703260e341c7824286ff009c0c9838d071e0dfc1ca82430b32161c33b8389071e44741c6838b23560e5e4ac84a1072d0fde1ef8e28872f24ec1c5838d071e59144aa439586fe082c2cc85870cee009c1c4838b071a0e3c60e91272356447428d8925126631f4af6437f841616642c3867704f20dfc1ca8389071e449c88e851b1116153ca8a43958b32161c33b81930712242447e8541224d0dfe2cc85870cee064c1c4838b071a0e3c96c933f235623da13cc193071a0e3c68f855c841716642c3867707120e34105910e8487155c96c88f4841716642c38677071a082c1c79145098e09e42658f4503623b4c1c5912b07ae009c71b80e900a6216c2d28fc48417082c2cc85870cee0e341c79145098e157413c420b83260e341c78d1e804f082c12185990b0e19dc013841f03260e241c6838f12024b642ac82790842449a13cc38d2295009e01385990b0e0e3433b9142804f064c1c6838f1a3e009c63e8278850312848a9427992b20fdc49d402792ca107c2cc858707120e3433b86f1004e18248a691290842457a013c5990b0e19dc20f8193004e006c1c5838d071e242496c895d113a09e449e9543017109e61c683f70912450a121c41f10a6152c26c88988417253c1c7838d032623e496c8941103e107c4b480270712006c38b82431912082c1bf827912220a041cb80b91d0d09e61c7838d032623e496c8941103e25a438b82431912082c1bf8c7d125e09e4436848b018e4bc445b427986ba31f4497838f071a4b644a085450d7e159413c88cb0c561dcc4238d0b26bd0dfe443841f07120e34378889d036a0dfc45b833d21ba43b421090e686ff252c2a286bf0aca0e2c1c68c6111960d8c314881d08e24c5c49784972a8621b2105c5990b0e19dc1c7838d032623e496c89410a8a082a0c9c1931291090e30888b68417107c2c3859507120e344044193832625b42cc85870cee0bdc4b4802b004e16541bf838907160e341c7854b04160aa423a8c6104860e544b4896d0326152c10584751222107c2ac85611b061bdc9b887c088eb31dc38b8c2b29e6239c42682ef08e91f060c9841f0ac225b42cc85870cee1f02449d4872502443c2198ec4872f161c2ca8620872b452c8b391272276424482f901b0cba040c1ca83970b7217acad847c1883e161c2ca8389071a32440158389071e06d49eb927b065a0cc444f420b8f82224c60e820a91271f040c9841f005615846c181432aae4d723e0c19312da152c20f85990b0e19dc2ca8389071a1f04404d14b224e10ac31091708f83064c20f85588327064c105c20b11251a060e18680832725b43e08c1d129225642a081928f8324a429e8557032725b44b481930d8216642c38677071631dc4ac88e70aca05ac14a88d90f824ad4404896518fa24ec464846f08da44c2464c7170d820d7c3b9884729e6351a404c7171aad1f0638b86c10b32161c2ca858f1012211c36c8331117d064e4a4838b071e307c4a8896912da1c5c36085990b0e19dc1af838d12aa31dc4ac819309421ed48a29133103a11bc619893b18fa259226cc53d183a24fa105c96d030231744a485990b0e19dc3e0820b07120ccc1c7927b03020bdc26c836d06ad13660c08587004e16541c4801b071a244413e861b04f602d4230420b8b32161c33b81650f821b044b487170666587436c88470f5a4e5c428876d109a1fec61581810056006c08c81350ede137426c8197055607d4081803d00e2082c20f837f07164f646f18fbd07b622c602994d68f831f043608c8912591f063e0885390a615442a6894e90a7) (q (ReplayFast.packedGroup 6 0x94107801910ee1cec12f87370db6004406a80b51cc2243c47f871b0f821b043dc88270dad035636d873b038a23fc115827f0e6e097c39d85890b2e083c30d903f0c162582008c597081e21dc48781c50e7608b4115820f0e6e05ac96780b1207e097c06a86d10c0a022c108901f0d8223d443287bf0f6e1d6c90387ad185a1b0c18181cb038604040b4820f1eda08144ab886310e624dc0758403006a0144008903482d7071439d822d04561cdc10787a5259e40fc0b59628845b1b6c47f40d58db623fc06a87370e7607142cb820f045640f4116840f207d08b61078737038a1cec1158f6d0422407c0c0825f0b3600a4730860f03623c2c07e82b502d658a422b945d20662a9c81c416b841e1cec12f86111cc2182c058827f1255035636d873704be1cec43b81c5004a083c00c80d5110221fc11586c10f5e22540b588011cc105ae360871b17c21a0497a40d582d61b6c39b825f0e7621dc0e2820f045a23bc115816525f640f43d987b10f5a1db43cc88472c321b7c435891301aa0eca116c6db04be1cec0e292bd0f6e1eb497d88fe81ab1cdc39d820f003203545a492951d12239a0b5c8770e76097c39b86db045a0714440888910fe1afc11586c302d61ebc3d987b10f5a22543da87990f6e148c61687c107ea2d24442422d8db61cdc12f873b10ee0714107822d121a23ec38d822b2a32562c12a8f6c845b1b6c39b825f0e7621dc0e286bf02ce08b4477822b25f61ecc3d887ad0eda1ed43cc88472c32148c36f886b07ea244c5a483b3985a242a116c1670e6e097c39d820f0e3607dc116956907651b6e108820f062e05c41c5825f0db6214e44c888e8db70844107831702e21b6c045889704be1c6c0b08737045a223a36dc8530e76225c12f871b0422083c18b83190d7a05c41c58737004a006405a87c11cc21ee4413888f0db622662a48956912f21dc48748538e6e1cec2c48597041e49ac967473784be1cec43b8211041e0cf41a3885319ae220212fc73b10ee0844107891704be0c9419d890719ae225a12fc73b038a21dc48b8211041e2264115890707160c5c47b817112b6058447688970aca07dc39b88dd05d6097c3df836e8e6f084410781c50e7622641158907062e0b2439b86b724852266108820f1fca407c81282d3250623b216bc8df11fa241212fc1c506c6084410782eb20c63fb481282d704be0752432d48f10e50b763db92070f7e0d8c06281f910420b740ea47c18e36523c95e8864845f0c0411783028e7721dc10888a9118e1c6c44c873b10f607dc95e87b9104e240444d82c702321f0445c838b114a1b040b2876f1169240643b88a9118e226439d887b257a1ee4413821112024a2c3e088a1117224441c588a48e7724244528877118e226445482110e76226c480891125162282488c2eb14652426108820f19ad22664548211041e226419f831702e221ea480c59b04221624155950a91fb084494548f98002340a44cc899115108ce01e93dc841b1974119820c91ef08441078319062e1c04a6c48f5838a083c11583311fc9230e44d88c3052a229243bc21110ee0b245258d5a90ef235c2cd82110b1241c452586788cb758a43d28876845f08bc32d48e78f4a4b3a46cc211250523360a2962c916f3bfc1588f848c270b8c45042fd8a0205720e2c8cd103a24dc139896104de09c44878873116e22ec0e28321064a184c47f41c583f2189c1078a152b82071216cc2fd05ae0b648f948cfa2b63f2c124905091971c6c97648c991fe0e2c4ab48b790e6233440e889f892224da44ec211041e51e2445c9571116223a443c957110e223a44cc3291149222e2a18944910f059c1164877841e09e2436c1f92af5214e4548917066223ba309c211041e0c5c18c81e30e06184a40fc329291d207606f863b0c252026ae38eae900309fc05a473b84221cea33fc59b0b1219fa3e0c54919f51e1e2cd8589282d1cee09782c68de31c6430586d68dbf1c64639438b82fa0e2a36ec63504d91b3e36f86e10db91a961158629249a190a2e2c01b2b71166631d952e8b2b0f6c01b82d30b1f089ca0c87868b0f0c6c18b851f8bf64e2a271c6af0d6a1c4a26cc1b1091701f405b446f96a227e42a48b4a88db49fc6498c9687b338b4237846d07c60f64715447980361b1c36585c488eb16e423c446f88da387c1ee8e2088db0f841f483e721fd0e5e26684c122390e562a1854f172d0e3e75790eb03123cba1c6c1f703ea267a1c5c211041e1b3418f43898e422f621bfcf9321920924815435dab26383a140c6891b09006e1bf85870b2a0e241c5801b0c360e54140896d12ca182c1ae8b1c85030e5400d82811a6225b443b828106fe4bb43de882f12ca30cc24c9440803716642c385950b1e09fc45f896d10ee006c1c78b41050234c41bf92ed0f7e1fa44aa8c7d1276123c1d892db04e6233a140c91104f60e341408876871b32544b24281992a244413d837f0932006c488872518c20e341c7828125b200ac50943958b32161c2ca858f117d0dfe48f85e100350d761c5838d091a550c49d42818b32161c2ca858f1202233c45f8965255225b213ccdad0275090e39287230505082e1ae81670e75064e34882e880570d2ca1b402785260b8a00dc96d004e25244b48717005615a400d85990b0e19dc0c9838b071a0e3c4808d2b18ee) (ReplayFast.packedGroup 6 0x165c2c885dd0bbe231445583e9014a2262145c0d50ca617742ef82db05ba08441078ed106ee51420b3c87302ce022c10788bb1da203a41ae41678ca6035209dc8bb012e249a06ac13b02ce0b74008821102020dec145802b20d63e6416a82b506ee035216ac211041e41ac67e88a1050e2292145c025003202d416e81670a3a0aac00885890b2e186c1ac82f71f3243441458eaa82770b440b3813b05ba07142cd82110b12165c2c8820f11fa231428e82e505c608ac38081e1063e0b5a0b3c13b0b3608442c485970b22083c0b382d125160b94171870103c20c7c16b858f1189059e09d82dd038a059c1d882d507fa23021d8c1c50b3616242cb859107fa231216ac5e102ce0bdc43982d50761184e2cd85890b2e164445f458f85ba07141fec22b0c250ec60e2825d050621cc155801106b2231c2c7892085ab07143148719076220a490392350456228414382d487631c640e28629005200840128019275a190c30588ac85ab1b040088321038a481c3d6882106020b540e693b6853f23ac175891482cf0a7c0e2887300220c8412e8283118222941d8834b10f6231c0fa81670e320ff2315c68f0d750a7e09d8873038a0974008828306f60a7c015890512061784478858f893225b214fc589004a165c00c80b50c360b74309829f048e128e1278fe2853f0b74108862b1d3904ee14f82ed05e2238444c801106f60b740e28589004a165c10780190c2608ac46c889711be128c05a861b0276165c207829f05da226416e861310e608442c7862b1f0e0924849462b85ba0ac41578f0106ee39d2309c211041e408c1578f7c8b1f083c04580e91da10dde0088025003232ba14fc2dd0b1e21cc0e2825d042241ac7cc82b505060aac10883772506004419088c1114221ec38e828703ea0ec414f88c686ef1a7c108928306ed163e16e801104220094107801920d63e6467e82b5016a06bc793451d841e40c2251c1c504ba00ac141437780220d2c36c42dd855619fa16dc59b0b12165c2c8820f10e6259c48e88bf121e07e4178837707d20d7206ac2111e023c5c1578f26819b03544b080cd10e624dc247820b8bbe247209bc1f50aa2312a06ac89f019b035409b80cd002207144b5888f069625a445d40d5838a033431f80d4826f0334105813710d2219c0e292a910f104de10580cd03ea04dc0498906826f033410588b3118e1c642b488a50d8205940fa81c5018a18a41b182110eba1ec439f86f5272e04dc16d86128417082c46380cd041621e40fa81c5018a0e2c008832101264c0494e87590ece245c4ad834911ba48e44a6420b8716033416e84a3038a033431480c526a20604008889b0692082a251c0cd0e320e2c17b81c50c52004419082dd018a07d49a883b102ce0ff635f84a311690b7638c80110642071443788670d7e1524305922a819b21cc16e80cd038a004419088bb11fe223c049838b03ea4c044ab875902ce1d9c4458194876322941c588b885bb21cc06681c5126e22ec447822b03ea024c61692e126010336066827d12c10336439896b05ba004419081c5121e24dc38d92d5291e1efc3db875b0fd2481c1fe92db019a00c410888e5237e254c1d8858e85bb004419081c506c6243c49b871b0ad218ac96a948f0f7e1edc3dc87e9240e209c9888c2d118623fc44e838b11761af44ab824f0ee64d7c28e82dc9187071411588ba8db3231c46188a08d07209c36c420b80220d5c1c581c5018a0d8c45c887b118e22cc45485650d7e059c0fa92bd0c561c6c10587b7026e1dcc34182dd05d22282495c1c5041e24ac481896f0c22025c1158e92913f227c439496d80220d2c0e2896b12d34aa447f4907838a4c04971875b120e20cc42b496591ce055a4aec5a70c35175602d945a8b9717542e5859c92b31524a5f4955812a47ea4a8c17d0d9a4e6c25d831a929f024c560494b923e06e24a4c1fb24ea06da4a0c0dd005924fe05380ad11cd106e22585f10b5e16fc1f683a9002600541e8841b0fde248c3289630927b16ac023844d07da0ea249dc2490f9e1e0460d82ab266524ce0218c19139924c6723912107ca455a497d00d1bd20f94802492d8b2216fc494c05d0059249603c951c81e303c4afa4837806601a22e0c5c12bfd006e00d88369247006c96047ef80361fba0bdc01b02f5247e00d931a8d1b006c346491b803657ea489c01b25b9244600d959e921b006c885490b803654e2484c01b2a1d240600d944491f7006ca2f48f780364e6247ac01b259523be00d91ea91db006c92d462d803618b2474c01b2321239e00d918e8c47006c311402d803600b22cec01b0b39190632086ef0d412386108928311c1226646c88a0912f23a430588ec83cb079467648898e324c7a40fc71b103d22168bf8bb481b7036c02e42058b360812440c0dd14dd21de0a0926490d716acb28417788b65252035c17700d5219603d9360882718cc2094863800230c2400c0011a351f060008bca8f6700046b647af8002332a3ccc00119c91cee0008ca68e6f000463346df80022fea36dc0011ae51b460008d4e8d0300046b24605800235e22a3c0011a79148e0008d688767006c12e81c525190a7e2a494e684bf0e4471a422d890e45f2102c695053d070e2a6854682d70374aa740a58e3e02920b4c497012e18348f84101838a035612e82828023)))) (q (q (ReplayFast.packedGroup 6 0x15640ef847b083e50940f680e51a7107b607281df08f606ec1b08d1908aa11242ed40e583be11ec0dd83610b1e49cc07281ed05f234a4a12841f238107b60dd836103da15ac35b838a81cb06ec1b08cf300923314a0080e508f6365c6aa8c050dfe35aa0efc1ed03be057430c86b718fd18660dd836103da15ac63f838b8cf6555c2ae42f987aa0e2c17c8d428c27141456545db9af6358460886ff1b51164622b92e88b1f07b40ef82fc8afb173c2ce456f806a4e4c90a84de8adb095422295788a3b0f9c39c44df806a50ca23dc47b09be33e228dc0230481137e939847b09be32e40f6870b05d2462226fc47b09be0acc62a44df89be0ad423d8c5489bf11ec26f8c25037648941b044df88f63372255cbdf1a720f6c6a6447b855611ec255851b05760abc26f8c208a3711ec25582ab182e0ac462884df8cca13da255cc7f0576311223dc70b03da0ba40dd83610ad611ec25582b70afa343a255cc7f08f706ec1b09189244a32fc62882ad18b50ff6169822687bb092427843bb855e50921d8c5bf07a50be617c8bd307be35aa17cc3e107ba2f32106c2f904190e2e2b6856f1abd0dde26f83ba85bb15b42b783ef1abd0b6e4e685a525ca2d4a0b3c16716e50a2e0f681df02b906ee0dd82db05162e1a16dc56b072a0b6c2a08a0e85b715ac1ca8a08851706ec501856b248107c606386270c1647c20ddc1bb24e5079e2838b7e83770a2c0dd812f159106ee1458377037606bc3af856b17020b6c16e89450e0a07c40f3870b05560d4c093840f0b2617cc2f8831f01120a94a4088f486ef0a2c0dd834b16160d3c56481af0ebe15ac5c082db05ba07b4385840f0b2617c452391b91b1e0b9c28d8aef050e331a145c12f0ebe0a2c1bb8ad319d2363c3af84f718d619941578ccc851704bc3af81bb0ad61504566838b06960a2c3af83b11b1e13042638d9b252e34e21d8c75f0a7a19ec6bb86b718da0abc66684c119a10e2e2b5812f0a822b340f6870b165e0e2c17582e915e50e2e3af828b851607c40f681df03ce33a467c84c10d6e33aa16dca7705b6150454342db8ad62a02145c67b19f106ee14581bb07160b6c682438b8ada15ac53f8a81094229da16dc1bb06ee1c141a1833d06620b6c28d854109562b245858cd32c0d0b6e37e856b076106ee145853d03be079c0dd875f1acd0a2e29e81df03ce06ec3af828b037a4e8c37e838b1a0e11ec16d8a7707fa2e1a23dc6fd0ad62a045cb8343067a0ec65669371165d0b6e145856f0a822df454389b9091e2d441d88d5308d634fc23d84591a4613341f782da88f70a2c29e847b08b90ec62b78cd3175232ac1268d88871715b42b5856f07162ddc91e8b748717079c29e828b27460ddc0ef81bd015606ec2b5838b170226b428d8167091e2d141d884ab94ee1bf467f83fd86620cf4585802b16510e2e1bb828b0ad615bc2a084c1098e26cca33849117260ec41c5846b07fa116469483ef1a210ff6145853d08ba11ec94b8d42876314f42b5856f175210742ed8bb326190e2e1458cff1a2e1b4c22c8d5c86ef15b42b58b91172e12845c3436f89222dca16ec36f05ba334c6598c79049e313216ed2b904aa0b721b7cc0d17ca3004124851b17d10b76631851b18d50b6e6aa851b1afd0a2e145856b05ab2da45b7854116bd0a7e2c985850c390a2e145829f084610a468e82d505160a7c21884231a4a2ff2145c4ab05150a7e14f8d17086a354214fc29f1aa210f46928bf685af004c67342d585160a7e14f843b085e354214fcd5d084635d2145c56b0ade482c64e828b1a66111c5fa428b8882110c606420b8e121bec31b863302761aea032c8510f6a21343ff806483a33bb4123906082cf12445c1413b8cea19cc2ce4101835646c2077c17d0d9a12a418d8b0523c24b62075c7772b2d0336066896a81ab098437592ee819b21cc06a801101de03341a788d6819b09f407580d5002207140668101069204ec38c88c1112a240c0fa809325f64d1c547413b8c2625840088321038a18a430581d111fd040600888db11360d6443e87190c160e2c4ac88d4819b009400c80b5019a16242cb853d10a6100c69a846281df03ac06a80cd00220404077813b06ae0e2c429413b802204ec1a688d68277082c29e859b0b12165c2c8890f0e3622fc0fc801106420dd43db87ad0276059c4ab413b83f20f540e280c50b12006420195fd2342022c22e86010dca23fa077c0eb01aa033409d828b25661af44878011064207e438d80ef06e90a2e487895703f21c6c008832106ea1edc3d688d7069a059e0e288bb0d8623fa09dc88f00220d5c309890f01260e2c00883210e36221a077c6830f7103aeb14816701d61e940088321038a083c45d813b121e184474981f9270e08ac46440eb84fa1e94b1480d50022071410780ef26ca125c0758ed1069e226a0b3c0d500220c840e288d1115e059c13e8349069e03bc47988830d8205949aa4167838a097414185df041e58a43d288af1da2162400c83a912320ffc1f2865a81df035446d85890b2e18640e2825d00222304b148283069224aa075c0d50022040443e8349038a21ec954887e81ab035410880eb04fa177407788e105e24a0c47540ef85a20bb414f40eb81aa09f406a816700220c840e2828b10ce22a406281f906de1eec3df883d0eb603bc075859b0b12) (ReplayFast.packedGroup 6 0xa241134c739ef63d9c7dd80751f8517ae21080758bd601d2636cf59049a3d7203ac07508d646949134c6ba05e091484d4c679fd209147fe4c6380a254c257fd0411f56092488b49f59c4e0f7c88149e98bf608f24f0caff13d2278419889f49893087c6248cb118e931261278255189111d61c1847498c317ec145489da1ea22747ed4c5f9f92455c12a8ed698bb36bc6e982551c1d316e12a90a898ab3e44751825521850f3607283cd03e531466ee82551b6d3136ae18c4d049e574a626ce6304923a123d0d0c90f423e4a625c1450d3917065a98c3306ce1704619830b001d3116aab8ba694872bfc5214c3b8b7a1a72592c20112123bf257cc01d030927a6192833d13d11cce3998af906622c9257fc33b068e0cbc57f4c33847a08ec2c5951698630cd41a0834313e930b633682c895cb2d3c572958913f130ae1f8845e91ab23547a54c258ca24fd2610c5f10f11307e34c82e4983b06cc22f4c1b809242ca60cc0832939305e18282a30b2650ea608c5ff0b39303604182409817169c5e64c05808a056a600c71717352ff605780a90b892fee2d294931fc52a9e18f86c7154d2fde4f78f5493e7513c39594bd242e513c39583db29792426098890893bf0bc417589de93b327cc4e882ed13b12496022892497eb0a4c1ab4be98e121bec35d46cb8d8e1b2c00d4be592a6383a5f0c5bf2c4d2f7e1b3828b0d2f0a4434b4bdb8bfe1fba498c93117b6389c1f18e3e97b70f9c1f4911697b31b1c18f4bd797ae38041f18e0697af0f9c1f490a297971c045e54bd388423b3a5e6c6d90c352d4e2fd8b52979717fc34c4bb5821a22d25d8c6cd29652ea62308467081215725d3c65101792d562cb85890c352d4e186823c969718749334b49863e0d5a59fc4070f112b6e5808ae515b62afa59dc0e507a12cce01180e083831a1c0e04b2f83de1af2595d4d5096d0b9e380830905cd25ae7cb896b1e492c862698fe0963f134c3824af38bde1a5e363859c8c8f191c34b859c91bf237c5994adf932e0bbc4cf499da0ea0ad479e4995932a26724d7d3a100d126564d782ef13292b6e14a8b4e954f1b2c2ce4a8f8406176a537cecb1d8a0f6c6de4a638a4a333a519c4cb1dc1044e089926694274ddc6674a05a19e134c85549ef89a2133c89346998d321a542ce49eb84ba07141b582350616239c0f94993924625c60bd853892df09042c982a892db17e4145496b856a41a24b4c69d0515259e2f9859c92c30a2c18f856b0d3923f647e89611c2a0f5c709496187be0f94869495b95b60bb458f4953a1520f94861494d83b607a44348154926f18d447684b3048124ae84b8dff07ca425227ac05b09e9249e6f5902907ca409a490c1fb036d246e04d809712e124660a8815303e5245e0828e86922b01ec2c3823a921f01e405a48ffa1aa23fc86b44ed921e13b44f5490f867a0cec4fd4907920e0cf419d8a04920f2cac1a389ee906f1d2441b45718e8215c45d849058b5a1882481c1fb0fe923fe86a90eb0852438a47ed0e11c2e0f6c86b44ed868e2c821e6c4ed079923ce00b88b491e3194405c48ef923e07ca475c109005903de07b80f503e523962d893d48c4f189c3b048e1924622aa46fc2ed15bd237651e8a1b143e0bbc56848c99192261246dc35b13260b3246bc2bb1fb9235615d8fce91a31b4c8af48c994c2123c5394125824a1a6a463c5a31ead231658d82ef15c9230e31184f8918300ec5d348bf8d1e53da45cd457131a515417782eb15a122d62b582a49167123450048ad957e2b1c2468ace8a6314c44554887910e22b47648247209922b612482551d1522ae2fc841c8a5f14bc0f248a9a0223fe4369900e914f3f347e586d31f392296491853891430d9c23c828a913f094c44ec2511dc9102e0bd840b0111226e39286ba912f05e40164895912a0aec1578f12912b3c8415a906491170ad415d9066910f39a47dd824f1ee1220e7bc8e71049e3f7a371c6e314c105d60bc8175005921fe35d868b054913d627a933690fb169c5ca487b91ee03e243cc1db25bd21ce1b4814303e521be254811490d304a409883b28d571fbc3554867a4f217cc230485d860a2182429c54f24b91b3e2a786ce8f6b16945a947b191da1e961d9826c8ee7078c90491830c66120a3b3d2830ebf053c25d475d891229ca3acc5db0e7f066c0f94713a632198c287867c8e1710a464c47059eaa3d3c2638f3e8dff020c0f946fd83fe05c41a581b68bab17545318a5b0c12299a2eacb3f167618445aa44178832105c2fc853685bb16b41468a470cbe198416e861a81cb03942ea45c181ca170220dc0e50835138e07284e28deb0394b1246e581ca2f5a36cc0e517b514b6072852c897b039425e46c381ca302a35fc0e5233d1af607288a685ff039417f406d81ca01b2341c0e52b0119fe072961e8cd30394a26465b81ca246a328c0e52a59187607296208c330394b0d45db81ca51ba2c7c0e528a515fe072946a8af3039491f456b81ca19a2255c0e5270911ee07288ee82270394089438b81ca4c3a1b0c0e510b90be607291b485bb0394328429181ca4792030c0e500c10a2e072871283e703940f941fd82ca1b040fe41ed9f060b4c7b2400f81ca17541e74005801e001404f41df8af20a420ddc5b90afd03960dd828b01ca49cc16e9297095506ee0dd83610ad6)) (q (ReplayFast.packedGroup 6 0x94c124903a9b6f36dc7ed4e6f81be09b2734d3070b3939963298e869cc336342304da7846e369a251ce7509463df2722c24d04a63daa71ac5a90d5a1acc5e64e2d8bee17ec17c4e158ebe4fca635cc6b1f2d384e0f1826c9beb04341544df38092580a6f6c3c324dd37ae1a387190c16026c2a881970ed61db44178851267a190a6f4c19928752566305871912b1366e3de882f1b35222e4458f229bbb22741464dcf84ce54926dbcf77049a3e7a6d4c6b31b5115262a489b29b5b198427b4da98c3213da6cdc60b0c890446088831c97ab2f547ee4d57821a0a9a68cc725286d32fe64a8771110a2c143c44c979a3232fc8514bf7892e264257ec90108f90c9e5018b29064e2c2a4f7d43117310ca655a832915a522ae21c90dc913f2fdc4f7452988ce118429488aa913b164c6ab484b95fa0cb459a46c78d8e05fa424c89d192e227a2d9c84b0b6621226bdc4972ab921264249125087e3b025e9d5ad1f69108e2118bd31b3635ea6d3c3b30db936968039047220601d48864b7d973626e42488b7c8387070c5014cdf938e0594524450f8a1e12d2563c489158d325e12b8cde992b325c64a825504ae3e723b8ce610ee1368672b84271e59367e26884c31e61367638c8b869b37110c7664d97877e10142ce4d4d83c235320d1c1ad034607ca6cac17b0a75363e49185369a3f06ac0d081f2963f0a9ca868668821b043468f4705a4fa2c7c3824d898b5a2f32576d4730b262bb2659c111021a32cc1514d759aea3f226b2cd6528f93616a86861892db17d44b64d838a4a12e26bfd143085a3b726bdcebd0862441a6bcd1192af23f3a6bbcacf2c56264255ec34706762af26bad579222535ce1b486910db12fd65fa8b048d531aa45274187a1d63b640c38f469adb17ec27148678b16160c2c988669ad704ec5f44bf5a6ee04125b5c2cf17ea0b325acc9a916b212445b54d698906359e38487030ce224026b2d1cf1ac53586582846094c7118453184669abb131c8b248b393f222cc5054d59a1b247f47cf4d578b0a186a6aad11f23fa3f62584c4911611354e88991fd1f91354648084829a9f1a644894d4d83b206da450c723114130c61f091d4929f0cec4a740658a820192562c1db2451196e0fd865a939f2b14a4c49bd939e26f219bcc31066d17ae1eb85ea939f0cd44e74bb583d62ed268ec27f2a0d0f762d183dc891b1234a6546c78d8e3472600c71d180135260a195569a8f010c9c944d988a2136206dc14101b50c56336831480d71b140354cf1869635622a1c33b19e114862a1852095371c5c54d46d584aa1b526a1d0a5239a42da69fd059226a405c8aa8075228d34f62a58a0e9a7334445014d37a17e3a9421390b6857b0af47934917883e245a383c70722423b9421c915697a334dc21b8bd09a6f42ec21090c297ef13345fb49efa24627bc79f4d2ba0864424802910100ea444a691cd2b1a4531d67bb8c751f9134d67d48f5f1f4e3eac03a8f6e8c5b09fc066862c91ab23548624921802223d44904bd3884644fc76c842d2229108e2118bd2963f132458f911c9a5734ac21a843b215134ce7e9853a95d30b8c17482110d31244ea82891292b7256c1758ae89a632db456182f1164534ae86190a308824302694d12722760f6c7264d19997e346421e8e9e9a4f10ac85c4d23a19a429c21b90c09a3f04440f94d1d85320c620f3c1e7170923de00888f69a37008c0bc92e69a3332fc8534d1795762ab4568958913a92b965728b1a9a2315342a88b8699a72e1c585832916512b6e56d8b509823164c2fd8c3b051518b63168c1097a7334c92a8bd29a1f293c53282f11441340e5328a4f05de28d2634c1450a26057252cd0bf215e42947c983d72af1191e323828a949b0cdc5154a2f945e340c50f49bf949a31a219bc337137e296267fccff14a902f6022812f0179342e05380ad0059341e30c92909a0b29dc53085091509340e19f89ba99ff539454349c9825604cc01646a994ce0cfc4e0433786720cdc4e443718d0a1c7c1b88bcf0d5133f68768eaf088a435a5edc70117b533ee53b8a850a0a29fa67cc131025200b2676c437087e3ab2675c50124021b8a674c3df1f4d339e9cd8ce589762ec266ec5411501334e88a92551d810f0e1e183c513253346738824b1ef1275e12882451d21274661889d1067a275a4f2c32f13a10c96192833b13c933166628918862b0c5408882a8939f0c9419d89ce999b40f475982471f411b3636694ea999756f46658e8f048a39ba665c24b04a23dda211c43d084610d475d4b6996d22d7c2a189fe994f1c7cac543d3803a0f4a173c35b06ae0b9c6534cc78c3219da662c92504491a4e3498bde997f561486084391d4d32e6044891f02f20d5a659c36703e532266448de0996301142ed4caf806a4e7a5a4c1af16920d6a656c05b028a0f4a633cc671ecd31b6636824904a63f92644cc891be932ae8128f890492426a653c293063d327664e8dcf049a375264ec24904a637b264cc2ab0cf52d2615f8b488ee34b3c3b8824b04a23dea64bcedb1f9a0944876489f9cde227c7584c959cd6094c7574c938b02163433b4c05980a2442648c3e52af932261228e1a98c70f946314c7f98fe0f941f4904298ff37bc1f18df298fb566c82d4c79a0a609148764c779ee609347ce4c759eca3ee403a8fbe8513) (q (ReplayFast.packedGroup 6 0x6bc0cd80ab0362301447a88e708ba145c440814f091e31ac45c85d30b9209cc7b5867b26e62afc8258477024634041228ca4891f3a9c1328b0486c30b9c329827d06c211847a6835b0ee10d86173864f03ba09f432b827f019a0d844d3848f02aa49d48d78bb50ba617245288351954e0d42528c5c90ba6195c329864f04fe0334624815524ea46bc5da838b14a10d860ee85df06c10b9e2ef81dd05ce270e097958685cf0b9c28085df04fa194c4e184611e9a3dec3b883210a2e053c57249c385ce07742ef865304fe295c1b085c914da270c28b9587184a3aec10e83cf2846412c1eb8bc2938709fc52b86532b0e3aec1e788fd1386412a554c94d04d929b62ef81dd05ce022c155841f04fe145cac38145160e293610e942502450d8613f92772b0d0b9e155841f03ba177c329827f019a056c9e09243240204c41398b3b12220d841ec9285259a01f463a41dd83f609f4173835b03b9288e13f80bb0ca6193c58287891cca1bd644286e39a6231521b0cb050e4e11820eec2e704e617242e981fb03ba076c0eb85df04fa195c329864f04fe03341b086e30716293405d8cbf0a2e341c0a786f511ba41c47548a22949b09fc066864f0cae075c2e985c906c20e2c17381fb0bbe09f45368a4d137e343c46e8bcb11f929b613f80cd0c9e195c0eb85d30b920d841c586e305ce07ec0ee827d0ca61dc44fa86692506294632b864f1a0e41c44f085011a2d1c1e55482ef156d0e2e1c58e688dc70d8417381fb0bbe09f4329827f02b6269c3b88c870dc63dd43838a2314da0bc452846e38dc6053c46e848b17ae296a643c65306c209f42ef81fb0ba6172417389a70ee2193c13f80cd190e34147ba4c879a1e23741ec8bcb829e4b1c7678698934f056c479c27f091f27d48bc436185ce09cc0fd81dd03b6075c2ef86570c9e09fc0668b0506c21c9c7d788f286c3193c329827f08c22f2a173c5c90ba607ec0ee81db03b2075c2ef827d0cae194c3278361190e123c695827f019a0d5c1738bdf154e1c042b589610b3a13ac5d484830ac222142d98ed114d5123e64383610b92174c0fd81dd03b2075c2ef827d0cae194c3278d2b02a60d5c280827f01760c840668bdf154e0b9c380856b058225842ce862d09d213ac22884050e0a2b9453b904b091e26544d38249124d34ae0fd827f190e0d842e485d303ae09f4066815b057e33a6553835698eb34aca128c74990f0d8413985c90ba607ec0ee81db03ae177c13e86570ca6193c13f8b050f1233a42308e65190e054c1ab8cc70331321e13f8885160a03340ad81290ac22ce445284bd16d2321c71e83e7222933a675393d11e8e06625e5ce65197e29aa4fac0171f810d860ee864f0cae0d840a98f47059d270e4ca8253134f27d41eb83e51c5d26564ca8ce91bad26561eb83e51bb1123e4ca848f16e50d8615582730b92174c0fd81dd03b607642ef827d0cae194c327827f019a0d844d38b050ee234147ba870713860b242b5859d175229aa4e1c15b04fe033431f861917da167494185e51da6340a4d3c6530c9e09fc3c484611cca221465f8d051386294476b915721d23f2489e833f0bce4ac21b0c15b0252195c329864f04fe0334393836100fa269c7dc82c905fe2f2c9634fb98cae193c7a34a4d94c229344954c25828a3094ac34fb3816602ac4734faf829e145a7d4c151160f19449a149a3821219a2354c91b13450f4e20983d289db13b4354491b92362c1a718ce311c813e9e21c915109963d227c6c1f92aa53e1670883e721553e0e5f294b704aa3e0c74f452d89d214b26e3c3d71b8d32de00f80e10219290e52189be91e7245447991b0990b47dc6424c5398a60acc65b43c78e360f1a64ed37d0ab129064e083331481322664e8c889efb05347be4e3187ae38c27bdcf7b1da130b66168eda9f070f946d74f7d81ba5542502ca051e4d3dee1ff83e504f13de67548e0b214a42fc3d083e513f93dd665e90991c16429486490bf1f260f947b8c2532af13db62308f4d84e62c12693d3830952577a372c5610b6511de072865103e61b9405c847708b932166428f4d0882349a642d0a9219a10a485d469384fe0334642869324f13dae13f80cd17be1c049c14f679712445a7aed0a3284a3e42722d591215132ae7c68f6b1f223d6c03a8f8e98d731ac7228caa9eb307847a8c1e300b93d36853842f214134be69790ca9e8f18644ed4f31935a26c428289b69e2737f41578de29db70b24a0682ce8917107c2458ea90362348a245cbd109163aa2769c931282a52d2767c3d11abe016420287889d9b17a4412461395a2184c5644929811224344944bd197a242a4ae290a293fb4294abc8f92934f09fc066836717be1c04316856b063125ce162867a8137269c04d809712e5269e4fe8093134d13ce27981129d9704341524ec98092176a5eacbd521951c9e562815b1d4e01ec1008c0489eb080c393837c890b13d42424ec18406244275dc63104fe1f7c9a14eb3835e004449f4da9841e38b409d8da89d5b17a436a4ea7841e011403d93e711ce0d82750c37b16a60a2a59dc5bf16753a4e15f8c9a9cdb3dd4736824f1fa93a3e11c826c9d170a2c2bf863c9d13182c5c34e85982208f2739c1af017539c634c82e898df31bca7f826c9cdf18ec7374db784aa45aa172c2e509ea0b8a63ecdb718fa) (ReplayFast.packedGroup 6 0x2b3c24c899096b30d9c1504b3f82f6231259ec02d12822cfa599c03500c52cbe10e8b2f07ae0f945e14b2f843a508c5e44b1781d232ea581c7ef26b112d65f084b52c29062e0c5818d1cb5017602e802c936726b44dc854113652b965c28a0d0a9e2e72570c85f0bb62ccc09a454d806e01046df41c38a9a070a4e9c4e7097512262448b58836f078c0ed81b6868b0204623432b93a60cacaa689fa86570d141958b029357124459344899af626ac24489b4956f26e424b8b9a928303644a04a6d821a0bfa52cd26d1fb1140e2848503171d06a60d4819f03e5288e88c8fcf1afe55e2311c0890c450e1e1c083872221212e52c90fa8cd719b49c1461d9fc2288c7da43978c3a3f4a194c3290cd50ce6add8e2886530e5c6ae912286470ca4425833906462c520e1c1c316d1296687b84cd21bd0ca61948aba863312a408a83188cd745b489384c322cd0c6618c83170cd653422a6cb690a7e15345044a51941e150450447b1852e1ec2519cd3916bd079e0f392849447131c7eb47d98fb2089a4f6c03d1cd5270e5058975092228024d3ccb3054921be43793f292b724ac5614927924e43ba495cbf7159d249eaad8fce91e723d493448f1834a23c246fc32f068e2c0a156c2ad056e313a28dca03012626b2189c5fb0626146c17f48c5924614ea007c5dd001d228632788a0917323145a748819cbe1c9e5198ec48e0f049c096819f0766246237ac6f5157d0c96192958313d91b360be937d052e1b3237acb4f05e22c6a371c0652c2d17462e88cfe8d27261404a89c68c2b26a404989fe8ba3174459a834713e1174619e833b141d123e6048b6e89172ca457782ef170911de1758ad115760bbc556438b93220e164cf82f1136d0d8652a8a8505de28ea175c8df05d60bc457a435195c22c5c1778b3c80bb239c02e430b8d324b1a173c0531c750a461ab82bf17610776097894882f3239c934400f85ce003c0ee85df04fa194c13f829119d60d840bc83512b0d05e6383865304fa177c0ee829105ce33ac1b0800f0c9e09fc185817906a33ebc46e848b14d50c2e329827d0bbe077414882e719d60d84007864f05561a4c28b814f06160d44372861486a309fc31f848b08ee296a185c27f019a0c2c440921112110c2e48b8a6a85230b9c00781dd0bbe09f4329864f04fe0c2c1a88517029e0a447bd8c4d12b60e2a148c27f0c9e194c2ef81dd001e0b9c148835104fa0c2cac385171e9a399437a827f019a22043c4807f11e90d469e09243158a480459d83d909064a144428c5e8523177c1a88faf06a2177c28b827f0c9e194c13e85df03ba003c173830b070a0d440a885010cae1c9c7a68e650dc622143c4848108fa4a3c2758291165d0d4618582e7001e07742ef827d0cae194c327827f019a05749218ac50ba617241398143176a32fc5118350870b055493a887927d2051459d8483110a3b4462a89171a610c2e173800f03ba177c247812f04fa177c0ee800f05ce123c32b86530c9e09fc1c2850102a2145c0a7872706160dac0f78367020e087465f85d118660afc4428d3b1992338c2ca8bc88e4f3dec3b8832115c90c2e13f80cd0616220448486ff80fe1bfa185c27f110a041448b8c9504e62d4c35e85c10616158459c92d7163a528c5b482551db1123e32b86530c9e09fc066815524ea46bc43c93e9028a2cec24188851da230442e985c904e61674742861903310e16327827f2782490c562920116760f6424186a9250a221476b42e7801e07742ef827d0ca6193c13f80bb05ce33ac24783852b0e04b40a885170172053c3ef865111ba232467147078bbe07744e1448f82b6461409781af11ba3dd2173c00f04fe50f405d808b03ba177c13e86570ca6193c06682e7070a1a4c09681af02a2145ca4580b9029e00743ef8651110a06142bb904b091d1a4e0ee85df2b0d123e635906d07171c1c568438584fe077400780bb0bbe270a173c15b278248043939185025e06bc68388b518fa41c4309400f83ba177c13e86570ca6193c1738ceb001e561c097812d024e0e14233846106c206cc0a88517029e2374530892b137e0d9c25588b507662c1466b438584fe0334ac3812f083e18fc05581b1180a23d422e85171102123c0a788c911ba430c7c88e071d9a40a2007c5df03ba0b9c675864f0ca6107c13e865704fe18fc007817911e611841b08517029e237453094b717ca2f8c2d185d30b9209cc10b86930ef60e14493417982aa49d48d7887927d2051446e8b3b0906232485190ad1c0e0f6c530400f8bbe07741738ceb0ca609f400784611eda174c2e483612b0e145c45c817906ae195c329864f04fe03345ef8ba90fdd05e62ef8517029e04a432785c90ba6077432b8179071522e620f86530c9e09fc066863f03de269c4648483110222e24d3cbf918ca35c47568ca49173242420381848717195c32782ff198e0b220bcc15104fe03345ef838b09d6078c0bc805d121111de49394b72a962f921b0d3c102ba490c9008f7902862cec1ec8d02801f177c0ee82e719d6107c13e827f14ae172400795871d76054428b88c9079e2c1c0a78ce3043a2f24a118d02801f056c9e0815d24863aec007814307b2340c52c42e78ca6177c0ee83612b0e0b9c233846103663d343b842e786c2177c0ee827f019a561c09682e70c9e194c13e86570116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ac582936b122e24242c585830b2617ec2308c270d7e195413d85111292070c2ad915d14222db43ae953505e20cd45b3837116bd0a7e13f9205040203e429489e307120344067956f1dfa09ec2e7829f16aa242214fc5110b4e080490d80f92ade3bf4112827f16ae0d6c0088b5b068a0a7c4a4855a96b70d6c008844f0aba22744a449bd97b626f2579c01115e52d5e30f85a7185617c430d49bd937a345a59bcc071455278e2d386b10d722f32294c27b0a520f5410080f901a255bc77e9297019e038c4f1890900220b14493827984f2119c2d988ae93c708042ec85110a2a0f5490d80f901a2498cab78efd252e19ec10080f901a6033cab78efd24364814112827f01c6278c108810909762d5c5ad82790eba11842ae84090e5239c459b4b618b2646e213cc84104f20ffc5fd94b096b7278c76890c511ba4b1c37c87010e1219a418e83210c4d2d5e23385b3082e14d40e1915d16da54d450882f1171d14a613d83890d721adc100921b01f20344931956f1dfa4a5c06980cf240a09fc69d8b3712120044aa486bf124e14a42d98d0e966f278c0848d2b0549278e1ad877120e228aa1c4c20101f2034c06880cf2ade3bf490d827f0a2e1044af7827b121234ec94889e3237e0d6c8388388891b2cdc5ab8b6116b612345b1489782a2083c0308919112e1af26aec2571ba9189e4e38a551506189c5394d3b829e583c28b49bb822654345a5496f86c23e247f68be71bfd249e148855c915b020c086831112dd061e1258187124e26ea1c4c8ad04960e22698c10d1a6127461ed8f40866f0cdc4e84d399f423fec86d856f1c31331e9e183d8815f02a405788e695872b0c6638ad2842b08548ed8b3293f727ec7204d339ece3f32520ce27049237ba517d221163927ee01b839f242a018a1c4c8dd071127464e88a2e93c71044a4b48df9482237c4fd833113c529065208a669a633b2c695d50d11692dae5b5835a9a4f08f42c594aa9a1f29ac59c8d0784f20ffc1ed888690b7216c6ea4cff84da39bca9d4ac78e021bdc6c44a1195862b1c567420d8bd208321c4ca2d1376287c508862903ee0e223aeca6b0eba2a0a366d5072bd21b32676cb4d171a141c5cc411783d2045c4a04ceb8a763d446ca4b5984923a52590c249206522ae67688aa957b10dc6dd48ab91563ad253dd04700e23b0a522d425164218747e98f0093a32af44e84a39877a2bf24d5c99f13562cc2513c33d25e922d65ac88b48a8b2e1c2a28b8091e302ec02288f0852b28e453d8a7d144e0a545224ce3825e158244ac8951dee0ac47c04cd1a4862b140444b0996122c42666c4c31df1332664993fb1189331e2a889d48a972b24569854b15850ec61d883f290d3076c0f4886902b132fe5d282ce9973433c87d82b71fc132ce2828a06990f2b245698541159914fe29f854b172d314e15b90aa98770ae48dc90708eb3083c3ac41f18e3207c2106c245041926564ca94a297b74dcc15c489f8a02227a547c1051a4d0ab61568c5294a3037499a4a2386964c2a06bc0d71d1d09ae2fb826a8a63021429848eb842223aa4b3c20f12cd25a600e8cb8845f1ba411742d986be0b624b0c36712c125264918d3281e3126407849378e122f6a3acc9372a491b66022875883e312440f8420d856608321a0c365151d03be077861f08a6116422d841f07aa1b641b2826f04064db41be889d0dee1bec4a4896906823ea4167434193ea45e443c8789068125a66038c5e9293107c1ea80cd2a3e02cc9389383024e0a9c65290711aee317a36cc0ef0c3e116c06682830b4e0fbca8380db0db227d46c887a504da011443c46d99f66196c938434198ea059c4e18d770682047479c40ef87e203ba366c89d2bba1ca44b4436b94a2280a077c61f0d4e0dac101889d06fa1be413785110c3e113c96386d90aba03bc3668eda81df227438380ef25ee22741ea80cd1446169c1f78afd1aed1c1e1558c868db3227437d861f07aa03344a4812f025a049ca4b8ca520e2461c6bb92f714450dae1b5861f08be17c4207436b8c3e1444141844f0e0e03342e785a706d622744ae87290aba541c6c886d904da30ec0f1876711891c1e141836b0e0e252214dcafd08fe0a6c4a0416782ce26b231dc63b194b0f0459e4c878572525c8384b8fa17242c481680751fe90f061e08b8e98eb2a0c4c2849114e531ae22f83eb08f9319695489e698bf4464a128fce93af275c6688ccc8c4707840f486228f630a643d84c4fa1ae50947ce491f923e06f2623c09313a930ce17481e904d9288e1258a22955f373c14546a788be062e2f8895c82230a9408882a2830f062c0c3466b8212525c33582a0864b0c943534095812a26024f2c313051520266238a6a8497092c6198808937b26f455789e5143d312674f8b891cc509ae13594ec988f261424b8a8293af275c6664c3384a20914746424b9cd63dcc1258f9c984b3fbc81390a100ea427a604cf63044e3eda15ecf992af242aa15cc2bd18123e9415c8f00857b427415e8f9895e72bcc18e4c1189122352604c2bb056e3ce219cc3391c992fe6486815c97ef384c9834be583de1c443c44637877e18dc23e4bdf8a0a2d9a5ebc78908fe18dc1e84b6996d22afa5e5c941176b24043c4438fa93606e20c5c18b071d2ea67a5915309924572461c10b11852e3e4a0848296d3) (ReplayFast.packedGroup 6 0x55bc04585cf0286056c0228ac5196209ec900887707aa0fcc656831504220afc25d918911d602bc03e93a90abe0ca40e181911a710c5605285cf040205741f98cad158a55bc0ad8cb10bb2490c13d920110ee0f5413f80e3062a0b1498c80110b0e2424057807d082643949d4855f038620d42944315840202940ae956f158a056c658887708f6490c1648315129202bc493832912890c5610080a52402056c3a58bb106ad0c3eab780af27dd0bde37486a285d7119c20a42ad8e5226ea12fd5b71f6908764f988d2842b104494841c187122b2207ad3e902261c12067c9951332268478982af07ca41da052c0cf014a03d42898511038103d606780f5014a4f9c10a8919198a09c49e8936d27162c140be8583043a14549929554843b145c10a80cf014a4f9c07a820102a211ec1f7912c842b09ec10a80cf014a01ec6e793e704e2147c35f4215819e029410a821d058e0b3c33282712716160c33b421d842a033c052820124ea46bc07a8271271624542c989a6842b033c052835b04e24f449c58bb30331079607c82c8838309fc32a81c08323241c0c841c184e24e2a0c8ca7d14a629d450e89c4820f29f4534860914f1034e51a8a4f14ca27040e08a66817b123458c8ae3168e0bbc5e840a5819e029405e80452a8e05442d388ff01ea022c10080e301a60aac0948d1d0f120644a8d8ba724c6041c10e8123165e16949b38bb717862f242f58bc683230aac47f80f5011609fc20f80a9125a0644289851513c60f2c5978a4c8323169c13f85e307de44b45aa8b2481a70114aa388ff011632c48ca885f17d6041c10e8a3702462f9420f9263165e5094abe82ad177502f6052855b019d029613d8201019e03d447f82eb014a144c28a86b701a60aac2438151008a022c0c881e5017a02a448e8b2483cb064417580a50a2a34ec2e682710402033c07a88ff0a261adc06982ab090e0544045827f01c60134a8d912d083e357c526944b09da085416483150d7e568c22e855d0a32097c42d8fb48323029428a851305d60544067804511fe08040f2951b03222e9a0f2c201019e03d447f82eb014a144c28a86b701a60aac2438151008a022c071841f01520bdc026912d03ca357c388821d02462f948c582db195e11443a5833885ef0aac24380e311d62c949e1899505ee32bcac7805100a60f9480042f79c6238047138de71bde37e412482d31131079617580cf01ea246420f80a50a2a34ec2e68271040223fc28986b701a60aac0a8827f01c6013489681e5042a0b2418a86bf2b4611742ae851904be52bc7da425f890e32bc71489cd0eee46a46fb940b1c6d085614883570aba0c3c22e95a30d7d079624387e71f9e27343bf874716663902069c04519620d0442f80d303234f0c59740a584f60bac0a880cf11fe03d4045820101c602941ea83ef032244b40f282ab058a0044484807d0ca2041c10e8123149a16949b3825e83cb022c6588beb020e0874091841f06b655e4abe8c88832302941ea82eb02a2033c02288ff01ea022c100848701a60aac0c880bd974e02f4083821d024601f49b3825f1499064617580cf11fe02941ea815107de144410080f501a602a420f82ab090e038c8968b250b3600447e98945124e291430e83392b4a4774029900081a7022c6588beb06d20d9c10e8123083e0d6c5ed9424814b0bac0a880cf008a23fc07a820104fe145c20880a50b52309c16285e3025216fcb30892d015219441168b2f09da3402052c2eb04fe34ecaf78151019e23fc07a808b0402121c39582ab014a44b459280a90ca21c3c3ef810702462cbc11693671791029610080cf01ea0bac69d872b02a20114052951b174e02f493187110fbd029628b84eb09ce16fc175827f0402033c07a8d3b0e5604a415588ff04e257bc20886550232022c28080e30152242402683c90c7a14c415f85770552246417b84a902c20c545ee81e508ba1c5429e82152ace534c45980d3067607dc0c88769107a029451d4215890e415431387e71f9e27341228777042a1e2c9238e328fcf2bfc7d58e2117ce400a313cf9d21da09244b7453184020b2429887f506ce0d5a298c2c90642107c08c827f01c60584493845d0a62079438a80d30fce187431390550492457a3f3c48714ee27ec57f472b8a0232c41b3835b13790bae13d82ea897f1f9c167448797f612fa1c4c72b297a485ca2742eb819e23fc2438515071216a42e782eb174a16a493a82c1122e2526abf8ce8922f356c5fe42eb890e145428080cf11fe0e241008155027e49d48d7929106b6551492788351a2e0bacaac43898712004416782b917fa158419b8ac321f50e261008155028a46bc1ad82cd04222ff42b084bb0e0a0e245af44878402033c47f95870d6e08049f48155028a49d459d958701ea175c2438917059e0ae455f4917840205540a2827f06b60aac166821109762ff42ea83570ac20a643828d51045a34ca243c48711fa0b3c19b448784fe0d6c166821117fa28bc1ab84870532354247fc3f12c091d767d882492089156e13f861f16aa2ff2294d0f921b6386447f85a129610e262458d2286e32a1c2a789c6868b40b47ca824921990cd6254855c853f41541248fce81f316c46c640d3a9a622cc0fb932306e9033e10080f901a60344067956f1dfa486c902822504fe4a5c14f820f29da)) (q (ReplayFast.packedGroup 6 0x138c2f786208753008c00a82350f49027615d93b080ab16a4a104003809a000c02a907a803310e40748c9080073fac6fe80511f0e00d4001908907be006483b85ab013a019c3a087430e5a1de4913907f19de45cc849869b1d39027600c90770b5637f484483df1f0e00d47f580e91d3a50cc3a0872d244e45cc83f40199bfa42241ef8feb00a23e1c00185a5003101567f58dfd00a23e1c001908900aa41dc2d283e5003300646414055800616ac1f68d8c8033422421a84210872424483f84d91d39000e6fe90891fd63e1c0288055083e000c83b83e52c71000e02a841f1fd601447c38f172112000c83f80192122115c22a8e9d212603a412a806280333c5c02a800320fe107c7f580511f0e006401f9089099e423c47f8e9d01d201cc0c4809d0e9a1d0c5994003883e3e1c844844b089a000a02ac0191e2e015483f83a920ee16ac9fb87d107e2005400b908f099e13148488aed21150ea67f580511f0e3c5c84483e5076a134cb1c9091086e10e429290930fa63a7202acfeb00a23e1c844805520ee0f94210963880ab3fac0288f1721124fdc43583d520f6489c41b87da80333c5c8448feb1f0e015400c907f1bfa01442e190770b560fb41d491b31d3a03a4213806304aa091c8498c7b20450ea61f685ab20fe0ea49928e9c8753107c2d58feb00a23e1c84480e900c6095412390932046028e3298d90803337f400c841f00aa3c5c8448f870b8641dc2d583ed0146112c001c4491d3a424c84880e90b460954001401980aa42247f58f8719b237f402885c320ee16ac1f680a307523a7400c80e90836424c2d1825510b20fa42e245c39fd601447c38f17211216941f2932120d5018e01f88c10e9a1d0c0314055a0f63e1c78b85c30ca6424c2d18feb00aa42247c3906b1bfa17ae1ef93208b8741ec7c38f1721123fac2e1907720d637f415d83df09be4d9c3a085a30e5a424c913963120fd170e7c38f17007e42242d283d7073a1f3c3c085c28b8b4fe484745c3a81241aa2cdc3e51759163e0a9858e8b2f013409389f48b1f01347d445898ea647422bbc04d050505de0bb845b2661028e22691b280e301c43c6874f104627dc051833309e1156e35b89da8a632504325452988fa1e241f592c88a3f1c7c35145199f1e10ac7cb450380a207020b6c1e302da24b21c7c38f287a0a9a1c7c38f037d13ce7f38249200d13be9b0826b051512160f48484812b0254534412382462efa275c2db223d123627981f282ff0d240bf442f973a4d4450641338266012a20ac41509a2333220acfad098a3bd2065c2a10546008c06543cb9f16316c74f4389a0062eac803436992da3a2a1a8c34f059d0ce69b08aae862b00f43aa9308855b394c72e82491ca109e667b92bc84bf169485540eb8f0603aa100c20122e908b688b9107085e4452112c44118e1087685294251f25080610094ef2241080622184411dc907ae15f919483cf079c2819284838300d46464191841e239c0c841a982a204b409381fb041e064400e807f0cb6225a0c8c241047e0ecc361413f8ebe21ba08bc1e3022d015e72180571b71048e3868ec4822757a46c88af281eb57a42d78b551b222a9a058cfcf22be095476e40af8de62d92056cd4d0d7a353425540a7870622c2052c4ef0b86199c34e404d814a02bc093812f014e07ac13f80f5002201340568d0b225a4f041f780d0809b03d400880a5015e049c09780a703d60d9c1b4836504fe038c056808b01624f9c685804d225a187c435848702462f6c6578bbb191226fa07ac0a7015e02940d7920481a31adc10a40af814e07ac77e40ada40a029e0528201027e02b4053812f015d029e052813f014e02b40ad80d100221712068c0a5027e06d40d080b101a24fdc05380ad040209fc071887924d217143fa81410b2e08442cd95ef2786439408986b70e0a0b34243821c81a304fc05280d1002206bc07a815a81a3029409f80a7016202b410080d081eb029409f80a7016202b410080f50022034649f88f30b8a311406886d881eb176428a83ef027e23fc100958d014a029c056827f01c606bc0da91af0b8a09ec108859b0d9a03d44ed82cc81eb166c10888792b1a0f543c380f5090e070209fc0a5040209fc0718191025e04b4093956f2436089443d815d027e163c931820f0b364a5c613822d2bde278c23385b30352341c457422d840255bc0ae80a5032204bc093812d10f6166c613929704fe23642c4813f04f6038c1ea85e10a221b340d4c20f04f10646100956f02a902be09380ae827f06cc47b81a8815f3acc36c91d911ed029605293c104e202ba05ec25f1fb902be0c882ad1be6064415680a5040209fc43b815d158a480409f81432ade331c8bc804504f602f410882bf231223ac057807d17ae08b427690ee817b0294100815d04f604fcab7917910ee48046638ac504fe02f4162801109da2424057807d17ae0c5471a822d0baa43b218ac27f061f10444ed40bd814a08040ae827b027e55bc8bc8877158a11ec92182c9017a327c5a440bd814a08040ae827b027e55bc8bc88772402331c0a18ac504fe57bc2088d99121202bc089807d17ae02f469795991a062b9c3068350855b02940ad4191814a080413f815d158a490c900813f2ade09ec2ec85e103220fb4a3b83ad061e550c156853522c1064610080a502ba) (ReplayFast.packedGroup 6 0x94c6cf489991325682455c94108fd22862738d830046310a0efc1df2b7e13248b24885809a221244fc89f07ca274244fcdc71b910e0e92f8b0526fa284a0ddc3e5103506de1c181ba815b06dc05648999132094c59048999ede09347cd463f98f23f32019c63f1dee00cc6ed4365aa260d9244bcdab1aba3782242cb050d7a27a4a8984850515098e314826290ff182c58a42f78dc20bda039c05300e521ee22b9494841b168c10648778102250420c486b809a02ea42ec41f08170134a4a41ef804a102a06bc02501ad01fe0f7807e8c7b17dc31e458f8ca2163a20dc6510835216e46c830a844b10dc11243c18ca223c2010c02107810c4e37b8312906f0134753447b8ca211ea242c70909091ec6026948a8e7f011405a82fb834a194439f42d985f60b62108c2110f610a6e108829a8a5b14b45a5429185220d6a412c4451f4d0d961b28ea08817007420543c180260f023f3c011123d12d632984b48fb3567472447d38ca22c1a3c6c5bf2bc50c4e38183128f0f1f646b1462d8b3a1024316475f8dfe08fa3aac049232510d621b8435084245222bec5d90af91d46775817709923b823a5cfe11e0213247eb45f38be62572395d61323011c5620882a48e1713349ce46d5856e50920bfc34f02fd0dc61b88a76853f0a7c8af463f806a00fc6e4427994aa2a1c13c8a48891f123c5194541849240c2229cf911556428a219c16716fa15044d98b7709222e4a0efd5bf22d905de780863f08663d4c0bb8f5703be3cfc2298dcb1e0e3c9c3a480510f9e24cc2b78ca1055e11b444f8f45161e000a31fc4331ea6077c79f83e71b95114e3858dcb28663c1a219cf4b02ee3d5c0ef8f3f0e961c2c91687c50e5a114c7a2843307de3d0c9138f06886731040ef8f3f1e961d2c0bb8f570daa3c042b68e5f04923c3c03d8dcf04a63ce443286bf086e509421986551e4e18fca1d470b83be3cfc0218f008dab05dc7ab81df1e7e3d2c21b874b0ea1114e0bb8f5703be3cfc7a584370e963c04abc8f2702ee3d5c0ef8f3f086e1d2c780942504921caa0bbc1df1e7e3d2c3a58f011b963c9c36a947d284a1f1415582b9055e46a400181771cbe0064783417783be3cfc21981771eaa187c2298f450e2a4a941828f0f0e1604547a7471583be3cfcb0988611e1e1c2c7a746d58866107c30f41df9b96077c1f68f4300a60fc47a983d51e4e3c0401a8c310e821d0c39687790daa3d5c463959703820aac15c82af0492000c787885d1e0e0ddc7a746d58e2a077e43c8f4b1b9610cc0ad9603008e397c07493f7002601342d58ab11a96144c5eb8449080626cc7aa407380e600c407481df196910ce219800e8c7f0abc182800288671d7c72f87551e1e194c7ab863f04e62c147a284330bce1b54780475f8eaa3c3c139807b047e160c2ef93248eab3d2c3298f570bd2372c31f87551cbe3c041248825083e177c97447558ca63d5c2f48dcb0c7e10fc12788251e011d46abc8f008e970f946e5472b85720abc7878ca900051c8e15780028e2b372c1ea86531e963c0478384df0e821d2439687cf0e2a3cfca3e841f084247bc7a2471587aa58c41f68f45244e3d0a388c01500fa2cfa387c1e303b606e21dcd3ab1295077e8d4872d00a611ac0ef83b88e1b39bcafb8cfe8de7449472583db22711b662ee84148297052c171432b865611bc87946cd87ce168464146c38bd201bc11846518ca201349e646a582164f5a328c5df1be6003a326c00f2799161e35b830e89df337454344ab87ce509220ac5a72bd2278c2f143678e221bec384864d18150c5e5108a2512ee286c516847314510bae20a8bc483530bac0d4815a80ff01fc27742eb8b0e07ec0d4812d08f20d9c097804d019a2b148c29201062e339c1a581af12d2177436585e1095639bc68d8df30b262274175458783f606a4096847906ce01ec11a8a23095701342ee828288f30134066891086cf04bc09381a902e2013406681b31496583c1b383170aee04b40fd804d019a08d4488431782e219ac18b43678e4611e418d918910fd06a60b88367009a033428981a90956049c09689191282161c0d98c9d151e12ec96c85588b0f06a402685150956049c0b88367123204b41d983a702a223c4511800f050509ae23e826b08fd12ae0d4804d0a2a05c40fd83670a262cec2559377110a1ae401586b7019a19440aa85d70d9607a463786bf11aa099cb0393830a962b3c35289cf292a456a255c6b9005601340668651050506a6289851502e20d9c0fd804d019a06a42c384ab1f661bf49c48b3b0d4b1adc1b380cd0ca20a0c4f193770d962ac435f88d504ce3b4451546518d6222822c3c879035314540b88367009a0334093812d12320ecc4a085870aae06c40d485150a2604b40b883671232049c1d9804d019a2504328812f19ae583c33541a982a207ec66781a90dfe4dac2c18e608b0f1454289812d02e20d9c48c81270766013406689410ca204bc0fd92610b0e583c33594970b2606a2328c1af036657f40408b0519ce10743a885831b19192e02689808c7b099cae746278c4e09541298e788c4f3ff41288e808c4300ec1238c8a8c3b0aaca0382b88663182c38e83310bdb1b0435245c5875208d414987090e06542206bc59d11da035a2e1c8ab19f913163928d08883706c42c743b5920a4f6c2f693cb0b5a))) (q (q (ReplayFast.packedGroup 6 0x18142d8880f0fe200e4218d3fb0d010f0e00083d50dbe0f0c1fcc6d1090a1cda1e1c3c30ca61b6a1e1c6050db60daea4184290ca9052647d82f8823f541c2718afa80731324398400186d61b7c302880110c6000401c87b30312047cb2386df0f66062408f81890c0a16c42b4856713fe28044478a070862111c36886db0be21fbc9a0411f8c0a16c42b485650ace27e41d18a01111e2824503840307864cfa01cc981083e112422a86d10db60e643f287810d3500063028863000200e48cc93f9002e148c1fc868104ea509a01cc6050b6215a42b28567095e11242ab83a312ae2ddc5c58b430a62052451c400189820aac0c086df10c600e430287b3037e0c84160834d069e1cdc3d780fd0aaa1b5c00089cf0fca1d9408f40018dbe000436d846325a2472c92f877f28521cea36bc1c70dce2c8c1ba87b9104e1b5c36d825514d51b5e37686e70c021b5c5b745558862111c3688a170db513060c086df10c6181426085230aaa1ecc3eb83f12c8d1f5e20f87d7101e205c8d48781139e1b6c34dc69b0e6d1f5e30285650aa613244f445558c0a4fe425784490aae0fac47285690aca159c5bb964517151306431860507f227a21b5c6df0c0a0dac40083ed01f10dae2a388010c0a4a4c20f80490aca4a5c29187c113c61f5c3ea8735102a1f844e783990db61b4422487b30aaa23e416289f303021d541b586810f5e130454449f38c0a15942a984c113d3239434045558aca0634369855488031974081840093cb1f843e149e38ad2159cb1f49c580fa01ec4e249db902a1f2c3f549d1835e163a4e7c41f08960e6436849c599462ee468a49c187b61f024dfc8070a1926f63e58189186d1f7621683990fba3382221c6df0f66110c40047eb8f6a1cda1dbc5690ace014c1ed83b68ae71594369818d0fd512162b48c2f0ae61f921c4c485071117ee2fd86ae86cb08f41b286830b16164c0a18c4a9377383c703843f1b5d26ce7c584451f2d268e70095791ba52636a528fb493034fe40ad496f927e0b324b6d3f9001d21b64369511287d25a634586ba9197366c465494b81ca06124a2c5a3255a085a127c2ad049e095477747518ea20a0a15acf9902ee0ad400147518c7209b23a5c74b0ea2091c12a89449293271c0fb81f512f1077e0ef8176928b3c3482e84c920ad12162428439088a4042242ce81086e39f210fc21f090924fe10f8df49267087c4f14415843e1052246c21f09191bfe10f86fe876b087c1da4369843e0da219cc21f067102b610f80ac915b087c456492d843e3b22493c21f1a61247e10f89e4872f087c1cb491d843e2b8248cc21f14d914b610f852c922f087c4d14909843e3d1a189c21f0625241e10f8b4a9207087c6ab48f7843e2cea479c21f1b5123c610f8e2c821b087c08641a3843e068a477c21f1799219610f8ac68feb087c68f4759843e25b235fc21f1b09191e10f8646879b087c1e646bd843e246235ac21f120503de10f80f685bb087c16e40e5843e0392271c21f09c512f610f84bc8d5f087c35f4683843e1af217fc21f05fd19fe10f86828cd3087c33f4619843e19a22fbc21f0c31176e10f85da8aff087c3fa4579843e15fa2b5c21f0af112ce10f856a85f3087c17c4061843e0182145c21f051507ce10f81f2872b1dc463a436b8586465214bc55d08a23652036c04d00f623bca64806c82b30dac9c88395170101b610f84b311de01b45d9943b009a05642d48cbf069219dc32f807b2a560ce40078728841f4494a128fde82b312cc477806d176650ec03d80b303220d3414b82c680db087c03d820f0cea01b40fd8fb3035204bc3ac81591ada0902036d60f009a49dc0ad86b50d5e087c03685f718c101b610f86750ce601ec107823f027623b403689e510ca0b1a477c04d0cf6291ca1d81a924ee1adc0ad44b3809a01ec10780bb03f6301435b89db0cf6164c259943a91b3134c0bb48d3843e2c7c0118cb6918f00548d348b394960a0a458ced114b522be0d483528c6b18d46b546978e021a5a3d8cc511c8d138610f81fb11dd0ebe1d784e08f0f365c5da46d989a205da253c4590f6110f610f86f90e021c2418e89a28853087c71a42b3856635f2112c225228210a48ad426ba6ee2c141354421889a129a175cdc31de610f479983e708423cdc2d083911e321b64782805109e215bc64182af099a0bac2158f111e6a2c3c796443d9e5e0f9421e942505564f2415c443d884210f479b46d988423cdc1b9843d886e3cba210cf2f0ca610f479486d9083e108236ccdc307ca1e1c782443d9a4a395c21e8f2f07da3cac36c8dc30ca6022cb188f2d1b4201ca21ecf2f0ca64f3c79a8dc31e0a01443d18e570db23bcc01a80e9087a019c3a2874f0c4217cc78546d987aa370c45786d91e560f7c79748af9b863ccc1f48f2e8db3087c32985bf0db258523c3cef30b4a4bcc6e14421884247bc79646a9809a1aa23afc75f0f0e3e9412a90fc8f0f094412b8fe28ebf39d477682531d6d0bde10f875e81370bdc36b4095813602544e3465185a61e1a326d3a1044d13c62d19366843f4eec10f42338b4a00f410b877f0f9a210c2b684450ef6208c3a987770f1632ec27882328ac701344c6421f843e158a278c1f5088a4724a3a89f7046613c42a787191a8a4e3c9d64563a40a193210fc08b0ca2087a175c2eb0ac6) (ReplayFast.packedGroup 6 0x36fa139c47104e513de1f78054801703a42d18d8110b21dfc005858889d31ccc47e40d582ca08ac06a41d38c16289a04dc71903a620f404d86a3109e1bbcaba41d38e3220b442681d289c748cc9c644d1840631a2267cb5f17be2db2264c4bb029e4782261d05f1dd6091c7f044c18bf6006a25ec49b1fc112be14c8bd8895b36ec6d582531b6112ae24181e909f9015e02b85df001e12166f9815a888f2c8c57582ef16d90fde28c8f8a80af015c007427f806a3712139d11907ee441202bc5d30bbe172413f80cd0c9e195c8d0801704e6015a19bc1fb2b0d09ce25e890709d2111a02bc5df066e174c02b91a104fe09cca94896d08924a5c2ee85c9019a49d4462848480af17742ef80570a2d0b0e76888db1929015e161827f019a17242ef85d30c9e195c19b8273252e1774329927510f20514b0291a10d6a118c0098015160a061447086690c5a242419b86530bbe581413f80cd0b92174c8d08013030a09cc327865709564a5c0ac8057095a23245d48a76895b118c582874b095a221c1ef8b44895b118c5828ed0866f174c2ef9325095a140494b827d0c9e195c13982c30ba6177432985c904fe03342318405160a167401484b3183e0b3425782b9037e1dc450d8ad1066e25dc7c68a1e895f09fc06683530d2e51ea256d29712da112443c92308957500c25544a5894a25d2255c52d120e12f445284e90a5d12962a489b880e70f7c039449b857605da116c2250459121628b86b50ab9111e491828a88871114555443185b21864011823b0219083e379820e885b31b46334401a23e55e47ec43f98cca0b0433e42f19aee4de417889aa813b45447e690c31e92027488b423b84ca08ea1e1c013003a11e21dbc1af02b5071612e81c511d90b6613395128003000416c43a5800246b21cec0010ee90e6600093b683ab00040ea43158002215217ec1fb0dfe0642161c5df27ed0ace0fd92750371095e4c28a6109322a0a0ecc14309c107360268984838f2d444d289f91636298438d8189929e072c2a1414996a227e42a78b44821f3ecc8e340298b5217dc2ce4001800200a40a488ff100100a601485230722043c1f786050b5216fc35b800f0bc5052629180298e6e1f04014814909a20f9c0e64149900200a400086050ace50042d880470f66133c0c483d50a16200c3e88d2522e646a420f86db0f861b42014c8630292000401481a5038e2004000807b0c0a500468687b30db61cec39b824906e1071e00081db03b2013439f4029829201340668001008a00a447382fc80530004302807700fa01e4439857f23124c640e39401138a34840148cc2838f15942b385351715043e08785468293052443180010c0a01340858257038e07640d2917904060aac16283c1083e17445de84ab18b1095e000804d019a042c022810f00ee00b402c8546838f000402681c703c201e439f41c78c0a198c2bf8fd28293052439b8043038e1a020e6c5670f8e351a0e3c5670986142c2b285671006201c3f887cb094a15d41ce410f8f82043c40083b70fb61d241ed93ec821f043c0c4c6050b624c94000410f87aa000402386050b621f044f18d25233245cc3ea86db083e279436840398d2629aa014d1a308010006302802910c600043d78665058613da000c6df021e1b6c1fc8189021e1b6c302802910c600e400086df151a1a0420087350f96210c26186b70a450626302802910c606243d7866505864a420c4c6df021e1b6c01c8605031203ec081868115e20fe20c4c6df021e1b6c01c86050052218c4b988f904ae00042d0873705661ddc1fc87f103122a3434041898aca159cb1d410f821e0624340414987ce1f02087c0290072043c00886050b5a218c33193b927f6149c0a44189805200e408788f90c0a218c8dd87af00021b7c2b285670206197425687f70f021e6439b825119a9043e30288630dda07340e386e70ace0c840c4897303662d045c88a070ede2dfa01cc02910c600041c886050aca159c22180390db6043c18a88f9058a062439b86810f6a1f143f884a50cb20a3218ac10f0f6600041c884430dbe15940c689db0aa506263318188821f00e436d87b30052218c0008605098e1a04331810f03130b14146410f91f21ecc36f818d0002131c34084cd0a4600a443186050cc64f1c2a383910886270439b80010dbe15a42b385a504a251f418a87c50016126a01cc7b300020e44221802910c61b7c3028039099a131c29186810cc6309c39b82c50ae623e201cc00107221804233844316bd00a636f8001007a15940c486db088a00a43d984d3137a2b52014c60500721a0400085a9005213445598522805318142d480390d021b7c00081890db611142d086630ad215943ee86d115e24ef42928029021e2dc45ae84050fde16742ad85bf09f9062630280390d02198c00086df0ace06241d293cb0da21a7c35b842d0732148c3f184d1137d062630285ad00721a0436f80010722110c3d9818908624fea1d2c44f0be251cc0118af080731b7c000860509961cc43f987350fc2204c3e588430db600e43f5842d0da217c448240398aca107c1cc86d1089e2ffc3d940018c0a20042d8800107aa1b7c1e183a50c0a03e420f844910c61ecc0c48039086318142b285670d3e1adc29184cf0aa614344028810807318142d885650072154c26484308073)) (q (ReplayFast.packedGroup 6 0x39d21c7d1b9071d06fe1019586830f06fc0c344ad8b5e4a646d1815a84a312b444b825504a2386a1d5c3ab26c1177e011807b0f49177631f8c7704a64caa175c2bb056e0baa2e9c0ab03f611e2113d003044e43fa2e8c67b1af1172631492448b134a0c34a91b88aeb0f54663457386ea4a844f745699a2234f451944238b6647b421142479dd2091c82e4567aa5224722b2cbc1225100a632780288aab1c8c86245538aa6010c01d8ebc8aa727b47d5445faa860334455403189fa2f8c6eb80311ccd02162ae845e805b250401680850f11035690387ad01a9002e00590ce8a9b056c1ae8e0f04a637fc196c04d285d021604281f2860302cc02542878d820a1c19683008a9311f445581091acd14e60268ab08a63004493b807b03360694475802d122a099403044f5997e19ea195c491171909162028afc83cb080c1be801103ca110c8f486fb09ea01340ad9203122201ec3ef8ab10a9200241958fc921d2413c15b812f048a0c5a221c015180907960f28443040605740a081e52406129eb018cc68887004c0ad80492406331a0f2c1e5088634b222bc4ff0c3e3252195c1e50406056c0ae9203028237cc66341e58a92129c101837d0dee13d4525804d02b62b1492191e9001210447cf8531063a24fc83782af03ca011405a80bb00fa107ca1290d901f2115c1648539065507967cf800920de0abc7588ccb123628840f28d588a6349dc296895d0a61152610192011496079a298c84914c1129e137820306fa1bdc46f91e703c20c745828145149601340ad92770292079c39e855d1fb23b8c1288a608887080c1be91e9025e292c09384f50e2a461c56d42c18582315a215c255088510a635b83f119260152212c5bf0a6110862df829a875310a457d437f8286521210ec02307520a9a07bc5a70535038e4e18c75067626aa03ac04d01dd019e1c689f080c70ae41678b68803319ec0bb400b8e463f82004ce0b00160024b02800900163e4c85285a5217e0f940318ff30032432465e837f04a6318c03a821c8033015c85290bf07ca002c9938d431032206c07187c5235200645584063a14a42fc1f2800b00c6432432993271a8627f2031d0a5217e0f9421b89fc8013002c7c980632192168c1ea8ff3001242dc033893d084211340718bf506fe48ea033c06307aa4294033837f174227f2033d0a5001242dc0318b0504e22e8403190c907aa002c7c989fd043a094c03340099fe6018c86483d500163e4c00490a5085627f4abe821d06fe094c03ac0e300cf0aac84c942f01ee222a004cff300a2002c7c980632192168c1ea803507da42fc8578425244e01d43ed902b00121d243c0807b0442019ca15825d01c6094c9e883e12a560d2c84c406387aa002c7c980350ca63fcc0289327216e018c1f6804708b2129c85f90af2ada40ac913807508fa1f6c6bd941e80c70f540058f93214a169432993271fe601446a18c82803342dc234848119021522005cff300ae15347c98ea5217e006485280632c6243242d1800b087e2c5c1ea902b160a09c412b40639d4a3e4c85f8019214a03a4028854d216e34dc46080630e9a04043a1963307aa03e4865454d9f263a948eb87a1048e194c6c8902a8a934db48154547a98a3d72298c3ef2955069e0ce81a703e514be021854c807f010401f949e8a5b162c2c1829a84e709cc4cc45278d5e0ab62bc829a849f093c1568eff048e3c3221ec1af033619ac21e92c68a4b0134244452384aa002a277c2bf292d0ede36e8282875b13bc53b429b80ae178a087c04d019a58141f883ed008e16ac8b993ef1a4a043c14d9521236224da14dd60507e203342d593ef075a0a6c20f8d2522e60fb402383b6821f04bc08743b787aa17840ad8ac52486173ca8f8837114a0edc0ac8c2919f514664bf93070af90ede69f8159114a3d644c9429b8642033414d960507e20fb41ea8047011616ac43d94a9084214641db80bb2362590c20f80570a460d242f085cf114a056469f920319f63cc44678b7d26f2270c584871703ea07f2291d1b129520f843d2870316920d5c10882cc876f58141f883b68a33011c066960507e2008c4fa93f5035625921f0c05705050a6eb0283ed008e4ddc1f080cd0536108447188ab05060d3c4fa429b8b5658141f68047059245cc14d4421808e10821f0d60507da16ac8b99542815302a403d80770ea10f7e36586ae86ef27d48d887a486d71e0c3cf876326c50d5672d8f3b088a3d2218ac3e106ed0c2e3ce831482033c840808f1b0616395447f815a86173704074830b1e4a3bc42d1825517ce3c0a185c3550ca603a40808f1b2c623c7c21386531de216ac78180512c661d143a7862106150d5632983e907be3c8c78e85bf09ee05da185cd911e1104061c88ef10202370211dc5bf00a9051e02680cd0b02162c185405580ae0152080c17700ae0404a07835482033c0c78d823b1e123c6c01b81470bc20dac79282490201051e57d814686ab3c0c78d81470477395400c8f20828f3bc47928f1b00860404124806d1e11040677883550efe1f3408083e51e4104062d0839b020205dc20f85b127de395421f8f2082033c6c21b8f2081ef0c14a1d807b182e164c11d82a72936240c00b814701ee0402286c8af06b5142e3568759005113f601e8037008636aa238c47109363842238cdd328ca) (q (ReplayFast.packedGroup 6 0x72c0b08add03e6022c06094628187030c5c340ed828617e2061c0071592062458585ed135a2ca4061960f15dd030e05881f9276a2dfc2898274818314f40e98a76800f280c5c185ed03122c2c0038ac916522a5c3db87ad170e05949cb8287050a06a2003c5ed16522e0c0c48b0b135a280c54b87b9104e1edc3d687bf0eb61db40b2832703f2250c4a380cd170e1b0409b92f9272e2d7c14280c10186285450e8195031e2dcc5c0853d023203f420182cb0cea19cc37883c71202180c0038499269a4cfc5a283bf1245030e28d8a76818306242f68356800f1c8494e92d501da03040618231000e1e3a0d4d28b15dd06262f08b45135a17b45948a771706126439081a914060cec0c485d125d614f45af8b73254e0562079c22901e517b653b860d03522c2c525826f170636741908a99170e182c2f6460d94062e1c5c1826f153218a44d68a77018a4d4424c85e1168917e605892688a0b175c0e244218dc21bac324440d9c2a1c12203c0b103d50cae282832a877302c43aa4353877a0d4a141ca51077100a632b802882ff16ac1f6842082af126c4c6406180c2080c026846707da4ddc1f04061809a033423383a1081a118c20383a311ce1014201815705ee05fc1d1804d019a477c318932d07d62cf4030896482ff06f402680cd11ce07cc1418155125a04a40bf86c682af0e8c9bb862107d601840ab455b84062fe22a0c54121a1015602a858d0ab50ea602b83a885eb1e9c17a40ff9d3203fc84345f5816249da2e8d47f0f7a20bc30684970c89172e0cb876d10a24e322ded2fd1051139ea638a828307139c0c193c48ab330d432e8558884f0fb42704073884e01ca195c04d1e620cac5ba458b996628322c4cd1321ed15a636286c900351556251825516b1152e1558c3a89c316fc07b448f8b7a03da23ec511097504d608480b10269115e6d98abd23e910f62a88954881b1e1c6a843d39f9a47f488b43c38aaa3f3a1e0c18b06a50dfe1bc828286a711f4319895c864716bcb18950708f90bf62a78ad2820f15a424740af815e041a174c0b1265d0b5e95e94c3256d092e47d86ae848f013406688a51926162c2e541d7809a075c0f087d324e9085602b8b3083b302c455c41bd81620aca0d8c0b102b506762c583d2833717846f94191821e0fca0aec7d91c5104be01188c2825b220c093c2470492095474840ef8b120ba2058c0b103f656340778ac5025e490c1e1812d08f246142ec85cf0bc2015c02680cd0cf6049c1f080d702ba0644309907106a608d4553419188ee00220aec89d019a4d6c3368235063a06bc0ae92cd03b200220aeccfb08ee3132093c0b10bc204bc0fd958d01de0574093812d08f246142ec805704de0644678819b054201f40c5867b033a184c67d819f989a1c8c251419d8cf64b3400495f91455066e097867b025a0134066890d036206bc7d98bdb0c26152c8b64191825e19ec0fd958d078604b423c807b1b2206440d9819b17aa1d7c67d419b8c262124515419183f6288c1b287e682db4a641f6946c81df054405883ef02da4a5c2ec85e107aa015c09781fb009a06740cd867b033e03bc0c881b107821174582843d20e235dc2ee8a2a832304bc33d804d0322122464a8b36832304bc33d804d083e064463a8d78833f06cc0d7834b0d06067c3538466833f0f5430f848908463b446bc419d824e04b402680cd128205ac270419b816205441f7816d02df015c2bb416d809a033406d865a816302c40d9812f024e4f5c096960300ae07ec0cd819d02da156410a816f0646327425481a9082214b41bf82fc82df170c535416d83f604bc09680b1024e4f5c0d98057009a066c12b819d2c060464230819f042a05bc0de816d064505be093812d02dd085602b804d0162066c12b81b3025e346410a8b3682db015c02680b10336095c0d9812f02da0c746d68b36837b3abc86b8f9d21da08cc81b419f8bf217d4206852d0d5e11e20cec057009a03342d3841510fa36445fc419b836604bc09393d7025a580c02680cd08ae06442d3889d10fa36445e58ab104950646093812d0ee21184433816f810e0642058c16d025a580c02b804d02de187c0cd81af0b6629ac02b8b3909fe187c91080b10b0e24c20cdc61f009a13fc09681fb037a0f0405c82d700f605440a285750bba29820b7c12f02da04b4b018057024e07ec02680cd083e05bc0d78fb3015607cc47a83b312820394558819d0a5a066ca76895d0bb9067602688b28337085413985d082df04b4b0181fb08ce015c02680cd0b4e10544ae8d910be22fe20b6c16f025a07ec02680cd033605b4488419b83c201340b98171033a067c02b812f03f6057469d80d117b62da464390ea82db04b40b68171033a066c02b812f01a205440938d3b17b60c8c68c80f70a5a0bf43b88a2a86d70b4c1b541d983b223720efc3291836077a21ac723219508960978ab8841310d411241b7841206da012c0250c7d05b60f0816c83df00540f745df802a177a27bc5bf09ed09fe021827e8c5b193c31e424d83c618b2010c01f004101c612680708a6b52b429a465d9ab6332232ac723215518fe00e871082db05bc0b6463b8db23b9a246c667091918b60eb88ac8c43207431d460587be30b435745fb86b60d5c18482cc856b05dc00182b1056911be252846f093256522f1ceab0e46) (ReplayFast.packedGroup 6 0xbc0a8816b19f100be010804d019a015c27b803f08520ea4017804b01f900be0108ad7085201542d486b7009a015c27b803f26ee033407193c9197e5994081802f00da0aac332846907aa0ea420f807100de1144061810501d634d40508da4820b0414a128dcd1bb219446e841059bce387c3288df881d7509463985a101b101be20f845d08060564107806f0eba50942d080ea80df083c53b862f2af201bc7124103a8da02d207ed46d02f2488a075c0d91bbd038e122857c81b33d8464140a184fe01beacb877f0e8e13c48ea9000807f01bc9e4803f00ae0ea402686b70b5219dc67a80a104de1afc1bd8395058e106ca8f858e814316a435b8cf5055601541ea8ad70852015c27b83a90042107c05083a90bba01541ea842900ae13dc1d48021083e151c1e980fd01d90346abc8f9080df1adc037867a818732aca128c2480df00fc02a8ad708520ea402b804d004201bc0618c7505560f54066841f0162555c0b38fb307fe093ca1284cb1cd9030e037805507aa10a402b84f70752013406680210d6e16a420f82ab0a8e02c4aab80d11f6635341fc80ec80df013402a86b700ae01bc155803f085213dc1d48021083e030c2ee854707c22aa438492c706c1030e35b804d00ae015403782ab07aa2b5c21484f70752008420f85a907f202861628071813a151c068807080df14049bc89ab1386038ca1881f706ea1eec41e86a10a221a146118b8c807f0ea40108429007e01b4230403f80aa173c02b84f70d6e16a493c86650cbe19ec043838324be0d243948338805300fc77a402180aa00a42b083ef00424ddc02683e100521adc33d85a9069e13d4671867a804300a435b85a90ab21adc2d493fb004101a6ac7806880671d043a187830ef2089c4e68c0880430fc4026805709120e1c0828029076a00841f783d50d6e16a433d85610cee33d45d98659241e47fc20c91f501fe01bc90980a10066097435f872901730d3c0ee40a1a2a244bc081806180a61cba019d213070e00cc75e90ff20824444029947502061e3a019d213088a16847468ed51d8e17a40818475071100a6010804d0b521adc9fd80290c3e0fc4211806107de0fc41f080bb26ee00ca030c3f1004216a40148423009a187c35b93fb019a0fbc05d943d00660184116820915fa22ac23f8809156e199402281e30c220284607899d1255018605d807d0ee602e433d8045181d00ce244822d00fa1dcc20b40298b8e013406686b700510086026805700661adc280806100424da459195f1135101860618021819a0ea402b803307de0fc46c58b5f0912202413580eb0df6120c01080d900c103ae10185a90d6e4fec9b8837d0ac2041c05d82c5024e18ba061c6b70b522ecc42d844680c333e443c4029976600a2019c0330d6e0ea41f783f107aa16a40758bed08d2018407680c3225e3f346b290108187168406194252af20abc124826b204103b6038911681d700cc23486b707520fbc1f883d50b52018406890ff222e38847d582e71e7503460688fcd1bb61684ac78c8281a3509444a83f905d5018685190ad1f2235947f8403387de0f5403080d101d603b42d0812500660e6c3e78749026e0baca1241379bb63edc9ff8ef6824b03b407580d100c21adc1d483ef07aa16a45f6906d01fa177464a892500f601145d78271291503f62d091fd018503b6075806107de0fc41ea86b70b5243fc7108fab00a6168c9908f3b17da01c2075c0d100c20ea41f883d5222e43b436a8fcc81a3018435b83a907e20f542d483f901a2445c84383bb1f99034603086b707de0fc42d483f907aa01c42d080c319325092061cddb1f6e3d8c7c0881b0b720b4cb1787c480e338847d5900320e600d416982af01d6089a030c6b707520fbc1f883d50b52430c01d90a3215a00dc2d08053073601843e287cf216a1e042f38071212e0fe48328f910f063fc40db8289139901c68518f711f2101861f890a3006e0e04082902907aa1adc2d485a110361f143e493fb217a018475191ff12763e42030c4b100e2040c84b83f920c900ee1d48e0f01fa030c02b80d101da374c703803b117601842268047009a174c12b8c7513ea0fb4455406180ae0134562825700c231d201dc5a3089250047028daf0076049207ec0fd075203440768a6a81fb0ea47038e0f137610ec21b8e0d28023802076cdd30a9a3172068c0570752383c27b8e0301a203b41ea83f11c02381c21b8de51ba6268c6b2835d08d211ac0828e0481db034402b84f70752383cb238e011c06381c1eb85d481a3015c2c383a91c1e0fc4061cdd3018636bc12a841f13460f5407640c39c02107c1d480c31ba60b6c07e82ab2791030e1d48e01083e030c0048dd30a9a381c1f189a2818738041d48e0f0b42015c20f85a909ee1adc70180c307aa381c0688e0d08a23814235813702022e8c3e2872d1ac6379209bc41f12e6374c4d182531bfd03461ea841f098e134c70481010e260aac09b40c380ae380420f80d10556381c0618137a84a374a07ec54d155503b61d48e011b5e383c70380c30ada374a061c3e307ae002411d8e028183474c10d4007818617b459489ad03122c2c5c3881f0f6e1eb43608cd3000e2e0c39081fb016208940768c03168a2bbc5bf849925d61a245b983990c522a6406f80c1060608a43869376818302c40fd86c103f2))))) (q (q (q (ReplayFast.packedGroup 6 0x49d403181b91f663052031c879235e05540a0827502b6144c25d9275051205640378515009a4f0c8ae806309fe2ac4a368bd7090658c422687090df60ce414340079752001a144c537273619b449f4287825a095a13dc1fb0d6a23da13ac5e1090a16442808513279e580c358929727ee004c43c844917ae09d4381856b009a2ac4316960f1da22a0c530898514fe29cc2398a3a84eb144c94b88792c06004c9fb844917ae005c00a85ab279e164402b8021009a2ac446a86b90a261abc93a86b10a020334b0785cd07be248c17f855d059a248419c8ed1062d094e1c8822683ab05940ea424f97a6126c45142478352131c46c9153278e09ca11ac0512b1e0fbc80640d183523aa4068415f8722003c0af420f846a0ce2091d5990246095405e4011942e083c2d780110092349494b865312ba36440589243260e156c41a424580f608c60269342841f003c87741c1844e06a41f881c1035205fc11382450462083c45382530da6229c71e85a30da60f54281900e841f178470b82450462083c1ea867b0556229c27888a8841f083c8774245942e01342d7801100923494329895d1b222b142ad83b68487042c6f6926684630044876820f0b6208c42f08676847709ec2f64231841e16c48ad858d0cc602c40ac92431b1d0706113817f0352070400783ed2261070667981c1001e457a0e0c1c1045b003c72041c18b5628fc0298cf3001e32541ea8fcf0b460702113cdf30351086e058858e841f23448ae416b82d636d2106c2c505b9082e2d5829a82ff05fc0d44201809a46c20fbc59723b107ae024813482ff4a5c0f582c5057e043c8ac85ab218a390480980031f9e465c16981f70d3e05fc898864d186107de60987ab0e8e36341ea943283d702c494b8049033607ac4b98ac525060d0423b90c483df13bc1e141dd8cfe19c20e9ce6f2a4d070e3298932816f013405b41b7883e21aa0d4c00f2231065658785b283130b441794179846a33e4037819882d7376c12a8e3e822f045c5da416194aa55ec5188a848277349c341413787ce0022093cea9192e169c3298b950f2d047e43285ad023d049645b8f96820b0aec1578f148107020c35e4103859e0b341a493f281fb01340668013003a007c562805c81f3013412140eba63212ec16440e388da17b205dc267123d02862fe86dc81130fbc9bb40719366398a036c5bf077a0a6a017cbd100fa3aa2012ce3f1bb609541248df11b69003e010815b005e01b4359804d019a1734012800f05f2142c2b493b91682578a007c025005e003c03680b1009a033452b859700e20612012c5a9005e003c03685cd075202c407c804d119a4c6405d934300fa0094aaa40718042082c8bc406d805e015c187400f805e00840ad80f9001e16a4017806d0b7e008414d815b01622b14921804d019a02245a093c311ee217c10180710275022601085a900da00bc2df829b02b62b1402680cd0cc64c6400d920300e323c41db406d8042056c038802f004203e41d4806d07b2400c73e8f630ada4042038c02f0042056c07c800f061e00bc010815b01f20f6405880710752488c05040718042056cb079189119a4c6435686b3005e03e400783d9016201b402680cd075201c417c862d1da2028420f846108ce35d41b4855d011209bc148906c814302c407c86e5167101c62e683a90d6603e42d487030a1623cc7308e87116101b6026802102b62b1407c800f09fe2ac42d483a9016203e4036921908cd01b6730847f110900be02680cd004216a403780b10bc201c41f692930092490c562802f24ee0ea42e7806d263219ec094805d010e118c46280ea811302247038e391bf60a3c7154089a32e01a43a087430e5a1de41098fc7062a3eda036c021158a013406685a9160604bc901859300da0172017c0e30b521784037807117da0084921929307da02c402680cd00ae0ea42e78aa7011203f461c802f0cf602c416280a1185100beb068785005d03f602680cd0b52198c9dc857d0812091a044c3a900ae038c2d485e100de01c45f68021158a490c024929307da01340668973280211243b8808908fe24a41db86ab021600ba071c5a90bc201bc0388bed00422b149218049252602c402680cd24063b041a0805707524c6400e816d058a19dc0508661005e1dc414b8c28805f33ec63a802e80e3038c037802100e2178490193192486173c13783a90162013406685a924ee2c144628e87263202c41ea80eb08ca133c5af81c314b23b8c6db840081d702c42ae40e380de008403885e12406490c2e783a9016201342d480e3083e02ec33d80a1058a338c6148cfb0401038e9018ac5263202c41ea804d019a19ec05082ab058a04c476080e30aba158401281ee81c730a467d8d54818702c41ad404b8d0e012a038c06f01621e142d4806f0bc22fb40109243016201c4050c53d0cee4fec330853702b101c62f08c9900de178403883a907aa0284010806f0bc2490c2e783a900ae02c402685a927f619dc1ea80cd0e5215842ae85f7083e231420184d90c5a0e5462740a19c323fec87c84f11f4101c60109243016216a4038867712fe20d2038c6791486198418d406f8042056a036c0d707c101562c58a028097147c5e78ad8807f20a48ce402fa106413c8a7915721d208347e44021a792008402680cd00ae13dc02a803f28da) (ReplayFast.packedGroup 6 0x18ac55f95e10a720f0a29ac5a70b9a14ce18a86531b222b141db4435886a3f7228fc7231f0a10d2051c0a30a3d14c6329889c8a5f39bc0b7451b91ae126c77d40a3a3d2028a170c6531b2257a40f082e115e60dec47740a38146056c92192c7028617e40a385d901de1a541ad896715e5028e00786530a36169c30d80a30a3e064c26281e9076d147e329889d292e056a28dc6531b311466058886a823f194c08f44a5880e157222bc6530c36541c61040cd8c7203321c2c65305e61c643008303070a09bc187862906620c5c1a582cb08ae2cb454d44578596153c168443f8ca60bcc3008337068610fc04d8302887f194c19b960f0a1a080c003843f056a478445182d0887f583c329889d016213bc1ac85f3066e2ec4252855d001510e67269127273a406a13fc7f507f1068e0d181f329f2157213bc27708ae10fc713427788ae10e48fa41f983f20b2a014c52f04fe00a2066c0cd0c690136026827680c7013403140dd809a03720bcc0cd02f1038e02680e28a17033476044ff819a156a27dc0cd0ad10e2e026838a825f0334097437f809a0dfa27bc0cd0c0913d60268ade80bb033402e44e7809a139a1c2c04d07090bc602682f0872b01341ca44f1809a159a26cc04d1ce5134e066854888870334221402d819a00b2033c04d00cd133e02694dc87bf03341ef4377809a0dda265c0cd0a310ede02683b6894b013425244c1819a1302263c04d1291071e02681c68987013428d4039809a00e204ac04d0129095e0268256896301344694297819a0a5a256c0cd10ed128e066857c82eb03340ba4495819a1b2a244c0cd19f10e3e026838e890b03346754477809a26aa23ac0cd0c4511ce066897088df0334652446d819a307a235c04d101111a60668d94889b01345b4444b809a3042223c04d092910ee02684fe8867033459f4429809a256a213c04d1239108e02689f4883701343e94417809a1852209c0cd1f6510260668aa6880f03344624401809a49621fcc04d14ad0f860268b7c87bb01346bb43d7809a270a0b3c04d02cd0f4e0668d4e878f033432343bf819a22921dec04d27e90eee0668698876b0134487438d809a0e321d5c04d18e9006e066801a87530334491417b819a05ea1c3c04d28790e0e066868c87030134b064369819a24021b2c04d288d0d7e026946086bb01349bc4353819a23a205ac04d0169038602680e08683013443a433b809a21c219bc04d13210c9e0268988864701344bc431b809a261a18bc04d13350c56066859c861f01344c54303809a26da17fc04d12f50bf602689b085f3013479842f3809a26d2175c04d132d0b9e026898285a301344d642cb809a25d2163c04d133d0b06026897c857701344dc40cd809a0332060c24901820f72159c5411f3107560f59070824b0d7c0ea410592d6041409242af8a7e151214dc60b051f015c5a64289801e38720e8c4a30aaa0742143c65300e701340394283809a17d213bc0450a6109c6101836484970c148e18243860a10c2112c00f1db9083632b8728830f16ac1f883ab23421abc00a81868257009437a403382de009629688b9004a050c963894d004e1c249bd4025917209c40a782ab00ae0b4400a801d0b8a4f0c0958a610286051c96385f901ee082c38483770aa600940198068830f14b4120412b809a583455840f581620cda06ec16726f20334581832a80e7018c5588c1b01ea4f3c06e87a32c6216bca8395dd1b22095c9a6807308de0b044eb40dd8c3e11542d7950700c61e8cb188c1b0e1e1e24558406381ba187c22c84550b5e541cb18812b18d6018a095c61f08b211542d78d9102ce2df463a89c300e6153c4eb82c1041a03d206ec5af2a0e187c1d1845908aa58c406680dd00e631d46528283025604240c340dd9bba089457d4073ac6216bcaee861f08aa01cc95d84591b22186ca8380cd04861e2420980dd0e1e45ec4e48049080e061a121c433098501ce30f845908aa0334121824b15620fb4039424b8c3e115444e85af2bba541cb188afd0f124d341f6878d084e07a408a841509f5090e30f845908aa16bc6c8889d2bba58c406680f5022e012412582430a660564261424b81ea33cc0268d2500e7285c329832302ce2df44e1854f1dd6393489d80732295061e07a83b9022e01340668cf3009207742d78187095a0fac22584590a9235dc56486170162054c4ea892d123a09dc17e928f06b6275c515418781ea16bc94c80f50772013406681dd0b5e112c3298d771ace018a08bcc1b01eb194c026861f08b21154159861f08aa16bc00782cd08b2364408b81dd16d2061c1ac927501e9045e30f845908aa16bc6c8889d2bba2d54b18800f059a077402683a304960d4c5958116849735dc0c394bb190e45720eec1b9183606e415582dd19e6002c1e190710772012432985af009a0fb406696310a9214d421941b9801e0ad205fc0b1056901be007800280c72b143c440078bc2580c024827502b6144c43c80170026018c02680cd0b564f0c01093f9059a0ad45b4800700de55c433f8d68800f1ae40108513009a241c003406f84ea0134b01804900c6056c01082cd056a2da49fc851324ea21e402380cd0e0616ec0378463017e18b4137947b030d01be2dd870327f21ac401085ab0896092c45281dc80c717846f9815b0a2a09d402680cd02aa)) (q (ReplayFast.packedGroup 6 0x15c054425780ae095a203c057124d0f8602b8cec87bb015c20843d780ae11da1e2c05708d50f0602b844a876f015c22343ab80ae10ea1d4c05708510e3602b83e0870b015c292438180ae0f721b3c05707ad059e02b816686bf015c600435d80ae0eaa199c05707010cbe02b950c8657015ca9e431580ae0d7a180c0570a710bce02b922085e3015cab342e980ae0d72170c05716f10b7602b8b8c85ab015c50542c180ae2e4a158c05705e50abe02b8b10853b015c54e429780ae258a148c05712bd0a3602b8b988517015c5cd428780ae2a8a13fc5ff0629042e22f810b09a509f64f5835684bf126c7f1423b82a6012421341738bf62dac4b08356829b1144252411f829a09fa083c53d020e047c0b982e88103020407042339b7a393c12a8de283bb07741ae420b844e056a0fec1b100cd07e654184e714ba124417f41df8e0611cc0ac41dd8656059a0ecc2ab026a01d201dc03b1c21074e2228224838755e404994b0835b4f0c139419d9506296c24c82c081bf091c8ae40a181be1204b2483810142176418a829d08d9064602b8ace8317015c22641338ec22952097c27d0475047e15782d4822b14449014017802e04ba005c2ab0015044e14b856081f3000c91140f78c3a0ad206bc057076d035619981fc817309241194085865e035203acf131c21014e02985ea803f066c10540038ca6000c00f841480e7263c113401f8006144400f406383ea0732008c37b0515000e00f81450006007ca02865300ea00441e2815b091201cc03184592c623342031c00300ea056c00f8011078a1224329889d202a018c042841b040615dc2ec80d6810b501432986a700ea007c00883c500e6000c0ad8489280a113c66840738ca617646c8401180ea194c00f850f15f613e444e8063000650142ec8d910c3617c41f9819100e60e8c0ad84ff24de0a440084075803e12d4270801f0ca61a3c00786bb0b4e2f846c8861b01f2074c36e40638006194c031834d02e2044c2d6957680c7000c32980630aee0d3ca02807508b6547a03ac6530006018c05c857680c7000c00f8063029e194c44e800f1db5018e00f8653029e018c44e8003035a06cc03a8265281e25ba03ad40500c6115422781b308b6007c2fc830108e9018ea0280630ca636442d7872a80c70d9c5548002803f000c329889d0386045408f81330ca6145403a8349069e018c2c7801e80c7080c07b8879161a24fa00fc1330386045408f86530a2a01d41a7801f0722018c0bf401f803e5014329818b010904560e186530b4e04cc6c8818b280a045422c83a309fd04560e186530266103c0c5940507e606740ec81ff022a11e20ecc01f280a0214118815a8387007c25b800f0ca6070c49985168387070c60d815a8387070c0f382ab003e501420f80f50aba056403741c38266007c3299611047615740ef41338ca604cc2bb406f865201ba099c6530b4e36441b38aa8822b02cc0994067871a019a088c71f173104365848316803f007c2d386532bd20ea444e818b29a901be2758fd880cf07e4033401f8ca62274037801f1fa612ec00780f7859a000a037c0f70ca62274933810d023e01bc001410d82b603dea028653113a499c227810d01ee490c27d853a81ef0434a028653113a499caf4844f01ee490c2ec8406821b501400181310ca62274933844f02a2070c28b84a307de17bc242406f803e501422792d90ca622742ab82cd059e0aa41ab8379235d007ea02844f0ca657a400b801f0b4e10ca001c0a305ba194c00183ef0781006625d8bd28007194c0ee80a30a2a194c44e828d0006044403780a30c020f841d5816706ba0f5c03a83430a9e2a6c08e88510eda065c0498385087d000e0888653113a187c037828701460a340ec80b103f614440b3801900ea000c50288a30aae12da001c2f105620dec1a5810d0005044632983dd00dd043613784b080df169c329811100de227408a837b06f2526c30d85f1280a541c0868917292e115c17081f304de13c2086c653022201bc44e811506f60de4a83810d0c320a941708154821b0444037811506f2008c00f825f02190456088940506b6045422c8455037904560378111246e194ca02861b0be20d6c22b88d52bba538c0d4811517de2b2222bc1eb035e3072088c5a70ca62274007806f0146541c30d95dd1b22044416e865300ea35cc3488c3301f10b7632981dc84bf09bc070406f8ca601bc0eec415014501be16e81dd07aa028c32981a907de0f0c30f841f0a8e50940378ddb1ec616547db41dd87e2028a08bc71d0c85028e08b86530b4e003c00583d5280a107c05181dd08b214d41ee8ac508ad0776051800f2506056c05881dd0016000c19b8a2b13aa2ab404982d31d05077608b800f00160f540ad80b1066e28ac4ea8093044a36bc7318e77050e097c9b3400b8b4e003c051865320e20ad4af481dd001606cc6c88359248610220eec0a3001e0ad4838811703ee10d41e181dd07aa501420f85e3091e42ac70884cd01d20b42247c7231e263ed43858f68822f194c299848f09c2169ca8080a3280a045c20f800f07b214d429c844d0956079c21a45358786317a299c0a3022e003c29987250c56169c2e68531062a17c429a8be90a6f1e341ec45338b4e173429885328a6b194c44e800f0b9a2fa42d380a30ca60c542f885350e4a) (q (ReplayFast.packedGroup 6 0x5bc0ad802b01f6094c07a8003126252d412a8225048a05242ee414182ce056c0a28141019605bc01593c30296094c2ba418b801e09ca0b3c1450282032c0b781672786052a0b3c151028a050407a80cb0056000c0b388ff001e0b0a0b3c00f0359016e0d282fb00b611ea0a5d37705e1052619683bd1cde2be2090c0031f063152089c14f0e1a4f0c00e8c8f0295041649f8054819709bc06540fb83f20a32065c303019600ac14681f9153e18a4062842e819700ac14680b1016a2a7c0fc8b9d25522c4a05ac0f70df902ae07b8224805702ac5a7829b001e02c400180af016a00ac0b7825d1c9e407402893670ae2137a05ac0031fc502ce39190d080571c94015961105360194001960f016202bc9ef810481572d3c05580b304de292c14d83210a7a0a3c5a88a950e3218a427186428167003c00180b3053613b487e40b3969e02ac1ad80b30bae363429e80b50a5e0cb407c8560816b0c040e340b382de003c02a835711b60a642828aa8815f097c86840ab801e0a6c0a4800322e1022e1158259010a1e4203bc71d10764e3202ac2cd056a0192020c055036a068403288ff002203dc15a88610e0a010403b80ab0116000c12f40aba586059c46a408b8022019402a81b511fe03dc15a88610e0a010425e841b1d120eb203bd405015e097a020c8ff00aa06d400880f700ca0ad44308705034207fc0208387280a0e3c5af91bd0b263212020c05506f6019400882b501ee01540da88ff10c21c140808077016602ac1a987f5040a0a9c07d841f215601040c0808b0b3e04841cf408b815602cc48987090e0207fc07b806500220ad42188205054e0f4c13784cf080a000c2ff4077825e0a8c06582950a620aca037c62925c621fc8f84055802234640c540118162165c8bc80450232022c15580b110d60fe42c783b5040202d420f807700fa03ac19082c5040621cc2bf8231032216042c28fd30d3a043c2ec81e7049e0154089801103be01ba127c9c706e2065c3b5876d105e214420885d904ae108453b8a8510a62a1a0c8c0b10b1e011410080b500fa03ac1628077076a08c4101857f10d6107c1fc82ab03221bdc3818397021e015467d87890aea0d746a9405584de1c0c03b82030afe01f4001886b083e0fe407b848700aa15d41844055817a2a6402a8b0b04563dda02ac41b153218a46ce8b8700aa0be4305878906de557c92541918162163c0228201016a01f407582c500ee0ed411882030afe21cc15f8321000621ac20f83f908460aac08c80f70116064400886fb04de043c2bc82ad090e0f541278473086614f424f8283063a162c67d81970ed21dac3fd87930612096c26d8f691bc601443664309a84a0c24520431d86420aac004831d138e065c51d876903da1feca1284d6863b0aac1908b9f284a388c184d42526ce13ca141c41b15322c2c5c28a7706622e1a127c55d02b212e41948438832302c402280b500fa03ac1628077076a080c001886b07f2123408981908463000c44d85d717d2327c2ff838281d7011405880b500fa01dc2c7800310d608041da83f90846292c10181e50afe0df407586f70df6044c234846f02b230a467d835d22a905c6382812e829b093c09740f7829a1c9403c834900ca0d2c268960f0406001c0b8858f025e075c00780f7084608c4152926717621574382423180ca2f64337824e82e3108c2218495076a080405a831f1a3655144b4414d80f20d240a6834b084647620a6c15b11fe21e4101815500f20d2c0eb8b0d02e20d24032886b0006109407b82b5061247844d3826f06f615e41278585080e55c40a6815914ee12f41a2417180f20d2433d407980f205c401586f7063a0a0c03c826f02e200ac37b831d271634645d9817a8323043c22e4079857208c4122807903220c7215cc00f02f5064637b8d92831719ec0bdc2b9059e0192092c4970e3215441a3843d1066214494f407b801e327a032cad300f60cdc55d819114560194465407b80f604945698a2b0322019419b8629018a215c954935110522ad44ea9207286e05c491a86f726510496515819115a6182c38c8065066e049455a834b13aa10ec0fa930300f50496515819115a60194954807b84de2a2a035c1f5024901960c580650bc22b42032c3370e3a1a7c1d4818b07020194201863714a22b2403d839107460e840bd83bf086614f424f83b91a8214a4565861306d2135403587f908be1ff41d7407b80060ea40c5838108062944955846108ba022c29e855713aa2b4c0fa80d5156a4b643528d4109762ec403d933904d64f14964406580ca113455d8115031511361c0818b00ca582c225c36d02dd0196564869f0c262b2c3428acd0e3a2b4c03296170c1628aa029d1031e7a014c71344479102209441f4441851e067424b82fe87ef1a7c33d4071872201c41fb84412c7a3e5221fc465108a0c944258b5e84ff0edc1a38426815305bc03d80ab01520d5c1ad840906120a640e2827e85370a6c5a8443b988e0cda0f7c70703de2352214c25d02dd109e15d849905150e361b3854f071907e624c830280af015c0fc410d80ae04320cec0570339044602b81108143015c050400780ae001a06ec05701b9038e02b80e28837015c5c141dd80ae0772057c057015d0dfe02b837e882b015c273441180ae2a0a1cac0570729103e02b85728153) (ReplayFast.packedGroup 6 0x1da033c09303e2019a029c487015e50940d480532151019e305812501260d1c137851100060f54033825b04b208a400783f1090e0c24057801103a1019e305812512b2024c1a387910f26481c42786cf15322e045b98b5f018a022c91a8403161608a467292d880c3182c38c85e1068e09bc0268a9f06ca0c0c200888901164c0c5b68b1305d203dc1f880f8809f07d428a8302809b09bc026804f00061dc40ff80b10159013e1a7834b009e0dec0ff843100ca003c05f404f809e013402dc00303a1013e1a78d8b07ee007a026c011001e0d44020402780ce05bc011850100c2013416385150a221c841ba830305fa1edc34287ad004e15ea026c061008e019c027804d164e07c459a404f80c2011c033804f02de008c2808a150e420dd43dd87bf0ffe1db402685150a222dec5ba868500b6072c0e78543154a063a02dc685126a24e403383750f7e1db43dd87ff00b501860238067009e05bc0118501052e0ac410a82910a2a14442078111051a0b743dd87bf0d0a1ffc3b6804d05c2031c02dd2bf15820e3409c816f00460f542a181970392058c08d806109c9013e20d804d05a22ca450a8b72809b05bc0448022808f130c0b78023008e024c28a84010a22140417e806701260264047868502de008c1ea82b1058e0d0419d92a10f761edc3ff87ad0272013401d802789ea4b1c384838b25060a140a18027155203cc18b404d8e5e029c02784e4808f05bc01183d50a020b2c0468097012227fc03384c3111a27c416a88912542145428887bb0f7e100450387ff0eb61fa43428139008e0d9c500917700c250fa023d2ab0142282414089dc8057100417784f501262772011c0470006003c0e880470046013400f869f0a5a37cc137805b0056000ca5a83d9126204840898255044a122c28487b107ca3afa011c04d003e1a7c296800f07ba016c0158055060a090400a801d00460aa40a784a6808f013400f869f0a5a003c023832d28760c1402a4047801e013400f869f005639bc03a8047021e0cac1bb8065035e050203ace6f00b600ac03a826d03c6076c4a583d880eb39bc026805b005609a41ec8185023e1c32026c003001e1d7c00f802b00b601d4132800f02f6052c34f83dd009a03ec4859497021e0f6203ac00f000631f464483e9053d016e02d807500fe003c10d82ce80ff01d402d801f0d3e2744007852d1bd2016c03f800f07f223fc0158e6f24c609ca03fc05b035601d41a689d1003e1a7c1ee800f1a9221e4082407580b6086c007801f0d3e14b41ee8065005601540bd80bb1cde050202dc003001e074402d8065001e007c34f852d07ba00ac132807f01760ad403a929702060f941e140bb84ce0c1410e824080ff01942a59071019605ea02dc00300b61dc413280bb001e052c16780030ee2007c34f852d00fe0a4c0a78c0d02a623da03fc00f00fd02ee001805b0ee20994007814b059e02ec065c3110d7902ee137800f00b60b3c94b80030ee200ac92f8e8708c213a203fc14b059e093435e405b80b6000c00781d080b7007c34f852d04ca306435e801f0d3e14b400783dd005601540cc8241002a008c15481132c06062a015c26f00562c6c19e8b5080572d4414d828f003e1a7c095809a803f01fc02d80cb0a1a0aac03f80cb02de097402d8003001e007c0158267017601540cd80f5090e052205dd60f057e0c4c357815a805701fc015852f01c60c54b0281a8803f01fc007801f0196583c0b7802b00060534166815b0d721ac405d852f062a0a7a0a6c00f00060e44243807f0556032c0b7825d00b60afc07a80b101c613f413380cd00121ec40a682190efa1ea40b58c132032095473f416b8006423412a8e9a829b3d940f68051029903361ef8356803f0aac03f80cb02de097402d802b00061404066886904da003c2e681b102b6007c7498837090e05241f383e302d505260188003079605240b882190efa1ea46098e7b04aa401a0b8cdd71ebe0144169814d85ea088a0a4c00320ea3a5c12a8f7e820719547da40f5877a27445f485de81c701fc0b7802b000639bc18a8ed081070aec30582b080ff01fc08180e3002203d4015407f801e038c02d80cb0e4a0524358833900fe020a0a4c0cb0e4a18ac5f48103005609bc5828536825b0d24032410380b60de400380ca81c7016c1bc80cb000e003c065960f00b60154065812d2c220d241bc87250056000c08180e3029207a4212893f12320b641378d07065e21ac23f845102e1052602d837902a904b602d80cb00ca0ad409681e103260c1a096c0cb00b60de43928065056a090c01581411cde04b4337814c82830c5446a412d80b60de4065872500ca0ad4121802b0006173409689a7120607cc26280f72956341a096c01b03d2064c8f082a50546038c267863307bd016e0a0812d019600ac0078a4b02f6052c5f4816f008a04241bb83b30f4a016c6f983d882830504096c0cb0056000c3b88c9504a20fa409688488283003c10d817a825b003c52586b902de052c13384b3098103ee132805b048903d60018f7a819705240a080f5019605bc0158003001e14b407d816706b60d5c4a6812d060a0a7a096c35b02de000c166858f02a604c457281a304fa04b20b3c00302f6163c0a9877104ca1bfc0f9824102fa57440a5c2c920e201920a4c15b005603ec12983d90196)))) (q (q (ReplayFast.packedGroup 6 0x3c0ad80910006231c08781d1010e118c29e80970012212415f9283005609bc1a4827080570d9c174835d02de0f5c0bc810d0056329a04bc07707e2000c007809506ba17841f6809102b6231c08781d10b5603740ee8239022a05ba04ac07707e2056c02483ed0b5609ac297816d0a15024603b83f10361023e34f852d29c101de6f9807702b5015e0408057007232a4297408d8c122d42044c51b001101de0108df30b5605ec02a8077291202240468065155206fc0b7408d804237cc0bd80770b56522402a88ff0112235402d825681130c140c3407780421a7c00f825711fe09d40de837122b901ce113937700ad01b6040805680c301dc603405987b20e4400783d500b20c54105405997d22b14241403d807a0adc7da83e71bc500f614483e721bd00e61ea808102de120420a4031807a00e4058885f118e00c410d806500b201840368513278501b620883dd0636003c9e18499029e07ba030c21b006202c4463885f00720164032869f07ba003c9e1814f04ae07ba02cc0650006008c00f869f001e4f0c0a7852d07ba08fca4b819e807300f401c8049031500f605888c70062086c53080030046007c34f800f0a5a08fc0e840398062019409a80390d3e007c12b800f078500e601892970162054c2ed81350072107c10d8065001e14b40ec85e302064a3c001819f090e271c06781c301b100e605885610162086c01883ab044a025442f86a9074e003c4cc92632786037c289858500d900c6018802704360f140588039044900c61f880310436016420f83d5000606a40af8225007a0e6c3e78749004e55e41f780691bb50166013808906b900c6001821b00620fc4233403180621454058897300b201241d083eb047611240854059806202c442f88c704360d642ae80f902fa0182018c16f0162217c46380270436054c1be86f71b160dc4018855d00b203e404b806181c21af202cc04907721124234403199720192017c9a1057900760468061005a0f54113802f07ba003c0a58c07011e01940a78edb0062024409f8059003a05e40b7405985120f9c874403187aa0f74030808d005e003c047814f180e019476d8131028a14b400180b102a600c400e90ee8063091c0a5810911d605d40f993a5095a01ca017c08d07aa089c030802d010200bc20f8aab132a003c02c93c3029e02b2017cb5f011a000c0588061005a003c6038065005e0074a8d85c2805f0f54244802f0916051c69d814f07a20f6200ec3d5011a02c4030802d0102007402c80b7044a025400e80b7044a00c41ea852d07ba089c0018393164627fc192808f067e06347be841900e624c4a5a89450bce450a039c073030609ca039ccc122b9016600e83d50a5a0f740468c0700ca089c0308003029602c40168081083e023c7be814f1db60264050807302a601641e6817d083a5552056c48b08a50286a5a80911555026609f824514c502460ae83e722b1023e0f3851722b102361ea802d04ae0206011816e80c358d415c402d87aa080c1be826f03ca1bec046808f016200440a881290262145c0488df30006080c1ea802d060201842b0809708c215fc072808080c30184083802122b9025e001855d0ac214ac230402d879200b2048c3d503ca023c28b815104060df437c826f2b5200840a7852d02960bdc437408f87aa06fa046c20307aa561c03283d50cf602341808c06811b0f5433d80b1011a0eac2b0810722b9023633d8011016201940ea80f880ef05fc46a407580060342030c00308cd011e0018e3e804f013c01380b103f646bc28a820d02de01849ba8003001e17e443c805507e211f448c862d008e0e1420981d0808f2fc424590c4804f013c0b7806126ea27841ab8047004e0d9c007817b0b1e0892030c04f02de0fbc9bb85cf0bb2003c288851500060834030807500ee059c0bd82370b1e1dc203bc00f009e05bc1f793770a2a083403080db00060c841ad802702f225341b380d71da2128c0eb84ae80eb05bc0f0815102f6015446d835b053207140b94061816217e40bd8055069a092c032805b08260f02027c5e100c2013c13785110a0201d45508b9105760a2c5ce8685018a1c7404288390d4101d603a804f162901d607b8061009e09bc00183d515420aec1458b9d170e18a4062809303ea0d7c0b48075069201946c5811d1d063bb47558dbd02ee181c176805102a22bdc64182e303d63b1203ac511009e0aec1378aa1018a0a2c3148b9d06be01840fa816916de024c5c38b9101ee0134001807512a2118c0ac8b97160a128418c8ede80eb157403b833480c3013c0268a0e809f144402785e1009a280c16a860b0e3209bc4e582cb140e1404506868500ce279c03086e31411019e31483630e321b04185935280c30b5413789cb0c52182c38c82cb0c8620a44159207104e48d41148ce7095214f4190938c809f0d1c288850100c207d402782fd05621a1403a82d080c30d1c13785110bc2018414682dd05621c5c04980670836153c29080d505820abc1a4807f895201de582873c80cf019c308860f00c20ac40498065068e0f542808d8b0836153c08e8177032e00443b48e831b7a1fec0288c8309b9019e03082b104de0a740628093068e000c04582af01ee3ad41a48d8b1dd90186030851100ce0bf4342826f061e18a430587190a02550408b40758a9e) (ReplayFast.packedGroup 6 0x292c03f802d14c1002e0068029001609bc00984ef009e0f72009c00d057e021a005c00d057e04d400a802f03ee2f8c264800f005200c4032800b0232004c0b7852f04ba0104091848b18990106032800b090e28f410b84110076025c697877700d614743c182211fdd00be15f830516c20902009c02f029e003415f8135002600c429783b0805f00a400682bf00620f748dc830502de2b1497f92c68053003415f803102121a7c00785e117d2007cb0791e1116a0dec014835b03660ca452f4029801a042415f8031001e2fa4b0788b506f64d6c18291e10b9a1784014852f117d00a600682bf006204d400985e127860162006c15b0042056c001800d005e121c0148041008e03dc0298027003e013434f886b08460f7420f849d054d014e00687392af22174206404782de097402383ef004e4ddc10b835d0eee44c4a679012808f0a3c04087392af20bfc46c841f092e102c8ae404197e60194006802f090e06a402080f704de0d3c9e8886b009e107c0d4830904ad0106020806d004e0d72020c08502dd00be017800d008e03dc029805700820d6202bc2ab069e06dc16d40539c2a56bc1f28bf0808f0f5402b804711aa0192023c2ab07aa00340178057008e0b6c13989d317e1011e0b7841f0816082403e8ca90b322aa2017c00d17e601941ea848700520864017877d0102008c00f804d0f520db41a4869f08464f441ee84bf03123912017c3d504ae06a2006c003001a00bc1ea8047014a02ac39c8471093602bc12a856f1ced011e2d283d50052009c10b87392af21dfc3e68893032a02da006c00302b6121c0148bf304321dfc3a3802f07aa081c1f781a900a63a1c0478ca9008e148c07483fb14f6440c00680a680a700bc0d483ef090e00a45f982190efe1d1c1ea80531c52148c023ce5927fe3ae2017c04708e2126c00180af21563aac12a8445005e0dcc044402f888a0954215802f13a6228a055c0a51711023e13b91f4808f056c0018047011e50945c480ab0b65027629181a8811f000c0478047013a11040d4408f8046007c04783fe813b000c023841f090e06a42308ca91c5202742918ec4813b3b0c58b9046808f02740238176813b02740324047808e02ec05a85b3017e336c33781831a51011e05d80b50052121c10c877f0f9a011c44f89d3016e0b6c1aa83e504ed02760408023018e3dea023c487008e027421b81d2813b1ed413989d317de56bc2cd8726808f121c0658e87008e0f9458e88a10139011e13b80468197393c0dd915e818f0d241bc813b031502fe3828b5e817702d41d581a8816b119c20f8029090e08643bf87cd016a1ed42308b0f016f2fbcad7859b110102d60d4846119520ffc12b40ab9d0e2c3c22340a58c7615b42b240938e3a18a4af24085866606647374061846e2fda02dc1810126018401380ab002e0fcc0378003004e005c00785d90bc20f540b7875f041a016c1ad8357041e0aac11b83bb014a048c04240ab804e0f540018017001e1764045815b015321ac0088045077a0ed403e80a88117121c435841f02f609142168c8925e62262042c48b189101be137804e80cf09bc0154061804600ac062801f0d3e0204049800300c22d4414d834701162c0407b8067069219ec776406180de008c01580c5003e060424c827f084e018405a80850d82211c429841a80c301bc04080f703020c0403083aa80df007c1af802300560314040809303ea4c043ab80850156031403782ae816b2c0424c82ae812b095c0b0407f809e05ba035c64b14a621b4538406781264c12027c5e1009e104401381b105aa013c208802702b6003c00880030562024c00b81d11dda2c1423082f2809f000c0158629009e03dc04a8067141e0aec5ce8a87018a07d41af816916de003c00b8d6103a1019e04a80f70056019c013860b02b60464007806b0c16000c00b8deb03a23bb46b0841680d718a400182cb141a045c2de81d080cf02544e38a85022a29fc3428719005618a467d806700ca024451d82ed012e047453b4067822a29fc0158363069229dc03f880b1501013e027802a80c3005c07c404f8c520454030814323d217e402789c706e22a1c5428a4914fe1c646c34061822a000c0358061062e2924013860b02b606c4008800f13ce024c776406180d602d40308a3b15ea54cc03340618d821c64314836300c22a14a998cfb07390186013822b00ce06c40308687141902d6035830306620732035c2bb17222bdc58a8a87018a04f49a980270f3606c40358a0e80c348d49a292f880572a842258a9300562864030834701690186030844b152600ac187829d0006182c07b8eb5012602d64e58095816202d2030ca9908962a4c015830f053a0c841a5834913962a840328a190126153c08e85ca8057286404a802b003e178454f402b95220184550830f053a272c0fa80930c1600ac96940ad84064a0c0a192c70df20df41ac82bf02a90286427882f109a20f424c864081330d3c0324097801200c40804095809a06c2048cb0d010f00c48f44077ac220192030c71d0e2e0a1a024c06517aa00c40bd402b8a9e2a6200bc07707e2000c1c8815b001e005c0e0817f00c201940878c95150d005e03b83ed07e203f4007815b00922b142f080950056017424488eb002e01940ee8434805701dc1f885e1012a0d741f6838501fa)) (q (ReplayFast.packedGroup 6 0xce019806480f313dc032407589960192039c70d005501b600080bc80d70004a50406985562762030c2ab193501764bf806480b30aac2b14057800252d2029d3770055014614980648097099c0154047846e00aa022c2bf00c9010e0948064807f00047c5403980023d8a01ac0011f2d00be0008f5a804b00047ee401b80023f8a00cc0011f6d004e0008fa4802300047d1400d8002006402a400b81022982004c0810025001604080950821000600180010016001400785d90296015405880a8800b0004005800f0296015419680110a5e01b400240018006005c000800f1c5200241ea80170002006c155808f284900260078001000a08cc12b40059c820006001800f0002107c0178519002e2104000c001005e00d400d82ab0016001400b800f0296121c05889d1065a08641fc80110eee1dfc29787830f9a0024894818507aa51f2002c001006a006c1558017000a003c24382190efe1f34894947d000224c2004c01b0556002c89b94250011001600b800100360aac0108005284a44a2002c017001a002c0008021090e00d400d82ab04321ddc3bf87cd004a1d4c0a583ef084a001400a80231ef60dfc1a48682800b00844a9915f07ca03a483a9007000a0daa012c0251d85003600b8001006a006c155800b0042121c10c87770efe1e0c3e6800928fa06ec58e4009a15241d488183fd200d00060078001083e005c017800b02961364420400180360aac0049425002e00bc005800f0296000412e800d04aa0924762832d20910036005803500360aacacb8777284a052c3c580571d8a0cb41de86c320910006005814b0642006c1559425006a565c3bf8753005605bc00883491d8a0954291800d00a60004208823d0c5217941308945240e00fa004c043002e00bc02585bf07aa002c007814b008e002405883f9065a39bc1e7400987aa011c011826f04ba00d400d82ab2b2e1dfc3a987770f06002c022803903520f9c004892f00d2420a01cc0391879011e005814b07aa00d400d82ab2b2e1dfc3a9811902de0dfc008837b0692011c10f85c08097005c1ec8043808600bc00580210296274402540438086107c017800b0042052c4e88017006a006c15595970eee1e0c1ea812700b216fc2128e87071216cc3f680510366017412e802304461044169849301fd01761bf81f30a56157a02cc3d5008600bc00580210296274400b805900d61114537405987aa010c017800b0042052c4e88017003605bc1bd834900b2341c90f8410808700bc00b804300360aaca12800b0042052c4e88ec500af006c15580568087002c010814b064200bc1ea805d04ba09bc011804304ca018421281a7138e00e40398021202501ce20885a3006a014416f85b5026500e620883d5007210540ce849907ea100c193832305ae0b9a030c05d04ba0f540178017006a006c15595970efe1f343bb87830b4601ac1ed81bb00360aac005900b2b1e151c030907880d7008c039406980a20186169822280bb006c010800b02960f540b7837b0692010c02ccb532a2608f42c185268087002c01080430295015ea12809c80a70004824404b802e002c025805707de5754029856d0a4603b202bc08d051d014e00b803500360aacacb877f0f9a08949168ec48097006c1559425013a3b12000c03500360aacacb877f0ea600341b1877b10461ddc3c1878b0b4627dc9ee91c9018256ac36081650c52467438c80e710520e9490387ad04c64e5400085b726c5011e022804703520f9c05c904e808f203463f4045844a0f941f48ebe808700bc4e8801b058a005c08c80430352089405c9054808700d400d82ab2b2e1dfc3a983e51d8a2034824402f8016003c02a40258376089200dc065004a00c4051802f0022005c00d402f80ca002c017800f20e100be03280c30049006e007801a804b002c0dc401b8016178c059851f0ada040a00ac0270101003606280c9013d002e00b8015001a000c007800b0ebe05ec0228134802b0034007800b002a05ea006c00b001e006c006802307aa009c01280030362022a012c0030ebd006e005800f059e0424006826f008604c405884c7005e006c023802500960a646d384a28097003c005800d04de010c16780b1005e04c400d804727e6014c24588350b1100965328025149e012c51a40478016007200dd24304de003c5f4807b1552006c1bb925f00064fcc023402f801a09bc005800f059e02c44e38131129a010c155825d0a02086c35e8be3049a084c297877f0e8e015c017805900060fbc1ca80691061016605880d2805f0f540174057850a175c108827880a74fcc69787392155006e14c80610035010e006826f0016003c167810905262534963960f026202c40a187010e121d9c1bb87a524be010c9218003008f52e421f40438262054c35e86ff181a01741f7852c8027341404a400d801a02c400940298a020084024400d8026042400580292312003401882a1014600540b780790ebd01060b7807f03c90036155801300524624005816f01d6292c0018487001a00b412893670c4d00be180801d117201d2014c0130016003c0148031014600540b780110ebd00560328015008600c405184870092085c3bf802f056e00ec7fb8f850a0500be3a3828907ce50cc7ff40298016003c61f80ad02dd005662990de8027002c15c400d82de) (q (ReplayFast.packedGroup 5 0x7c001800505da01f417540038012000c003805b0016007c0068b510a0e283c9bf8b908007001c02d800b003e1a7c001800d07c24dfc16a400d8016003c0124003800e182c001800f0035002e0008007009a016c5078001000e013402d82d500020014003801f0e2e0d0c02d804d0a02008c30589f901420edc04986e90de1001e000800700ce00ac0028029000f000403780071a0a00040338257000e10445428a611ade024c53f8687029e28ea003c007001301bc0004007800e095c007800106f6583c00286bb0d1607ba003c00106f2001c268812f000a00c4007800c800b0004033800f000a0024001801b0106000402d804f00150026000800500ce0134013801f0012000400182b10576020c165834706620044096831680130004033805b0002007c34f8009005a27e2002c1cd0002019c2088629001e000c00b8487018a22f4543871900262a14027825714c200b43ca95f5064202640968829138e337c52487ad0732001402f822e80270004208871900ce18a445e800f0006005c24385e1149601dc12b8a61064204b44e386490b92292466f80631052463490387ad0732017c117882080170794004c001013204b44fc8a0f076e319416a40058002013c0318a61039a104431480c501e22a12000c003000a10a40098017001e06c4243815b158a00242ec85e10002002c0a18ae900ca011c06b400b947a016402d89df00d1002604084110016004c0fe80170852015c03880088017004c0078005002e01ec017800a802700540028031002e008400c85110025006600280290062008402a801710f249d401f8141006a14bc13d80608027003453b4005800600140ad8017001e121c00e80010b9e176400c80430362490c214820d002601141ab92830812011c186848b00960f1c483806c802700140d89243002620d403a804700ba128a00ec019000a07f42148017010214b42088009007600ca00cc0050bc2005c02b800a800b10a400b80150a0200141ea83ef00a60d741168039003206a411a8221006e26ba002c01d000900ee1b0803b0315007600b85f9084a062c0054005802a1404263803d007e0014020801d057101061ab836100a24a0a01ec01504ae10a401080172c1e144c005803d00f2012c039818a807b00544e38321019a189401e403f802a298201ec0150266104201dc14f05ca4f0c0398051253500be024803d005d00d60ab806a805f00ec09b803e80030f5401d8035007e00bc00092f2805709740204029855600a2011c0230055013e12e804e80630aac01840498556012203ec2ab012101c6095802a80030004038407b85561432032c2ab01dd) (ReplayFast.packedGroup 0 0x12000c15880030576001c00f80050686182c04d8001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33507 : (runProg 6 (evenMask 217) (s33507,get4 s33507 0) p33507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h48 h58 h76 h84 h86 h88 h104 h106 h112 h116 h126
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33507 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R Z7353 u83 83),(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z5168 u48 48) u112 112),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1897,Z6080,Z1897,Z1897⟩,⟨Z2753,(R (R Z6819 u68 68) u92 92),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z233 65),Z4146,(R Z7612 u104 104),(R u65 Z233 65)⟩,⟨(R u88 Z1228 88),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2027 u104 104),(R Z6234 u83 83),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3017 u106 106) u126 126),(R Z6930 u83 83),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4500 u48 48) u112 112),Z7736,(R u1 Z423 1)⟩,⟨Z1470,(R (R Z5668 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2242,(R Z6506 u104 104),Z2242,Z2242⟩,⟨(R u127 Z3253 127),(R (R Z7052 u58 58) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,(R (R Z4792 u86 86) u106 106),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),Z6658,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3496,(R (R Z7220 u82 82) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3774,(R Z7416 u104 104),(R u65 Z26 65)⟩,⟨Z936,(R Z5330 u86 86),Z936,Z936⟩,⟨Z1925,Z6120,Z1925,Z1925⟩,⟨(R (R Z2804 u86 86) u126 126),(R (R Z6841 u68 68) u104 104),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨Z271,(R Z4262 u86 86),(R Z7644 u92 92),Z271⟩,⟨Z1282,(R (R (R Z5505 u48 48) u112 112) u126 126),Z1282,Z1282⟩,⟨Z2084,Z6310,Z2084,Z2084⟩,⟨(R (R Z3092 u52 52) u58 58),(R Z6974 u92 92),(R (R Z3092 u52 52) u58 58),(R (R Z3092 u52 52) u58 58)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4586 u126 126),Z7761,(R Z481 u12 12)⟩,⟨Z1500,(R Z5716 u126 126),Z1500,Z1500⟩,⟨Z2318,Z6547,Z2318,Z2318⟩,⟨(R u63 Z3273 63),(R (R Z7111 u92 92) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z705,Z4857,Z705,Z705⟩,⟨Z1750,Z5903,Z1750,Z1750⟩,⟨(R u49 Z2547 49),(R Z6698 u58 58),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3555,(R Z7244 u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R Z7446 u104 104),(R u1 Z44 1)⟩,⟨(R Z1074 u86 86),(R Z5353 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1941,(R Z6166 u58 58),Z1941,Z1941⟩,⟨(R Z2880 u52 52),(R (R (R Z6868 u58 58) u68 68) u104 104),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4302 u86 86),(R (R Z7669 u92 92) u104 104),(R u15 Z302 15)⟩,⟨Z1321,(R Z5550 u126 126),Z1321,Z1321⟩,⟨Z2137,Z6410,Z2137,Z2137⟩,⟨(R u63 Z3128 63),Z6997,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4656 u106 106),(R Z7801 u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1517,(R (R Z5764 u48 48) u112 112),Z1517,Z1517⟩,⟨Z2354,Z6583,Z2354,Z2354⟩,⟨Z3351,(R Z7138 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z723,(R Z5078 u86 86),Z723,Z723⟩,⟨Z1798,(R Z5991 u68 68),Z1798,Z1798⟩,⟨(R u113 Z2632 113),(R (R Z6736 u68 68) u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3619,(R Z7268 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z154,Z3886,(R Z7488 u58 58),Z154⟩,⟨(R Z1153 u24 24),(R (R (R Z5378 u48 48) u86 86) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1973 u104 104),(R Z6202 u82 82),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2943 113),(R Z6902 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z349,Z4426,(R Z7698 u104 104),Z349⟩,⟨Z1383,Z5608,Z1383,Z1383⟩,⟨Z2210,(R Z6462 u92 92),Z2210,Z2210⟩,⟨(R u63 Z3232 63),(R Z7026 u58 58),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z618,(R (R Z4710 u48 48) u112 112),Z7833,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5799 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R (R Z2400 u106 106) u112 112) u126 126),(R Z6628 u58 58),(R (R (R Z2400 u106 106) u112 112) u126 126),(R (R (R Z2400 u106 106) u112 112) u126 126)⟩,⟨Z3417,(R (R Z7179 u82 82) u83 83),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z747 79),Z5127,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1827,Z6030,Z1827,Z1827⟩,⟨(R u116 (R u84 Z2693 84) 116),(R (R Z6762 u68 68) u82 82),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3665,(R (R Z7289 u58 58) u82 82),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R (R Z7361 u58 58) u83 83),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5183 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1905,Z6088,Z1905,Z1905⟩,⟨Z2767,(R (R Z6823 u68 68) u92 92),Z2767,Z2767⟩⟩,⟨⟨Z244,Z4170,(R (R Z7617 u58 58) u104 104),Z244⟩,⟨Z1239,(R Z5424 u106 106),Z1239,Z1239⟩,⟨Z2033,(R Z6262 u83 83),Z2033,Z2033⟩,⟨(R u63 Z3037 63),Z6936,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4512 u126 126),Z7743,(R u65 Z440 65)⟩,⟨Z1480,(R (R Z5683 u48 48) u112 112),Z1480,Z1480⟩,⟨Z2256,Z6519,Z2256,Z2256⟩,⟨(R u127 Z3257 127),(R Z7070 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z689,(R (R Z4798 u86 86) u126 126),Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5851 u106 106) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2529 113),Z6668,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3506,(R (R Z7227 u82 82) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R (R Z7427 u92 92) u104 104),(R u65 Z31 65)⟩,⟨Z1023,(R Z5334 u86 86),Z1023,Z1023⟩,⟨Z1929,Z6127,Z1929,Z1929⟩,⟨(R u63 Z2815 63),(R (R Z6847 u58 58) u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z277,(R Z4270 u86 86),(R Z7650 u92 92),Z277⟩,⟨Z1287,Z5511,Z1287,Z1287⟩,⟨Z2107,Z6326,Z2107,Z2107⟩,⟨(R Z3096 u52 52),(R Z6980 u92 92),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4608 u48 48) u112 112),(R Z7768 u58 58),(R u76 Z488 76)⟩,⟨Z1504,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1504,Z1504⟩,⟨Z2329,Z6552,Z2329,Z2329⟩,⟨(R (R Z3316 u112 112) u126 126),Z7118,(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨Z710,(R (R Z4872 u48 48) u112 112),Z710,Z710⟩,⟨Z1761,Z5931,Z1761,Z1761⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6712 u58 58),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3585,(R Z7249 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R Z7452 u58 58),(R u65 Z70 65)⟩,⟨Z1083,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1083,Z1083⟩,⟨Z1955,(R Z6174 u82 82),Z1955,Z1955⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R Z6877 u58 58) u68 68),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u15 Z314 15),Z4336,(R Z7680 u92 92),(R u15 Z314 15)⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R (R Z5568 u48 48) u106 106) u112 112),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2143,(R Z6422 u104 104),Z2143,Z2143⟩,⟨(R u127 Z3164 127),Z7007,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4660 u48 48) u106 106) u112 112),Z7813,(R u79 Z551 79)⟩,⟨Z1527,(R (R Z5775 u48 48) u112 112),Z1527,Z1527⟩,⟨Z2358,(R Z6597 u58 58),Z2358,Z2358⟩,⟨Z3359,(R Z7156 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5087 u86 86) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1809,(R (R Z6002 u68 68) u104 104),Z1809,Z1809⟩,⟨(R u116 (R u84 Z2680 84) 116),(R (R Z6741 u68 68) u104 104),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3635,(R (R Z7273 u82 82) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4002,(R Z7576 u92 92),(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 Z1165 88),(R (R Z5383 u86 86) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1977,(R Z6210 u82 82),Z1977,Z1977⟩,⟨(R u113 Z2953 113),(R Z6908 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z366,Z4458,(R Z7713 u104 104),Z366⟩,⟨(R (R Z1392 u83 83) u92 92),Z5615,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2218,(R Z6472 u92 92),Z2218,Z2218⟩,⟨(R u63 Z3237 63),Z7032,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4716 u48 48) u112 112),(R Z7842 u58 58),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5807 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6635 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3454,(R (R (R Z7187 u58 58) u82 82) u83 83),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z751 79),(R Z5137 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1836,Z6044,Z1836,Z1836⟩,⟨(R u49 Z2707 49),(R (R Z6774 u68 68) u83 83),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3686,(R Z7305 u83 83),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3743,(R (R Z7381 u83 83) u104 104),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5313 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,(R Z6100 u58 58),Z1912,Z1912⟩,⟨Z2773,(R (R (R Z6828 u58 58) u68 68) u92 92),Z2773,Z2773⟩⟩,⟨⟨Z259,(R (R Z4175 u48 48) u112 112),(R Z7629 u58 58),Z259⟩,⟨Z1260,(R (R Z5450 u48 48) u112 112),Z1260,Z1260⟩,⟨Z2040,(R Z6278 u83 83),Z2040,Z2040⟩,⟨(R u127 Z3051 127),Z6942,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4540 u48 48) u112 112),(R Z7748 u104 104),(R u65 Z449 65)⟩,⟨Z1490,(R (R Z5702 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u76 Z2277 76),Z6536,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3261 127),Z7096,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z693,(R (R Z4822 u48 48) u112 112),Z693,Z693⟩,⟨Z1712,(R (R (R Z5859 u48 48) u112 112) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2533 113),Z6674,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3527,(R (R (R Z7231 u82 82) u92 92) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R (R Z7433 u58 58) u92 92),(R u1 Z36 1)⟩,⟨Z1046,(R Z5340 u86 86),Z1046,Z1046⟩,⟨Z1933,(R Z6143 u104 104),Z1933,Z1933⟩,⟨(R u127 Z2840 127),(R (R Z6855 u58 58) u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z288,(R Z4280 u86 86),(R Z7656 u92 92),Z288⟩,⟨Z1291,Z5522,Z1291,Z1291⟩,⟨Z2122,Z6342,Z2122,Z2122⟩,⟨(R u116 Z3105 116),Z6987,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z499 76),Z4628,(R (R Z7781 u58 58) u104 104),(R u76 Z499 76)⟩,⟨Z1509,(R (R Z5747 u48 48) u112 112),Z1509,Z1509⟩,⟨Z2341,Z6563,Z2341,Z2341⟩,⟨Z3320,Z7122,Z3320,Z3320⟩⟩,⟨⟨Z715,(R (R Z4890 u48 48) u112 112),Z715,Z715⟩,⟨Z1770,(R Z5958 u68 68),Z1770,Z1770⟩,⟨(R u113 Z2575 113),(R Z6720 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3594,(R Z7253 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R Z7470 u104 104),(R u1 Z91 1)⟩,⟨Z1093,(R Z5364 u86 86),Z1093,Z1093⟩,⟨Z1959,(R Z6184 u82 82),Z1959,Z1959⟩,⟨(R u116 Z2896 116),(R Z6884 u82 82),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u79 Z331 79),Z4386,(R (R Z7687 u58 58) u92 92),(R u79 Z331 79)⟩,⟨Z1341,(R (R Z5582 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2151,Z6432,Z2151,Z2151⟩,⟨Z3191,Z7014,Z3191,Z3191⟩⟩,⟨⟨(R u76 Z595 76),Z4676,(R Z7821 u104 104),(R u76 Z595 76)⟩,⟨(R Z1547 u86 86),(R (R (R Z5785 u48 48) u112 112) u126 126),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2368,(R Z6604 u104 104),Z2368,Z2368⟩,⟨Z3376,Z7165,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z738 15),Z5104,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1815,(R Z6011 u68 68),Z1815,Z1815⟩,⟨(R u116 Z2684 116),(R (R Z6751 u68 68) u82 82),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3642,(R Z7278 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4033 u48 48) u112 112),(R Z7587 u58 58),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5390 u86 86) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2001,(R Z6219 u82 82),Z2001,Z2001⟩,⟨Z2961,(R Z6913 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R Z378 u24 24),Z4474,(R Z7722 u58 58),(R Z378 u24 24)⟩,⟨Z1407,(R (R Z5639 u48 48) u112 112),Z1407,Z1407⟩,⟨Z2230,(R Z6480 u92 92),Z2230,Z2230⟩,⟨(R u63 Z3242 63),(R (R Z7041 u82 82) u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4758,(R Z7851 u58 58),(R u79 Z647 79)⟩,⟨(R Z1628 u24 24),(R Z5818 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2509 49),(R Z6646 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3460,(R Z7193 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5144 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u116 Z1858 116),Z6062,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2732 113),(R (R Z6786 u68 68) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3697,(R (R (R Z7336 u83 83) u92 92) u104 104),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R Z7390 u83 83),(R u65 Z22 65)⟩,⟨(R Z888 u20 20),(R (R (R Z5323 u48 48) u86 86) u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1920,(R Z6106 u83 83),Z1920,Z1920⟩,⟨(R Z2800 u126 126),(R Z6835 u68 68),(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨Z264,(R Z4188 u126 126),(R Z7638 u92 92),Z264⟩,⟨Z1268,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1268,Z1268⟩,⟨Z2049,(R (R Z6291 u58 58) u83 83),Z2049,Z2049⟩,⟨(R u127 Z3062 127),(R Z6964 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,Z4554,(R (R Z7753 u58 58) u104 104),Z459⟩,⟨Z1495,(R Z5710 u106 106),Z1495,Z1495⟩,⟨Z2295,(R Z6542 u104 104),Z2295,Z2295⟩,⟨(R u63 Z3266 63),(R Z7107 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z697,Z4836,Z697,Z697⟩,⟨Z1734,(R (R Z5869 u48 48) u112 112),Z1734,Z1734⟩,⟨(R u113 Z2537 113),(R Z6687 u58 58),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3540,(R (R (R Z7237 u58 58) u82 82) u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,Z7438,(R u1 Z40 1)⟩,⟨Z1065,(R (R Z5345 u86 86) u106 106),Z1065,Z1065⟩,⟨Z1937,Z6155,Z1937,Z1937⟩,⟨(R u127 Z2850 127),(R (R Z6863 u68 68) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4294 u86 86),(R Z7663 u92 92),(R Z296 u86 86)⟩,⟨Z1300,(R Z5535 u106 106),Z1300,Z1300⟩,⟨(R Z2131 u106 106),(R Z6404 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u116 Z3114 116),Z6992,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4635 u48 48) u112 112),Z7792,(R u15 Z525 15)⟩,⟨Z1513,(R (R Z5757 u48 48) u112 112),Z1513,Z1513⟩,⟨Z2345,(R Z6568 u58 58),Z2345,Z2345⟩,⟨Z3326,(R Z7127 u58 58),Z3326,Z3326⟩⟩,⟨⟨Z719,(R (R (R Z4900 u48 48) u112 112) u126 126),Z719,Z719⟩,⟨Z1788,(R (R Z5982 u68 68) u92 92),Z1788,Z1788⟩,⟨(R u49 Z2610 49),(R Z6727 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3615,(R Z7260 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,Z7479,(R u65 Z127 65)⟩,⟨(R Z1100 u24 24),(R (R Z5372 u86 86) u126 126),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1969,(R Z6191 u82 82),Z1969,Z1969⟩,⟨Z2912,Z6891,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4408 u48 48) u112 112),Z7692,(R u79 Z341 79)⟩,⟨Z1356,(R Z5597 u126 126),Z1356,Z1356⟩,⟨(R Z2159 u58 58),(R Z6446 u58 58),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3200 u58 58),(R Z7018 u104 104),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R (R Z4696 u48 48) u112 112),(R (R Z7826 u58 58) u104 104),(R (R u76 Z614 76) u92 92)⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R Z5792 u48 48) u112 112),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z6616,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3393,(R (R Z7173 u82 82) u83 83),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z743 79),Z5116,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1820,(R (R Z6025 u58 58) u68 68),Z1820,Z1820⟩,⟨(R u116 (R u84 Z2689 84) 116),(R (R Z6755 u68 68) u82 82),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3649,(R Z7283 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4046 u126 126),(R Z7598 u104 104),(R u65 Z225 65)⟩,⟨(R u88 Z1218 88),(R (R Z5400 u86 86) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2019,(R Z6228 u82 82),Z2019,Z2019⟩,⟨(R Z3013 u126 126),(R Z6921 u83 83),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4488 u106 106),Z7728,(R (R Z401 u68 68) u104 104)⟩,⟨Z1452,Z5654,Z1452,Z1452⟩,⟨Z2237,(R (R Z6492 u58 58) u92 92),Z2237,Z2237⟩,⟨(R u127 Z3249 127),(R Z7047 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4788 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1646 88),(R (R Z5832 u48 48) u112 112),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2514 49),(R (R Z6651 u58 58) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3489,(R Z7198 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5153 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1892,(R Z6074 u104 104),Z1892,Z1892⟩,⟨(R u113 Z2743 113),(R Z6808 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3707,(R (R Z7346 u83 83) u104 104),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R (R Z7355 u83 83) u104 104),(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1899,Z6083,Z1899,Z1899⟩,⟨Z2755,(R (R Z6820 u68 68) u92 92),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z237 65),Z4154,(R Z7613 u104 104),(R u65 Z237 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2028 u104 104),(R Z6250 u83 83),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3018,(R (R Z6931 u58 58) u83 83),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),Z4502,Z7739,(R u1 Z426 1)⟩,⟨Z1471,(R Z5671 u126 126),Z1471,Z1471⟩,⟨Z2244,(R Z6507 u104 104),Z2244,Z2244⟩,⟨(R u127 Z3254 127),(R (R Z7056 u83 83) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z676,(R Z4794 u86 86),Z676,Z676⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),Z6659,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3498,(R Z7222 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3813,(R Z7422 u58 58),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R Z5331 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1926,(R Z6122 u92 92),Z1926,Z1926⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z6843 u68 68),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨Z272,(R Z4263 u86 86),(R (R Z7645 u92 92) u104 104),Z272⟩,⟨Z1283,(R Z5507 u126 126),Z1283,Z1283⟩,⟨Z2087,Z6311,Z2087,Z2087⟩,⟨(R (R Z3093 u52 52) u58 58),(R (R Z6975 u92 92) u104 104),(R (R Z3093 u52 52) u58 58),(R (R Z3093 u52 52) u58 58)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4596 u106 106),(R Z7762 u58 58),(R Z483 u12 12)⟩,⟨Z1501,(R (R Z5721 u48 48) u112 112),Z1501,Z1501⟩,⟨Z2319,Z6548,Z2319,Z2319⟩,⟨(R u127 Z3295 127),(R Z7113 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z707,Z4859,Z707,Z707⟩,⟨Z1751,(R Z5907 u92 92),Z1751,Z1751⟩,⟨(R u49 Z2548 49),(R Z6699 u58 58),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3557,(R Z7246 u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,Z7448,(R u1 Z45 1)⟩,⟨Z1075,(R Z5354 u86 86),Z1075,Z1075⟩,⟨Z1942,(R Z6167 u58 58),Z1942,Z1942⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6870 u68 68),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4306 u86 86),(R (R Z7671 u92 92) u104 104),(R u15 Z305 15)⟩,⟨Z1324,(R (R Z5555 u48 48) u112 112),Z1324,Z1324⟩,⟨Z2138,Z6411,Z2138,Z2138⟩,⟨(R u63 Z3140 63),Z6999,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z4657 u48 48) u106 106) u112 112),(R (R Z7802 u58 58) u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1518,(R Z5768 u106 106),Z1518,Z1518⟩,⟨Z2355,Z6584,Z2355,Z2355⟩,⟨Z3352,(R Z7144 u58 58),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),(R Z5079 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1799,(R Z5994 u68 68),Z1799,Z1799⟩,⟨(R u113 Z2634 113),(R Z6737 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3620,(R Z7270 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z3959 u48 48) u112 112),(R Z7567 u92 92),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1154 u24 24),(R Z5379 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1974 u104 104),(R Z6204 u82 82),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2946 113),(R (R Z6905 u82 82) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,(R Z4444 u106 106),(R Z7705 u104 104),Z353⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5610 u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2212,(R (R Z6466 u92 92) u104 104),Z2212,Z2212⟩,⟨(R u63 Z3233 63),Z7027,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4711 u48 48) u112 112),Z7835,(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5800 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2401,(R Z6630 u104 104),Z2401,Z2401⟩,⟨Z3418,(R (R (R Z7181 u82 82) u83 83) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z748 79),Z5128,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1829,(R Z6034 u82 82),Z1829,Z1829⟩,⟨(R u116 Z2694 116),(R (R (R Z6763 u58 58) u68 68) u82 82),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3666,(R (R Z7292 u58 58) u82 82),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R (R Z7363 u83 83) u104 104),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5187 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1906,Z6095,Z1906,Z1906⟩,⟨Z2768,(R (R Z6824 u68 68) u92 92),Z2768,Z2768⟩⟩,⟨⟨Z247,Z4172,(R Z7622 u58 58),Z247⟩,⟨Z1247,(R (R Z5427 u48 48) u112 112),Z1247,Z1247⟩,⟨Z2034,(R (R Z6266 u83 83) u104 104),Z2034,Z2034⟩,⟨(R u127 Z3045 127),Z6937,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4522,Z7744,(R u65 Z441 65)⟩,⟨Z1481,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1481,Z1481⟩,⟨(R (R Z2264 u12 12) u48 48),Z6520,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u127 Z3258 127),Z7071,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z690,(R (R Z4809 u48 48) u112 112),Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5853 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6670 u58 58),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3517,(R (R Z7228 u82 82) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R Z7429 u92 92),(R u65 Z32 65)⟩,⟨Z1025,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1025,Z1025⟩,⟨Z1930,Z6130,Z1930,Z1930⟩,⟨(R u63 Z2826 63),(R (R Z6849 u68 68) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z282,(R Z4274 u86 86),(R (R Z7651 u58 58) u92 92),Z282⟩,⟨Z1288,(R Z5514 u106 106),Z1288,Z1288⟩,⟨Z2108,Z6328,Z2108,Z2108⟩,⟨(R (R Z3097 u52 52) u58 58),(R (R Z6981 u58 58) u92 92),(R (R Z3097 u52 52) u58 58),(R (R Z3097 u52 52) u58 58)⟩⟩,⟨⟨Z491,Z4610,(R Z7775 u58 58),Z491⟩,⟨Z1506,(R (R Z5737 u106 106) u126 126),Z1506,Z1506⟩,⟨Z2330,Z6555,Z2330,Z2330⟩,⟨Z3317,Z7119,Z3317,Z3317⟩⟩,⟨⟨Z711,(R (R Z4879 u48 48) u112 112),Z711,Z711⟩,⟨(R Z1762 u106 106),Z5939,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z6714 u68 68) u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3586,(R (R Z7250 u82 82) u104 104),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3875,(R Z7454 u104 104),(R (R Z87 u68 68) u82 82)⟩,⟨Z1084,(R Z5361 u86 86),Z1084,Z1084⟩,⟨Z1956,(R Z6175 u82 82),Z1956,Z1956⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6879 u68 68),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4344 u106 106),(R (R Z7681 u58 58) u92 92),(R u15 Z317 15)⟩,⟨(R Z1337 u92 92),(R (R Z5573 u48 48) u112 112),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2145,(R Z6423 u104 104),Z2145,Z2145⟩,⟨(R u127 Z3165 127),(R Z7008 u58 58),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4664 u106 106),(R Z7814 u58 58),(R u79 Z555 79)⟩,⟨Z1529,(R (R Z5779 u48 48) u112 112),Z1529,Z1529⟩,⟨Z2365,(R Z6599 u58 58),Z2365,Z2365⟩,⟨Z3372,(R (R Z7157 u58 58) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5098 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1812,(R (R Z6003 u68 68) u104 104),Z1812,Z1812⟩,⟨(R u116 Z2681 116),(R (R Z6747 u58 58) u68 68),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3637,(R (R Z7274 u82 82) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4006,(R (R Z7577 u58 58) u92 92),(R (R Z166 u12 12) u20 20)⟩,⟨Z1171,(R (R (R Z5386 u48 48) u86 86) u112 112),Z1171,Z1171⟩,⟨Z1978,(R Z6212 u82 82),Z1978,Z1978⟩,⟨(R u113 Z2955 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4462,(R Z7714 u104 104),(R Z374 u24 24)⟩,⟨Z1395,(R (R Z5621 u48 48) u112 112),Z1395,Z1395⟩,⟨Z2223,(R Z6474 u92 92),Z2223,Z2223⟩,⟨(R u63 Z3238 63),(R Z7033 u58 58),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4718 u48 48) u112 112) u126 126),Z7844,(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5811 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6636 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3455,(R (R Z7190 u82 82) u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z752 79),Z5138,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1846,Z6050,Z1846,Z1846⟩,⟨(R u49 Z2719 49),(R (R Z6781 u68 68) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3689,(R (R Z7331 u58 58) u83 83),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3745,(R (R (R Z7382 u58 58) u83 83) u104 104),(R u65 Z19 65)⟩,⟨(R Z885 u20 20),(R Z5314 u86 86),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1913,(R Z6102 u82 82),Z1913,Z1913⟩,⟨Z2776,(R Z6829 u68 68),Z2776,Z2776⟩⟩,⟨⟨Z261,(R (R Z4176 u48 48) u112 112),(R Z7632 u58 58),Z261⟩,⟨Z1262,(R (R Z5460 u48 48) u112 112),Z1262,Z1262⟩,⟨Z2042,(R Z6280 u83 83),Z2042,Z2042⟩,⟨(R u127 Z3056 127),Z6944,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4542,(R Z7749 u104 104),(R u65 Z450 65)⟩,⟨Z1491,(R (R Z5703 u48 48) u112 112),Z1491,Z1491⟩,⟨(R u76 Z2278 76),Z6538,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3263 127),(R Z7100 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z694,Z4827,Z694,Z694⟩,⟨Z1723,(R (R Z5863 u48 48) u112 112),Z1723,Z1723⟩,⟨(R u113 Z2534 113),Z6675,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3531,(R (R Z7233 u82 82) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,Z7434,(R u1 Z37 1)⟩,⟨Z1048,(R Z5341 u86 86),Z1048,Z1048⟩,⟨Z1934,Z6146,Z1934,Z1934⟩,⟨(R u127 Z2846 127),(R (R Z6856 u68 68) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z291,(R Z4282 u86 86),(R (R Z7659 u58 58) u92 92),Z291⟩,⟨Z1293,(R Z5525 u106 106),Z1293,Z1293⟩,⟨Z2125,Z6344,Z2125,Z2125⟩,⟨(R u116 Z3108 116),Z6988,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z502,Z4632,(R Z7786 u58 58),Z502⟩,⟨Z1510,(R (R Z5748 u48 48) u112 112),Z1510,Z1510⟩,⟨Z2342,Z6564,Z2342,Z2342⟩,⟨Z3321,Z7123,Z3321,Z3321⟩⟩,⟨⟨Z716,(R (R Z4894 u48 48) u112 112),Z716,Z716⟩,⟨Z1785,(R (R Z5962 u68 68) u82 82),Z1785,Z1785⟩,⟨Z2594,(R Z6721 u68 68),Z2594,Z2594⟩,⟨Z3595,(R Z7255 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R Z7472 u104 104),(R u1 Z92 1)⟩,⟨Z1094,(R (R Z5366 u86 86) u106 106),Z1094,Z1094⟩,⟨Z1960,(R (R Z6186 u82 82) u92 92),Z1960,Z1960⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6886,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4394 u106 106),Z7688,(R u79 Z334 79)⟩,⟨Z1343,(R (R (R Z5583 u48 48) u112 112) u126 126),Z1343,Z1343⟩,⟨Z2154,Z6434,Z2154,Z2154⟩,⟨Z3197,(R Z7015 u58 58),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4678 u48 48) u112 112),(R (R Z7822 u58 58) u104 104),(R u76 Z604 76)⟩,⟨(R (R Z1548 u86 86) u126 126),Z5786,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R Z2370 u48 48),Z6608,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3378,(R Z7166 u58 58),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z739 15),Z5105,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1817,(R Z6012 u68 68),Z1817,Z1817⟩,⟨(R u116 (R u84 Z2686 84) 116),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3644,(R Z7279 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4034 u48 48) u112 112),(R Z7590 u104 104),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2002,(R Z6220 u82 82),Z2002,Z2002⟩,⟨Z2995,(R Z6915 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R Z379 u24 24),Z4478,Z7723,(R Z379 u24 24)⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5643 u48 48) u112 112),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2231,(R Z6486 u92 92),Z2231,Z2231⟩,⟨(R u63 Z3244 63),(R Z7042 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4761 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1629,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1629,Z1629⟩,⟨(R u49 Z2510 49),(R Z6647 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3464,(R (R Z7195 u82 82) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z757 79),Z5146,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6063,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2733 113),(R Z6788 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3701,(R (R Z7338 u83 83) u92 92),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R (R Z7394 u58 58) u83 83),(R u65 Z23 65)⟩,⟨Z889,(R Z5327 u86 86),Z889,Z889⟩,⟨Z1922,Z6110,Z1922,Z1922⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6837 u68 68),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨Z267,(R Z4258 u86 86),(R Z7641 u92 92),Z267⟩,⟨Z1271,(R (R Z5495 u48 48) u112 112),Z1271,Z1271⟩,⟨(R Z2051 u48 48),Z6298,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u127 Z3063 127),Z6966,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z477,Z4560,Z7757,Z477⟩,⟨Z1496,(R (R Z5713 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2300,(R Z6543 u104 104),Z2300,Z2300⟩,⟨(R u63 Z3268 63),(R Z7108 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z702,(R (R Z4845 u48 48) u112 112),Z702,Z702⟩,⟨Z1735,(R (R (R Z5870 u48 48) u112 112) u126 126),Z1735,Z1735⟩,⟨(R u113 Z2538 113),(R Z6688 u58 58),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3542,(R Z7238 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,Z7439,(R u1 Z41 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z5348 u48 48) u86 86) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1938,Z6156,Z1938,Z1938⟩,⟨(R u127 Z2852 127),(R (R Z6864 u68 68) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z297 u86 86),(R (R (R Z4298 u48 48) u86 86) u112 112),(R Z7665 u92 92),(R Z297 u86 86)⟩,⟨Z1302,(R (R Z5538 u48 48) u112 112),Z1302,Z1302⟩,⟨(R Z2133 u106 106),Z6406,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3120 u92 92),Z6993,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4636 u48 48) u112 112),(R Z7793 u58 58),(R u15 Z530 15)⟩,⟨Z1514,Z5758,Z1514,Z1514⟩,⟨Z2347,(R Z6574 u104 104),Z2347,Z2347⟩,⟨Z3327,(R Z7130 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z720,(R Z5074 u86 86),Z720,Z720⟩,⟨Z1789,(R Z5986 u68 68),Z1789,Z1789⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6729 u68 68),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3616,(R Z7263 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,Z7481,(R u65 Z129 65)⟩,⟨(R Z1102 u24 24),(R Z5373 u86 86),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z1970,(R Z6192 u82 82),Z1970,Z1970⟩,⟨(R u49 Z2927 49),(R Z6894 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4410,Z7693,(R u79 Z343 79)⟩,⟨Z1357,Z5598,Z1357,Z1357⟩,⟨(R Z2161 u58 58),(R Z6450 u92 92),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3201,(R Z7020 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R Z4706 u126 126),(R Z7828 u104 104),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5796 u106 106),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6623,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3397,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z744 79),(R Z5120 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1822,(R (R Z6026 u58 58) u68 68),Z1822,Z1822⟩,⟨(R u116 Z2690 116),(R (R (R Z6757 u68 68) u82 82) u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3651,(R Z7285 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4126 u86 86),(R Z7604 u58 58),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5401 u86 86) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2022,(R (R Z6230 u58 58) u82 82),Z2022,Z2022⟩,⟨(R (R Z3014 u106 106) u126 126),(R Z6922 u83 83),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨Z406,Z4494,(R Z7729 u58 58),Z406⟩,⟨Z1464,(R Z5656 u106 106),Z1464,Z1464⟩,⟨Z2238,Z6494,Z2238,Z2238⟩,⟨(R u127 Z3250 127),(R Z7048 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4789 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1647 88),(R (R Z5833 u48 48) u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2515 49),(R (R Z6652 u58 58) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3491,(R Z7200 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5156 u126 126),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1893,(R Z6075 u104 104),Z1893,Z1893⟩,⟨(R u113 Z2744 113),(R (R Z6811 u68 68) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3710,(R Z7349 u83 83),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3726,(R Z7357 u83 83),(R u1 Z5 1)⟩,⟨Z811,(R (R Z5177 u106 106) u126 126),Z811,Z811⟩,⟨Z1900,Z6084,Z1900,Z1900⟩,⟨Z2762,(R (R Z6821 u68 68) u92 92),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z238 65),Z4158,(R Z7614 u104 104),(R u65 Z238 65)⟩,⟨Z1235,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1235,Z1235⟩,⟨Z2029,(R Z6254 u83 83),Z2029,Z2029⟩,⟨(R u63 Z3024 63),(R Z6934 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4506,(R Z7740 u58 58),(R u65 Z434 65)⟩,⟨Z1478,(R (R Z5676 u48 48) u112 112),Z1478,Z1478⟩,⟨Z2245,(R Z6508 u104 104),Z2245,Z2245⟩,⟨(R u127 Z3255 127),(R Z7057 u83 83),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z682,(R (R (R Z4795 u48 48) u86 86) u112 112),Z682,Z682⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),Z6660,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3500,(R Z7225 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3817,(R Z7423 u92 92),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R Z5332 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1927,(R Z6124 u92 92),Z1927,Z1927⟩,⟨Z2806,(R Z6844 u68 68),Z2806,Z2806⟩⟩,⟨⟨Z273,(R Z4266 u86 86),(R Z7647 u92 92),Z273⟩,⟨Z1285,Z5509,Z1285,Z1285⟩,⟨Z2104,(R Z6322 u104 104),Z2104,Z2104⟩,⟨(R Z3094 u58 58),(R Z6977 u92 92),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z484,Z4604,Z7764,Z484⟩,⟨Z1502,(R Z5724 u126 126),Z1502,Z1502⟩,⟨Z2326,Z6550,Z2326,Z2326⟩,⟨(R u127 Z3297 127),(R Z7116 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z708,(R (R Z4864 u48 48) u112 112),Z708,Z708⟩,⟨(R Z1759 u106 106),Z5911,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2551 49),(R Z6700 u58 58),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3572,(R (R Z7247 u58 58) u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7449,(R u65 Z66 65)⟩,⟨Z1081,(R (R Z5356 u86 86) u106 106),Z1081,Z1081⟩,⟨Z1943,(R Z6168 u58 58),Z1943,Z1943⟩,⟨(R (R Z2882 u24 24) u52 52),(R (R Z6873 u58 58) u68 68),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4308 u86 86),(R (R (R Z7672 u58 58) u92 92) u104 104),(R u15 Z308 15)⟩,⟨Z1333,(R Z5558 u126 126),Z1333,Z1333⟩,⟨Z2140,Z6418,Z2140,Z2140⟩,⟨(R u127 Z3162 127),(R Z7000 u58 58),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z4658 u48 48) u106 106) u112 112),(R Z7807 u58 58),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1519,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1519,Z1519⟩,⟨Z2356,Z6588,Z2356,Z2356⟩,⟨Z3353,(R Z7151 u58 58),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5081 u86 86) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1800,(R Z5995 u68 68),Z1800,Z1800⟩,⟨(R u116 Z2678 116),(R Z6738 u68 68),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3632,(R (R Z7271 u58 58) u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3978,(R (R Z7571 u92 92) u104 104),(R Z163 u12 12)⟩,⟨(R u88 Z1158 88),(R Z5380 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1975,(R (R Z6206 u82 82) u104 104),Z1975,Z1975⟩,⟨(R u113 Z2947 113),(R Z6906 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z360,(R (R Z4454 u48 48) u112 112),Z7708,Z360⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5613 u48 48) u112 112),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2214,(R (R Z6467 u92 92) u104 104),Z2214,Z2214⟩,⟨(R u63 Z3234 63),Z7029,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4712 u48 48) u112 112),(R Z7836 u58 58),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5801 u106 106) u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6631 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3420,(R (R Z7183 u82 82) u83 83),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z749 79),Z5129,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1831,(R Z6036 u82 82),Z1831,Z1831⟩,⟨Z2700,(R (R (R Z6767 u68 68) u83 83) u92 92),Z2700,Z2700⟩,⟨Z3670,(R Z7296 u83 83),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R (R Z7378 u83 83) u104 104),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5188 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1907,Z6096,Z1907,Z1907⟩,⟨Z2769,(R (R Z6825 u68 68) u92 92),Z2769,Z2769⟩⟩,⟨⟨Z250,(R (R Z4173 u48 48) u112 112),Z7625,Z250⟩,⟨Z1248,(R Z5436 u106 106),Z1248,Z1248⟩,⟨Z2036,(R Z6270 u83 83),Z2036,Z2036⟩,⟨(R u127 Z3049 127),(R Z6939 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4534,Z7746,(R u65 Z446 65)⟩,⟨Z1482,(R (R Z5694 u48 48) u112 112),Z1482,Z1482⟩,⟨(R (R Z2265 u12 12) u48 48),(R Z6530 u58 58),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R u127 Z3259 127),Z7080,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z691,Z4813,Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5857 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6671 u58 58),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3521,(R (R Z7229 u82 82) u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R Z7430 u92 92),(R u65 Z34 65)⟩,⟨Z1037,(R Z5337 u86 86),Z1037,Z1037⟩,⟨Z1931,Z6138,Z1931,Z1931⟩,⟨(R u127 Z2834 127),(R Z6851 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z284,(R Z4276 u86 86),(R (R Z7653 u92 92) u104 104),Z284⟩,⟨Z1289,(R (R Z5517 u48 48) u112 112),Z1289,Z1289⟩,⟨Z2109,Z6335,Z2109,Z2109⟩,⟨(R u116 Z3099 116),Z6982,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4620 u126 126),(R Z7777 u104 104),(R u76 Z496 76)⟩,⟨Z1507,(R (R Z5739 u48 48) u112 112),Z1507,Z1507⟩,⟨Z2338,Z6556,Z2338,Z2338⟩,⟨Z3318,Z7120,Z3318,Z3318⟩⟩,⟨⟨Z713,(R (R (R Z4885 u48 48) u106 106) u112 112),Z713,Z713⟩,⟨(R Z1763 u106 106),Z5947,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2572 113),(R Z6716 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3589,(R Z7251 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z7459,Z88⟩,⟨Z1085,(R (R Z5362 u86 86) u126 126),Z1085,Z1085⟩,⟨Z1957,(R Z6176 u82 82),Z1957,Z1957⟩,⟨(R u116 Z2886 116),(R (R Z6880 u58 58) u68 68),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4354 u48 48) u112 112),(R Z7683 u92 92),(R u15 Z320 15)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z5577 u48 48) u112 112),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2147,Z6428,Z2147,Z2147⟩,⟨(R u127 Z3166 127),(R Z7009 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4670 u106 106) u126 126),(R Z7817 u58 58),(R u79 Z556 79)⟩,⟨Z1532,(R (R Z5783 u48 48) u112 112),Z1532,Z1532⟩,⟨Z2366,(R Z6600 u58 58),Z2366,Z2366⟩,⟨Z3373,Z7161,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z734 15),Z5102,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1813,(R (R Z6004 u68 68) u104 104),Z1813,Z1813⟩,⟨(R u116 (R u84 Z2682 84) 116),(R (R (R Z6748 u68 68) u82 82) u83 83),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3639,(R (R Z7276 u82 82) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R Z4024 u106 106),(R Z7581 u104 104),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1181 u83 83),(R Z5388 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z1980,(R Z6216 u82 82),Z1980,Z1980⟩,⟨(R u113 Z2956 113),(R Z6911 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4466 u126 126),(R Z7716 u104 104),(R Z376 u24 24)⟩,⟨Z1398,(R (R Z5628 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2224,(R Z6476 u92 92),Z2224,Z2224⟩,⟨(R u63 Z3239 63),(R Z7036 u58 58),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4720 u48 48) u112 112) u126 126),(R Z7845 u58 58),(R u79 Z645 79)⟩,⟨Z1606,(R (R Z5812 u48 48) u112 112),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6639 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3456,(R Z7191 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z753 79),Z5139,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u116 Z1847 116),(R Z6054 u92 92),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2727 113),(R Z6782 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3690,(R (R Z7332 u83 83) u92 92),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3746,(R (R Z7387 u58 58) u83 83),(R u65 Z20 65)⟩,⟨(R Z886 u20 20),(R Z5315 u86 86),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1918,(R Z6103 u82 82),Z1918,Z1918⟩,⟨Z2778,(R Z6830 u68 68),Z2778,Z2778⟩⟩,⟨⟨Z262,Z4178,(R Z7633 u92 92),Z262⟩,⟨Z1265,(R (R Z5469 u48 48) u112 112),Z1265,Z1265⟩,⟨Z2043,(R Z6286 u83 83),Z2043,Z2043⟩,⟨(R u127 Z3057 127),(R Z6945 u58 58),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4546,(R Z7750 u104 104),(R u65 Z452 65)⟩,⟨Z1492,(R (R (R Z5704 u48 48) u112 112) u126 126),Z1492,Z1492⟩,⟨(R u76 Z2288 76),Z6539,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3264,Z7105,Z3264,Z3264⟩⟩,⟨⟨Z695,(R Z4831 u106 106),Z695,Z695⟩,⟨Z1729,(R (R Z5864 u48 48) u112 112),Z1729,Z1729⟩,⟨(R u113 Z2535 113),Z6683,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3536,(R (R Z7234 u82 82) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3832,Z7436,(R u1 Z38 1)⟩,⟨Z1063,(R Z5342 u86 86),Z1063,Z1063⟩,⟨Z1935,Z6150,Z1935,Z1935⟩,⟨(R u127 Z2847 127),(R Z6861 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4286 u86 86) u106 106),(R (R Z7660 u92 92) u104 104),(R Z294 u86 86)⟩,⟨Z1296,(R (R Z5528 u48 48) u112 112),Z1296,Z1296⟩,⟨Z2128,(R Z6346 u58 58),Z2128,Z2128⟩,⟨Z3109,Z6990,Z3109,Z3109⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4633 u48 48) u112 112),Z7787,(R Z510 u106 106)⟩,⟨Z1511,(R (R (R Z5749 u48 48) u112 112) u126 126),Z1511,Z1511⟩,⟨Z2343,(R Z6566 u58 58),Z2343,Z2343⟩,⟨Z3324,Z7124,Z3324,Z3324⟩⟩,⟨⟨Z717,(R (R Z4898 u48 48) u112 112),Z717,Z717⟩,⟨Z1786,(R (R Z5966 u68 68) u83 83),Z1786,Z1786⟩,⟨(R u49 Z2607 49),(R (R Z6724 u68 68) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3613,(R (R Z7256 u58 58) u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R (R Z7473 u58 58) u104 104),(R u1 Z104 1)⟩,⟨Z1095,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1095,Z1095⟩,⟨Z1967,(R (R Z6188 u82 82) u92 92),Z1967,Z1967⟩,⟨(R u88 Z2900 88),(R Z6889 u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z335 79),Z4402,Z7689,(R u79 Z335 79)⟩,⟨Z1350,Z5587,Z1350,Z1350⟩,⟨(R Z2157 u58 58),Z6436,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3198 u58 58),(R Z7016 u104 104),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R Z4680 u48 48) u112 112),(R Z7823 u104 104),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨(R Z1549 u126 126),(R Z5787 u126 126),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R Z2372 u48 48),Z6612,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3380,(R Z7169 u58 58),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5111 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1818,(R Z6016 u68 68),Z1818,Z1818⟩,⟨(R u116 Z2687 116),(R (R Z6753 u68 68) u82 82),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3645,(R Z7281 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4035 u48 48) u112 112),Z7595,(R u1 Z213 1)⟩,⟨(R u88 Z1216 88),(R (R Z5398 u86 86) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2015,(R Z6226 u82 82),Z2015,Z2015⟩,⟨Z3006,(R (R Z6916 u58 58) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u88 Z382 88),Z4480,Z7725,(R u88 Z382 88)⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z5648 u48 48) u112 112),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2235,(R (R Z6490 u58 58) u92 92),Z2235,Z2235⟩,⟨(R u63 Z3247 63),(R Z7043 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4764 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1630 u24 24),(R (R Z5824 u48 48) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2511 49),(R Z6648 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3465,(R Z7196 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z760 15),(R Z5147 u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z6064,Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R Z6791 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3703,(R (R Z7339 u83 83) u92 92),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R (R Z7397 u58 58) u83 83),(R u65 Z24 65)⟩,⟨Z934,(R Z5328 u86 86),Z934,Z934⟩,⟨Z1923,Z6111,Z1923,Z1923⟩,⟨(R Z2802 u86 86),(R (R Z6838 u58 58) u68 68),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z269,(R Z4259 u86 86),(R (R Z7642 u58 58) u92 92),Z269⟩,⟨Z1274,(R (R Z5503 u48 48) u112 112),Z1274,Z1274⟩,⟨(R Z2052 u48 48),(R Z6302 u92 92),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3068,(R Z6970 u58 58),Z3068,Z3068⟩⟩,⟨⟨Z478,(R (R Z4574 u48 48) u112 112),(R Z7758 u58 58),Z478⟩,⟨Z1497,Z5714,Z1497,Z1497⟩,⟨Z2304,(R Z6544 u104 104),Z2304,Z2304⟩,⟨(R u63 Z3269 63),(R Z7109 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z703,(R Z4852 u106 106),Z703,Z703⟩,⟨Z1736,(R (R (R Z5871 u48 48) u112 112) u126 126),Z1736,Z1736⟩,⟨(R u113 Z2540 113),Z6695,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3543,(R (R Z7241 u82 82) u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,Z7440,(R u1 Z42 1)⟩,⟨(R Z1071 u86 86),(R Z5350 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1939,Z6162,Z1939,Z1939⟩,⟨Z2855,(R (R Z6865 u68 68) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z298 u86 86),(R (R (R Z4299 u48 48) u86 86) u112 112),(R (R Z7667 u92 92) u104 104),(R Z298 u86 86)⟩,⟨Z1305,(R Z5541 u126 126),Z1305,Z1305⟩,⟨(R Z2134 u106 106),Z6407,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3124,(R Z6994 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),(R Z4648 u126 126),(R Z7798 u104 104),(R u15 Z531 15)⟩,⟨Z1515,Z5759,Z1515,Z1515⟩,⟨Z2348,(R Z6575 u104 104),Z2348,Z2348⟩,⟨Z3328,Z7135,Z3328,Z3328⟩⟩,⟨⟨Z721,(R Z5076 u86 86),Z721,Z721⟩,⟨Z1796,(R Z5987 u68 68),Z1796,Z1796⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6730 u58 58) u68 68),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3617,(R (R Z7264 u58 58) u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3884,Z7484,(R (R Z139 u68 68) u83 83)⟩,⟨Z1129,(R Z5374 u86 86),Z1129,Z1129⟩,⟨(R Z1971 u104 104),(R Z6194 u82 82),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2932 49),Z6899,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4418 u126 126),Z7695,(R u79 Z344 79)⟩,⟨Z1361,(R Z5601 u106 106),Z1361,Z1361⟩,⟨(R Z2162 u58 58),(R Z6452 u92 92),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3202 u58 58),(R (R Z7021 u58 58) u104 104),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R Z4708 u126 126),(R (R Z7829 u58 58) u104 104),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5797 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R (R Z2397 u106 106) u112 112) u126 126),Z6624,(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R (R Z2397 u106 106) u112 112) u126 126)⟩,⟨Z3399,(R (R Z7177 u82 82) u83 83),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5123 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1823,(R (R Z6027 u58 58) u68 68),Z1823,Z1823⟩,⟨(R u116 (R u84 Z2691 84) 116),(R (R Z6759 u68 68) u82 82),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3661,(R (R Z7286 u58 58) u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4134,(R Z7605 u104 104),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5402 u86 86) u106 106) u126 126),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2024 u104 104),(R (R Z6231 u58 58) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3015 u106 106),(R (R Z6925 u83 83) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4496,(R Z7732 u58 58),(R u1 Z414 1)⟩,⟨Z1465,(R (R Z5659 u48 48) u112 112),Z1465,Z1465⟩,⟨Z2240,Z6495,Z2240,Z2240⟩,⟨(R u127 Z3251 127),(R Z7049 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4790 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1655 u92 92),(R (R (R Z5834 u48 48) u112 112) u126 126),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2518 49),Z6654,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3493,(R (R Z7201 u58 58) u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z786 79),(R Z5158 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1894,(R Z6076 u104 104),Z1894,Z1894⟩,⟨(R u113 Z2745 113),(R (R Z6817 u58 58) u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3716,(R Z7351 u83 83),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R Z7360 u83 83),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5179 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1901,Z6087,Z1901,Z1901⟩,⟨Z2766,(R (R (R Z6822 u68 68) u92 92) u104 104),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z239 65),(R Z4164 u106 106),(R Z7616 u104 104),(R u65 Z239 65)⟩,⟨Z1236,(R (R (R (R Z5414 u48 48) u86 86) u112 112) u126 126),Z1236,Z1236⟩,⟨Z2031,(R Z6258 u83 83),Z2031,Z2031⟩,⟨(R u63 Z3025 63),Z6935,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4510 u126 126),(R Z7741 u104 104),(R u65 Z437 65)⟩,⟨Z1479,(R Z5679 u126 126),Z1479,Z1479⟩,⟨Z2250,Z6512,Z2250,Z2250⟩,⟨(R u127 Z3256 127),(R (R Z7067 u58 58) u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z688,(R Z4797 u86 86),Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z5849 u48 48) u106 106) u112 112) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),Z6667,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3505,(R (R Z7226 u58 58) u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R Z7424 u92 92),(R u65 Z30 65)⟩,⟨(R Z941 u20 20),(R (R Z5333 u86 86) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1928,Z6126,Z1928,Z1928⟩,⟨(R u63 Z2814 63),(R Z6846 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z275,(R Z4267 u86 86),(R Z7648 u92 92),Z275⟩,⟨Z1286,Z5510,Z1286,Z1286⟩,⟨Z2105,(R Z6323 u104 104),Z2105,Z2105⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6978 u92 92),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4606 u48 48) u112 112),(R Z7765 u58 58),(R u76 Z486 76)⟩,⟨Z1503,(R (R Z5728 u48 48) u112 112),Z1503,Z1503⟩,⟨Z2327,Z6551,Z2327,Z2327⟩,⟨(R u127 Z3299 127),(R (R Z7117 u58 58) u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z709,(R Z4869 u106 106),Z709,Z709⟩,⟨(R Z1760 u106 106),Z5915,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6711 u58 58),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3581,(R Z7248 u82 82),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,Z7451,(R u65 Z68 65)⟩,⟨Z1082,(R Z5357 u86 86),Z1082,Z1082⟩,⟨Z1944,(R (R Z6170 u82 82) u83 83),Z1944,Z1944⟩,⟨(R Z2883 u24 24),(R Z6876 u68 68),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4310 u86 86) u126 126),(R (R Z7677 u58 58) u92 92),(R u15 Z309 15)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z5562 u48 48) u112 112),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2141,Z6420,Z2141,Z2141⟩,⟨(R u127 Z3163 127),(R Z7002 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4659 u48 48) u106 106) u112 112),Z7808,(R u79 Z550 79)⟩,⟨Z1520,(R Z5772 u106 106),Z1520,Z1520⟩,⟨Z2357,Z6595,Z2357,Z2357⟩,⟨Z3357,(R Z7154 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1808,(R Z5998 u68 68),Z1808,Z1808⟩,⟨(R u116 Z2679 116),(R Z6739 u68 68),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3633,(R (R Z7272 u82 82) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3986 u86 86),(R Z7573 u92 92),(R Z164 u20 20)⟩,⟨(R u88 Z1159 88),(R (R Z5381 u86 86) u126 126),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z1976 u104 104),(R (R Z6207 u82 82) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6907 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z364,(R (R Z4456 u48 48) u112 112),Z7710,Z364⟩,⟨(R Z1390 u92 92),Z5614,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2217,(R Z6470 u92 92),Z2217,Z2217⟩,⟨(R u63 Z3235 63),(R Z7030 u58 58),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4714 u48 48) u112 112),(R Z7839 u58 58),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5803 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6632 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3452,(R (R Z7186 u82 82) u83 83),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5134 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1833,(R Z6038 u83 83),Z1833,Z1833⟩,⟨(R u49 Z2706 49),(R (R Z6769 u68 68) u83 83),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3683,(R Z7297 u83 83),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3742,(R (R Z7379 u83 83) u104 104),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5189 u48 48) u112 112) u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R Z6099 u58 58),Z1911,Z1911⟩,⟨Z2771,(R (R Z6827 u68 68) u92 92),Z2771,Z2771⟩⟩,⟨⟨Z255,(R (R Z4174 u48 48) u112 112),(R Z7626 u58 58),Z255⟩,⟨Z1259,(R (R Z5439 u48 48) u112 112),Z1259,Z1259⟩,⟨Z2037,(R Z6274 u83 83),Z2037,Z2037⟩,⟨(R u127 Z3050 127),Z6941,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4538 u48 48) u112 112),(R Z7747 u58 58),(R u65 Z447 65)⟩,⟨Z1483,(R (R Z5698 u48 48) u112 112),Z1483,Z1483⟩,⟨Z2276,(R Z6532 u58 58),Z2276,Z2276⟩,⟨(R u127 Z3260 127),(R Z7081 u58 58),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z692,Z4815,Z692,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5858 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),(R Z6672 u58 58),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3524,(R (R Z7230 u82 82) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3829,(R Z7432 u92 92),Z35⟩,⟨Z1038,(R (R Z5339 u86 86) u126 126),Z1038,Z1038⟩,⟨Z1932,(R Z6142 u104 104),Z1932,Z1932⟩,⟨(R u127 Z2837 127),(R Z6854 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z286,(R Z4278 u86 86),(R Z7655 u92 92),Z286⟩,⟨Z1290,Z5521,Z1290,Z1290⟩,⟨Z2121,Z6336,Z2121,Z2121⟩,⟨Z3100,(R Z6985 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u76 Z497 76),(R Z4624 u106 106),(R Z7780 u104 104),(R u76 Z497 76)⟩,⟨Z1508,(R (R Z5743 u48 48) u112 112),Z1508,Z1508⟩,⟨Z2340,Z6562,Z2340,Z2340⟩,⟨Z3319,(R Z7121 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z714,(R Z4887 u106 106),Z714,Z714⟩,⟨Z1765,(R Z5954 u68 68),Z1765,Z1765⟩,⟨(R u113 Z2573 113),(R (R Z6719 u68 68) u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3591,(R Z7252 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R Z7469 u104 104),(R u1 Z90 1)⟩,⟨Z1086,(R Z5363 u86 86),Z1086,Z1086⟩,⟨Z1958,(R Z6182 u82 82),Z1958,Z1958⟩,⟨(R u116 (R u88 Z2892 88) 116),(R (R Z6883 u58 58) u68 68),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4356 u48 48) u112 112),(R (R Z7684 u58 58) u92 92),(R u79 Z328 79)⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z5581 u48 48) u112 112),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2149,Z6430,Z2149,Z2149⟩,⟨Z3186,Z7012,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4672 u106 106) u126 126),(R Z7818 u104 104),(R u79 Z557 79)⟩,⟨Z1538,(R (R Z5784 u48 48) u112 112),Z1538,Z1538⟩,⟨Z2367,(R Z6603 u104 104),Z2367,Z2367⟩,⟨Z3375,(R Z7162 u58 58),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z735 15),Z5103,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1814,(R Z6006 u68 68),Z1814,Z1814⟩,⟨(R u116 (R u84 Z2683 84) 116),(R (R Z6749 u68 68) u82 82),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3641,(R (R (R Z7277 u58 58) u82 82) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z194,Z4030,Z7583,Z194⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5389 u86 86) u126 126),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z1989,(R Z6218 u82 82),Z1989,Z1989⟩,⟨(R u113 Z2958 113),(R Z6912 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z377 u24 24),Z4470,(R (R Z7717 u58 58) u104 104),(R Z377 u24 24)⟩,⟨Z1401,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1401,Z1401⟩,⟨Z2229,(R Z6478 u92 92),Z2229,Z2229⟩,⟨(R u63 Z3241 63),(R Z7038 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4726 u126 126),(R Z7848 u58 58),(R u79 Z646 79)⟩,⟨(R Z1627 u24 24),(R (R (R Z5813 u48 48) u112 112) u126 126),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6640 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3458,(R Z7192 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z754 79),(R Z5141 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u116 Z1852 116),Z6059,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2731 113),(R Z6783 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3696,(R (R Z7333 u83 83) u92 92),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R Z7388 u83 83),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),(R (R Z5320 u86 86) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1919,(R Z6104 u82 82),Z1919,Z1919⟩,⟨Z2782,(R (R Z6832 u68 68) u104 104),Z2782,Z2782⟩⟩,⟨⟨Z263,(R Z4186 u126 126),(R (R Z7636 u92 92) u104 104),Z263⟩,⟨Z1267,(R (R Z5484 u48 48) u112 112),Z1267,Z1267⟩,⟨Z2046,(R (R Z6290 u58 58) u83 83),Z2046,Z2046⟩,⟨(R u127 Z3061 127),Z6961,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,(R Z4550 u126 126),(R Z7752 u104 104),Z455⟩,⟨Z1494,Z5708,Z1494,Z1494⟩,⟨(R (R Z2289 u106 106) u112 112),Z6540,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3265 63),(R Z7106 u58 58),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z696,(R (R Z4834 u48 48) u112 112),Z696,Z696⟩,⟨Z1730,(R (R (R Z5865 u48 48) u112 112) u126 126),Z1730,Z1730⟩,⟨(R u113 Z2536 113),Z6684,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3538,(R (R Z7236 u82 82) u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R Z7437 u104 104),(R u1 Z39 1)⟩,⟨Z1064,(R Z5343 u86 86),Z1064,Z1064⟩,⟨Z1936,Z6154,Z1936,Z1936⟩,⟨(R u127 Z2849 127),(R (R Z6862 u58 58) u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z295,(R (R Z4288 u86 86) u106 106),(R Z7662 u92 92),Z295⟩,⟨Z1299,Z5532,Z1299,Z1299⟩,⟨(R Z2130 u106 106),(R Z6402 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u116 Z3111 116),(R Z6991 u58 58),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z512,(R (R Z4634 u48 48) u112 112),Z7789,Z512⟩,⟨Z1512,(R Z5754 u106 106),Z1512,Z1512⟩,⟨Z2344,(R Z6567 u58 58),Z2344,Z2344⟩,⟨Z3325,Z7126,Z3325,Z3325⟩⟩,⟨⟨Z718,(R (R Z4899 u48 48) u112 112),Z718,Z718⟩,⟨Z1787,(R Z5970 u68 68),Z1787,Z1787⟩,⟨(R u49 Z2609 49),(R Z6726 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3614,(R (R Z7258 u82 82) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z113,Z3881,Z7477,Z113⟩,⟨Z1096,(R Z5371 u86 86),Z1096,Z1096⟩,⟨Z1968,(R Z6190 u82 82),Z1968,Z1968⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6890,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4406 u48 48) u112 112),(R Z7690 u104 104),(R u79 Z340 79)⟩,⟨Z1355,(R Z5591 u106 106),Z1355,Z1355⟩,⟨Z2158,Z6442,Z2158,Z2158⟩,⟨(R Z3199 u58 58),(R Z7017 u104 104),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R (R Z4694 u48 48) u112 112),(R Z7825 u104 104),(R u76 (R Z613 u68 68) 76)⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z5789 u106 106),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2383,Z6615,Z2383,Z2383⟩,⟨Z3392,(R Z7172 u58 58),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z742 79),(R Z5114 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1819,(R Z6023 u68 68),Z1819,Z1819⟩,⟨(R u116 (R u84 Z2688 84) 116),(R (R Z6754 u68 68) u82 82),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3647,(R (R Z7282 u58 58) u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4036 u48 48) u112 112),(R Z7596 u58 58),(R u65 Z221 65)⟩,⟨(R u88 Z1217 88),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2016,(R Z6227 u82 82),Z2016,Z2016⟩,⟨(R (R Z3012 u106 106) u126 126),(R (R Z6920 u83 83) u92 92),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u88 Z393 88),Z4484,(R Z7726 u58 58),(R u88 Z393 88)⟩,⟨Z1447,(R (R (R Z5649 u48 48) u112 112) u126 126),Z1447,Z1447⟩,⟨Z2236,(R (R Z6491 u58 58) u92 92),Z2236,Z2236⟩,⟨(R u127 Z3248 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4785 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1631 u24 24),(R (R Z5828 u48 48) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2512 49),(R (R Z6650 u58 58) u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3488,(R Z7197 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z761 15),Z5148,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1873,Z6072,Z1873,Z1873⟩,⟨(R u113 Z2739 113),(R (R Z6792 u58 58) u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3706,(R (R (R Z7342 u58 58) u83 83) u92 92),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,Z7412,(R u65 Z25 65)⟩,⟨Z935,(R Z5329 u86 86),Z935,Z935⟩,⟨Z1924,Z6118,Z1924,Z1924⟩,⟨(R (R Z2803 u86 86) u126 126),(R Z6839 u68 68),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨Z270,(R Z4260 u86 86),(R Z7643 u92 92),Z270⟩,⟨Z1277,(R (R Z5504 u48 48) u112 112),Z1277,Z1277⟩,⟨Z2083,Z6307,Z2083,Z2083⟩,⟨Z3071,(R Z6972 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4576 u48 48) u112 112),Z7759,(R Z480 u12 12)⟩,⟨Z1499,Z5715,Z1499,Z1499⟩,⟨Z2312,Z6546,Z2312,Z2312⟩,⟨(R u63 Z3271 63),(R Z7110 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z704,(R (R Z4855 u48 48) u112 112),Z704,Z704⟩,⟨Z1737,Z5883,Z1737,Z1737⟩,⟨Z2541,Z6696,Z2541,Z2541⟩,⟨Z3553,(R Z7243 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,Z7442,(R u1 Z43 1)⟩,⟨(R Z1072 u86 86),(R Z5352 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1940,Z6163,Z1940,Z1940⟩,⟨Z2859,(R (R Z6867 u68 68) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z299 u86 86),(R (R (R Z4300 u48 48) u86 86) u112 112),(R (R Z7668 u92 92) u104 104),(R Z299 u86 86)⟩,⟨Z1320,(R (R Z5547 u48 48) u112 112),Z1320,Z1320⟩,⟨Z2135,Z6408,Z2135,Z2135⟩,⟨(R u63 Z3127 63),Z6996,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4652 u106 106),(R Z7799 u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1516,(R Z5760 u126 126),Z1516,Z1516⟩,⟨Z2353,Z6580,Z2353,Z2353⟩,⟨Z3345,(R Z7136 u58 58),Z3345,Z3345⟩⟩,⟨⟨Z722,(R Z5077 u86 86),Z722,Z722⟩,⟨Z1797,(R Z5990 u68 68),Z1797,Z1797⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z6731 u68 68) u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3618,(R Z7267 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z148,Z3885,(R Z7485 u58 58),Z148⟩,⟨Z1141,(R (R Z5375 u86 86) u106 106),Z1141,Z1141⟩,⟨(R Z1972 u104 104),(R Z6195 u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6900 u58 58),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4422,(R Z7696 u58 58),(R u79 Z346 79)⟩,⟨Z1364,(R (R Z5604 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2191,(R Z6454 u92 92),Z2191,Z2191⟩,⟨(R Z3203 u58 58),Z7023,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R Z4709 u48 48) u112 112),(R (R Z7832 u58 58) u104 104),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5798 u48 48) u106 106) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2399 u106 106) u126 126),(R Z6627 u58 58),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3412,(R (R Z7178 u82 82) u83 83),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z746 79),Z5125,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1825,(R (R Z6028 u58 58) u68 68),Z1825,Z1825⟩,⟨(R u116 (R u84 Z2692 84) 116),(R (R Z6760 u68 68) u82 82),(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3663,(R Z7288 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4142,(R Z7611 u58 58),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2025 u104 104),(R (R Z6232 u58 58) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z6927 u83 83),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4498 u48 48) u112 112),(R Z7734 u104 104),(R u1 Z415 1)⟩,⟨Z1468,(R Z5662 u126 126),Z1468,Z1468⟩,⟨Z2241,Z6504,Z2241,Z2241⟩,⟨(R u127 Z3252 127),(R Z7051 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z669,(R Z4791 u86 86),Z669,Z669⟩,⟨Z1659,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1659,Z1659⟩,⟨(R u49 Z2524 49),Z6656,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,(R Z7217 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5161 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1896,Z6078,Z1896,Z1896⟩,⟨Z2750,(R (R Z6818 u68 68) u92 92),Z2750,Z2750⟩,⟨Z3719,(R (R Z7352 u58 58) u83 83),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33507 ok33507)
