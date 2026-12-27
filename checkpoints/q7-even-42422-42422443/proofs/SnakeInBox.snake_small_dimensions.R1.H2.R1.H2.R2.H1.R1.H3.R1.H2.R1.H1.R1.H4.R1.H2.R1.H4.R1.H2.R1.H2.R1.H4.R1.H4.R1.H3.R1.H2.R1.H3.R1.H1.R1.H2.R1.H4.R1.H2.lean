import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s11526 : Store4 := (node (node (node (node (node (lf 155655) (lf 62128917192783) (lf 3326217) (lf 981902372551442516)) (node (lf 990895282853224602) (lf 51133398294605) (lf 3309929) (lf 122608834625604)) (node (lf 11745452199) (lf 7181262891) (lf 918844285615964188) (lf 101160438923276)) (node (lf 516151) (lf 113643749955258445950812216) (lf 102260219002924) (lf 9002839868166017318962))) (node (node (lf 42333143965709) (lf 133055538446547) (lf 3457327) (lf 134155384815624)) (node (lf 1826971) (lf 778327) (lf 85766403620892) (lf 1099000918718709842)) (node (lf 16443187379) (lf 16175194319) (lf 112155286667304) (lf 990902974870536204)) (node (lf 1459212463857246274) (lf 2056379) (lf 1008919572671741996) (lf 990893079265935416))) (node (node (lf 10035389081661512728588) (lf 135804250415303) (lf 3195205) (lf 14965833748)) (node (lf 15100813469) (lf 876645) (lf 1008916277358231568) (lf 134148203380744)) (node (lf 66524816023593) (lf 7852679251) (lf 927847081589604392) (lf 1098976173398310932)) (node (lf 50033081294923) (lf 115457138689183988937637950) (lf 9150449853951027707962) (lf 120952453726276))) (node (node (lf 14496825494) (lf 16711885001) (lf 3490135) (lf 1004418176765280294)) (node (lf 15436529831) (lf 15638257863) (lf 927827290380140572) (lf 91262015406092)) (node (lf 9224227824150620029082) (lf 8121147479) (lf 136347495596072) (lf 1044956066809085972)) (node (lf 51132727140365) (lf 2105593) (lf 1008918480139583564) (lf 51132727140365)))) (node (node (node (lf 2617319431) (lf 53331750395921) (lf 3457297) (lf 1080987063388209236)) (node (lf 270359) (lf 53332555767837) (lf 3506545) (lf 127558314950724)) (node (lf 16174817455) (lf 15772246187) (lf 8265060165114212745244) (lf 1098979471933243404)) (node (lf 1564855) (lf 141303956283577) (lf 105558753935404) (lf 1098976173398556722))) (node (node (lf 9887797121270329483274) (lf 64327135158341) (lf 3473719) (lf 122607492284428)) (node (lf 1564815) (lf 1827031) (lf 900805697044971536) (lf 1342275592)) (node (lf 2007225) (lf 16040911055) (lf 123151745122344) (lf 127550328799244)) (node (lf 1630279) (lf 2056413) (lf 1117010363385823276) (lf 945859281344299068))) (node (node (lf 5570207763) (lf 1777753) (lf 3162439) (lf 122610311200788)) (node (lf 12953329809) (lf 1990887) (lf 85764860084252) (lf 1098976173398310920)) (node (lf 136902151184567) (lf 16443662547) (lf 112163608428584) (lf 103359462211604)) (node (lf 128656686547147) (lf 2056439) (lf 918836584202731578) (lf 1098999263142838340))) (node (node (lf 3959660571) (lf 51133398212635) (lf 3318163) (lf 1004400584847409194)) (node (lf 57728185999369) (lf 16577781959) (lf 1008892084880769052) (lf 4563566604)) (node (lf 35738222026781) (lf 16712130775) (lf 1117012562409111592) (lf 6936804525309719674918)) (node (lf 14832738507) (lf 17249018097) (lf 117661166649428) (lf 14832738507)))) (node (node (node (lf 1188972292932182022) (lf 47834460741651) (lf 3277077) (lf 14965374984)) (node (lf 1319067) (lf 14832853149) (lf 3375481) (lf 1099000917913403462)) (node (lf 16107700398) (lf 1957999) (lf 1008892084881096732) (lf 111055641018380)) (node (lf 11806492703664705601568) (lf 9445854497302812360920) (lf 1116998268757737516) (lf 7305757431078695960632))) (node (node (lf 3154255887) (lf 51132995510293) (lf 3350935) (lf 122609103093772)) (node (lf 4362346525) (lf 106389051217826615441096736) (lf 918813493921382416) (lf 5368807432)) (node (lf 93696104730989123407757334) (lf 1657395039200723048) (lf 1116988373152940072) (lf 91264028819476)) (node (lf 127008023060679) (lf 2105533) (lf 981880382318870574) (lf 8117477222917199183932))) (node (node (lf 151738242007061) (lf 66526963769429) (lf 3391821) (lf 860280998456541222)) (node (lf 352291) (lf 7047258181) (lf 1008892084880736284) (lf 1044936275599491080)) (node (lf 2039993) (lf 16846315699) (lf 119860189937704) (lf 120952453627924)) (node (lf 44535388921925) (lf 2023615) (lf 109964048367680) (lf 972892974139195472))) (node (node (lf 14698127515) (lf 121510733439179) (lf 3473761) (lf 1004418177570586674)) (node (lf 90068884532266470469812234) (lf 1908841) (lf 900822190524940316) (lf 828753594659684364)) (node (lf 12685107357) (lf 16577781975) (lf 109962840096812) (lf 8117414160427787976742)) (node (lf 100949364644900102929465358) (lf 17248821441) (lf 1117010368754810966) (lf 100949364644900102929465358)))) (node (node (node (lf 5033271307) (lf 133055538446547) (lf 3162407) (lf 122608163454984)) (node (lf 1826977) (lf 1008927827197264028) (lf 3416479) (lf 122610311200848)) (node (lf 11289920813158002606098) (lf 7584210991) (lf 100059182366760) (lf 120952453627916)) (node (lf 565315) (lf 8255135803) (lf 117661166649388) (lf 909828284765208632))) (node (node (lf 13892722831) (lf 65426781003847) (lf 3506497) (lf 134155384815628)) (node (lf 6510092321) (lf 9445746397716005191840) (lf 900822189719633936) (lf 4563566600)) (node (lf 1515577) (lf 16175194345) (lf 1008908577555300392) (lf 93463857414164)) (node (lf 127557845983430) (lf 1153058959936684220) (lf 1117002670965456950) (lf 111056043720772))) (node (node (lf 1761431) (lf 14564384969) (lf 3490127) (lf 860290894061338662)) (node (lf 88859811084653856798556166) (lf 7047274535) (lf 837755296490553372) (lf 1098981670956531720)) (node (lf 94905178124558541550600218) (lf 13724918087124272316500) (lf 1117004865827602472) (lf 127550328799252)) (node (lf 42336231399437) (lf 8658034753) (lf 1008911876090396736) (lf 42336231399437))) (node (node (lf 51129237020685) (lf 1810525) (lf 3162467) (lf 122608163520572)) (node (lf 33538124898317) (lf 136905372803273) (lf 900825489059872796) (lf 1098976173398310924)) (node (lf 12953559197) (lf 2039929) (lf 109963377033260) (lf 1098969576328691750)) (node (lf 1071978770998018190) (lf 3285391) (lf 1008918473160163404) (lf 1071978770998018190))))) (node (node (node (node (lf 9518817198302440800262) (lf 53331750412305) (lf 3178765) (lf 1008923970718318676)) (node (lf 120958896808090) (lf 51133398294557) (lf 3285391) (lf 122609103093828)) (node (lf 11745452175) (lf 1958123) (lf 109961632448540) (lf 945857082320945164)) (node (lf 516143) (lf 136905775554745) (lf 1008908577555300396) (lf 8560136024794692288562))) (node (node (lf 42334217707533) (lf 51132995625029) (lf 3162419) (lf 14965440524)) (node (lf 1237135) (lf 778319) (lf 136347495235619) (lf 1044957723861254236)) (node (lf 1548467) (lf 16175194287) (lf 5637505064) (lf 115454224498700)) (node (lf 1459221259950268482) (lf 16846315707) (lf 123151745450028) (lf 1044936275599687736))) (node (node (lf 10035389081661512728584) (lf 135804116164759) (lf 3260741) (lf 122608834625556)) (node (lf 1319057) (lf 942183) (lf 1080973871396290576) (lf 828753594659684360)) (node (lf 12953526455) (lf 7852679219) (lf 105558753935400) (lf 846777889042399252)) (node (lf 50032947060747) (lf 2105591) (lf 918844287629230138) (lf 990907372917112900))) (node (node (lf 118759605141654) (lf 1117015867454570696) (lf 3359067) (lf 1004423674323501094)) (node (lf 31338833174537) (lf 15638257831) (lf 85767544471580) (lf 93461307097100)) (node (lf 9224227824150619963546) (lf 7986667575) (lf 1008923970718318632) (lf 1098999263142838292)) (node (lf 51132458639373) (lf 2105585) (lf 1080976074177642572) (lf 51132458639373)))) (node (node (node (lf 4764803079) (lf 62127843418129) (lf 3490065) (lf 122606687084582)) (node (lf 270351) (lf 53332555702301) (lf 3539313) (lf 134155384815684)) (node (lf 16174669969) (lf 1974507) (lf 927827290783072284) (lf 103358656905228)) (node (lf 1564847) (lf 141303956185305) (lf 963875879145439276) (lf 9003001997752602951730))) (node (node (lf 9887797121271134789642) (lf 46734814781461) (lf 3506487) (lf 122607894986764)) (node (lf 1826959) (lf 1827023) (lf 7600761199080276983824) (lf 91262015340552)) (node (lf 2007229) (lf 16040911023) (lf 136347495268392) (lf 1098993765584617484)) (node (lf 12027736546106338197510) (lf 2056381) (lf 1117012562409111596) (lf 990895278289092668))) (node (node (lf 1243039678521843730) (lf 53332287348821) (lf 3211591) (lf 127558314950676)) (node (lf 15100813457) (lf 1990891) (lf 109961632088092) (lf 846777889042399240)) (node (lf 16711622839) (lf 16577880275) (lf 113263120072744) (lf 1044938474622779412)) (node (lf 128657491853515) (lf 2056415) (lf 981886979388637242) (lf 1099005860212703300))) (node (node (lf 6107144219) (lf 104576584825608357357961242) (lf 3375457) (lf 1004413778987139114)) (node (lf 1400875) (lf 16577781927) (lf 1080949679992438812) (lf 115454224007180)) (node (lf 33539064438813) (lf 16712130743) (lf 1117015860944044072) (lf 828753596270444582)) (node (lf 14765629642) (lf 17249018081) (lf 123158724870228) (lf 14765629642)))) (node (node (node (lf 145138219294726) (lf 63228026183699) (lf 3326229) (lf 14965440520)) (node (lf 1319063) (lf 15101305037) (lf 3449251) (lf 122609103142986)) (node (lf 16107552912) (lf 7584211051) (lf 1080949679992766492) (lf 5369266188)) (node (lf 11806492703664705568800) (lf 9445854497302812360888) (lf 112163608428588) (lf 7453331383668640809016))) (node (node (lf 5301739535) (lf 64327672045589) (lf 3375425) (lf 122609640030220)) (node (lf 6509830173) (lf 106390194929471084095537184) (lf 79170474672144) (lf 127550328242184)) (node (lf 135802102669479) (lf 1657386792662138960) (lf 109963377033256) (lf 945847186716147732)) (node (lf 127008023109831) (lf 2007261) (lf 1008901980485746734) (lf 990895278289190972))) (node (node (lf 5838659603) (lf 123709622509769) (lf 3359055) (lf 860285396503117862)) (node (lf 417827) (lf 7852564549) (lf 1116978477548240924) (lf 103358656905224)) (node (lf 16711688377) (lf 16309182643) (lf 123158724870184) (lf 127550328700948)) (node (lf 51132727140427) (lf 1958111) (lf 1117002671636545600) (lf 990910671452045392))) (node (node (lf 14698373275) (lf 121510733373595) (lf 3490145) (lf 1004423675128807474)) (node (lf 128655344124075) (lf 66528037642281) (lf 837755298235498524) (lf 846767993437601804)) (node (lf 1548475) (lf 16577781943) (lf 1008901980485435436) (lf 8560136018197622521894)) (node (lf 100949364644900102929432590) (lf 3162371) (lf 1080987069293920352) (lf 100949364644900102929432590)))) (node (node (node (lf 5033517067) (lf 14631485651) (lf 3162411) (lf 14965833736)) (node (lf 1269911) (lf 1826911) (lf 3359103) (lf 127558314950736)) (node (lf 11289920815357025861650) (lf 7449731119) (lf 102258474057768) (lf 134148203773964)) (node (lf 581699) (lf 2056435) (lf 119860189937708) (lf 101160439021624))) (node (node (lf 13892968591) (lf 103367511432038939215151126) (lf 3522881) (lf 105014500835348)) (node (lf 1319069) (lf 1153045214564941984) (lf 900825488254566416) (lf 5368872968)) (node (lf 35737953558569) (lf 1974511) (lf 1116994970222805032) (lf 1044928579017981972)) (node (lf 14497161414) (lf 1056891) (lf 900825491073138746) (lf 972888576092618820))) (node (node (lf 14429905047) (lf 16711885015) (lf 3162451) (lf 1004406082137194534)) (node (lf 12215238823) (lf 6912794663) (lf 864776894657429532) (lf 115454224400392)) (node (lf 103916399583387) (lf 1675403390463279188) (lf 1117005965339246632) (lf 134148203872276)) (node (lf 51132458688525) (lf 8657969249) (lf 927853686846767180) (lf 51132458688525))) (node (node (lf 103364831715482) (lf 53332555817045) (lf 3178857) (lf 1004411581171810364)) (node (lf 1433647) (lf 136355549880550) (lf 864776895999770652) (lf 846777889042399244)) (node (lf 1548445) (lf 66528440393833) (lf 1008906378532012076) (lf 9002956955159259398182)) (node (lf 53331750412365) (lf 3178761) (lf 8265123241897275113548) (lf 53331750412365))))) (node (node (node (node (lf 1006706695) (lf 62127843434513) (lf 3326221) (lf 1008926169741606996)) (node (lf 120958896832669) (lf 51133398229021) (lf 3375473) (lf 14965932100)) (node (lf 8781505959233624260750) (lf 1925323) (lf 918820091528314908) (lf 990893079265738764)) (node (lf 1581247) (lf 136905775456473) (lf 1116994970222805036) (lf 9002857882564526833714))) (node (node (lf 42334217805837) (lf 64327672045651) (lf 3359031) (lf 105014500835340)) (node (lf 1564823) (lf 1843423) (lf 702640709391581200) (lf 1099000919389798492)) (node (lf 2007219) (lf 16040943823) (lf 117653515894824) (lf 118753162035212)) (node (lf 1459221260487139394) (lf 16846119099) (lf 136347495596076) (lf 909830483788464188))) (node (node (lf 10738606222) (lf 9076798002144061571222) (lf 3293509) (lf 122609103093780)) (node (lf 1581217) (lf 106994141370981130044981282) (lf 1117002668415320080) (lf 846767993437601800)) (node (lf 1515703) (lf 16577896691) (lf 981890277923356712) (lf 1098979471933243412)) (node (lf 99740291179273090748661770) (lf 2105583) (lf 1080973874214862906) (lf 1044950569250865220))) (node (node (lf 14497022102) (lf 51133398278219) (lf 3391835) (lf 1098983323579875366)) (node (lf 57728185999399) (lf 16040911047) (lf 963856087935975452) (lf 97859890479116)) (node (lf 1548349) (lf 16712130803) (lf 1117010363385823272) (lf 1099005860212703252)) (node (lf 12249052440094493458444) (lf 2105569) (lf 1008919579651211342) (lf 12249052440094493458444)))) (node (node (node (lf 4765048839) (lf 62128917192721) (lf 3522833) (lf 122608834625599)) (node (lf 221199) (lf 51132995575837) (lf 3277173) (lf 1004418178912763974)) (node (lf 16174817425) (lf 1974477) (lf 963856087936303132) (lf 1044938474622779404)) (node (lf 11806492703664705601592) (lf 141303956054201) (lf 981890277923356716) (lf 9003056040948131495986))) (node (node (lf 1171471) (lf 64327135158293) (lf 3359035) (lf 14965833740)) (node (lf 8191210140627507527822) (lf 1843297) (lf 79167790317584) (lf 101158827950088)) (node (lf 134153036562610) (lf 16040714415) (lf 109962840096808) (lf 765703198936973332)) (node (lf 118211393167559) (lf 2105589) (lf 1117015860944044076) (lf 1044938474622844988))) (node (node (lf 151738241949714) (lf 66526426882133) (lf 3162443) (lf 134153237331988)) (node (lf 15101075617) (lf 16242262246) (lf 918820090991149084) (lf 101159633616904)) (node (lf 1581241) (lf 16577880243) (lf 13422460968) (lf 1098981670956531732)) (node (lf 128657491869899) (lf 2023663) (lf 1008908577555513402) (lf 972888576092667978))) (node (node (lf 6107389979) (lf 104576584825608357357895706) (lf 3408225) (lf 1004423674591936554)) (node (lf 32438747504683) (lf 15503777959) (lf 1116978477548273692) (lf 127550328307724)) (node (lf 35738221912093) (lf 16577880279) (lf 1117024657037197352) (lf 846767993974652966)) (node (lf 44535523139655) (lf 17249018049) (lf 136352864600148) (lf 44535523139655)))) (node (node (node (lf 145138219352073) (lf 102158438002440724053245970) (lf 3440927) (lf 122606686879752)) (node (lf 1319055) (lf 15101304989) (lf 3187075) (lf 1004423676739420234)) (node (lf 16107700368) (lf 7584211047) (lf 1116978477548601372) (lf 115454224400396)) (node (lf 12953559225) (lf 9445854497302812229816) (lf 113263120072748) (lf 846777890384609336))) (node (node (lf 5301985295) (lf 64327135043605) (lf 3408193) (lf 122610311200780)) (node (lf 4362346513) (lf 106390194929471084095471648) (lf 1116971880478474256) (lf 93461307097096)) (node (lf 9076653869361651925142) (lf 1657395039200723024) (lf 1008906378532012072) (lf 1098969576328445972)) (node (lf 126458200129735) (lf 2007229) (lf 900825490804703286) (lf 8560280145480326545468))) (node (node (lf 5838921751) (lf 15101272279) (lf 3408207) (lf 1004400584578973734)) (node (lf 1368103) (lf 1892455) (lf 783712100156801052) (lf 990895278289027080)) (node (lf 33539064487979) (lf 2007157) (lf 136352864600104) (lf 134148203773972)) (node (lf 44535388921869) (lf 9445859000902036996286) (lf 918839882737614912) (lf 9003002015344788996178))) (node (node (lf 1286173) (lf 9224371956933029675162) (lf 3514795) (lf 1044957721042681906)) (node (lf 15704899755) (lf 13282160193960349040680) (lf 8264979100320919928860) (lf 1044926379994693644)) (node (lf 12685107357) (lf 16577650871) (lf 1116988373152940076) (lf 9002857875967457067046)) (node (lf 1071978770998051014) (lf 3187075) (lf 1117015866312949856) (lf 1071978770998051014)))) (node (node (node (lf 24740957888523) (lf 16242098387) (lf 3359023) (lf 122608834625544)) (node (lf 1269903) (lf 794719) (lf 3383707) (lf 1004423677276291154)) (node (lf 12550856883) (lf 16175194347) (lf 105557411594280) (lf 111056043720716)) (node (lf 614467) (lf 2056427) (lf 123158724870188) (lf 990893079265837112))) (node (node (lf 1187857) (lf 103367511432038939215052822) (lf 3547567) (lf 122606686879764)) (node (lf 10805813393) (lf 1153045214564909216) (lf 918844284810657808) (lf 115454224007176)) (node (lf 66524816023607) (lf 1974505) (lf 109964048203816) (lf 1098971775351734292)) (node (lf 15570903238) (lf 1056879) (lf 864793388674187322) (lf 990902974870536260))) (node (node (lf 14564139169) (lf 15101272265) (lf 3408215) (lf 105014501081126)) (node (lf 126456052433063) (lf 16040927463) (lf 109961632120860) (lf 134148203773960)) (node (lf 7010609527555859234970) (lf 16712114419) (lf 119852807913512) (lf 990907372917112852)) (node (lf 51132727140421) (lf 8657969217) (lf 112163608494156) (lf 51132727140421))) (node (node (lf 120957017759898) (lf 53332555817037) (lf 3211625) (lf 1004423675799896124)) (node (lf 11142328850567594852366) (lf 131957033582792) (lf 8265006121918684200988) (lf 101159633616908)) (node (lf 532543) (lf 66528306077785) (lf 1116992771199516716) (lf 9002812842170206535722)) (node (lf 62127843434573) (lf 3211529) (lf 981897974504915022) (lf 62127843434573))))) (node (node (node (node (lf 1543577607) (lf 62128917192781) (lf 3375377) (lf 1080983764853276756)) (node (lf 270363) (lf 53332555767885) (lf 3482023) (lf 122610311200836)) (node (lf 12953444497) (lf 1925291) (lf 8043699236229295472668) (lf 1044936275599491084)) (node (lf 1564859) (lf 136905775325369) (lf 109964048203820) (lf 1098976173398458418))) (node (node (lf 9887797112474236461066) (lf 51132995624981) (lf 3424567) (lf 122606686879756)) (node (lf 1826967) (lf 1827035) (lf 702640709660016656) (lf 1099005867393450088)) (node (lf 1548473) (lf 16040943791) (lf 119852807585832) (lf 120952453726220)) (node (lf 11953940565911115702338) (lf 2056437) (lf 1008923970718318636) (lf 103359462277180))) (node (node (lf 3422724115) (lf 9076798002144061472918) (lf 3342661) (lf 14965932052)) (node (lf 1843361) (lf 1925351) (lf 981863889644453904) (lf 846774590507466760)) (node (lf 16711622839) (lf 16846332147) (lf 1116998268757737512) (lf 103358656905236)) (node (lf 1053962173398221003) (lf 2105567) (lf 1117002671233892410) (lf 1098993765584617540))) (node (node (lf 14497022112) (lf 67626206978123) (lf 3490139) (lf 1099000915765919782)) (node (lf 57727112241161) (lf 16040911015) (lf 981870486713892892) (lf 103358119706636)) (node (lf 35738222026797) (lf 16712130791) (lf 1008926169741606952) (lf 6936777503711955402790)) (node (lf 12249052440094493409292) (lf 2105537) (lf 1080977173689270350) (lf 12249052440094493409292)))) (node (node (node (lf 145136608681990) (lf 50033618231379) (lf 3178773) (lf 122609103093823)) (node (lf 86441664369572614215221262) (lf 15101305051) (lf 3309941) (lf 1004423676470984774)) (node (lf 12886327440) (lf 16108044492) (lf 981870486714220572) (lf 1098981670956531724)) (node (lf 96718788228421268288241696) (lf 136904835801273) (lf 1008911876090232876) (lf 846777889579302968))) (node (node (lf 1140973575) (lf 64327672045637) (lf 3391803) (lf 122608834625548)) (node (lf 2214830097) (lf 106390194929471084095537232) (lf 109960826781712) (lf 103358119641096)) (node (lf 1499191) (lf 1974385) (lf 927837185984806952) (lf 846767993437601812)) (node (lf 127007486189767) (lf 2105565) (lf 918844286823923758) (lf 909830484191166524))) (node (node (lf 1243039678521843730) (lf 66526963769431) (lf 3195211) (lf 134155384815636)) (node (lf 319523) (lf 7852597349) (lf 85767544438812) (lf 101160438923272)) (node (lf 16711688377) (lf 16846315731) (lf 117661166649384) (lf 115454224400404)) (node (lf 1679437) (lf 2023647) (lf 918844288031883328) (lf 990902974870585418))) (node (node (lf 12550643867) (lf 104576584825607806998102042) (lf 3440993) (lf 1004411580500721714)) (node (lf 90068884478223274941366282) (lf 9076870068535266164902) (lf 819740899725983772) (lf 134148203380748)) (node (lf 12953559227) (lf 16577880247) (lf 864786790262095916) (lf 7748479278952925855782)) (node (lf 43435743043599) (lf 17248952545) (lf 1008923977697722454) (lf 43435743043599)))) (node (node (node (lf 2885787659) (lf 102158438020455122562727954) (lf 3490079) (lf 122607492284424)) (node (lf 1564833) (lf 14832738461) (lf 3219847) (lf 1044957722653294666)) (node (lf 1466419) (lf 7584211023) (lf 8265123215508996046876) (lf 118753161936908)) (node (lf 9445602264933595545760) (lf 9445854497302006923448) (lf 13422460972) (lf 8560136028093227171896))) (node (node (lf 11745239183) (lf 48934106488855) (lf 3440961) (lf 127558314950668)) (node (lf 6509830161) (lf 106390194929471083827036192) (lf 109960826814480) (lf 103358119706632)) (node (lf 9076653869361651826838) (lf 1657395039200673872) (lf 109963645501480) (lf 846770192460890132)) (node (lf 126458200178887) (lf 1810621) (lf 918844287360794678) (lf 9003056046445689634876))) (node (node (lf 1499287) (lf 136903762043081) (lf 3457359) (lf 1004403883113906214)) (node (lf 30239724216359) (lf 7047274567) (lf 819740897712635932) (lf 1044938474622779400)) (node (lf 94905178124558541550665754) (lf 13724918087124272316500) (lf 112155823800360) (lf 1098989367538040852)) (node (lf 51132458688581) (lf 8658034785) (lf 981890277923520576) (lf 9003056058540317540434))) (node (node (lf 33537050976269) (lf 9224371956933029609626) (lf 3539297) (lf 1004411580903374904)) (node (lf 15704998059) (lf 13282196222757368004648) (lf 9150422815860589019164) (lf 846774590507466764)) (node (lf 1581245) (lf 9150697582724241866934) (lf 864791188308672556) (lf 945847186716393510)) (node (lf 1071978770998050958) (lf 3219847) (lf 981896874993287244) (lf 1071978770998050958)))) (node (node (node (lf 24740957921293) (lf 16242131155) (lf 3408175) (lf 122610311200776)) (node (lf 1564827) (lf 778331) (lf 85764860043292) (lf 1044957723190165586)) (node (lf 1515699) (lf 16175194343) (lf 13422133288) (lf 972888576092618764)) (node (lf 680003) (lf 2056411) (lf 136352864600108) (lf 909828285167910968))) (node (node (lf 44531361882121) (lf 119311441748167) (lf 3178821) (lf 122606955347988)) (node (lf 12953329821) (lf 843877) (lf 927851484065415184) (lf 127550328307720)) (node (lf 66524279136297) (lf 2105585) (lf 918839882200645672) (lf 97861903990804)) (node (lf 15571026121) (lf 1007727) (lf 8265006138411358617658) (lf 118753162035268))) (node (node (lf 12349341846) (lf 16711950553) (lf 3424599) (lf 122606687125542)) (node (lf 15436464295) (lf 16577798375) (lf 918820090991181852) (lf 1098993765584617480)) (node (lf 9224227824150620029098) (lf 2040053) (lf 123151745450024) (lf 1098993765584617492)) (node (lf 44535388872717) (lf 8657838145) (lf 981896882375311436) (lf 44535388872717))) (node (node (lf 990895282853224602) (lf 53332555816989) (lf 3260777) (lf 1044957721713770556)) (node (lf 11142328850567594819598) (lf 136355549880520) (lf 9150449837458353291292) (lf 909828284765110284)) (node (lf 516155) (lf 66528306077753) (lf 109963645501484) (lf 6936804527508742930474)) (node (lf 44535523155985) (lf 3293449) (lf 1008919572671791182) (lf 44535523155985))))))
set_option maxRecDepth 524288 in
private def p11526 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x33a1ffc01107fe0bd2225c44b0339029605286258312062c06d45e586be0e4a138c271043112fe11a877888c3005c01441ff82aa15fa08dc4bf0bca07fc26040f385f20e42052c0f3014a025c02f40f3824e04a408f86590cca194c31d86250cba01dc1a180470fd2103c211811b02aa19440c3818b01e5102e23080d886a30b5c19540b5816a102a1a6c351069920c61f784648197032c15e41f1816e00cc0f882b6810302f4040427580e60e9413a429387ca0a4a0c9c0cd032520be13e81c103f61f3a40cc0b70406206206cc36300aa0362044c089047505c6037817100f511e60c3806f015910d6196803b03f106460ac8435032101b605c80ed02ce0e640368479105b056421ac42f08691fee18380f482eb05d43fd480b817211e225fc1fb041212fa22bc3c1101507c60f8845708e1091e2448334826b01641234117822e04d2415c02910531014223482787ee11021d1c1870745018e02b8062904b02ec03f4823861a0452410c27907ca0cda149c29305752066019804081830f94060445588b61152405c48506691fee03788068fef0db41ea43a3874605841a6c34d07a91fb6018804081e70c1c0794475817211d224cc3dd09311276051805e893700d40f9440b8322102c0204499890e119c19a449587de1032249c07104ed123618b81f0891702740224337818e0aea199c337077a0cca243c0b109070f740c8440b881610e2060c295018111e61ef819088eb0f7c0c887eb0261119e21d848a88cb032c15d40c181820aea231c131087b11cc24440ff863603fa206c25d018e0e2a1acc041066a103424542b5864207e2151c2d306b10a7e0d68246808700cc021426d8312202a007c199001d08561eb87fa82fb05f43f641c5853e20620c9c2a50fed060e14f826c830305f40c940fd830603f2077c0d101dd04c614e82b481b3060409840cf819e036207fc18301fd06760ce81c48237034c08d418f82fa063a0c6c17d0319068e0cc81a28357067c10a419b833606aa0f8c2a303e110ee21e843a881b10f4206408f88ea023a22cc47508b110c623a8466881711d4205440588621012200c4310801115e24384568843121c210445f8926117a22dc49908c9114624c8450885f126421743c1893a0f02229c49d08c510b624e8452884b12742164417893a109220ac48309190b1624a82c48007125400143f3892a116a1e0c49b07810b1623c82c4811f105c04742a1882a023a001c3f30005055e0bf815682b305fc0ac426f853e09ba135c29f04d508ee150823a847b0a8411e41f3854607ca10bc19f042d0abe14e82ae85630a7415842b381720aca0afc18702bd1d0e1538742857b0a9415e4469830a11a2240c187090120260a688088feb02dc3fa408587be02123eec3530441069e0cc81a68eef0a443ee4105831604120fac2ab03e907e615581f8826f062409b415d830e0572123c2a9048d09161548244826b062409a4197830a065a13ac2a704e909de153827685770a9415d414b82961dda02dc18900b5123e024858488c310ac222c47508c1109e249842686b30d640d28445091d1de602385848e631cc43bc4103820603d240fc30b0599207617681b6834b06640d2477783120dac02b813485670a741ef82b28e670e7c14883b88e631cc439982350eed1cc611682290e61206e17180e08f8708b43e147c5846a08b43e2481980da0e64107826a902f030c02f415f8742057a15bc29d056d1f5614e80b305120aca3e4c2e305f51dee3b187c904561f522c2c199009a1ffc0d244ff86a6087227bc58509fe13dc0b384ec8ef31cd43bd822b0ef1170618482cc8b0b17042c881690b090ae6152825d018e0f9415c4161830e058240ac0910136017a409c099014e017a408c2a705520862407c2eb05ce0f5208cc0d30231203605d805e8b8305ac0b685c089030e840b0446987ce065a1ffc48108d20ffa405c057026d20260c280c502ee065a0b1c18702c5201e0c383a102c5200e18480f681e3200c078432b85a20bda193c32b064e0b320d0c199034103c6068801701e10af61f782bc8a0312f4280801f0b25201616881a48f7b07840ef81d50f79200e20d8402888b11a422248018332078c03c81a70fd21ffe22384138862104a3fec2ed01c11fee12882b28ff306141f880cd032d1fde1f882ba8feb0a741ed820d05691fce082803b0391108e24a842280cf00e4022406580ca024c033400f8346003c1fec3fd088102160be80848fe300ec0db47ef8866107624e841c873b025c054804487370e741cd82cc84db01ac13641f7855600ec0fb47ed853a02e404282b50fd710e4239c47508e5021605c81928107020c04880848fd308d4023804e892f030c02243fd892e0ff23f3c03d02250fe61d083d486eb03ec01e832f02250d6e1fc848d06b5016e1ba805b0269069e1698235034d1f9611687e38092013a208c48308211d0e1cf827487170a9415e4385870a0e2c1ea447d86120722227c44f0e9a04a43a1444f8256049c3a241238256048c3a041f7865a07da226c057028a017a224c49508990fd61fa84488837125420d444b8896113a1fbc3f708f9112e1fb844a8833125420c47e185b20bda3efc4710813121c20447dd873e01c413a419182fa06423edc5e1041a12f23ecc5f30412130a0fec20703fa17920c7c0b9031d) (ReplayFast.packedGroup 6 0xd741c940a3835a0a7c05181f8817b02f41a083b700f900e601c80bd0089064617483d48117022c3e2827280bf015c02f415986920862045c5850f95021e0b380ed07ba0c6404380fd011602340c84087883e1074217843302b2021c241425f818e097c1f5838a82c70e840b14277873e09da176c31b0935084e1cf837a81bf0bb406f419f833e084a278c5d709f217d412585f0827f13c42dc813f028216d22dcc5b90276174a16ec33905b917760f181dd0e0113e62eb825109f1175e2f585ed049e17a22dfc7250f9a07643df45bb8bb213ec13f85d68b6f075c38e4593850a0a2c302422d845a1c522c2c7d704561d922c1c0c300c1125e19d849685cf0b9c06e446387b6118c19a44f18a7a155409e853289971acc07286aa88ef11dc278448f8a7a147c0b684ca887b10f42414467891e178a21ec467087916062c484e302d2160224bc2df092d0326064817708d1125e0888037092d15fe0a0813f0aed155e024822b0b0913f627e86b90d7a08a436044fd89fa08d411586de89fb1b7411686da89f309342f741fd83fa17821cac151072913d63d1876b01ce1b3a0fdc1fb0bcd0f9e2db85dd07ce16ba00ac01503450d4e1a9821e89e313c427e4493892613e42c3816b0b7513c62df816b0b1d12f613f85f68927124c0b681690afd124e26e816709e1058e0b9816283fb07f42f944918eba08a43a8448f8402176a21ec3dd06690cce21e833288ff02e41ef82b70fd6202a23bc47709ea059c274433187ba0cc4233848288ef05b40b48582888703d40af40938126028c022443b887607740e987a488771ec40e887aa885307643cf4421884210a220bc0b9056d0aee08d84bc8123024415d44158f9a1efc3e886230fa510461458556826b096409a4401852a20c21fec44508710fe612f80ca8653035c06c42dd85ba0bf2181c303061d06ae19481aa86af0d5c24843f380e201f21f3c0d70e610df62ce859503f6164a1bdc29109250d6e1eb82b68527008426e405b823a016a066c0cd0525015602a823a84ef0a3c13b4357882e036200ac3fd002909ce3a982730ec90ace21b842701b1056e0ad80f6831f0acc3f5818e868700441fe81a2868302f403d42a3846a0d0c151432585ea068a0f8c20303e1018e0a2806285ef062c3f9429d830e0fe210ac29d04290bc60b6848683370a340cd418f87be063a15ac03905690b7e1f3880885af0a9c3bb41a585a60692150c2dd05be0f52139c22f046a1d8210bc2ed073506ae19282cc82fb0f7c0be41218066081418b81f2809709cc0e5401388ee10ec04240078092011c3384005800a0b4411e4005800a10440948812800b18ac31682f1001e08b4315862d033e1854178800f000a03a43148627047a201422384130ca2049c150400580260bc400780070c2a182c14d819f02420df41bd823d100a10fc22383f3082610040d58217009601ac00241218026048417b835708fd08f615482ab0829001e0248047047a18b41a9800685430aa41558632847b0aa41538049044218b2009c2a9054e0d041a1862d0fba001e15482ab0c5d001600a8013015e001c00282a10479048622182d705b218740908235045618dc20841218c3a0b5c16c82bf05520aac090881d0ef219541bf848f0c59048630e82bf10260b5c16c835b08221de4090866e86b70afc161835a8c170aa4155860d103a182a31bc6590c5918ce33d881d0cb518be337881d0ca918b615482ab0cc22074346461d85e2003a30ac2a90556187440e86148c530aa41558677103a195a313c2a90556189a311c22303ae18ea1a8c3510c59003e31182a70556003c0e6c3050399184e2248612801b07b400646138032005c335461185a2068a224c30701ed0fd605c83df03021fac159419d9052068a007c1a70c8a0064007864105a207640d1843f07ea112432381ed001a067431e8301084618fa162c2a5013202841538632801f003c32042138006084c162400f8c8a190c0d381d905a20aac154881d0c7a191c309803f001d110e15482ab05b20b5c20ac65f103a1a02208c2a90556199c40e869085b7198c40e868e83370a941538283051217ea006c00d05b6066a150c45f0541069e0d3863683d7080430341a7882a1a5c15381a707661a8c0ed86890cb21a7c132822303d617da0d3c6110d461a9c314864b0c561a7c31784110886069c344463385320edc03d462f8ca20edc33f462b85520a9c10d4629882a1a5c0ea869a8c231a9c3258689046601e420a869703b620040d38675088e0dfc20987e30d3d105615382ab039a105434f82cb1021105631b84150c95110615382ab0612073220ac0490ca6073c0f486890d4608ac03c804b07ef104422181a086af10541ab437f85520a9c3ee400f8012003a1a8c6370c220b44317862b0c66069422083f706a20dfc31c81250c461de431446338c4608d411586390c6619661a488108c5f0b44317461185a21844315862f8252047c3118639097e18a21adc35b0349184607486108c4f18bc40e86268ca70a9c15581c7860a071a1a8c2d105520aac1a8862f103a1f84313463183c618c2240c17309010e5e1f4839687f30f8c1fc42f5904e0bd2245c0910915194603b87e48c7709942fb442382021fea0e4c3050391106618481ca8233108c08c404d834e111c209804c86b70d6c22140cf8832)) (q (ReplayFast.packedGroup 6 0x6d4027423783a21c820dac003036a0db440f423586160f8c1d5822f839a013a115c36b028e0912050c3e10141038603580e0844b013c03581cd01c1088e11881168437045c11a877a834306841b882cc8403062c00187f083df08ac11a872a83af1ba437782290dd507361b9836f0599071e120881c83830e0c1c4804e83770eac1d8804e834f0e1c1c6804e834b02ec03d419b84320e4a0ccc025004612a2090c76d0ece1cbc090877482670bac09940cf8f4a1eac3a382650f51004621d81990f4d0026004801106860fec15f80ce833310ec3d981d70f5d06461d680a6830b0b44192417f85a20bd40d1416f80120b641ff4161863e06b2078c0f108c1055e0b3847e8293025424e4125828a2032090c2350fd21ffc0d24117822e04843af822f0e9d048611182250ea9045e248876281eb07dc07a40038006064207fc00305c903de001812481a7000c1a440b380060cca056c003070902ae0018272814f000c07f40a180060a7a04cc0030541023e001829c810f000c1a6407d80060e8a035c003101d013e00183d4809b000c056401d800609cc110400f828209441fa400783760b8417d400585a612fa001c813009e003c0938005003a01ac0cc835101420aac15381c7034e0b140e783b30c2210fc223811f0902104c00386130892000c1bd86190c42185c03b87e88007000c02680d30cd101ae04c80a100f60aac1538005003a071c0d380ab06a219e430d868300ee0114342803f094a12ac07381ed0479013e0a881270796028408f816107a602ac04c833d009e1f2407b8105008a044a034c2e305f900164098129054e0aac0e6800500d20894111868a80d301a431586a080d308cc10d400580fa066c13c83cb078e0a9415382ab07720c340b2806b000a1444285850f0a26099c1348201062e0d6c2dd816f09e605fc155850b062e0a94288820107b60aa428680a705360f3c19a8457090a0d841b184250a2a13bc0ab8149022d00161e583c704f201f41dc816503360c3415282a905360a9c155800504fe02cc30085fd0382181c1ed8317087a16ec0b785cb02fe01a404381ef048e11cc0478237056d021e15382ab0bfa021c244845902420bb426381070b61021e15382ab0bfa0c5c1ed8334800b0f2c1e382790772066c18682a5054e181430485a304ce0aac15285ff062e05941e980ab02ee05cc2ec85cd0162021c24c8185066216cc0f680eb000901ae1e583c704f201f41dc816503360c341e980ab054a0aa414d82a70556183c1bf85a302ee05cc28885ff0c0a180c30485d90b9a01ac18b82f101620f741cc8185066210e4219808701d610c41e085b304de08e4002437f83360c341bf827f03821a4a1bfc19b061a01f415585130a160804349407d84f20264050807c8437193c1178640800f0aa4153821b000d07ae23884090475070615382ab03d617f20cdc279014207040cd4005820a0354002426584ca089c2fb419b86fe0a9c0cd838b87160a2425e438b8a0e09ec282437f8ca60dfc0e981d70d090dfe318868286f70024005800483370a94153819b0a221424140851683370a94153819b06be17e218dc2510fa904de0a2813685f30cb4155818b02490a3e147846485cb0cfc18d407380e60e9413a84ff02c10a4605d881500f509360bd821580e20a4441241e982da11d204dc0bb013601ea0c8c2e503210226126836104f6083c0448214832f065c02a40a3814610320e3c1e9038d095e17c836904ae0e5a1b2c3df082d0d7e146859282fb08240be41c182f620920cbc1970389060e0e0818286b702e421e42ef86ce0bba045c08b09fa039c398417d850e05f2079c3e901e5004e1ef801280ab0d8c02a424587c217920aec0231031015610780548027004c20b406f80de05720eac2450b7e1eec0ea8716847702dc020413382660382108c0bf02f211a20c1c48d08aa060a029c00300a6084411d434f864207d21a4c0bb08f10d1e05d83f286670ebc1d483d4861309f414582870a1d0b1e1ae82cc8347077c0d1425b85a20b641924245848a07440ec8724848b1f340ef871e81df005c0148403080a106c22380ef0582068a02cc05906d2096c12242bd816e0d6a149c293096d087e18480f4818b0fb406241a185521fda0c2c169090e01a4416412b841a0ccc3fa407f80e20a4403f412584e6087a068c3e70a9102a605486fd0e02074437f40a981521e6c0ea87988153077c214402783be068c4148026809f0b1c17d40498152025c0c58185008a043a023c35f0579007634c868701a218d430f803f024a111c209840506920d1c32480470092007402741258d0e03441a381a081a31a640ef8634809b034400b800280930d1c0cc8047009201343524049808e049409586730cfa034c03b804f081e000c024861e868f0d1c35286590c9208ac34e43498052118400c866d08821a521a3c2350c910b6e41581a280930aa4155800900160b6a023c049008e19cc1bf869c8577081c15d419788b611720a9c073074a0582062c153018a065a051c3c50786028a15ec3e10729031e06382bc84ef0c140e5409187ca0a3c048827686370cec1ea42bb87b604c208dc2bb0236178410185da86330a3c0c9429f83120dac1ea429380460a4a139c34f06960f5207fc347068a0f5201ac03501fd08661b38365059906b61f4881f06ca) (ReplayFast.packedGroup 6 0x2f610881148163041408940398072099c3cd40a5835607d204bc56b041a12d2049c18b0113025c0874055900607da014c02900aa024c04440a386be144204bc00d0221024e0f185b6807b11240824035806a045c119803c81131c4c0ed87b88103020410f4085831208ba040c43508f901ce23385e080db025c03d4061835607e202dc2530145015601487cf0e4e07643e0402983a600a201ec22704461f1a01cc2670072078437e403984ce1e7201ac77b04361f0c08b4029819e1ef411b401b8342013a008c32305cd0036006810b021a00440b280350a3a006c02b84c902d2146c185803c8037003408680350a3a14641f1801b0a5220c406583f9051e0a5412482550a56148c29384c90a4a0f6409e80b100aa0ff40c0401b806a0034008810d0a3a146401484c902d2146c0c380390a5604f41ef8085087211cc00d403982a206da014c035001a0044086851d02ca018404d880d049204e41fa8279005100d6006810d0072032c12e8587007200d402d406389160d0202dc0390196095412483f904ba0fbc006810d0216024c200828f00b60f6426e80b1030210dc22f85970af2166402a859a80b715d42d285a90afa16ac06b840b00a900e619e800d0072043402d858680af015c092405b80da003401c810d07c6163c06a859107ae016c085856f0022059412c858b0b120c2c04080930aee018c06b835501b210ac239844501121f542c6873309b501b60068039021a06fc2c340638b220d8404985770702035c1ab405b821a003401c858f00b61644128858880b7043400680390b1e05442c4824b0b16095c2c34039867a00e201ec11d088500e601e800d0b3a035401e806304c600e424b80dd07c60044006810d00da06240a2824700b606cc27b8141017901b618680d5007a018c131803901ba0434006809300da02f41fa809f056a09e4139823f0e85018e02480c300c601b624b830d007200f406e80d500220034086810b012601cc05e82b503660e6c0da4039807a0354061800d021a042c01c844d0126029201ec0dd01aa0044006810d02160c34185806d0102024c0df825900e615cc27485ad0af6169c05883d9007902060a281cd04da037c0de407382ca024c04283f5086e09e4139842700e60204144858080db037406a80c300220594006810d021600e40308259089a024c03640dd81aa092400681bf0b2e1674128859e80c3030c04d806081ab0cf40a8806a814b16742b885790b2a021406b80a4817b02f4009408189ca135419484d680db02042b985a70af6168406b806d01b102061fa805f84f2020a01ec0d70566060201ac3ef1062062424b824706e602ca014c48b0101006e18d85228023006c00680110a3d006e19e80c3003600d4006810d0052017c0494029850600d4085800d007a1e5c3c787950df6077c16881a3088e1014014846100321dfc10f879280370cf41418035065e00f400d8625036d006e00d80d50dae038c3b940d581d20394362401b8f2e1e3c36582d1003500d619e80f702a204e4086810b001a037406a80df056a00d206ec28301b903de19e81bd02160a0c06f80dd823e04a409b816f0536039c0e88774806b167c2c385710b2a0f6401a87ef031902f6186837c814b1fbc01a40938afe164409d857c8117024c40b406d884200d2035c1ad06ce0912033c0d501ba0294035400d821604343fd848b00ce02f40b18493061a0c2c033839d02161fec19f810d06760a0c0b583c9039a06d415a81c900da0864070813f0f221e4c3b487950f1e00343bf406d861605ac0e6833f06760f241ce81a1067a0a0c245810b0ff6058c033811f0252022c1248133077209e409b806d051e03dc09085370a6615442a781970a9901b6036830b02d60cfc1e4808b06760e7403381a104c505ae141848b02161fec0b1830d00ce0e74086833b01fe02cc1cf883104ee0772045c0930b0501b6094811f067a0a0c245810b0ff6058c186830b00ce0e7419f810d06760de411582390432036c0d380b3073e20c4036808b04790486090816e826f1eb414e874a82430a6c16880e70ede155c397408b84ca07b409080e7004a1bca033c39d0126122c08587fb067e0cf4086833b037e06f412480df002205941a0830d100e019c16481af03620ba400181c901660e9c1cf8831044211dc1398137102e04e413783f5011616f40b584fa819f1f043de87188023042c19e81bd01be0e74245833f06760cbc1418341061a019c16482d5035e06c41748003039202cc1cf88310022088413f80cf0ee21b543da80e703090a763c180050f6d0a6e36980e70ed9019e19e81bd00ce06fa141c093024e205a0eec0110479019e061825900cd01b629b853d0a5a15440368552836f0c2c19f833d0432066c1d380fe835f06bc15a41b383660ad2033c067036d074e0f081d303ba1c4213fc2730bf617e4141850884e70c241c5426f84de14d42af85670ac6065c29c426f87ea14fc2a0882f0a8909a613484cd050e133a134c2890821099e2ee87a103be1c12090c1ed04ca039c09042658f5a1edc3c182a30e9507b636c86d30d6e0a8c36341d18e5e00143b3416f8dae1b1436c86d301ca1b2c08f86b7000a1b1a00dc76901ce05ba006c1d10602006c0f6844b0019091e185839b045d08f62ef85af0bc2173c03685c2847308641c841b587c6))) (q (q (ReplayFast.packedGroup 6 0x49c0238063008e01d40938007007204a400080090d6e1afc35486b90d761ad416780108013011c03a8127000e00e40948001004e002437687530eb21cec169801183be005c07c808e8013049c0038039023e011c03a802700de020c024801100121cfc39c80f903fd004637286e302aa14dc2e380e705e61b842e28145002204cc0594009824e001c01c811f008e01d4013806f01ae00fc07384c5096e12e417980f902ce130c00481090975009e37387370e8e1d2c3a4801705a200fc0134047823e049c01c804700a3022c0a68822808f057c045810f0dce00560a68492800f0054023833d000d011e19e8127029e051c01c80471036021c0144047867a0b7403480ce802b0cf41c782ff0017022c01440098e5a02240a180da80070f8c00140018dde1b043aa80010c9a01443ad803f002a1d94005874500ca014c3a680470e7a108c3fd873501f6038c004405382ee0ec41d58115092e02b4051404781f203bc07d811301920222005c6c10eb600fc02887550272049c08f844f0072002c39e8155002e03e402382da802b1b043ad803f00a21d543088447080a00543a28127089e00e4029401580a21d5436082d10eb600fc00a405382421cf2028c7550002073c0ec830f060a1d5a000c6c1001a000419e87650eb603a407387450e6a108c377844f00521cf401f80f9096d0006377833d0eca0cbc3ad80010e6a0b640bf875480031b043ad803f067a1d94006832f0846035c256873d0eaa06f407c82d1034605fc0ef83430ffa1d3421f82c3000204bc08c8122808f0b04078401581d20052021c0c709e10106045811280171be4021877d001603e43c281230f0e01041db878a808301e40f1823107ee0142005c041001604b4045817702290106006800b0f020cf4364878d008203a42564043860e010c3c2815b09021122021c00b02ca04b2005c1270f0a1be400580f900721df2005c1270f0a1d0437c80770086018c00540438df2010c01484b680871b24020c03f0f1100e601c87fa8057027c036401987c60e9c18583390322037a009c32f001f022c08a400b89c6002c27483e5081a1372005c08b094e0ab404d800b0492094412584ed09ca0da4023400b80160b7c26d400b801e13241b2801308d60504229800b09d9003e26484d705be136c09d80128017052c00580a107420e7c27184d909ce0d4c13d81c500b21392005c4dd079a0064275831d063e002c2768261058e03ca005c00f01160064275849501ba13a4270800b094d00661e28019081a13a200cc019001e138404584a7040a002e01980b70196002c020401989da09841e68046801f0c8419687e70189002e06980b70196010c01983d706220af40f8846b085a07cc0d4800b057a11bc22f8019079a128424f813509ca138c1b0800f0056014c201400f850e0b7c26d800f0991034e12884e2819700cc18883cd080e1024216847103e60af40d4824f026a1392062c08b094d026e10684eb09d2026c18684de8137081c10484eb001a129a047c19d0055017618380f4803702ac00d822080730c1c094811f089203140c5800d00520cf41918153067e0424081810101360c34047804b003a043c01c85970a9a140c2e8816d00b9026e04d80d2818b022c01e40c3852e020a02ac5d102da140a01dc0550075024e3fc83b70325022e01b808a810f125c06740378186053401b4045832a022201bc045006e022203ec0b702190176065870c80530544014803d829a0452014c33b067a0cfc0248029000606f2014c33d005206fa01ac049003500a619e833b00920c341f18495029a022409381bd028a1ff40a6805d04b200f413b80930ffa092409c80c500fa0a641dc803500520e842ea810b031e17e201ec145073e093406a83b90402021c01e40cb8d5e039c37940c5824e01ec0b8803c815f02ac06a40a985be0452025c3c300950086057820b00420d62043c187075e0a640438152813b02a43ec820b040e1302040c1eb055d01ce0fe8073040e07ea03ec27300fa020203dc09d012a01ea054c7db0bc5028e04c82fa812708fc00e408184e6028c13f407d84fe0a04146851680970f241e683d1003500ee21a87fd0075007e00f83e9067a05840d6830b05de066c1da8003018a024a00fc01f02f60a4201cc1d703de08b438d401f80720b7c00f830b023a04fa01cc2df009201f4044401f81960b7c19e804901120c3400f832307c600e408880a9061602cc17b804b01020ba407b40cb867a0b7c18680cb001a0124044810f00fb019412c832307c60cf40de830b023a205408b844902e60e8403e80d4803f0034197801e82230edc01c401f8a42007c088412181f2118208ec1cd04d9045e0a48104821f14040cc8292807300e408740dd89d2129c10184e0803f0374266801f096104460888706821f0034197810f0962045c088803f0d9a096c361411182221bc208bc6d1007e1c1a088c2d90221029e04380a70259044638381850df9000e0c883a70006207a087c4f50f461e6c12d876a821b0ac43ef823b103200c4297410b8a0a17540b485c881ef170403e880281cb090c10e40df81320b3206ec0250046129201dc32d0075036608d841481af00fc257403b80760412065c0cb099603a407186f481ab013c0018376819f022408a80370209032e38386ad01ce1bc2003c00705fd) (ReplayFast.packedGroup 5 0x14c4084856d020e12d410580c10a56134c012856107e215a4002855b05f2016c0188722800b082c18b8033000a0eec0104027804e004c2b58375092a15b2007c02f001d00c61078564805f004c2b584950aa9004e295801309a600dc018856d0026134c156808b012e00ba018c01309a6003425a830d0ab20824295828b005f07a416f85468027004c2b6800d096a00bc104830d0ab100be009856d006200ea009c013011600f42ac852b007e15b41038179017e128c25a807f016e008c01c856908c60aec09583bf062a0c4c235846d08e2114c228840903ce079411d832b05a2070c046802f08f6067c135403f8062084201ec179018500ee108854701720f7c295803d011612d408a803b056e055c238853b081205d4186841900ba15640ae855a807b022c10880890a8e0454191800302ca11fc01dc24900c900e61438560806304e400684b5061a1564018854702fa1582018c00d096a0c342ac8209016e02fc08481950a5614c401180310fda101c204841d08e201fc2b4827d02620ef407e80eb01da05d429d403785121582013c08b0969007604e834f0235006e06085528033002c00e801b076e0c2c1d48029039a0cec03583af00ca00fc00c81bc803b019418583b7075200a4025833b0766006c035830d001a0ebc00e8037021e009a01bc0c104c5009e38486fb0dfa1c0c114826301821fe402a8596803b009c00e82710122098a00dc33d075e0ea400d82fb00ca09841d783a900360cf417e402b875600da001c3e3073e1ccc00180168033090401e40038006002e04580a880070d141e6830b0006012c1da801906160c341d9800b018200e40dc803b008600aa01dc21300fe072404a8060805700340e58159069e00aa01cc0c1037a098a015c1b901b1002e1d3800b06160864014400b81160e9c005802b017900d619d8035039210d40bb8088806b0c140e583b707560c1401c8219006a010402381c904ea00ec3fe8045003d00660248018808f01240574041809208d200ec0490039000e0248002807f0124053403d8092035201cc049037500de02480e0805701240e04029809203fa013c0490155006e0248098802f0124027401580920132008c0490449002e1ae832700810026039800d0235001614281828003000406081270002014401c802b010601ec01b8005060602cc09980b0800b00040938083075e0ea40288005042600e4015807b006e00a4094830b01fe0cec09981cd0432012c00d810504c6010c0ea80d0800b085413b40018016022c01e812700720144000811f025200340af810f002a1c2c002870e800f01f42a94005800a1bda000c1510016)) (q (ReplayFast.packedGroup 3 0x54186854b0066147c00085490006008c003853d00d600141ec80b50102006c247400781260424003401180020f8c18580130642007c10b80108027000400f8013038e085c01440178e0203a43584015837a12ba007c2cb060a0292001c021000605e402f400380420304012855f04fa1574060855f011612cc10482d700e20e7c2a183df022a022429183e30646008c001801702ca003c05a802d01760052012c021018209e41438281068e159a010c021004a0a342af8025051a153413c82b8804b008441084d08043073c134401380020192007c34b01c900162aa80130ad6003c18c80130ad6003c0668559004e) (q (ReplayFast.packedGroup 2 0xc2c12f80930676021409f400380060044004800d003a09dc00083e3003e004421a800f06420e7c042806680070c340088003064207e404a8435069e00041f1803508d20222001c33d002206f419f8001003e00340018005061a043c000881500ae00ac0d24005802e1ca2001c00100ca092400881bd001a) (ReplayFast.packedGroup 0 0x160cf4000801103790006186800307de0cdc1d480010032)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11526 : (runProg 6 (evenMask 217) (s11526,get4 s11526 0) p11526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h36 h76 h82 h84 h86 h88 h104 h106 h118 h126
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u114 114)
  have u66 := (R (R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have good : Claims4 f s11526 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z2038,Z3359,(R Z5838 u106 106)⟩,⟨(R Z721 u70 70),Z2353,Z3799,(R Z6536 u98 98)⟩,⟨(R u88 Z1156 88),(R u49 Z2719 49),(R Z5148 u36 36),(R (R Z6975 u70 70) u104 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3094,(R (R Z5356 u86 86) u106 106),Z7577⟩⟩,⟨⟨Z262,(R (R Z2135 u73 73) u97 97),Z3540,(R Z6028 u68 68)⟩,⟨(R u79 Z750 79),(R u63 (R u15 Z2420 15) 63),(R Z4127 u86 86),Z6672⟩,⟨(R u90 Z1318 90),(R u127 Z2840 127),(R (R Z5199 u84 84) u86 86),(R Z7012 u70 70)⟩,⟨(R (R Z1734 u2 2) u36 36),(R u127 (R u126 Z3154 126) 127),(R Z5393 u86 86),(R Z7669 u104 104)⟩⟩,⟨⟨(R Z377 u24 24),Z2223,Z3633,(R (R Z6132 u74 74) u98 98)⟩,⟨(R u79 Z788 79),(R u49 Z2510 49),(R Z4864 u36 36),(R (R Z6747 u68 68) u74 74)⟩,⟨Z1412,(R u49 Z2920 49),(R Z5260 u84 84),(R Z7106 u74 74)⟩,⟨Z1873,(R u63 Z3247 63),Z5661,(R (R Z7750 u98 98) u104 104)⟩⟩,⟨⟨(R u76 (R (R Z613 u68 68) u74 74) 76),(R u76 Z2288 76),Z3722,Z6272⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R u113 Z2623 113),(R Z5080 u86 86),(R (R Z6885 u70 70) u74 74)⟩,⟨Z1496,(R u63 Z3024 63),(R (R Z5296 u84 84) u106 106),(R Z7167 u74 74)⟩,⟨Z1939,(R u127 (R u126 Z3291 126) 127),(R Z5757 u36 36),Z1939⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2045,Z3395,(R Z5847 u106 106)⟩,⟨(R u15 Z727 15),Z2361,Z3831,(R Z6560 u98 98)⟩,⟨(R u88 Z1217 88),(R u113 Z2745 113),Z5161,(R Z6981 u70 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3110,(R (R Z5366 u86 86) u106 106),(R Z7617 u104 104)⟩⟩,⟨⟨(R Z270 u2 2),Z2144,Z3577,(R Z6052 u70 70)⟩,⟨(R u79 Z754 79),(R u127 (R u79 Z2446 79) 127),(R Z4758 u36 36),(R (R (R Z6713 u68 68) u70 70) u74 74)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u127 Z2849 127),(R (R Z5204 u84 84) u86 86),(R (R Z7019 u70 70) u104 104)⟩,⟨Z1765,(R u126 (R u118 Z3211 118) 126),(R Z5406 u86 86),(R Z7691 u98 98)⟩⟩,⟨⟨(R u1 Z415 1),Z2242,Z3642,(R Z6156 u74 74)⟩,⟨(R u79 Z792 79),(R u113 Z2531 113),(R (R Z5057 u84 84) u86 86),(R Z6817 u68 68)⟩,⟨Z1427,(R u113 Z2946 113),(R (R Z5268 u36 36) u84 84),(R (R Z7121 u74 74) u104 104)⟩,⟨(R (R Z1920 u69 69) u97 97),(R u127 Z3253 127),(R Z5673 u106 106),(R Z7765 u98 98)⟩⟩,⟨⟨(R u15 Z621 15),Z2304,Z3756,Z6300⟩,⟨Z990,(R u113 Z2634 113),(R Z5084 u86 86),(R (R (R Z6891 u70 70) u74 74) u98 98)⟩,⟨Z1503,(R u127 Z3050 127),(R Z5305 u84 84),Z7332⟩,⟨(R u118 Z1958 118),(R u127 Z3295 127),(R (R Z5768 u36 36) u106 106),(R u118 Z1958 118)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u36 36),Z2087,Z3417,(R (R Z5956 u68 68) u70 70)⟩,⟨(R u79 Z742 79),(R u126 Z2384 126),Z3858,Z6600⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z2806,(R Z5174 u106 106),(R (R Z6993 u70 70) u98 98)⟩,⟨(R Z1630 u24 24),Z3118,(R Z5371 u86 86),Z7634⟩⟩,⟨⟨(R u15 Z308 15),Z2154,Z3613,(R Z6072 u70 70)⟩,⟨(R u15 Z761 15),Z2476,(R Z4775 u84 84),(R (R (R Z6724 u68 68) u70 70) u104 104)⟩,⟨Z1366,(R (R Z2881 u24 24) u54 54),(R Z5220 u84 84),(R (R Z7058 u74 74) u98 98)⟩,⟨Z1799,(R u126 (R u118 Z3218 118) 126),(R Z5489 u106 106),Z7708⟩⟩,⟨⟨(R (R (R Z485 u2 2) u12 12) u26 26),Z2254,Z3672,Z6234⟩,⟨(R u49 (R u1 Z830 1) 49),(R u49 Z2544 49),(R Z5069 u84 84),(R Z6826 u68 68)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R u113 Z2956 113),(R (R Z5272 u36 36) u84 84),(R (R Z7133 u74 74) u98 98)⟩,⟨Z1925,(R u127 Z3259 127),(R (R Z5710 u36 36) u106 106),(R Z7818 u104 104)⟩⟩,⟨⟨(R u79 Z648 79),Z2326,Z3761,Z6428⟩,⟨Z1048,Z2647,(R Z5128 u36 36),(R Z6920 u70 70)⟩,⟨(R u90 Z1532 90),(R u127 Z3061 127),(R (R Z5317 u36 36) u86 86),Z7349⟩,⟨Z2001,(R u127 Z3300 127),(R Z5777 u36 36),Z2001⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z2130 u97 97) u106 106),Z3498,(R Z5988 u68 68)⟩,⟨(R u79 Z746 79),(R Z2396 u106 106),Z3875,(R Z6640 u104 104)⟩,⟨(R Z1259 u26 26),(R u63 Z2815 63),(R (R Z5195 u84 84) u86 86),(R (R Z6997 u70 70) u98 98)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u63 Z3140 63),(R (R Z5376 u36 36) u86 86),(R Z7644 u98 98)⟩⟩,⟨⟨(R u79 Z335 79),Z2203,Z3618,(R Z6100 u70 70)⟩,⟨(R u15 Z768 15),Z2503,(R Z4839 u36 36),(R (R (R Z6738 u68 68) u74 74) u98 98)⟩,⟨Z1394,(R u118 Z2886 118),(R Z5254 u84 84),(R (R Z7075 u74 74) u104 104)⟩,⟨(R (R Z1865 u98 98) u104 104),(R u126 Z3226 126),(R Z5615 u36 36),(R (R Z7741 u98 98) u104 104)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R u76 Z2277 76),Z3686,Z6250⟩,⟨Z940,(R u49 Z2598 49),(R Z5076 u86 86),(R Z6838 u68 68)⟩,⟨Z1471,(R Z2989 u26 26),(R Z5283 u84 84),(R (R Z7155 u74 74) u104 104)⟩,⟨Z1931,(R u63 Z3271 63),(R Z5734 u106 106),Z1931⟩⟩,⟨⟨Z689,Z2348,Z3765,(R Z6496 u98 98)⟩,⟨Z1084,Z2690,(R Z5138 u36 36),(R Z6970 u70 70)⟩,⟨(R u126 Z1542 126),Z3071,(R (R Z5342 u36 36) u86 86),(R Z7361 u98 98)⟩,⟨(R Z2028 u104 104),Z3324,(R Z5798 u106 106),(R Z2028 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2039,Z3372,(R Z5839 u106 106)⟩,⟨(R (R Z722 u70 70) u74 74),Z2355,Z3823,(R Z6540 u98 98)⟩,⟨(R u88 Z1158 88),(R u118 (R u113 Z2727 113) 118),(R (R Z5150 u36 36) u106 106),(R Z6976 u70 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3101,(R Z5359 u86 86),Z7585⟩⟩,⟨⟨Z263,Z2141,Z3553,(R (R Z6032 u70 70) u74 74)⟩,⟨(R u79 Z751 79),(R u63 (R u15 Z2421 15) 63),(R Z4245 u84 84),Z6692⟩,⟨(R u90 (R u82 Z1319 82) 90),(R u127 Z2841 127),(R (R (R Z5201 u84 84) u86 86) u106 106),(R (R Z7016 u70 70) u104 104)⟩,⟨(R (R Z1735 u2 2) u36 36),(R u127 Z3163 127),(R (R Z5399 u86 86) u106 106),(R Z7670 u104 104)⟩⟩,⟨⟨(R Z378 u24 24),Z2231,Z3637,(R Z6136 u74 74)⟩,⟨(R u79 (R u76 Z789 76) 79),(R u49 Z2515 49),(R Z4865 u36 36),(R Z6767 u68 68)⟩,⟨(R u90 Z1421 90),(R u49 Z2921 49),(R (R Z5261 u84 84) u106 106),(R Z7107 u74 74)⟩,⟨Z1880,(R u127 Z3249 127),(R Z5663 u36 36),(R Z7755 u98 98)⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R Z2289 u106 106),Z3733,Z6280⟩,⟨Z978,(R u113 Z2624 113),(R (R Z5081 u86 86) u106 106),(R (R Z6886 u70 70) u74 74)⟩,⟨Z1497,(R u63 Z3037 63),(R Z5299 u84 84),(R Z7169 u74 74)⟩,⟨Z1942,(R u127 (R u126 Z3292 126) 127),(R Z5758 u36 36),Z1942⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2046,Z3397,Z5890⟩,⟨(R u15 Z728 15),Z2363,Z3832,(R Z6568 u98 98)⟩,⟨(R u88 Z1218 88),(R u126 (R u118 Z2781 118) 126),(R Z5165 u106 106),(R (R Z6982 u70 70) u98 98)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3114,(R Z5367 u86 86),Z7629⟩⟩,⟨⟨(R Z272 u2 2),Z2145,Z3578,(R Z6056 u70 70)⟩,⟨(R u79 Z755 79),(R u127 (R u79 Z2447 79) 127),Z4760,(R (R Z6715 u68 68) u70 70)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R u127 Z2850 127),(R (R Z5206 u84 84) u86 86),(R Z7026 u70 70)⟩,⟨(R Z1788 u36 36),(R u126 (R u118 Z3212 118) 126),(R Z5410 u86 86),(R Z7693 u98 98)⟩⟩,⟨⟨(R (R Z481 u2 2) u12 12),Z2243,Z3644,(R Z6160 u74 74)⟩,⟨(R u79 Z793 79),(R u113 Z2534 113),(R (R Z5063 u36 36) u84 84),(R Z6818 u68 68)⟩,⟨(R u76 Z1430 76),(R u113 Z2952 113),(R (R Z5269 u36 36) u84 84),(R Z7125 u74 74)⟩,⟨(R (R Z1922 u69 69) u97 97),(R u127 Z3255 127),(R Z5688 u106 106),(R Z7767 u98 98)⟩⟩,⟨⟨(R u15 Z622 15),Z2318,Z3758,Z6320⟩,⟨Z1023,(R u113 Z2635 113),(R Z5085 u86 86),(R (R Z6895 u70 70) u74 74)⟩,⟨Z1508,(R u127 Z3051 127),(R Z5308 u84 84),(R Z7336 u104 104)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),(R u127 Z3296 127),(R (R Z5770 u36 36) u106 106),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u12 12) u36 36),Z2102,Z3420,(R (R Z5960 u68 68) u74 74)⟩,⟨(R u79 Z743 79),(R u126 Z2388 126),Z3861,(R Z6604 u104 104)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u63 Z2808 63),(R Z5175 u106 106),(R (R (R Z6994 u70 70) u98 98) u104 104)⟩,⟨(R Z1631 u24 24),Z3119,(R (R Z5373 u36 36) u86 86),Z7635⟩⟩,⟨⟨(R u15 Z309 15),Z2155,Z3614,(R Z6080 u70 70)⟩,⟨(R u15 Z762 15),Z2477,(R (R Z4777 u84 84) u106 106),(R (R Z6728 u68 68) u70 70)⟩,⟨Z1376,(R (R Z2882 u24 24) u54 54),(R (R Z5237 u36 36) u84 84),(R Z7062 u74 74)⟩,⟨Z1808,(R u126 (R u118 Z3220 118) 126),(R Z5490 u106 106),(R Z7714 u104 104)⟩⟩,⟨⟨(R u15 Z525 15),Z2273,Z3680,Z6242⟩,⟨(R u49 (R u1 Z831 1) 49),(R u49 Z2549 49),(R Z5071 u84 84),(R (R Z6829 u68 68) u98 98)⟩,⟨(R u76 Z1439 76),(R u113 Z2958 113),(R (R Z5273 u36 36) u84 84),(R (R Z7134 u74 74) u98 98)⟩,⟨Z1926,(R u127 Z3260 127),(R Z5715 u36 36),(R Z7823 u104 104)⟩⟩,⟨⟨(R u79 Z660 79),Z2330,Z3762,Z6436⟩,⟨(R (R Z1071 u81 81) u86 86),Z2665,(R Z5131 u106 106),(R Z6921 u70 70)⟩,⟨(R u126 (R u90 Z1533 90) 126),(R u127 Z3062 127),(R Z5323 u86 86),Z7350⟩,⟨Z2002,Z3317,(R Z5783 u36 36),Z2002⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z2131 u73 73) u97 97) u106 106),Z3517,(R (R Z5992 u68 68) u98 98)⟩,⟨(R u79 Z747 79),Z2401,Z3880,(R Z6644 u104 104)⟩,⟨(R Z1260 u26 26),(R u63 Z2826 63),(R (R Z5196 u84 84) u86 86),(R (R Z7000 u70 70) u98 98)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u127 (R u126 Z3151 126) 127),(R (R Z5377 u36 36) u86 86),(R (R Z7645 u98 98) u104 104)⟩⟩,⟨⟨(R u79 Z346 79),Z2212,Z3619,(R Z6106 u74 74)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z2504 u104 104),(R Z4849 u36 36),(R (R (R Z6741 u68 68) u74 74) u104 104)⟩,⟨Z1399,(R u118 (R u88 Z2889 88) 118),(R Z5256 u84 84),(R Z7079 u74 74)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),(R u63 Z3232 63),(R Z5653 u36 36),(R Z7743 u98 98)⟩⟩,⟨⟨(R u79 Z557 79),(R u76 Z2278 76),Z3697,Z6252⟩,⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R u49 Z2610 49),(R Z5077 u86 86),(R (R Z6842 u68 68) u98 98)⟩,⟨Z1481,(R (R Z2990 u26 26) u62 62),(R Z5290 u84 84),(R (R Z7157 u74 74) u104 104)⟩,⟨Z1933,(R u63 Z3272 63),(R Z5753 u36 36),Z1933⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z2349,Z3793,Z6500⟩,⟨Z1129,(R (R Z2695 u84 84) u114 114),(R Z5141 u106 106),(R Z6971 u70 70)⟩,⟨(R u126 (R u90 Z1545 90) 126),Z3073,(R Z5348 u86 86),Z7387⟩,⟨Z2032,Z3351,Z5807,Z2032⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z2040,Z3380,(R Z5843 u106 106)⟩,⟨(R (R Z723 u70 70) u74 74),Z2357,Z3826,(R (R Z6544 u98 98) u104 104)⟩,⟨Z1181,(R u118 (R u113 Z2732 113) 118),(R Z5158 u106 106),(R Z6978 u70 70)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z3105,(R Z5361 u86 86),Z7587⟩⟩,⟨⟨Z267,Z2142,Z3572,(R Z6038 u70 70)⟩,⟨(R u79 Z752 79),(R u127 (R u79 Z2437 79) 127),(R Z4751 u84 84),Z6700⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u127 Z2846 127),(R (R Z5202 u84 84) u86 86),(R (R Z7017 u70 70) u104 104)⟩,⟨(R (R Z1736 u2 2) u36 36),(R u127 Z3166 127),(R (R Z5401 u86 86) u106 106),(R Z7689 u98 98)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z2238,Z3639,(R Z6140 u74 74)⟩,⟨(R u79 (R u76 Z790 76) 79),(R u49 Z2524 49),(R Z4866 u36 36),(R Z6768 u68 68)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R u113 Z2940 113),(R Z5263 u84 84),(R Z7117 u74 74)⟩,⟨Z1894,(R u127 Z3250 127),(R Z5669 u36 36),(R Z7756 u98 98)⟩⟩,⟨⟨(R u76 (R (R Z615 u68 68) u74 74) 76),Z2300,Z3735,Z6290⟩,⟨Z979,(R u113 Z2632 113),(R Z5082 u86 86),(R (R Z6888 u70 70) u74 74)⟩,⟨Z1500,(R u127 Z3045 127),(R Z5301 u84 84),(R Z7171 u74 74)⟩,⟨(R Z1948 u54 54),(R u127 (R u126 Z3293 126) 127),(R Z5764 u36 36),(R Z1948 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2050,Z3399,Z5918⟩,⟨(R u15 Z732 15),Z2366,Z3847,Z6580⟩,⟨(R u88 Z1228 88),(R u126 (R u118 Z2793 118) 126),(R Z5172 u106 106),(R Z6989 u70 70)⟩,⟨(R Z1628 u24 24),Z3116,(R Z5368 u86 86),Z7631⟩⟩,⟨⟨Z300,Z2146,Z3589,(R (R Z6064 u70 70) u98 98)⟩,⟨(R u79 Z757 79),Z2454,(R (R Z4768 u84 84) u86 86),(R (R Z6719 u68 68) u70 70)⟩,⟨(R u90 (R Z1337 u74 74) 90),(R u127 Z2852 127),(R (R Z5212 u36 36) u84 84),(R Z7053 u74 74)⟩,⟨Z1796,(R u126 (R u118 Z3214 118) 126),(R Z5413 u86 86),(R Z7694 u98 98)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u12 12) u26 26),Z2245,Z3661,(R Z6166 u74 74)⟩,⟨(R u79 Z794 79),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R Z5064 u84 84),(R (R Z6819 u68 68) u98 98)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R u113 Z2953 113),(R (R (R Z5270 u36 36) u84 84) u106 106),(R Z7127 u74 74)⟩,⟨(R (R Z1923 u69 69) u97 97),(R u127 Z3257 127),(R Z5689 u106 106),(R Z7798 u104 104)⟩⟩,⟨⟨(R u15 Z634 15),Z2319,Z3759,Z6336⟩,⟨Z1025,(R u113 Z2636 113),(R Z5086 u86 86),(R (R Z6898 u70 70) u74 74)⟩,⟨Z1514,(R u127 Z3056 127),(R Z5310 u84 84),(R Z7343 u98 98)⟩,⟨Z1978,(R u127 Z3297 127),(R (R Z5772 u36 36) u106 106),Z1978⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u12 12) u36 36),Z2107,Z3463,(R Z5968 u68 68)⟩,⟨(R u79 Z744 79),(R u126 Z2390 126),Z3866,Z6616⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u63 Z2811 63),(R Z5176 u106 106),(R (R Z6995 u70 70) u98 98)⟩,⟨(R u88 Z1643 88),Z3120,(R (R Z5374 u36 36) u86 86),(R Z7636 u104 104)⟩⟩,⟨⟨(R u15 Z320 15),Z2156,Z3615,(R Z6088 u70 70)⟩,⟨(R u15 Z766 15),Z2478,(R Z4782 u84 84),(R (R Z6733 u68 68) u74 74)⟩,⟨Z1390,(R (R Z2883 u24 24) u54 54),(R Z5243 u84 84),(R Z7067 u74 74)⟩,⟨(R (R Z1815 u67 67) u97 97),(R u126 (R u118 Z3221 118) 126),(R Z5598 u36 36),Z7727⟩⟩,⟨⟨(R u15 Z531 15),(R u76 Z2275 76),Z3682,Z6244⟩,⟨Z917,Z2594,(R Z5073 u86 86),(R Z6835 u68 68)⟩,⟨Z1452,Z2965,(R (R Z5275 u36 36) u84 84),(R (R Z7136 u74 74) u98 98)⟩,⟨Z1928,(R u127 Z3263 127),(R Z5718 u106 106),Z7839⟩⟩,⟨⟨Z671,Z2344,Z3763,Z6440⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R Z2670 u36 36),Z5134,(R Z6929 u70 70)⟩,⟨(R u126 Z1536 126),(R u127 Z3063 127),(R Z5325 u86 86),Z7352⟩,⟨(R Z2024 u104 104),Z3318,(R Z5784 u36 36),(R Z2024 u104 104)⟩⟩⟩,⟨⟨⟨Z255,(R (R (R Z2133 u73 73) u97 97) u106 106),Z3536,(R Z5996 u68 68)⟩,⟨(R u79 Z748 79),(R u63 (R u15 Z2411 15) 63),Z3881,Z6660⟩,⟨(R u90 Z1262 90),(R u127 Z2834 127),(R (R Z5197 u84 84) u86 86),(R (R Z7009 u70 70) u104 104)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u127 (R u126 Z3152 126) 127),(R (R Z5378 u36 36) u86 86),(R Z7648 u98 98)⟩⟩,⟨⟨Z353,Z2214,Z3620,(R Z6108 u74 74)⟩,⟨(R u79 Z786 79),(R Z2505 u104 104),(R Z4859 u36 36),(R (R Z6742 u68 68) u74 74)⟩,⟨Z1401,(R u118 (R u88 Z2898 88) 118),(R (R Z5258 u36 36) u84 84),(R Z7081 u74 74)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R u63 Z3234 63),(R Z5656 u106 106),(R Z7744 u98 98)⟩⟩,⟨⟨(R u76 Z610 76),(R u76 Z2286 76),Z3718,(R Z6254 u98 98)⟩,⟨(R (R Z965 u81 81) u84 84),(R u113 Z2621 113),(R (R Z5078 u36 36) u86 86),(R (R Z6847 u68 68) u98 98)⟩,⟨Z1494,(R u126 Z2992 126),(R (R Z5293 u84 84) u106 106),(R Z7159 u74 74)⟩,⟨Z1935,(R u63 Z3273 63),(R (R Z5754 u36 36) u106 106),Z1935⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z2350,Z3794,Z6520⟩,⟨(R Z1153 u24 24),(R (R Z2696 u84 84) u114 114),Z5144,(R (R Z6972 u70 70) u98 98)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3085,(R Z5350 u86 86),Z7422⟩,⟨Z2033,Z3352,(R Z5818 u106 106),Z2033⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z2044,Z3392,(R Z5844 u106 106)⟩,⟨(R u15 Z726 15),Z2359,Z3830,(R Z6556 u98 98)⟩,⟨(R u88 Z1216 88),(R u118 (R u113 Z2733 113) 118),Z5160,(R Z6979 u70 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3107,(R (R Z5363 u36 36) u86 86),(R Z7596 u98 98)⟩⟩,⟨⟨(R Z269 u2 2),Z2143,Z3575,(R Z6040 u70 70)⟩,⟨(R u79 Z753 79),(R u127 (R u79 Z2443 79) 127),(R Z4752 u86 86),Z6708⟩,⟨(R u90 (R u82 Z1325 82) 90),(R u127 Z2847 127),(R (R Z5203 u84 84) u86 86),(R (R Z7018 u70 70) u104 104)⟩,⟨(R Z1737 u2 2),(R u126 (R u118 Z3208 118) 126),(R Z5404 u86 86),(R (R Z7690 u98 98) u104 104)⟩⟩,⟨⟨(R u1 Z414 1),Z2240,Z3641,(R (R Z6144 u74 74) u104 104)⟩,⟨(R u79 (R u76 Z791 76) 79),(R u113 Z2530 113),(R Z4884 u106 106),(R Z6807 u68 68)⟩,⟨(R u90 Z1424 90),(R u113 Z2943 113),(R Z5266 u84 84),(R (R Z7118 u74 74) u98 98)⟩,⟨(R Z1918 u97 97),(R u127 Z3251 127),(R Z5670 u36 36),(R Z7758 u98 98)⟩⟩,⟨⟨(R u76 (R (R Z617 u68 68) u74 74) 76),Z2303,Z3739,Z6292⟩,⟨Z980,(R u113 Z2633 113),(R Z5083 u86 86),(R (R Z6890 u70 70) u74 74)⟩,⟨Z1502,(R u127 Z3049 127),(R Z5303 u84 84),Z7321⟩,⟨(R Z1950 u54 54),(R u127 (R u126 Z3294 126) 127),(R Z5765 u36 36),(R Z1950 u54 54)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u12 12) u36 36),Z2084,Z3412,Z5922⟩,⟨(R u15 Z741 15),(R u126 Z2377 126),Z3848,Z6588⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u118 (R (R Z2802 u86 86) u114 114) 118),(R Z5173 u106 106),(R Z6991 u70 70)⟩,⟨Z1629,Z3117,(R Z5369 u86 86),(R Z7633 u98 98)⟩⟩,⟨⟨(R u15 Z305 15),Z2153,Z3591,(R Z6068 u70 70)⟩,⟨(R u15 Z760 15),Z2475,(R (R Z4774 u36 36) u84 84),(R (R Z6720 u68 68) u70 70)⟩,⟨Z1341,Z2859,(R Z5214 u84 84),(R Z7057 u74 74)⟩,⟨Z1797,(R u126 (R u118 Z3217 118) 126),(R Z5464 u36 36),(R Z7705 u104 104)⟩⟩,⟨⟨(R (R Z484 u2 2) u26 26),Z2248,Z3663,(R Z6168 u74 74)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u49 Z2543 49),(R (R Z5066 u84 84) u106 106),(R (R Z6822 u68 68) u104 104)⟩,⟨(R u90 Z1433 90),(R u113 Z2955 113),(R (R Z5271 u36 36) u84 84),(R (R Z7131 u74 74) u98 98)⟩,⟨Z1924,(R u127 Z3258 127),(R Z5708 u36 36),(R Z7799 u104 104)⟩⟩,⟨⟨(R u79 Z647 79),Z2321,Z3760,Z6416⟩,⟨Z1046,Z2645,(R Z5120 u106 106),(R (R Z6900 u70 70) u74 74)⟩,⟨(R u126 Z1530 126),(R u127 Z3057 127),(R Z5316 u86 86),Z7347⟩,⟨Z1990,(R u127 Z3298 127),(R Z5775 u36 36),Z1990⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z2108,Z3465,(R Z5980 u68 68)⟩,⟨(R u79 Z745 79),(R u126 Z2394 126),Z3868,Z6620⟩,⟨Z1235,(R u63 Z2814 63),Z5183,(R (R Z6996 u70 70) u98 98)⟩,⟨Z1655,Z3122,(R (R (R Z5375 u36 36) u86 86) u106 106),Z7640⟩⟩,⟨⟨(R u79 Z334 79),Z2198,Z3616,(R Z6092 u70 70)⟩,⟨(R u15 Z767 15),Z2479,(R (R Z4789 u36 36) u86 86),(R (R Z6737 u68 68) u74 74)⟩,⟨Z1392,(R (R Z2885 u24 24) u54 54),(R (R Z5248 u36 36) u84 84),(R Z7071 u74 74)⟩,⟨(R (R Z1817 u67 67) u97 97),(R u126 (R u118 Z3223 118) 126),(R Z5608 u36 36),Z7731⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z2276,Z3684,Z6248⟩,⟨Z922,(R u49 Z2597 49),(R Z5075 u86 86),(R Z6836 u68 68)⟩,⟨Z1470,(R Z2986 u62 62),(R (R Z5278 u84 84) u106 106),(R Z7151 u74 74)⟩,⟨Z1929,(R u63 Z3270 63),(R Z5733 u106 106),Z7841⟩⟩,⟨⟨Z688,Z2345,Z3764,Z6460⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R Z2671 u36 36),Z5136,(R Z6960 u70 70)⟩,⟨(R u126 (R u90 Z1539 90) 126),Z3068,(R Z5341 u86 86),(R Z7356 u98 98)⟩,⟨(R Z2027 u104 104),Z3320,(R Z5797 u106 106),(R Z2027 u104 104)⟩⟩⟩,⟨⟨⟨Z261,(R (R (R Z2134 u73 73) u97 97) u106 106),Z3538,(R Z6016 u68 68)⟩,⟨(R u79 Z749 79),(R u63 (R u15 Z2417 15) 63),(R Z4125 u86 86),Z6664⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u127 Z2837 127),(R (R (R Z5198 u36 36) u84 84) u86 86),(R Z7011 u70 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u127 (R u126 Z3153 126) 127),(R (R Z5380 u36 36) u86 86),(R Z7660 u104 104)⟩⟩,⟨⟨Z366,Z2217,Z3632,(R Z6112 u74 74)⟩,⟨(R u79 Z787 79),(R u49 Z2509 49),(R Z4860 u36 36),(R (R Z6745 u68 68) u74 74)⟩,⟨Z1403,(R u118 (R u88 Z2900 88) 118),(R Z5259 u84 84),(R (R Z7100 u74 74) u104 104)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u104 104),(R u63 Z3238 63),Z5659,(R (R Z7749 u98 98) u104 104)⟩⟩,⟨⟨(R u76 (R (R Z612 u68 68) u74 74) 76),(R u76 Z2287 76),Z3719,(R Z6256 u98 98)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u113 Z2622 113),(R Z5079 u86 86),(R Z6873 u68 68)⟩,⟨Z1495,(R u126 (R u90 Z3004 90) 126),(R (R Z5294 u84 84) u106 106),(R Z7162 u74 74)⟩,⟨Z1937,(R u63 Z3274 63),(R Z5756 u36 36),Z1937⟩⟩,⟨⟨(R Z720 u74 74),Z2352,Z3797,Z6524⟩,⟨(R Z1154 u24 24),(R (R Z2699 u84 84) u114 114),Z5146,(R Z6974 u70 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3086,(R (R Z5353 u36 36) u86 86),Z7423⟩,⟨Z2034,Z3357,(R Z5819 u106 106),Z2034⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p11526 ok11526)
