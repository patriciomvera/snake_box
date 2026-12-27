import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s27543 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 1098976173398622258) (lf 90117)) (node (lf 3020251149) (lf 8264916056523206393896) (lf 3020251149) (lf 3020251149)) (node (lf 15101206735) (lf 9150512907644345892928) (lf 15101206735) (lf 15101206735)) (node (lf 1135039063399366828) (lf 1044916484389896200) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10537246859) (lf 1080971124496269356) (lf 8560235114981610897478) (lf 10537246859)) (node (lf 64325255864357) (lf 963864884029063212) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106587159) (lf 12818571352) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 129749620555784) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107389979) (lf 1135014321366990912) (lf 6107389979) (lf 6107389979)) (node (lf 4362444829) (lf 9150593961442522431532) (lf 4362444829) (lf 4362444829)) (node (lf 1135030266232520860) (lf 1004423673115541524) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056887) (lf 828743701202665492) (lf 1056887) (lf 1056887))) (node (node (lf 1026915284114751620) (lf 85767007666204) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7046995977) (lf 1008911876090232884) (lf 7046995977) (lf 7046995977)) (node (lf 7986798631) (lf 1004411581708681284) (lf 7986798631) (lf 7986798631)) (node (lf 3326259) (lf 8707773020082839044132) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597579) (lf 107212853116956) (lf 945857082723811384) (lf 1597579)) (node (lf 130303739076749) (lf 92364077432872) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410819158163) (lf 9298239982621621616704) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507192107241) (lf 882796790993436680) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1704078) (lf 102265520603188) (lf 8707854105766852788298) (lf 1704078)) (node (lf 9076653869361651925158) (lf 7084387488397454164012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 122608700391432) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528305946681) (lf 8560036924712169029644) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127537679366701088780) (lf 1008922877850550356) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 532537) (lf 1080963973643681838) (lf 532537) (lf 532537)) (node (lf 106390194929471083827036192) (lf 945860936114782244) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067569) (lf 990873288056700948) (lf 8658067569) (lf 8658067569))) (node (node (lf 8486322021408760414342) (lf 8855274910680699322396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173398212802) (lf 1117009263874179124) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528037642281) (lf 108864469663814) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424585) (lf 882796792335859750) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221666949) (lf 774711505823563816) (lf 7748542345840383574084) (lf 13221666949)) (node (lf 7583670313) (lf 9298023796645367906344) (lf 7583670313) (lf 7583670313)) (node (lf 64327135158341) (lf 1117012562409111628) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 1044932977064558600) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 878307492667850806) (lf 1099008059235991640) (lf 46732801187861)) (node (lf 136901614297257) (lf 9150449846254446313516) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555817045) (lf 134153237331976) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615707) (lf 7453376395475658784780) (lf 8389615707) (lf 8389615707))) (node (node (lf 1826971) (lf 1117015865977405536) (lf 1826971) (lf 1826971)) (node (lf 97926681115943859833552900) (lf 123151745384494) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1004423674323501094) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 765702102512386084) (lf 3293449) (lf 3293449))) (node (node (lf 7046897705) (lf 1116978477548535836) (lf 7046897705) (lf 7046897705)) (node (lf 59928820162573) (lf 7600923349557583544374) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 1004423677142073424) (lf 7315742763) (lf 7315742763)) (node (lf 3391835) (lf 7305793452179133595690) (lf 3391835) (lf 3391835)))) (node (node (node (lf 5033517067) (lf 107213926858796) (lf 1062957271447437380) (lf 5033517067)) (node (lf 1089973376620322978) (lf 864785690750468140) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510330785941) (lf 9150566961834990714964) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028083) (lf 936857579513495560) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1761431) (lf 105564055633984) (lf 1761431) (lf 1761431)) (node (lf 1126004372998078618) (lf 7896161321232462676012) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725718556749) (lf 1044957718492545036) (lf 68725718556749) (lf 68725718556749)) (node (lf 8389615733) (lf 9003074034455920082956) (lf 8389615733) (lf 8389615733))) (node (node (lf 1400995) (lf 7822194192156302082076) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 963870381587218484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564517) (lf 105015306551346) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 8707691955289546227748) (lf 3260709) (lf 3260709))) (node (node (lf 90068884532266470469812234) (lf 8855446047466539712540) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8191291231262545068174) (lf 1008908577555447866) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792233005) (lf 1062972122370768988) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244397) (lf 9003074050948594499626) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 155659) (lf 3391869) (lf 7305793459875714990136) (lf 155659)) (node (lf 3020201997) (lf 92362466770984) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 8855392024062220468288) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 765702099425329160) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611119757) (lf 10939170862) (lf 1098987168514900038) (lf 11611119757)) (node (lf 7852171285) (lf 1116987273641361452) (lf 7852171285) (lf 7852171285)) (node (lf 1108007568553951430) (lf 122605478772744) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130775) (lf 1062977062656868360) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698127515) (lf 119859854393420) (lf 14698127515) (lf 14698127515)) (node (lf 8389042221) (lf 9298276000423524368428) (lf 8389042221) (lf 8389042221)) (node (lf 778331) (lf 1062972117538930708) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 8117450179329202356244) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 56628540203047) (lf 981870486713958428) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159817) (lf 116553870311476) (lf 7047159817) (lf 7047159817)) (node (lf 16577798375) (lf 945863686705791044) (lf 16577798375) (lf 16577798375)) (node (lf 3522871) (lf 990882084149723172) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 878307490923020316) (lf 1098979471933505592) (lf 2483101701)) (node (lf 129753983303820) (lf 1080956277062271016) (lf 129753983303820) (lf 129753983303820)) (node (lf 8043744303020015894674) (lf 1008919572671742028) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124990184) (lf 1044926379994693640) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5570207763) (lf 13086851124) (lf 1044949469739286608) (lf 5570207763)) (node (lf 1515577) (lf 8043618180232095678508) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 122609103093768) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445145505848) (lf 8707628891700623392780) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506572181645) (lf 981902379597906006) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 1008908577555300398) (lf 565315) (lf 565315)) (node (lf 843877) (lf 1044957720103157796) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 9003056024455457079316) (lf 8658034785) (lf 8658034785))) (node (node (lf 31338833174565) (lf 7600923335263932383260) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058124478159274122) (lf 1117010363385823284) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803301) (lf 1044957722384859206) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408207) (lf 891803991590617126) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764803079) (lf 107213658374184) (lf 8707773037675025088580) (lf 4764803079)) (node (lf 1369155863667130408) (lf 1080956277062467624) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 64327403610181) (lf 1135030259721961548) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315699) (lf 101160975794184) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840616371454885892) (lf 1008913531129298998) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711688377) (lf 963864884029259820) (lf 16711688377) (lf 16711688377)) (node (lf 51133398294605) (lf 1004392886252634124) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980599027) (lf 8707754992490189996044) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564815) (lf 7084306414808068325404) (lf 1564815) (lf 1564815)) (node (lf 1026937276495052932) (lf 963886874261880878) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925283) (lf 1098983323579875366) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 6789203550022498926628) (lf 3293453) (lf 3293453))) (node (node (lf 128105521160359) (lf 9150512887853136592924) (lf 128105521160359) (lf 128105521160359)) (node (lf 59929625468941) (lf 8265006136212335362102) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726091) (lf 1044957723190165586) (lf 15906726091) (lf 15906726091)) (node (lf 3375457) (lf 8707746001783609655338) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13624254603) (lf 864785690750451747) (lf 9003002007648207601732) (lf 13624254603)) (node (lf 3825639475) (lf 963864884029014060) (lf 3825639475) (lf 3825639475)) (node (lf 134705007206597) (lf 8265123247394833252438) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028053) (lf 1098987168514752520) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429642887) (lf 954870336271843392) (lf 14429642887) (lf 14429642887)) (node (lf 4362559533) (lf 9150539918246993887276) (lf 4362559533) (lf 4362559533)) (node (lf 123709890978005) (lf 1099000914021089292) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389501021) (lf 738671708655091732) (lf 8389501021) (lf 8389501021))) (node (node (lf 88253503491431971867082756) (lf 9297933718055750565916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294601) (lf 864793387331960884) (lf 4765294601) (lf 4765294601)) (node (lf 15638241477) (lf 1044957721042681906) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 882795692824231972) (lf 3211559) (lf 3211559))) (node (node (lf 1053944578930204834) (lf 9298239962830412316700) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1712209) (lf 9298167921729048674362) (lf 1712209) (lf 1712209)) (node (lf 139104396091627) (lf 1099005865245966440) (lf 139104396091627) (lf 139104396091627)) (node (lf 3441009) (lf 7453367409167124955186) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 7674737348549831868472) (lf 1204357)) (node (lf 7315234829) (lf 954855485616799784) (lf 7315234829) (lf 7315234829)) (node (lf 50033483997203) (lf 8855401031261475225664) (lf 50033483997203) (lf 50033483997203)) (node (lf 16040943823) (lf 891802890870751240) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171595) (lf 13086851118) (lf 8707908146763358076998) (lf 1171595)) (node (lf 30239992635415) (lf 819749695282135084) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 122606686879752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 6125057699778824273932) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 138551552344140) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 5100699694) (lf 1564735) (lf 1564735)) (node (lf 1827035) (lf 860280998322323492) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 891794095985967124) (lf 2056383) (lf 2056383))) (node (node (lf 88859811084653856798556166) (lf 1134992876326256668) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 136347495530548) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1044957722250641476) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 9003001990056021557284) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 963877533110681628) (lf 7453376426261984362564) (lf 4630618117)) (node (lf 91277957943849737030778894) (lf 7084387486198430908456) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1744981) (lf 1080980466318344268) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 909820588183601160) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 123158389325876) (lf 1062964968028831826) (lf 12013707411)) (node (lf 66524816023607) (lf 9297996777246626889772) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439179) (lf 12818513928) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238713) (lf 7305793435686459179020) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 120956816408716) (lf 1117010366271782998) (lf 120956816408716) (lf 120956816408716)) (node (lf 1614019) (lf 927847081589604398) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 1099000915631702052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 7674593222366639472676) (lf 3162371) (lf 3162371))) (node (node (lf 7046766631) (lf 8855301932278463594524) (lf 7046766631) (lf 7046766631)) (node (lf 59928551710789) (lf 1135026961187029044) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664621465828) (lf 1004417079669555274) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3539279) (lf 936839987864404006) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208417415) (lf 927848736896958504) (lf 8560226106682844512324) (lf 11208417415)) (node (lf 32439284424723) (lf 8265105207707556298792) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132995510293) (lf 8265105228598277226574) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867093) (lf 909834881834975240) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537312389) (lf 927843788759089210) (lf 10537312389) (lf 10537312389)) (node (lf 3959840811) (lf 1116987273641558060) (lf 3959840811) (lf 3959840811)) (node (lf 51133398229021) (lf 882810539720867852) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846315739) (lf 8707773006888699510796) (lf 16846315739) (lf 16846315739))) (node (node (lf 6509830173) (lf 8855193845887406506012) (lf 6509830173) (lf 6509830173)) (node (lf 5302181895) (lf 1135026961187029038) (lf 5302181895) (lf 5302181895)) (node (lf 7315726437) (lf 105014769680426) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 801730899531415588) (lf 3326229) (lf 3326229))) (node (node (lf 127554691580068) (lf 9298113862040845713436) (lf 127554691580068) (lf 127554691580068)) (node (lf 1695823) (lf 1008906378532192310) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 122610311200856) (lf 16846250155) (lf 16846250155)) (node (lf 3490145) (lf 8707755008982864412714) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13624369291) (lf 94568939356204) (lf 909835982286176326) (lf 13624369291)) (node (lf 3557187605) (lf 1116987273641312300) (lf 3557187605) (lf 3557187605)) (node (lf 1098999269653364932) (lf 9150666042126304673878) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135043461982863588) (lf 1062960569982205960) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1228948) (lf 981891934036115520) (lf 1228948) (lf 1228948)) (node (lf 3959857181) (lf 8855401020266358947884) (lf 3959857181) (lf 3959857181)) (node (lf 121510733455517) (lf 860280997248581652) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067180253) (lf 8707610881700160389140) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88255274414894044026257412) (lf 954848888547033116) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047159879) (lf 1080966172666970164) (lf 7047159879) (lf 7047159879)) (node (lf 15906676901) (lf 105015709204536) (lf 15906676901) (lf 15906676901)) (node (lf 3195179) (lf 7453376408669798318116) (lf 3195179) (lf 3195179))) (node (node (lf 1417261) (lf 6715389554328785485864) (lf 1417261) (lf 1417261)) (node (lf 6510223439) (lf 963875879145537600) (lf 6510223439) (lf 6510223439)) (node (lf 132507057823917) (lf 882782497342062600) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178869) (lf 9002893911361545863218) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335431) (lf 774708756574732316) (lf 9002920936257845018680) (lf 1335431)) (node (lf 7315234829) (lf 1134999473395974184) (lf 7315234829) (lf 7315234829)) (node (lf 120410953392339) (lf 8855446067257749012544) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584194665) (lf 1044925280483049480) (lf 7584194665) (lf 7584194665))) (node (node (lf 14026924173) (lf 131952334995502) (lf 8707809069770579001418) (lf 14026924173)) (node (lf 101717107957927) (lf 8264961094718503436332) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 105015708942344) (lf 6510288983) (lf 6510288983)) (node (lf 2039929) (lf 738667310608580620) (lf 2039929) (lf 2039929))) (node (node (lf 1946329101) (lf 1080977173353726030) (lf 1946329101) (lf 1946329101)) (node (lf 1581247) (lf 136347495333934) (lf 1581247) (lf 1581247)) (node (lf 106390194929471084095537232) (lf 882810541331480612) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1958111) (lf 8707800032884510294036) (lf 1958111) (lf 1958111))) (node (node (lf 127005875298439) (lf 8855256896282189807644) (lf 127005875298439) (lf 127005875298439)) (node (lf 99740291179273090748661770) (lf 1117005965339246644) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266164902) (lf 1062972120760156228) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260741) (lf 7305676356389798494246) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000375941) (lf 1116999920441557020) (lf 8560181070686570725444) (lf 10000375941)) (node (lf 4362461225) (lf 7896071247040891846696) (lf 4362461225) (lf 4362461225)) (node (lf 48933972369429) (lf 1008923970718318668) (lf 48933972369429) (lf 48933972369429)) (node (lf 7718199347) (lf 1098971775351734280) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 138549404860468) (lf 1062970465587003480) (lf 12013756563)) (node (lf 66524816023593) (lf 7896071249239915102252) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675162) (lf 127556167467016) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905708339384) (lf 8117450174931155845132) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 86441664369572614215221262) (lf 1080983770423492698) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 1080969471201902638) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 945860936248999974) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 6789167521225479897124) (lf 3293443) (lf 3293443))) (node (node (lf 2751766537) (lf 963856087936237596) (lf 2751766537) (lf 2751766537)) (node (lf 59928551710733) (lf 1117024657037197364) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117024664621465768) (lf 1062972121162809418) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359063) (lf 8707908129171172032550) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1188972292462395396) (lf 1080971124227833896) (lf 8707809066472044118084) (lf 1188972292462395396)) (node (lf 102816619585683) (lf 9298167911833444024360) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762089264516544363790356) (lf 8265105231896812109908) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434676557187077582389300) (lf 1044942872669356040) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5838921751) (lf 1008913531397734458) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 8265069181109560524844) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555767837) (lf 105012756414476) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 990868890010189836) (lf 16846119099) (lf 16846119099))) (node (node (lf 352291) (lf 6715389547731715719196) (lf 352291) (lf 352291)) (node (lf 1035945575865442498) (lf 1135039055815114798) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852630117) (lf 1062972119015325738) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 9002812838871671652388) (lf 3522847) (lf 3522847))) (node (node (lf 58827831894059) (lf 9150548916650155622428) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912858300615) (lf 8265006138411358617658) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722662989) (lf 134153237332056) (lf 62129722662989) (lf 62129722662989)) (node (lf 3309923) (lf 990885382684606506) (lf 3309923) (lf 3309923)))) (node (node (node (lf 42333143932933) (lf 981879287706239020) (lf 9002920943954426413126) (lf 42333143932933)) (node (lf 64324987412501) (lf 864785690750517292) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002017000365523092) (lf 9298276025712291807322) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135043461982748884) (lf 115454627168264) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1507476) (lf 1080971125838446656) (lf 1507476) (lf 1507476)) (node (lf 8389091357) (lf 8855419034664868462636) (lf 8389091357) (lf 8389091357)) (node (lf 139103322218653) (lf 1004410478975811604) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105000128732) (lf 7748434233061047418900) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 774711505958748292) (lf 1134992876326207516) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7047094341) (lf 927847081589604404) (lf 7047094341) (lf 7047094341)) (node (lf 9003074085041038983332) (lf 1099000916973879352) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178801) (lf 9002902910864219226148) (lf 3178801) (lf 3178801))) (node (node (lf 7315234859) (lf 7600833269868454576168) (lf 7315234859) (lf 7315234859)) (node (lf 7583965261) (lf 1116998268757835840) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368016167084) (lf 801722100888010760) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3252619) (lf 8707773027779420438578) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 9003001997752602951730) (lf 155653)) (node (lf 7315234859) (lf 8855211866882985787432) (lf 7315234859) (lf 7315234859)) (node (lf 16174948559) (lf 9298086860234290741312) (lf 16174948559) (lf 16174948559)) (node (lf 1957999) (lf 1062930883167813640) (lf 1957999) (lf 1957999))) (node (node (lf 11610988683) (lf 1116987276527599660) (lf 990900775847395398) (lf 11610988683)) (node (lf 64325255864341) (lf 981879282806980652) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 105012755791880) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 134148203937800) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361555) (lf 113262784528460) (lf 10537361555) (lf 10537361555)) (node (lf 8389140525) (lf 9298167914032467279916) (lf 8389140525) (lf 8389140525)) (node (lf 1135028616763703452) (lf 1044940126843371540) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007735) (lf 7305793440084505690132) (lf 1007735) (lf 1007735))) (node (node (lf 1368103) (lf 927827290380206108) (lf 1368103) (lf 1368103)) (node (lf 7047159889) (lf 1080969471201902644) (lf 7047159889) (lf 7047159889)) (node (lf 6912794663) (lf 909834889686761540) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 936838888352776228) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 837759151358033948) (lf 990893079266000952) (lf 1597587)) (node (lf 95119165653132) (lf 927833887449972776) (lf 95119165653132) (lf 95119165653132)) (node (lf 133605361377491) (lf 9298276011418640646208) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107217) (lf 909818389160312840) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1704076) (lf 107214866432052) (lf 8707908148962381332554) (lf 1704076)) (node (lf 9076653869361651925142) (lf 837764093791649836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 108864469516296) (lf 8120901717) (lf 8120901717)) (node (lf 66527500640313) (lf 8707610877302113878028) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86322065875085) (lf 1080980471888609364) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581246) (lf 864793387331960878) (lf 1581246) (lf 1581246)) (node (lf 15101313244) (lf 1004418176631062564) (lf 15101313244) (lf 15101313244)) (node (lf 8658067553) (lf 1044916484390453268) (lf 8658067553) (lf 8658067553))) (node (node (lf 1035927981061849222) (lf 9150422815860589019164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 1135023662652096564) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121032745) (lf 122608834773062) (lf 8121032745) (lf 8121032745)) (node (lf 3162443) (lf 8707745999584586399782) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 774711499381112872) (lf 909834882774548548) (lf 13221798021)) (node (lf 7583834157) (lf 954855485617045544) (lf 7583834157) (lf 7583834157)) (node (lf 46734814781461) (lf 1135026961187029068) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 1062947375842476040) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801122309) (lf 107214598144054) (lf 8707908158857985982556) (lf 46732801122309)) (node (lf 16711622839) (lf 9298023798844391161900) (lf 16711622839) (lf 16711622839)) (node (lf 53332555817037) (lf 134155384815624) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389615675) (lf 7748524300655548481548) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237135) (lf 1135030264486920288) (lf 1237135) (lf 1237135)) (node (lf 125358554259650) (lf 131948912148526) (lf 125358554259650) (lf 125358554259650)) (node (lf 1892515) (lf 1044940128051331110) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 8560054952304818077732) (lf 3178765) (lf 3178765))) (node (node (lf 7046766601) (lf 1134992876326453276) (lf 7046766601) (lf 7046766601)) (node (lf 59929625468997) (lf 7822284278442500816950) (lf 59929625468997) (lf 59929625468997)) (node (lf 7181262891) (lf 1044957723055947856) (lf 7181262891) (lf 7181262891)) (node (lf 3473755) (lf 7453367404769078444074) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9597722763) (lf 819749701120606252) (lf 1098986069003272260) (lf 9597722763)) (node (lf 1089971177395601554) (lf 94563100639276) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470319301) (lf 9298140914424935563348) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641320661) (lf 108857557303304) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159251) (lf 107215269232704) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998013082) (lf 8043735273822407524396) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 51132995575837) (lf 1062954524816015372) (lf 51132995575837) (lf 51132995575837)) (node (lf 68727329366109) (lf 6567779561946705330196) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1466531) (lf 8264916049926136627228) (lf 1466531) (lf 1466531)) (node (lf 5436399685) (lf 1008906378532012084) (lf 5436399685) (lf 5436399685)) (node (lf 6778560549) (lf 122607492595762) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 9002839860469435924516) (lf 3309861) (lf 3309861))) (node (node (lf 102815948431499) (lf 9150593952646429409308) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125297806) (lf 1080966172667117626) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623630630956) (lf 1099000919389798492) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3342701) (lf 828760193877082162) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 882806687940509752) (lf 77978150488493595035746308)) (node (lf 7315234853) (lf 837761893560336424) (lf 7315234853) (lf 7315234853)) (node (lf 50033618231379) (lf 9150539929242110165056) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194347) (lf 801730896981164040) (lf 16175194347) (lf 16175194347))) (node (node (lf 774704907278172292) (lf 13086654510) (lf 8560280150977884684358) (lf 774704907278172292)) (node (lf 64324987297813) (lf 1135001672419278892) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 105014366601224) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130743) (lf 1099005860212703240) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627475) (lf 123158389325900) (lf 12550627475) (lf 12550627475)) (node (lf 8389042205) (lf 100059182432302) (lf 8389042205) (lf 8389042205)) (node (lf 778327) (lf 1098983322371915796) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 8560172037099036901396) (lf 2056439) (lf 2056439))) (node (node (lf 56628540137479) (lf 1008892084880834588) (lf 56628540137479) (lf 56628540137479)) (node (lf 12101532535098593296452) (lf 119852807847988) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15638257863) (lf 122608700555332) (lf 15638257863) (lf 15638257863)) (node (lf 3277113) (lf 1044925280483475492) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630585349) (lf 107212853313564) (lf 8707908139066776682552) (lf 4630585349)) (node (lf 1062944631225090188) (lf 1116985074618105896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8929188018558074372242) (lf 963886874261880908) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507124990160) (lf 1062940778772611080) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5570453523) (lf 116553870237748) (lf 9003074071839315427408) (lf 5570453523)) (node (lf 35737953558581) (lf 8264979109117012951084) (lf 35737953558581) (lf 35737953558581)) (node (lf 104575551798932480008470554) (lf 122609505796104) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 113643749955257345633878072) (lf 9002776796880513089548) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 86321998758028) (lf 1008923975214694486) (lf 86321998758028) (lf 86321998758028)) (node (lf 581699) (lf 1080966172666970158) (lf 581699) (lf 581699)) (node (lf 942181) (lf 1062954526426628132) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 6789149506826970382372) (lf 8658034753) (lf 8658034753))) (node (node (lf 22542605918217) (lf 7822284264148849655836) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 1135024762163740724) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388457) (lf 1062958370958917695) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440975) (lf 8560181054193896308774) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4765048839) (lf 107213658423336) (lf 9002920942854914785348) (lf 4765048839)) (node (lf 1369155863667114024) (lf 1134999473396219944) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 48933972254741) (lf 1135039055815114828) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 1044936275599491080) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981059645553156100) (lf 864793393975787578) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16711622825) (lf 981879282807177260) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605909) (lf 860280996711710732) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599019) (lf 7748542315054057996300) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826959) (lf 756690504405811228) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 1080980466318344238) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 882810541734133802) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 7231925407792333471780) (lf 3326221) (lf 3326221))) (node (node (lf 128105521160357) (lf 9298086840443081441308) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947140) (lf 8855301946572114755638) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 1062972121699680338) (lf 15906726059) (lf 15906726059)) (node (lf 3408225) (lf 9002893906963499352106) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11476787339) (lf 864785697394393132) (lf 8707908145663846449220) (lf 11476787339)) (node (lf 31339638579237) (lf 981879282806931500) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 8855419057754612645974) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641205973) (lf 111056580591624) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429905047) (lf 963875884313002048) (lf 14429905047) (lf 14429905047)) (node (lf 4362559517) (lf 9298113870836938735660) (lf 4362559517) (lf 4362559517)) (node (lf 139103322218715) (lf 860277698713649172) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419804) (lf 8560027921910960783380) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88255274414894044227608610) (lf 85765397004316) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5973352519) (lf 102259682132020) (lf 5973352519) (lf 5973352519)) (node (lf 15638241445) (lf 1062972119552196658) (lf 15638241445) (lf 15638241445)) (node (lf 3227943) (lf 8560172045895129923620) (lf 3227943) (lf 3227943))) (node (node (lf 1053936882281627786) (lf 9298275991627431346204) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436465229) (lf 9298239979323086733370) (lf 5436465229) (lf 5436465229)) (node (lf 132507057873069) (lf 1099005867393450088) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457393) (lf 7674728338052042227762) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 891813887195267128) (lf 1597573)) (node (lf 3020201997) (lf 1008898681950552104) (lf 3020201997) (lf 3020201997)) (node (lf 50033618214931) (lf 9150548936441364922432) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040911055) (lf 936838887815544840) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171591) (lf 116561319460910) (lf 9003056051943247773766) (lf 1171591)) (node (lf 93696104730989123407855654) (lf 7600878308063751618604) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 105014769303560) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 6272631652368769122316) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 954876383787122766) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 116553870114862) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 1004396186398179364) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 8560181044298291658772) (lf 2023663) (lf 2023663))) (node (node (lf 88859811120682653817520134) (lf 7084369465202851627036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033081294923) (lf 138546787221556) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781959) (lf 1062957271447273535) (lf 16577781959) (lf 16577781959)) (node (lf 3178821) (lf 8707908128071660404772) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 981891931620196380) (lf 7674737355146901635140) (lf 2483200005)) (node (lf 3154485289) (lf 864783492532666408) (lf 3154485289) (lf 3154485289)) (node (lf 51133264076883) (lf 1117009263874179148) (lf 51133264076883) (lf 51133264076883)) (node (lf 8255348851) (lf 93464394285064) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161191059) (lf 131954482479156) (lf 1098993765584666706) (lf 14161191059)) (node (lf 66524279136297) (lf 864785691555921964) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139035) (lf 14965997576) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905708437736) (lf 7453367388276404027404) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 270359) (lf 1117010368419266646) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 954868679756480558) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 860285396503117862) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 747687704002871332) (lf 3187075) (lf 3187075))) (node (node (lf 31338833174537) (lf 9150449837458353291292) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 1080987063388209204) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063144) (lf 111063492919370) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162451) (lf 8707800042780114944038) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355901063) (lf 963877533915988008) (lf 8707800059272789360708) (lf 13355901063)) (node (lf 63225878470707) (lf 9150548923247225389096) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672045589) (lf 8855401038958056620110) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867061) (lf 936856480001851400) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14295474325) (lf 954870335869190202) (lf 14295474325) (lf 14295474325)) (node (lf 8254873651) (lf 1135001672419475500) (lf 8254873651) (lf 8254873651)) (node (lf 68725718605853) (lf 1004410478438940684) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 936825694213242892) (lf 16846315707) (lf 16846315707))) (node (node (lf 6510092321) (lf 9297915703657241051164) (lf 6510092321) (lf 6510092321)) (node (lf 118211393151111) (lf 1080987063388209198) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852597349) (lf 1004423674591936554) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 8117369123332002562084) (lf 3375389) (lf 3375389))) (node (node (lf 127555698237606) (lf 8043744272225569259548) (lf 127555698237606) (lf 127555698237606)) (node (lf 100949364644900102929465414) (lf 9150593966940080570422) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 127556167467096) (lf 15772246187) (lf 15772246187)) (node (lf 3514795) (lf 9002902914162754109482) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624500363) (lf 107213927055404) (lf 8117477228414757322822) (lf 13624500363)) (node (lf 7852171315) (lf 1135001672419229740) (lf 7852171315) (lf 7852171315)) (node (lf 990909030104334484) (lf 9150593986731289870426) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1135043461982863572) (lf 114355115524104) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12349259924) (lf 1008911880586788928) (lf 12349259924) (lf 12349259924)) (node (lf 8389091381) (lf 9150548925446248644652) (lf 8389091381) (lf 8389091381)) (node (lf 139103053766813) (lf 1004400583371014164) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527069) (lf 8707628896098669903892) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 95119098552453) (lf 1008892084880785436) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973270537) (lf 1116994970222805044) (lf 5973270537) (lf 5973270537)) (node (lf 16443547845) (lf 122607895248952) (lf 16443547845) (lf 16443547845)) (node (lf 3244331) (lf 891802892078989348) (lf 3244331) (lf 3244331))) (node (node (lf 3020251173) (lf 6862963506918730334248) (lf 3020251173) (lf 3020251173)) (node (lf 7583965263) (lf 981890277923455040) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091565) (lf 76971719622664) (lf 139104396091565) (lf 139104396091565)) (node (lf 3277173) (lf 891810588660383794) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1597575) (lf 878296495806578716) (lf 936849883469054008) (lf 1597575)) (node (lf 95119232770189) (lf 819747494782468136) (lf 95119232770189) (lf 95119232770189)) (node (lf 133605092925651) (lf 9150593972437638709312) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584194641) (lf 1062939679260966920) (lf 7584194641) (lf 7584194641))) (node (node (lf 1163404) (lf 131954482479150) (lf 9002956974950468698186) (lf 1163404)) (node (lf 135802102669491) (lf 8855256905078282829868) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769431) (lf 107756703440904) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440393785) (lf 8560027917512914272268) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 51129237020685) (lf 1135020368882270286) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 138546787024942) (lf 1564859) (lf 1564859)) (node (lf 106389051217826615441096736) (lf 1004410480049553444) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1958079) (lf 945837291514511380) (lf 1958079) (lf 1958079))) (node (node (lf 819747502366670982) (lf 7084387479601361141788) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99740291233316286277107722) (lf 1135020364117164084) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1908841) (lf 1098986074036666436) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 8707664934791293583398) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074117765) (lf 1134996726765027356) (lf 8707755023276515573828) (lf 11074117765)) (node (lf 7583686697) (lf 8265006128515753967656) (lf 7583686697) (lf 7583686697)) (node (lf 51132995625029) (lf 1080981565829988428) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 882803388063301640) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161240211) (lf 138546787147828) (lf 1098999263142838360) (lf 14161240211)) (node (lf 94300641436780481776877608) (lf 8043645201829859950636) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 9224371956933029609626) (lf 127558314950664) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905574121656) (lf 8560172032700990390284) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1269911) (lf 1135026965952036954) (lf 1269911) (lf 1269911)) (node (lf 5704884293) (lf 1116998268757737518) (lf 5704884293) (lf 5704884293)) (node (lf 1876131) (lf 105014501244966) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 7231889378995314442276) (lf 3318163) (lf 3318163))) (node (node (lf 7046766629) (lf 981870486714155036) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140421) (lf 1135039055815114804) (lf 51132727140421) (lf 51132727140421)) (node (lf 1117024664621449384) (lf 1099000918181838922) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3424599) (lf 9003074048749571244070) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1138699) (lf 94568939110444) (lf 9002956971651933814852) (lf 1138699)) (node (lf 133603213631667) (lf 94561490026540) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400518164) (lf 8855401042256591503444) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 112434528969722038816768052) (lf 1062957271447273480) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237139) (lf 1080966176089964602) (lf 1237139) (lf 1237139)) (node (lf 138001260044443) (lf 8855364991469339918380) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057741) (lf 122604942458892) (lf 68725987057741) (lf 68725987057741)) (node (lf 9298289549712696230074) (lf 1062926485121859596) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 417827) (lf 6862963500321660567580) (lf 417827) (lf 417827)) (node (lf 963883583311200390) (lf 837769590141796404) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315693637) (lf 1098983323848310826) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 7231952429390097743908) (lf 3178789) (lf 3178789))) (node (node (lf 90067113590792198824411146) (lf 9298122869240100470812) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131405666967755) (lf 8855301948771138011194) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930637) (lf 134155384815704) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342691) (lf 1044928579018358826) (lf 3342691) (lf 3342691)))) (node (node (node (lf 42334217805837) (lf 1008900885470511148) (lf 936857580050448454) (lf 42334217805837)) (node (lf 3825639461) (lf 94563100688428) (lf 3825639461) (lf 3825639461)) (node (lf 1098999269653250196) (lf 9150666047623862812768) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023543) (lf 1044950569250865160) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 1116998271643877440) (lf 1269787) (lf 1269787)) (node (lf 4362510381) (lf 9150566939844758159404) (lf 4362510381) (lf 4362510381)) (node (lf 139103053717661) (lf 1004413777510744084) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105000063196) (lf 801722103438393364) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1026915284316102818) (lf 819740897712701468) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5436383241) (lf 954868679756480564) (lf 5436383241) (lf 5436383241)) (node (lf 7047274567) (lf 891820483057057855) (lf 7047274567) (lf 7047274567)) (node (lf 3244337) (lf 7748542328248197529636) (lf 3244337) (lf 3244337))) (node (node (lf 3020251173) (lf 7822194198753371848744) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192781) (lf 1135012667535753280) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218402152620) (lf 882786895388639240) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3375481) (lf 8707800049377184710706) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 8707908135768241799218) (lf 286725)) (node (lf 59926403964941) (lf 9150359772062875484200) (lf 59926403964941) (lf 59926403964941)) (node (lf 16175079633) (lf 7896161332227578953792) (lf 16175079633) (lf 16175079633)) (node (lf 7584211023) (lf 1098959680723648520) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246853) (lf 1116999921515298860) (lf 1044943972181147718) (lf 10537246853)) (node (lf 3557072917) (lf 1008900880973856812) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215052822) (lf 122604941836296) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130803) (lf 1044956066809085960) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361547) (lf 116561319460940) (lf 10537361547) (lf 10537361547)) (node (lf 8389140509) (lf 9150666019036560490540) (lf 8389140509) (lf 8389140509)) (node (lf 1135030266232471708) (lf 1044957719029415956) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1007727) (lf 7748515297854340235284) (lf 1007727) (lf 1007727))) (node (node (lf 30239724216359) (lf 954848888547082268) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973352457) (lf 1116998268757737524) (lf 5973352457) (lf 5973352457)) (node (lf 108203214782563847118569510) (lf 1004413780731969604) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3424567) (lf 8560226089090658467876) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 878304192388087836) (lf 1044936275599753272) (lf 7158066364012550996100)) (node (lf 129753983303844) (lf 981877083783725096) (lf 129753983303844) (lf 129753983303844)) (node (lf 133605092909203) (lf 954876376337989708) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507192074449) (lf 91265370996744) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 105564055535668) (lf 9003074068540780544074) (lf 1204243)) (node (lf 9076653869361651826838) (lf 7822257251347178405932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967257) (lf 122608834625544) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445950812216) (lf 9002758782482003574796) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506572230805) (lf 1117009268907638868) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953567416) (lf 954865381221548078) (lf 12953567416) (lf 12953567416)) (node (lf 123709958095056) (lf 105014367027236) (lf 123709958095056) (lf 123709958095056)) (node (lf 8658067521) (lf 1098959680724205588) (lf 8658067521) (lf 8658067521))) (node (node (lf 1384489) (lf 9297996768450533867548) (lf 1384489) (lf 1384489)) (node (lf 1053955576127045770) (lf 1008923970718318644) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905372803303) (lf 1004423676470984774) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391821) (lf 9002893904764476096550) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 878296496611885096) (lf 8117477227315245695044) (lf 1105927)) (node (lf 7583834153) (lf 981877083783921704) (lf 7583834153) (lf 7583834153)) (node (lf 64327135158293) (lf 1080987063388209228) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 1098976173398310920) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046450943836164) (lf 954870335600754742) (lf 9003056064037875679324) (lf 10182981046450943836164)) (node (lf 12953526441) (lf 927836086473424940) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057755) (lf 860268902083624972) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 891789697939456012) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564823) (lf 6346436651858344083484) (lf 1564823) (lf 1564823)) (node (lf 116561454579844) (lf 1008919572671741998) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990891) (lf 1044957720237375526) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 8707628904894762926116) (lf 3244301) (lf 3244301))) (node (node (lf 101716168335525) (lf 7896134290838605381660) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132458639373) (lf 7896071254737473241142) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040960235) (lf 115461539430482) (lf 16040960235) (lf 16040960235)) (node (lf 3490139) (lf 882798991359115306) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10403029131) (lf 878301994438541356) (lf 8560280149878373056580) (lf 10403029131)) (node (lf 1089973376418857106) (lf 927836086473179180) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 117112149942421) (lf 9150593983432754987092) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576213) (lf 1044943972181000200) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642899) (lf 927847087293972544) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 8265096202707324796972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 1062972117002059788) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389566573) (lf 7231862348601457147924) (lf 8389566573) (lf 8389566573))) (node (node (lf 1351717) (lf 8855211860285916020764) (lf 1351717) (lf 1351717)) (node (lf 5973270597) (lf 1080963973643681844) (lf 5973270597) (lf 5973270597)) (node (lf 15906709733) (lf 990896933328093234) (lf 15906709733) (lf 15906709733)) (node (lf 3326245) (lf 7305793448880598712356) (lf 3326245) (lf 3326245))) (node (node (lf 129205167038635) (lf 9298167905236374257692) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125265038) (lf 1135009369000869946) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016382146554406048989228) (lf 1062977068226936936) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3285391) (lf 9002839868166017318962) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 8707746009480191049784) (lf 1106053)) (node (lf 368653) (lf 864783491727212584) (lf 368653) (lf 368653)) (node (lf 47834460741651) (lf 9298113881832055013440) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194343) (lf 828752495148040200) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 105564055535662) (lf 8707854103567829532742) (lf 1171471)) (node (lf 1499191) (lf 6863008545114027376684) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 122606552645640) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880279) (lf 1099008059235991560) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111123) (lf 131954482479180) (lf 14698111123) (lf 14698111123)) (node (lf 8388976669) (lf 102258474123310) (lf 8388976669) (lf 8388976669)) (node (lf 778319) (lf 1099000914557960212) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 8707745989688981749780) (lf 2056431) (lf 2056431))) (node (node (lf 88858040197222780681601030) (lf 1080949679992504348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12101532535098593296392) (lf 123151745384500) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 15638257831) (lf 1004423676336767044) (lf 15638257831) (lf 15638257831)) (node (lf 3277117) (lf 1062939679261392932) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1409392645) (lf 927848736091652124) (lf 9003056044246666379320) (lf 1409392645)) (node (lf 129753983254668) (lf 1134999473396023336) (lf 129753983254668) (lf 129753983254668)) (node (lf 8929206032956583854226) (lf 981901273039798348) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507124957392) (lf 882798990016725000) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10134659219) (lf 116561319460916) (lf 990907372917162066) (lf 10134659219)) (node (lf 66524279136309) (lf 8855274919476792344620) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357961242) (lf 115461539381256) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554745) (lf 8707664920497642422284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 990878240020267148) (lf 1008923977362178134) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 614467) (lf 1135009369000722478) (lf 614467) (lf 614467)) (node (lf 942183) (lf 1062972118612672548) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 7231871364596804927524) (lf 8657969249) (lf 8657969249))) (node (node (lf 57727112241189) (lf 7896071240443822080028) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132727140427) (lf 1008926169741606964) (lf 51132727140427) (lf 51132727140427)) (node (lf 136904835899561) (lf 1062958370959122502) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457359) (lf 8707755006783841157158) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208351879) (lf 864783498371137576) (lf 936856480538820676) (lf 11208351879)) (node (lf 1466419) (lf 8265096200508301541416) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 1135043453861691468) (lf 64327403610133) (lf 64327403610133)) (node (lf 9224480056519836713138) (lf 1062950674377408520) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312403) (lf 878307492936286266) (lf 10537312403) (lf 10537312403)) (node (lf 1116998273120780456) (lf 1008900880974053420) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 51133398294557) (lf 1004396184787566604) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599003) (lf 909804096448970764) (lf 16980599003) (lf 16980599003))) (node (node (lf 999903581216882830) (lf 7822176177757792567324) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 5839118407) (lf 1008923970718318638) (lf 5839118407) (lf 5839118407)) (node (lf 8929278100447367282850) (lf 1004410480452206634) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 7305712384087305895972) (lf 3277077) (lf 3277077))) (node (node (lf 101166412513444) (lf 8265096193911231774748) (lf 101166412513444) (lf 101166412513444)) (node (lf 100344237589254090412032012) (lf 9150449851752004452406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 1099000918718709842) (lf 16040943819) (lf 16040943819)) (node (lf 3440993) (lf 7453376411968333201450) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13624270987) (lf 864785690951942188) (lf 9003056050843736145988) (lf 13624270987)) (node (lf 64325255864371) (lf 1008900880973807660) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206549) (lf 8855446079352376918102) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664461525) (lf 990902974870536200) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416376981) (lf 963877535526600768) (lf 12416376981) (lf 12416376981)) (node (lf 8389140539) (lf 8043744281021662281772) (lf 8389140539) (lf 8389140539)) (node (lf 123709890977949) (lf 1004392886789505044) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245805) (lf 8707601874500905631764) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88255274378863047984037892) (lf 837755296490569756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094343) (lf 954865381221548084) (lf 7047094343) (lf 7047094343)) (node (lf 16443613413) (lf 1099000916571226162) (lf 16443613413) (lf 16443613413)) (node (lf 3260711) (lf 8707745998485074772004) (lf 3260711) (lf 3260711))) (node (node (lf 8633913990596238000266) (lf 774711497971826728) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412365) (lf 927847081589702720) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639725) (lf 1099008064269221996) (lf 139104127639725) (lf 139104127639725)) (node (lf 3482023) (lf 8560172053591711318066) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 8707755016679445807160) (lf 1138823)) (node (lf 7315234853) (lf 1080956277062221864) (lf 7315234853) (lf 7315234853)) (node (lf 102158438002440724053245970) (lf 9298122889031309770816) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1080995317913796814) (lf 90165859352584) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695887) (lf 117660831105070) (lf 9003074066341757288518) (lf 1695887)) (node (lf 93696104730989123407855638) (lf 7896026213243641315372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 105015306240008) (lf 5973401685) (lf 5973401685)) (node (lf 16577650871) (lf 6789140486433576091660) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618171440365453450) (lf 963883583041880142) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 123151745187886) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 1004400584444756004) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 9002902902068126203924) (lf 2023647) (lf 2023647))) (node (node (lf 100616656707719) (lf 7896026204447548293148) (lf 100616656707719) (lf 100616656707719)) (node (lf 58829174317131) (lf 1008919572671742004) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577781927) (lf 1062957277017636932) (lf 16577781927) (lf 16577781927)) (node (lf 3195205) (lf 9003056033251550101540) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 1008913529384468508) (lf 891820484265033796) (lf 4630683653)) (node (lf 4362461229) (lf 7600923341861002149928) (lf 4362461229) (lf 4362461229)) (node (lf 48933972369477) (lf 1135023662652096588) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679251) (lf 1044928579017981960) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013723795) (lf 136350381572148) (lf 9003074072938827055186) (lf 12013723795)) (node (lf 66524816023605) (lf 7600923344060025405484) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029675210) (lf 120959097602056) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531563521933496) (lf 7748515293456293724172) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 270351) (lf 1135024766928781398) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 981890277923356718) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 860288695038050342) (lf 1925349) (lf 1925349)) (node (lf 3252619) (lf 8117315080136474017828) (lf 3252619) (lf 3252619))) (node (node (lf 57727112241161) (lf 9298023790048298139676) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625469003) (lf 1117015860944044084) (lf 59929625469003) (lf 59929625469003)) (node (lf 1080992019110461608) (lf 122609103208522) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3277139) (lf 990883183661350950) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13356032135) (lf 1008898686447255592) (lf 945863679793578052) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 8855446054063609479208) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 9150593980134220103758) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305913909) (lf 107758045659144) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295408773) (lf 963877535123947578) (lf 14295408773) (lf 14295408773)) (node (lf 102816351084699) (lf 7822347323339725979692) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767885) (lf 1004413776973873164) (lf 53332555767885) (lf 53332555767885)) (node (lf 16846250203) (lf 8707809035685718540300) (lf 16846250203) (lf 16846250203))) (node (node (lf 303139) (lf 774704900902060060) (lf 303139) (lf 303139)) (node (lf 127007486173319) (lf 1117015860944044078) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047258181) (lf 1044957720505810986) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 8560090981101837107236) (lf 3391773) (lf 3391773))) (node (node (lf 127555698237604) (lf 8265105201110486532124) (lf 127555698237604) (lf 127555698237604)) (node (lf 100949364644900102929465358) (lf 7822284280641524072506) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 127558314950744) (lf 1941613) (lf 1941613)) (node (lf 3162467) (lf 936842186887659562) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1155085) (lf 927836092177694764) (lf 8560199086184591867974) (lf 1155085)) (node (lf 29140480991253) (lf 819749693805723692) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364884) (lf 9298167939321234718810) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1117027414004498644) (lf 1044949469739221000) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12349259924) (lf 1008913531800387648) (lf 12349259924) (lf 12349259924)) (node (lf 3959791645) (lf 9298122878036193493036) (lf 3959791645) (lf 3959791645)) (node (lf 139103322218709) (lf 860288693830090772) (lf 139103322218709) (lf 139103322218709)) (node (lf 1139548161054703836) (lf 7231925398996240449556) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 125905692598437) (lf 1080949679992455196) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047012361) (lf 1135009369000722484) (lf 7047012361) (lf 7047012361)) (node (lf 16443547813) (lf 1062954527768805432) (lf 16443547813) (lf 16443547813)) (node (lf 3326251) (lf 8560181053094384680996) (lf 3326251) (lf 3326251))) (node (node (lf 368683) (lf 7084324435803647606824) (lf 368683) (lf 368683)) (node (lf 62128917192783) (lf 1008911876090331200) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590573) (lf 1062926485121237000) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309941) (lf 8560181060790966075442) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204363) (lf 89620667023388) (lf 8707800052675719594040) (lf 1204363)) (node (lf 130303739125925) (lf 837761893560385576) (lf 130303739125925) (lf 130303739125925)) (node (lf 118211795902611) (lf 9298167925027583557696) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584161873) (lf 1098968476816801800) (lf 7584161873) (lf 7584161873))) (node (node (lf 13959807116) (lf 136352529055790) (lf 990902974870650954) (lf 13959807116)) (node (lf 101717107859607) (lf 9150404810258172526636) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901719) (lf 107764957872136) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077785) (lf 8707601870102859120652) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6241361941) (lf 963886881576763476) (lf 6241361941) (lf 6241361941)) (node (lf 1564855) (lf 837769590141796398) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095537184) (lf 1004411579561197604) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1126035162746568894) (lf 8117513229723985657876) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 1035927981128999074) (lf 837755297698627612) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99740291233317385788735498) (lf 963886874261880884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121032807) (lf 1099000917779185732) (lf 8121032807) (lf 8121032807)) (node (lf 3342661) (lf 7305793449980110340134) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 1135014318951071772) (lf 9002902928456405270596) (lf 13221601413)) (node (lf 7583834159) (lf 8855301938875533361192) (lf 7583834159) (lf 7583834159)) (node (lf 64327672045651) (lf 1008926169741606988) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 891810587452260360) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161436819) (lf 138551552344116) (lf 1062977062656868440) (lf 14161436819)) (node (lf 12953526455) (lf 8265006130714777223212) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 129755190755336) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 8707745985290935238668) (lf 2056315) (lf 2056315))) (node (node (lf 1269903) (lf 1080987068958376032) (lf 1269903) (lf 1269903)) (node (lf 5167947781) (lf 1135012667535654958) (lf 5167947781) (lf 5167947781)) (node (lf 1925351) (lf 122606687289382) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 7305676355290286866468) (lf 3326211) (lf 3326211))) (node (node (lf 57727112224777) (lf 1008892084881031196) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 1135043453861691444) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 114362027802704) (lf 1925227) (lf 1925227)) (node (lf 3490135) (lf 8707664936990316838954) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2885787659) (lf 107213926809644) (lf 990899676335767620) (lf 2885787659)) (node (lf 133602945163411) (lf 819749693805674540) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510330785989) (lf 9150548947436481200212) (lf 121510330785989) (lf 121510330785989)) (node (lf 112434676543674628493180980) (lf 1098986069003108360) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1237127) (lf 1116999922454822970) (lf 1237127) (lf 1237127)) (node (lf 855786745484361882) (lf 9150512896649229615148) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332555702301) (lf 1004423672578670604) (lf 53332555702301) (lf 53332555702301)) (node (lf 2072701) (lf 8707854071681992327180) (lf 2072701) (lf 2072701))) (node (node (lf 1351843) (lf 7084324429206577840156) (lf 1351843) (lf 1351843)) (node (lf 1035941177349128326) (lf 864791188308672564) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693605) (lf 882810542271004722) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 828752497295687716) (lf 3195173) (lf 3195173))) (node (node (lf 90068884532267570048622626) (lf 8265123215508996046876) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 131405666967751) (lf 9150449853951027707962) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930605) (lf 1044956072647655516) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424615) (lf 1062942977796276266) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9887797121270128132100) (lf 1008913530458210348) (lf 8560226107782356140102) (lf 9887797121270128132100)) (node (lf 3825639445) (lf 927836086473228332) (lf 3825639445) (lf 3825639445)) (node (lf 1761367) (lf 9298240000213807661152) (lf 1761367) (lf 1761367)) (node (lf 8121147507) (lf 120952453791752) (lf 8121147507) (lf 8121147507))) (node (node (lf 6107144219) (lf 1116999922857476160) (lf 6107144219) (lf 6107144219)) (node (lf 4362510365) (lf 9298140892434703007788) (lf 4362510365) (lf 4362510365)) (node (lf 1135030266232520916) (lf 105013293285396) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139104597410012) (lf 8560090972305744085012) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 8412490009117514285188) (lf 837755296490618908) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047159877) (lf 963875879145439284) (lf 7047159877) (lf 7047159877)) (node (lf 7047274535) (lf 891820491177246788) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 909817290588504100) (lf 3162419) (lf 3162419))) (node (node (lf 24741897609229) (lf 7895981175048344272936) (lf 24741897609229) (lf 24741897609229)) (node (lf 7584096337) (lf 8265069192104676802624) (lf 7584096337) (lf 7584096337)) (node (lf 1135039063399415980) (lf 891794094777597960) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3424633) (lf 9002956961756329164850) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155655) (lf 3244411) (lf 9003056040948131495986) (lf 155655)) (node (lf 368677) (lf 9297933724652820332584) (lf 368677) (lf 368677)) (node (lf 131956429430990) (lf 8265096213702441074752) (lf 131956429430990) (lf 131956429430990)) (node (lf 7584210991) (lf 747687700647411720) (lf 7584210991) (lf 7584210991))) (node (node (lf 11610988677) (lf 1135001675037114412) (lf 1062958370959065158) (lf 11610988677)) (node (lf 7852171301) (lf 1080958476085526572) (lf 7852171301) (lf 7852171301)) (node (lf 135804116164807) (lf 105013292728328) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 1062970465587003400) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550643867) (lf 117660831105100) (lf 12550643867) (lf 12550643867)) (node (lf 3557138461) (lf 9298239971626505338924) (lf 3557138461) (lf 3557138461)) (node (lf 794719) (lf 1062954525352886292) (lf 794719) (lf 794719)) (node (lf 974959) (lf 882786896731209748) (lf 974959) (lf 974959))) (node (node (lf 30239724199943) (lf 963856087936040988) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047094281) (lf 1135012667535654964) (lf 7047094281) (lf 7047094281)) (node (lf 16040927463) (lf 1004417079266902084) (lf 16040927463) (lf 16040927463)) (node (lf 3506487) (lf 8707800041680603316260) (lf 3506487) (lf 3506487)))) (node (node (node (lf 872488965) (lf 864780749122306076) (lf 1062950674377670712) (lf 872488965)) (node (lf 1062944631225090188) (lf 1008898681950601256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8929206034056162730178) (lf 963883575726948428) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507057856721) (lf 990883183660941320) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3422724115) (lf 107215269134388) (lf 990906273405534288) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 7896044227642150830124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 111063492804616) (lf 1794139) (lf 1794139)) (node (lf 113643491687329514818043960) (lf 765688908372852748) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 121506572230797) (lf 1135023667417153620) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 981886979388424238) (lf 1597507) (lf 1597507)) (node (lf 15101313232) (lf 122606553071652) (lf 15101313232) (lf 15101313232)) (node (lf 8658034801) (lf 8707908119275567382548) (lf 8658034801) (lf 8658034801))) (node (node (lf 2751782949) (lf 864776895462899740) (lf 2751782949) (lf 2751782949)) (node (lf 1053962173196812426) (lf 1080981565829988404) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132506789404841) (lf 1044943978019749958) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359055) (lf 7453376409769309945894) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617319431) (lf 92369915854888) (lf 8560199085085080240196) (lf 2617319431)) (node (lf 1369155862459154472) (lf 1008898681950797864) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 51133264076869) (lf 1117015860944044108) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315731) (lf 882806686598234120) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981059645083369476) (lf 963870386754863158) (lf 9003074085033454960744) (lf 10182981059645083369476)) (node (lf 136902151184553) (lf 954857684640301100) (lf 136902151184553) (lf 136902151184553)) (node (lf 53332555816989) (lf 1004384090159480844) (lf 53332555816989) (lf 53332555816989)) (node (lf 114248065300118170422165562) (lf 8560181039900245147660) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1826967) (lf 756690502392545308) (lf 1826967) (lf 1826967)) (node (lf 125357547602052) (lf 1135020364117164078) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925315) (lf 1062972118746890278) (lf 1925315) (lf 1925315)) (node (lf 3260685) (lf 9002776810074652622884) (lf 3260685) (lf 3260685))) (node (node (lf 128104447402149) (lf 8265069172313467502620) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 8043645207327418089526) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 122609640079442) (lf 16846266603) (lf 16846266603)) (node (lf 3318163) (lf 8560172049193664806954) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476770955) (lf 837764099630121004) (lf 8707854102468317904964) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 954857684640055340) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470319253) (lf 9298276022413756923988) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028069) (lf 1062958370958917640) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 927848738507571264) (lf 12282159239) (lf 12282159239)) (node (lf 4362559541) (lf 8855392013067104190508) (lf 4362559541) (lf 4362559541)) (node (lf 68725718491165) (lf 1098983321835044876) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389566557) (lf 7305649324896429572116) (lf 8389566557) (lf 8389566557))) (node (node (lf 29140078370853) (lf 9150359765465805717532) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047012421) (lf 1135007169977434164) (lf 7047012421) (lf 7047012421)) (node (lf 16443580645) (lf 1004423675128807474) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 7453367401470543560740) (lf 3162407) (lf 3162407))) (node (node (lf 837764100167843978) (lf 9150666010240467468316) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8781650092016033906830) (lf 9298140900131284402234) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824868412175078228012) (lf 1062977070374420584) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3375473) (lf 7305793456577180106802) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 9002893914660080746552) (lf 1138821)) (node (lf 892973) (lf 92364077383720) (lf 892973) (lf 892973)) (node (lf 63228026200147) (lf 8265105220901695832128) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194319) (lf 882795691481792520) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301985295) (lf 107215269134382) (lf 9003002008747719229510) (lf 5301985295)) (node (lf 31339772796967) (lf 7084369473998944649260) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 105014500835336) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880247) (lf 8707529812508821061644) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627467) (lf 136352529055820) (lf 12550627467) (lf 12550627467)) (node (lf 11658900732827557789724) (lf 105557411659822) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 1843423) (lf 860278799299035172) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 9002893894868871446548) (lf 2056415) (lf 2056415))) (node (node (lf 88859811120685952419553314) (lf 1116978477548339228) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12101532535098593280008) (lf 131948912148532) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16040911047) (lf 1044942878508122180) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 1098968476817227812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 954870333855924252) (lf 9003074058645175894072) (lf 2483134469)) (node (lf 3154468903) (lf 7084369471799921393704) (lf 3154468903) (lf 3154468903)) (node (lf 8929206034056095482002) (lf 1008922871206674508) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132506990739664) (lf 891806189405683720) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10403094675) (lf 117660831105076) (lf 1044950569250914386) (lf 10403094675)) (node (lf 35737953558569) (lf 9150422824656682041388) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357895706) (lf 122609640030216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456441) (lf 828739303156154380) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120956816408724) (lf 1080981571400237142) (lf 120956816408724) (lf 120956816408724)) (node (lf 680003) (lf 105558217064494) (lf 680003) (lf 680003)) (node (lf 942187) (lf 1098983323445657636) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 7453232293481722200100) (lf 8657838145) (lf 8657838145))) (node (node (lf 2751782921) (lf 8265006121918684200988) (lf 2751782921) (lf 2751782921)) (node (lf 51132458688581) (lf 1117012562409111604) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803241) (lf 1062972120894373958) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490127) (lf 8707773021182350671910) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355835527) (lf 878307491728326696) (lf 8117504248913009967172) (lf 13355835527)) (node (lf 32439284441139) (lf 8855392010868080934952) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045637) (lf 8043744299713359953998) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 891820483057057800) (lf 2007157) (lf 2007157))) (node (node (lf 14295408787) (lf 102265520750650) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 1080958476085723180) (lf 1531963) (lf 1531963)) (node (lf 68725718605901) (lf 860288693293219852) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980598971) (lf 8117477196528920117260) (lf 16980598971) (lf 16980598971))) (node (node (lf 4362346525) (lf 8264898035527627112476) (lf 4362346525) (lf 4362346525)) (node (lf 6912860231) (lf 1117010363385823278) (lf 6912860231) (lf 6912860231)) (node (lf 1876069) (lf 945860936517435434) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 7748434241857140441124) (lf 3293461) (lf 3293461))) (node (node (lf 1044936279962468516) (lf 9150539909450900865052) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344827939109294114897932) (lf 9298023804341949300790) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 120959097602136) (lf 16040943787) (lf 16040943787)) (node (lf 3473761) (lf 8560181056392919564330) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11476885643) (lf 878307491996762156) (lf 9003074065242245660740) (lf 11476885643)) (node (lf 3557187621) (lf 1080958476085477420) (lf 3557187621) (lf 3557187621)) (node (lf 134704470204565) (lf 9150593984532266614870) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513108) (lf 1044946171204288520) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12349259924) (lf 981890282822516800) (lf 12349259924) (lf 12349259924)) (node (lf 3959857197) (lf 8265105209906579554348) (lf 3959857197) (lf 3959857197)) (node (lf 139103053766869) (lf 860278798225293332) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067245789) (lf 9002749779680795328532) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 88255274414891845003001860) (lf 864776894657445916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436399625) (lf 1008908577555300404) (lf 5436399625) (lf 5436399625)) (node (lf 15906676933) (lf 882810542673657912) (lf 15906676933) (lf 15906676933)) (node (lf 3162411) (lf 9002893903664964468772) (lf 3162411) (lf 3162411))) (node (node (lf 1053944578863022218) (lf 774711498374479912) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434573) (lf 954868679756578880) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091621) (lf 1099008066416705644) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506545) (lf 8707746006181656166450) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204359) (lf 107215269134371) (lf 909828285704781880) (lf 1204359)) (node (lf 59926403915789) (lf 1116985074618056744) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020455122562727954) (lf 9298140903429819285568) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974385) (lf 990882084149297160) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 123158389325870) (lf 8117504252211544850506) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 8043600165833586163756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882133) (lf 122607492284424) (lf 66526426882133) (lf 66526426882133)) (node (lf 9150697582724241866934) (lf 7453223273088327909388) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286173) (lf 1008919579315667022) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 131948911951918) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 860288694903832612) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 8707773011286746021908) (lf 2023615) (lf 2023615))) (node (node (lf 127004935774343) (lf 8264961085922410414108) (lf 127004935774343) (lf 127004935774343)) (node (lf 43435877294091) (lf 1080977167783411764) (lf 43435877294091) (lf 43435877294091)) (node (lf 15503777959) (lf 1062957271447494724) (lf 15503777959) (lf 15503777959)) (node (lf 3227973) (lf 9003074047650059616292) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 1080971123422527516) (lf 8117459212916736180292) (lf 4630814725)) (node (lf 7583686701) (lf 7822284270745919422504) (lf 7583686701) (lf 7583686701)) (node (lf 64327403610195) (lf 981902372551442508) (lf 64327403610195) (lf 64327403610195)) (node (lf 7852679219) (lf 1062942977795899400) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161207443) (lf 136352529055796) (lf 1044956066809086040) (lf 14161207443)) (node (lf 66524279119913) (lf 7822284272944942678060) (lf 66524279119913) (lf 66524279119913)) (node (lf 8191345281055680184474) (lf 122610311200776) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905708437688) (lf 882782498684698636) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 221199) (lf 1008926176385433690) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 1008911876090232878) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 882810541465698342) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 8560036937906308562980) (lf 3285391) (lf 3285391))) (node (node (lf 3825541157) (lf 954848888547278876) (lf 3825541157) (lf 3825541157)) (node (lf 51132458688525) (lf 1135030259721961524) (lf 51132458688525) (lf 51132458688525)) (node (lf 1117020816129425576) (lf 1044957722653294666) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3424597) (lf 1044926379995103270) (lf 3424597) (lf 3424597)))) (node (node (node (lf 891803995751956615) (lf 1080956280485314600) (lf 8117513256112264724548) (lf 891803995751956615)) (node (lf 92487031319405306755432466) (lf 9150593959243499175976) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102762974726248130400632900) (lf 9298276019115222040654) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329169461) (lf 990899676335603720) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954848892909928580) (lf 1008908582051905594) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001260109995) (lf 7896134299634698403884) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057749) (lf 1004418175020449804) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 9002956940865608237068) (lf 16846250171) (lf 16846250171))) (node (node (lf 319523) (lf 774704901304713244) (lf 319523) (lf 319523)) (node (lf 127008023044231) (lf 1135030259721961518) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258149) (lf 1062954526829281322) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 8707664933691781955620) (lf 3359007) (lf 3359007))) (node (node (lf 1400875) (lf 8855401011470265925660) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 8043645209526441345082) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722712141) (lf 129755190755416) (lf 62129722712141) (lf 62129722712141)) (node (lf 3228003) (lf 8707800044979138199594) (lf 3228003) (lf 3228003)))) (node (node (node (lf 42333143932939) (lf 954870334929666092) (lf 8707773038774536716358) (lf 42333143932939)) (node (lf 64324987412517) (lf 837764092583641132) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098995421161226388) (lf 9298239996915272777818) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1135041812513980628) (lf 1062963868517138440) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1507478) (lf 1080969474624847936) (lf 1507478) (lf 1507478)) (node (lf 8389091373) (lf 8265123224305089069100) (lf 8389091373) (lf 8389091373)) (node (lf 123709890928797) (lf 882810540257738772) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105000128748) (lf 7305712375291212873748) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 125905424130181) (lf 1116978477548290076) (lf 125905424130181) (lf 125905424130181)) (node (lf 5973352517) (lf 105558217064500) (lf 5973352517) (lf 5973352517)) (node (lf 15369543845) (lf 1098983324787834936) (lf 15369543845) (lf 15369543845)) (node (lf 3359023) (lf 8707755005684329529380) (lf 3359023) (lf 3359023))) (node (node (lf 3020251149) (lf 774711499985092648) (lf 3020251149) (lf 3020251149)) (node (lf 6510223437) (lf 1080969471202000960) (lf 6510223437) (lf 6510223437)) (node (lf 1135039063399416036) (lf 738671705165299720) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342709) (lf 9002902918560800620594) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1335435) (lf 89620667072540) (lf 9002947957855609290808) (lf 1335435)) (node (lf 130303739125901) (lf 864783491727261736) (lf 130303739125901) (lf 130303739125901)) (node (lf 133605361361107) (lf 9150666030031676768320) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991999184976) (lf 828753594659684360) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13959807116) (lf 138549404860462) (lf 1044946171204403274) (lf 13959807116)) (node (lf 135802102669479) (lf 9297978762848117375020) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288981) (lf 107758515421192) (lf 6510288981) (lf 6510288981)) (node (lf 66528306077753) (lf 9002749775282748817420) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6241361933) (lf 981901280086278228) (lf 6241361933) (lf 6241361933)) (node (lf 1581121) (lf 864791188308672558) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095471648) (lf 1004413778584485924) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067577) (lf 9002956945263654748180) (lf 8658067577) (lf 8658067577))) (node (node (lf 1035920284480454790) (lf 8264979100320919928860) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 129207314800843) (lf 1008922871206674484) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121098345) (lf 1004413780866187334) (lf 8121098345) (lf 8121098345)) (node (lf 3375433) (lf 7674728331454972461094) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11074183301) (lf 774711497837576227) (lf 7674755369545411149892) (lf 11074183301)) (node (lf 4362444841) (lf 9150449844055423057960) (lf 4362444841) (lf 4362444841)) (node (lf 51132995624981) (lf 1080983764853276748) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 97862440861704) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 864791194952532022) (lf 1099005860212703320) (lf 1220629)) (node (lf 12416639145) (lf 8855301941074556616748) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 129757338238984) (lf 1810525) (lf 1810525)) (node (lf 8389615731) (lf 9002893890470824935436) (lf 8389615731) (lf 8389615731))) (node (node (lf 1564827) (lf 1117015863829921888) (lf 1564827) (lf 1564827)) (node (lf 6778560517) (lf 113254932774958) (lf 6778560517) (lf 6778560517)) (node (lf 1990887) (lf 990896932522786854) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 7674611236765148987428) (lf 3211529) (lf 3211529))) (node (node (lf 3825541129) (lf 1080949679992700956) (lf 3825541129) (lf 3825541129)) (node (lf 51132727140365) (lf 864791189114060854) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315742795) (lf 122609505861712) (lf 7315742795) (lf 7315742795)) (node (lf 3359067) (lf 828755795830571050) (lf 3359067) (lf 3359067)))) (node (node (node (lf 5033271307) (lf 94568939159596) (lf 1044942872669519940) (lf 5033271307)) (node (lf 837769598262853778) (lf 837764092583591980) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007206611) (lf 8265123246295321624660) (lf 134705007206611) (lf 134705007206611)) (node (lf 112434676557187076642734132) (lf 909835981346619400) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1499287) (lf 1135009369000796218) (lf 1499287) (lf 1499287)) (node (lf 1126004372998078634) (lf 9298086849239174463532) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725987057693) (lf 1044940126306500620) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084845) (lf 8707908114877520871436) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1368227) (lf 774704902915325980) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 954863182198259764) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 1004410480989077554) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 8560118002699601379364) (lf 3227941) (lf 3227941))) (node (node (lf 90068884478223274941366282) (lf 9298140883638609985564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 9298023806540972556346) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722466349) (lf 1044957723861254236) (lf 62129722466349) (lf 62129722466349)) (node (lf 3178861) (lf 8707908131370195288106) (lf 3178861) (lf 3178861)))) (node (node (node (lf 81000834017453136196747268) (lf 1080958479508570156) (lf 945864779305205830) (lf 81000834017453136196747268)) (node (lf 7852204085) (lf 954857684640104492) (lf 7852204085) (lf 7852204085)) (node (lf 48934106587207) (lf 9298276029010826690656) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 127550328864776) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107127827) (lf 1135012670153392192) (lf 6107127827) (lf 6107127827)) (node (lf 8389140533) (lf 8855446056262632734764) (lf 8389140533) (lf 8389140533)) (node (lf 1008927827197329564) (lf 122605479329812) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056891) (lf 9002812830075578630164) (lf 1056891) (lf 1056891))) (node (node (lf 1026913085091496068) (lf 864776894657495068) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973254153) (lf 981890277923356724) (lf 5973254153) (lf 5973254153)) (node (lf 7449927719) (lf 891820484734795844) (lf 7449927719) (lf 7449927719)) (node (lf 3195187) (lf 8560199067492894195748) (lf 3195187) (lf 3195187))) (node (node (lf 59926403964965) (lf 8043555127638289121320) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353743) (lf 8855365002464456196160) (lf 132506252353743) (lf 132506252353743)) (node (lf 1135037413930598572) (lf 81369766199304) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3449251) (lf 1044932977064869938) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p27543 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x147289dc577227545f678790630872416a8bdc337066211da5eecbdd1366268c1748966a2f317cc37b4c73899a136463951778e9a45ac2a64bdd97ba2b041758aaea2eb00ec110817ca2e7143c29142e186360b823bac78f0ee945c60218348a2df02cc216516d8a22144c213516b8b2a164438e425582b609528b4c439088639525eec2f506022f72215c337016610aa8b3c6cf05c1459619b842a8e831f1c3a0516381be0a928b0c15f0b1a0672171c31b05c5421618d86cf05c53b760838130830305742ba81809d53083c0fa8ea883b7056402e81da9da3056402e81e09d9f3b3c82f837520693b3e1c0836921093ae67678ed11d720ec476e4ed19d9e3b441d78ebc9da30ed4767ced11d9e0f0c759515f800a1d0a625cc3f18961314622515d81c212328adc3b70766419a8acc03122a1455e09d80f0a2ab0c6c31e864105bd454e0ac806103c145462ad83408f371f1c3cd514f827603da8a6c0a900660a2c222911522351d3e3e3874ea29700ec0bc5149807606028a2c329078a046c89287330f3a1d463c78750a277010c0be4fbf8b2e3efa89cc4a10a3944d62ac86e50bcd44ce364871ca2630ccc28a851306c144b6357871ca25301840ef477d90061df286ed0dd0bba177c62450dd959a176c581417f82ba00fc0bf4795817a10ba14ac31505290f061e08794a05315ac0be5027807605f2812c15102a626a2811c06907454086084810507451dde4078776a037141c28f81210f961d564058754a02f038407b46c98d961b242a6417d82ba05f20cfc15f033d3f8e03483a49f7f057c86e432586320c927aec5670d6216ca780c6cd09e61bea757c0fd095d201603483a68fa31f4c3e847e1807202b401247a381be0af407b475d86361b5c3a6c60b0e391d1628784f70a451cfe288831b0db21c721a3c041068d1cee33486f88e6f192c05e82628e6b14c48a285e68e6709e422a80a70191178e3ae83c1900a1cfa0dec54f037a40942b585691eba402c0aa80370bc61ccc1e081708e6706f4812856b1eba159489a45e38ec61cec3cd87610e6e1fcc3af87350fc206f4812856920160ca42b58f5d006e159c8148565204e153c37282150bc60d042f391290b7e405a2f1c1bd204a159c814856920161594813856b1eba153c29c8535076244cc1e19017204644a41d39139096218d481043c1837a40942b585671eba40a429d8537051609dc7808fe30162434c13141bd9c9244b47ae81bd20360f0480b854f1f7e15bc81385bf041605b43af87350fc21ccc30c85e28e6739248968f5d037a406c2a78fbf0ade409c105816d0ec21cdc3a6875f0e6a1d143ad87330f460f0480b9131205214e48a48eaf007a44ec1a251498dc6408c36e85bf065a017c1dc913b073601fc25381170a0544ee21886e32046117423590211e0202a414580c69f7f3efc724512f8d9e1c72896ce490aee3efa80dc02b005244ec80543c18782392429c8535074a44b41c3901aa25b0f641ba9012a25744f43af512988aa113c2208f0120464084059912c878339241e08fbf8702402a1e0ce4900d23abc01380731f7e44bc0ac805b003a005489890290a9e14e429985770ade3d7481381bd0b8205b43ad875f0e661cd43ea87450fc20f0480d9149204644ac810832f0c6a14c42bd9129202544ae29c853708ba44aa8a4c6e30792179a1e0c027078201f2896c5390a6e10c4220912ca28f06ec0f9816ca28b1f7c40187d4a2870554017821702e145063cc87370e9a031289fc797227b1fe43f0513b8aee3d7289cc287226f1b9432e51358416409a899c3b1078e405c0348eaea26315cc8058567204a0e04724512f840a07f481385711eb944b6810912b896210b2894c3d906b9449e05480c6a24b157c01a84550681448e2a5853706914486310871ca23f192436c8264a23b111405480c8a23715841458170a2331a54075848ca22f1f943a651158ec21cdc3a680c6a22700f41a351118c1e18aa887c783101e1fea886c6cd0971442e2b5817a8a4f143c2935103866a440a884c58d03920a7402881a0a20f03b40a651058b7e0ed42f351038ba601cc1d251018dae0b7a87fc54d0c2a18f438e40ad815e02b40a6400183f2000287ec5690ade3e4a86bc16321ad0f8e28a83e2a1e315ac2ba906c8edf43c43b750fb90061e8a87cc15d02fd43de06f814ca1d30cc4874400590061dba000c005000217040ef50f581c205323dac7370f6943ce2b490ec8eff15dc30047698ed220143bf50f190061f7a877c8050ed143b61988346a1d7159c2b48f6ea1d315cc2378348a1cf1da440287708ecf200c3b347738ff21dca300c15d0301039607280e9004917f630085350bf9038e07380e30049439606e80db0049438e18c8322a1c31b3408484b8a1bf18ac2b2862ca1bb01540d046798162098a339c6790a6e19ca86dc20b041207cc7544bd79f1a084474c4aa997ae0bec1738aa9155613045524bd7a1b62f5c1778abb09822af25ebcbd909822f5a86dcab721b30bbc5ea50d78162190413150d5827604c2869c0df01ed434608381051fc9433e09e8130a19b0d9c1c0837d1cc505b60aa816c9e933d2413f826904f63d627f2c0b1004a152c1324f499fca09cc1438f489fcb3d8c1378fe4a1970134028814c81eb037c07a50c9807a0d2278ec03901ad111e21a84471e39) (q (ReplayFast.packedGroup 6 0x2ed48718b850e5e054c5c8898f09ba0e643e487a708062e6445b88b50472182404791ed14560f5c5d7834d0a222ea49018099010e020c17580e516e60c6c9005203931e438c5c2830505d62ef45b985f30d9a044c170822d22f21bec320817509de19d28d7d0e3235d4806089814c820b022404d41038206041401251ff81c2123a8fecedd02622dcc07d8109175e47b48e491fb8f821ea28fcc107210947de8ab812aa3eb1c2c37d51f380fe179c3a587e2a3e3136c2618bbd175e17cc78051ef8d1a1c728f6c39323d718241ea51e98da60b84322c6450e39479e01f8600a3cb1f4429051e3a1c62e128f0c4df0e460e628efc5cb03d143d628990f495132a2411a8b18895b1e3c25651dda1ca03ba8edc0d1019a00928ecc7af0fb1475e3dd8484a3ab0e441ea51d3807a0d128e8c18303a1473e3b2879ca39b46ec04d51cb89d645ca8e4c6c5072612ba8e3c087014546be5c291af1771471604783d6a3871b6425e51c18be215328dfc087010600928dec4bd0976106428251bb828603ba8dcc499236f0d3434180d9090946d606f82a2a367024c05051b1970a46be11e8b18a35b0b141924ea79d4e085c7ee51ab828603c28d4c0950141469e2c6819ea31313e4292517d821212ea8bbc60507a9458e2cb835ea2b7085c8a1912b0bcd4566069812ca2a3044c36c84baa29b1c4c24751478a261064870514589f245ca89cc60522530d341eb511b87ee2e423dac7b50f31434606980f08eeb1dd43ac501b807e3f962b590f88eaf1ce43ab43e58c1e0f92757c6c10f89205605e864b04c9204e006801701ad20460af9176901f0c748b1480d82a2406a405c44d22f920263949138900f058c868480382c63f92291c50f0a451ffe28491888ff30ee48ad474d878e4562365c6cb0e991fce0aa914c8fdb0ca48a847d3806a45123e3c5c322511f162848eae8f2300cc88d4733806a1cca28fc557228d05a60aa816883bb05640ee41e182b207820efc15903bd0e76196839c8733141c28f4297862a0a5a0c9c1570325063e0ab818e8323055c0c8418d82ae0632149c32d0731095e18a829284630c5c118416f82aa05ba0b5c15502d505c60aa817082b7056c12b434186520d0220ac32f082912ae28484aa895f142425743d58a1a0f5209cc79102711e263c887888f5f1f4c3d7478f8fa61f12005c78f00151d963c787648e971e3c3a547818f1e1e0239cc7c70e711d263e387488fd71fb43f547ad8fda1eb22c2c7ff0b091ede3ff87b68f771ffc3dd47a18ffe1e823f2c80b10111f0640587c08f4b202c3d247d7901e1f5a39ec80f0e791efe40787be8f73203c3dc47a7901e1e9a3c1c80f0f051f763f287f28f1b1f943c6478b8fca1e2a363c7f90d8d1dee3fc877a8fab200c3ea473190061cc23d9c8030f651c2640887088fb7205438447d990261c223ebc80d0e111b1e40386c68b0b1f742c245318fae14c23eac7d50a611d663ed85308eaf1f6429841398eb204e239ec7570271002e39e800a8e731ce400547318e62002a8d2c04108d60d22256c5090959120e2858482890b142c24243d38a1a0f4a1ebc50d07ad0e6e196839a882f0cbc20b45198a0e146228dc5070a35111e2258446a3230cc48c8451d82a614728c3c31b230d4436288910ca1930cc48645171866245c28aec51322b9459e18d9166a2df0cdc8b7514982ba45228a5c15d2295454e2e19152a0430cd48105023866a408a3cac64b0f29201619a8804a24b0ca489251438aba450a88fc163223d442e0ae910a9fc70cd47f15123807a448a1a3c331068d444e1989112a2030c6c88050fd8aee43f2870c4f321c143ae2b590eaa1e315dc878417982ba05e20bdc15d02f50f9e28a83e683cf05840f341eb82c207aa0f4c16103d112d628884b4868b0cc41a2434986620d221a1c33106850ea619a83a887470cd41d143a1866a0e8233cc1630cf10f8628a83e087bf14541ef43e58a2a0f92150c31d05410a9618e82a4854f0c741534427866e109a172c31b05c90b7e18d82de85bb0c6c16e41a182be06820cec15f0339068e0af81a283db05840f6425f82c6097a131c16304c510be19b842e88530cdc214419b82be066a1afc33306bd12462898490891f144c247448d8a261232151c31d05450c8e18d832284cf058c133426182c60982132c16304c907be0b081ee86c30ccc1b0435d86660d721acc33306b10d6e199835a874b0cd41d243a7866a0e9a216c3370859122628984888917144c24544bd8a2212f225cc511097112de28884b68977144425d45258a1e149278dc3331e353c161618f04a2eb15c48ba516d866e45b28d1c57502fd446628991188e6f058c39b50f3807a43ca884c15f221143a602090e8a343159c338519f814201340cf518d804a043c8c6519d81e2466e0a1809aa333038407847bd8fa61ef23c2c7ff0f09465e083812aa32b438c16651938e9e1fd28c8c56f069141562f485ef0a993c6e02a859706c105f6009853902f93c1e2a0801b033d3c1618e868b01be0a8a28ec5070e5e1472291c4f50a4511367838437089a11247824f079e3611142208f069e373c6c22a9054a31f1b3427986f8a31b02440a6518b8aca16da8c4c1010d8a102c25651878d9e0b7a290c5070a4146162c685b6a3071834305854ca3031f343fec7ff0ff945fe283815109b2) (ReplayFast.packedGroup 6 0x37b2643c24d190e158c2b08da6a51f069c0b752898b82179288ac341227e1792643d289250e4a3401b923f190e4a3c88a8cad06fe3712947d25919820dfc6ec5115851644540b74c87990e0dfc67e52778aca49da946c1a704d54a269438cd1251233da88ac4450152445289bc4450c6a44da944c24d247e362494481f10fe64a2e1268da6a51348cc6a581f30fe6369a943c31b063a2dca0ecc18903b21f52942c31b24a94a0e0c181cca24f449c6e252818636172c92a525f82d644ae89585e4a20b44143ad4027a4be00ac0138cd0a4bf32740188c82a20b43ec149432b8dd24412135c26b24be0caa93fc0370056322a93ec1291b9d49ee02e805f1a96499c6c15279845a088c2e581eea4ef189c2d8527582fe03c23bac5c30eea454a939c1a3001a1802938c53d0bfd35f610e8ed086570cac6be826aa4df14f42fb526d8b923f8a935c63f0166119c8b2522d863a0c649164da786360c746cd8d3b1ab935f66be8d8f1b4e32e292ac06703dd369e92a83691b4d49a602e807c9afb35f464e925506ce328a6bed25506ea0e046be5267863649762e9807303dd0cae135925524ba153c2bb85690ae615bc18e8533033a06940d1831b0a6a00540f78537002e099c19592671ba60dd46d0432b998232f46518cb91916324c64a85c1065615ec0aa81ff0c6e09dc3ea875b02d5499e92a926706e60e246d3526799460dc465c525f828a0c7492f916081931d3c0645265838a05fa931c75b02dd47968f28786a4c312a44dd525f839203da92ec14524b70d1c078525986360c7469d441588fe02a431a8414a4af178c0b647398e721d8a92ac31d24a7165c02a81a2900b172440251058aba05c48959104a4a30894045524f89622012926c31b0b96464400781eea49715cc23490c8a47f0c6c18e923d817a192c1335233863648f2768c31b23bd35260fa82d1156115462a886190bc934fe0a4809a9a7719041304d398ae208848a44d3785d62dd2699c05d00fd343e16580f699df0b2c35c4c8f85a21704768426ba476323c687826b039648ca647cc8f1a7633bc1bf8d3699df34e46998d3f04ea33bc13b90e91a9134fe926924b1a6e48fc69c8d33028a03c4020924f0ec21f74928846f08d6352469f85610c6e1b9c32e52518ad20d22927c26b191e00a40d2820702d149369258d37247e10c42b4814506920104078524b991e0dfc69d52498c7e491e2b38674a48b04a478e524382560464920c97f12fa0bb44c8523f84d605940e8523d80ce079a918c58b06bd350e31c80ab082934e613581a506360c74130825f0e6e2dcc32080a51a7233bc6a48445051600cc2b0911502dd34d60b8865b14371f743b0426ba462343c135831d1a6a0c645ae8d43143548d618d831d04c2097c29b801121f148b691a82cc9a8708e45854d35a462343c64781b9063a0c6c18c923b028a03c45b98d331a6a323c91e8d430d62352431b92311a1e15840148699245a287450f816f0ec21f741768658a47b0e2469d523b828a03da91bc63f22dd48c6918922d246e48e60a280f09a6b48b418e831908b20b3469a82b10566287a91bcd49063a0c6401f90f90ad6350c91a8459059a1a7c69a52358e2e1aca916c31d0e2e0c649168d3304d6343c9188d4904f209b46778d3502fe0b342b586b284d748b4699831d063209ac13b8d351a920b3435892339a76323c1c48d42a46305148d180f0a45f15d487c522d86360c74130825f16e614dc320801119de43e46a4828b1a1d0f9620183e4a45716bc31446458c921912914c681049e0ab412b52278ae6444a912c4050a49488e2008526a443101429351eb811e47aa90fc7130c51487608986d90971486e33486b6a43302440498024a42f1a4c153509789860e4c1f69096a42b1a0c06c8296a4270b1c1924e4b9c96070c0dc8f5e9c97392c0dd8e0ca423039424747e180ce05843f050dda422437457f5211a1ba31f42f08c44a05f40bc81586a1218d40be34e86a3205d2f5e5eb820b04123b6a907c0eb0921483633f86a4a4173ae43fc9045078e428205dc0bb016e0532904c4db09ba130c4ef520787ce101a902c4db09ba13544e85203801a005404552018636041c0a651f1820e0b8a544c0d9151147a603391d78b9607aa8d8c1eb00d6019c04f511b820e459a5ded1671773190433a45bb89f23b722dcc5b90a6616ea5dac0cf01aa00925d7c41909192e862b686709733034c0974b9189be136c4e04b858f5a1f3a5b9c0b104bd1f6e075848e8f131e243ed4b19866e0cd425b4a898d060a523d8d1d70f5504e609c87b088b32a245da845907d2149a544d11b08b128ae01e9190931f0c6c8f448b7827a028245ac5f30c55116622c90e3170a47c40448a8888b3438c5c28a89177a438c5c2898f08b222dc45a91f1010e020c5c891b1177217cc58c862f0c5608e4386860b0c1a183c515917917320e942d590ed0a9a19943208ba1067640fc175839316e62ebc08982e0a3fb439407b51e38a8a19d25dec98f177a0c148f151b1a1c646c28f8c459014546be3dd87cc97531f043e54459a1c62e145448b19235e10145da90e3170a1cbc0a98b91240247c41cc87c90f4e1f343db808908062e64304808f23fa47b41ea83d7175e0e441a5834d021213c45d4812b174202fc24f833b08b2102425e870b0911480658c91af080a))) (q (q (ReplayFast.packedGroup 6 0x34a2062c45302360cbc6db83b70fa644946b4879d256e1d446e480a9018930ee0218600962700b408d84530512032a4efc341239e2c4a197c32f1b92144c288851507460e8400e8545085d0cbe2888515065e408c670432f828201d4197813113bd2d6e11e8b5093bf0ea495e8d05252e379c1978ddf18762d6c4e285110dd2047c4e8840b13bd2d6e6aa870f0a1e050428880d305c61ba408f8b5b13220b441738d69136a1e8c5b94c3ba52e0cbc38786fa865f4af4682929718760cbc6f383a91aaa08142e092c3258e10c4960846b08da36446f5874d227e44d2961c3a900ea1c3c37b91f384524ac261dc3a91aaa017495e8d05252e379c2e080750a1e1444694855d042e00bc11592c3258a4b2427f86dd1bce045c61d91f2a593379c10b92c525864b1e287851109f94b166f380750e1e05046ef86fb02624b12961cde7042e1c3c06992c308da377c37d92c58dd2047c4b452c39bce1c3c6f586f7050e1b9454552c187920f1c6ef846b1b210ea6288851500e6174c1d452bf8c82099295ec0bf189d30ee287851109fa379c3878c3b1b224aec6db83b919c2492c37b52bb8a2214541d183a1001e14d41a44c3b98760ec46db52b98aea452295bc5130a224a6a95ac3c506814ace8c9865ca56300fc0c052af8e1e4694874856f0ded31460a380f6938b27146288c6b255b36446e1ccbb06fe3752635c14b0ade444c04d4c518e3218a2627c14701e130ee288851520464a5c67083c71bcd27162878515138a313c2038dc298571aac613d1810a3127160a3850f0a26144428a89c518a230e41c98db720460e8494b8ce10a6a379c1e483c7255a377a4e2cc3b0a2614544e283f507f6309a4e2c14701e230ec39685130a22145462990231b6e27141c98c6b0982131c61580d3137131ae28a8511204636dc4e2839300ea02fc2898ddf025231ac4dc49c580ea02fc2898515184e130c6ef8129138a31ae07e880c98a7052c04d4c3b828e143c28985110a2a31b46298c3b18d60e4c2618db71bbe408c1d0929719c214d46f383c7255b36448d280f0a55720043fd81830fa21e0c14b8c6982661482627c50f0a26144428a8c6918d60fd462752a987020dd46c58da306b60d64006853321d94a4e9498ce0a54f02cc21752a58ae205fa951c6f309f94a76289851125394a8631f916ca53f04ac27f529d816610a294dc3370f294a662b891e6a52f144428a92958b920e82949c38119094a4636c811305c544562df855b22294a3e1648324a517057c0ae81cea2c701548b152358aee0d1a404c50709ae1944404920fa3021a926fcc1f10bfd37de02581909bdb37b413b82791bed37b66fc828b1c1537a631385f70a7a171c2e2912d24ed37962c5835c9acb102425f8d649aef0a1c10981709aeb1b3425a4d65896a12a41db8c2c9ab712a46164d5783fa1fca6a7c5cb0bf534be2e483a49a43174c1d34d11821212f2685c05f077201fa3fac289226e04643fa874f2239341e1ba8f729a070dd48434cf58532068203ec05f077201f2678c29904c533ae070848a999f01c403982e2998b1a549074b5f8a6a14cc1ec835d002a0e92589c03702e1078e0f1810f05b909f6055826f02b609f40b847b58322091c3bd876a8ed300e406b801d01151d661378d648a571ed41a04529834e05b213ec77d0eb5063e13e875b02de14ac29482550ed2063a13ec7670efa09f220bc0ab082d19662c58658882f18e420b45bd8de6094e2b6867683b309ac0ab831b063a2d7c5b68b1304a607620c4c3b10b7e179a0c3c26b02ae0c6c0c481870eb21cc42de805b03dd321e18d831914ee29e41758956801300240ad41dd845e0772641d28f04d52f9e1688b5896b72f9c5f484c713492d661178b0c8e6b09ac0ab8711063a193c37286f716361cd40c48b668f03056c3c087588cb30f641ac452d9a3234941bf8c8a85070c6c18e831916b62d74175897a84fb063c29682548193321c064923f06360c7412f8b7304c20074320831b0a8a07bc6888d2f1a423464675844304d60a24117831b06322c4c5868b0f08f20bb41758b1b09f625aa064c26b06360c74943925904be098491a801d0a8a07bc064928b1a16356c117827d1aee072c66083811bd109f618c827d25250326943925919060c7418d82610a8a097c00e81ef16b2331431880a50baa37b491f87110dee0a0c6a580c91a9d0a0e14185c10dca09ac0ab831d06322c6c5c38b671176062415887d50fe21962662c5d504d61c4467886f704fe339a5acc31b063a097c1308545003a07bc91a8c830baa4964943826b0e221c6c6628cf519e2072c37b8d030c521b94117861916b1331618d831d04be09842a2801d03de029464185d524b237b491f826b0e2233146a586f7199d339e3728ce3845e2c6a662c5d504d61c4437b8cc51a9e333e11782890dca2c6a662c5d50e221bdc064c455006a0c6c18c82890dca44dc5ba8b870fea0bac0644c83a4b2321c67392872522320c6838ce3198a35d41418cce99bf086c9194ccf84d60c6c18e831904c2151494292951aad331691a81cb197a0e046f24c83a50e34e46628ccf246a072c641838119bd332e3b38190998b33141418d7d199609ac18c9295845e4a4e1908b0e9bdb321c6f6855f0ab23464948ccd11a7236526f6cc8706360c74945855b1a76339e6978ce71a72) (ReplayFast.packedGroup 6 0xe9a648c62d03a218340d14c7da296072c69c862e98f318442a649df806e277a63bc06703d9315e38686f498a7101404f4c4ba39a021404091dc986f1ca4906446380660a2c23142558c6e09524e9c28b04f234524dcc5130a2213742638c368c63143c28985111372274c26189d4818f031c3188780987711fc6a14beb8a26144431f842e97c71ff4352432f94560cba3c0c781071233825c7c0b101ad2d6e14c8678965304a427f47818a2614546528f1b1921000e0aa87810faa000c9314b2782b207d411787c695fb019c0f5479588760ebc6ad477588ce4a723a3c29904c11a762b7911284031ccc062820118a61a7469c8d09249633e42ba803b0e321c3c0a085110a2a408c67d83b10c02086c871862905c618645fb8be305ce2e3a34ec73318a61a7469c8d088d3b1754399851518a61444686902319f6031438a8cff0d661a746848d0d0e1e144428a86f70dca315c63c839318991cce6298d390402314c094850f0a2213fc1008c5308da04a4387850f0a221bdc280463186e20d9c6c5457b999a0ea466a42018e1e080437d8cc7040206d406287190e1e143c0a085110af631443a38775043618a417186310e6615d44e292650f2a37846a38d591ad608bc1688b27098a2ca23cac1410e1e0b8c3748d671aa6350430c82d1045e2caa3bac03f030218c4399474799ba1ba467247339bde1ba46f146318dce1b946f0457b998e08040da80c50e321c3c0a086290e8e18c42bd8cdd1bc2086c30c90e305c630845f582e7177518c62888c7721c62d6c60b457b83e2144c2888afd0c3233942bd821b0e6635646dc8b5102b20cb419b87951876318c6b58d990c620b442aa877495fb143c2888afc8e8f1c64314874701892bf66258c7c8e8f479c29a85370aee318c57e87471b192bf628785110a2a0e8457e8b5121ba1864625c4c318952d466dc84a91b952bf657e8c77046e2d42663cd01040234240da8cc7018a1c64387850f0a2214548118cfb076a1bec3148619189508060da82011a72331a100cd91040235a26c8cd39252643a466942018e1e1be46c882010a2234e49498cd319d230ec3738cd70952310a100c2011b2334e466e42019ad20ebc6c890e9040136466b483af018a1c3c38a85110df234e46698ce918761b9c66b8cdb0d6612a434e8c789ad34a5c69c8cd4840334e4669411f8402047a6a2c22f0f6915ee28985150afa15ec6a24d65842e07f46ac4d558aee45c20dac07518a506462be8047036a06426a2cdaf1e36351a69ec461253934a6320846d0b7934164e084c7188d04e609c83d499c3144c28a8d3d1e36368a631c5130a224a9a630c041232130962878511099a136461e44178952105a4e2c6410fa702c4132474786fa3742399c5110a2a408a231c63525664472229d1810d5110ce15f80f6818b4ab4287851108a6031427e92af189d0cbe387850f0a221bdc27e40c588a610cc6e480c71bd603142ea832f1b6e1c3c2888ddf0dea10f425486e318c5114e2198dc9018e37ac06285d5065e36dc4e2870f0a1e1c542888dd50d66313c2358ddf0dea12a43718c79093631d2219c147187603c2065c4632541031e0a390e901e103160a380cb018a370c3e98d90818b03146ef80c7255910362999270818f379c65d8c4e818b379c0638d910ade03148898ce0818f12fc06580c519c2379c1978db70a1e144419c83af018e034c69c8d29081a10a65c68981098e2e2a206cdeb04ee35a495b8470818f36446f584310a2614446828479006a449419b87950f3a35a43a880a704f2031a065c0c519c2379c28985110196372419b8795253a10a48b692a11ad2341400880170a7e18c429b8deb226236a42068ddf08a60cbc6db89c50a2a0d246c883af069a3092206c2790a1e1444515874709fa13fc6c886dd022e157c32e91930e65032e0628ce11bce143c288840d1bd618d42198ddf145613f427f8d910dba045c094855f0882341414480352566032a219c40d1bd60cbc6db89c5095210f4630440d9bce0cbc6db89c50a1e14442068ddf09523754219849918bd10362878511254503166f3840d01892c4e21d8c2c881b4ab40a3840d0fa711bc078440d881a15b41978db71bbe0edc03a8513028214441a490e9002234140968429023649846e4440d989e1bcc287851108da13f2062c32f1b6e017c6f38deb018a377c6278b13253a37242068cbb1b221104018855f08261e4c3e98dd4997715bc8d2441387660d02206d29d1b922714206841318c3143c2888c5f0e2a3754359849b18c12c4e6278deb065e36dc02f89c50e2a1444218846b08c236446e48dd50d660ecc018855f06821e4c3e984131882143c288849b18791f4e28a8513138a11fc6d48f1b1a8a055c1978db7065a1cc40238cba8e8f144c288843108aa11146c88dc92322004421440c59bd60cbc6db805f1bce0edc3e980c51aaa341408d807f0e8e445c5894d558fa603141978db7076e37ac02f8d551b22157c22792b50f3a1d2c08fc11f00fd1f4e01680311a0a35546c840c583e237ac2898511018a35546b28dc9016610bc29b91e70fa5359625f840908e20cbc6db8deb1b22113c6b24d55865e36dc1db89c5187637242548d549acb1c3c6b24d558a1e1c542888dd50d6630f4288849b188130ee232929c818b07c468280c51b2215bc61d87d38412)) (q (ReplayFast.packedGroup 6 0x1fac30f4ea59c3633d61bf8f8c83831c3437b856b20fa431c7938289150e15ac897824503823ee40d78e888c3b0ecc85141c18ad63c5488a8fdf19ea438c55082d12009043e087861d041e186429a8ea50ae615d40e08f5b1d462a1c77981eb00e6019c77e8ace838315d42cd81c103aa280a752c619064a2afc38686f7160e0c8437290071ec5187630e85730aea449230ec61d021e3a92351c6a3183d3a9638686f7064a43841218237199f2c3c1848b3c8d47090c11b8b3a8c3b043c192859b0e2618747b083210d723e343518ac08c3b0c942cd85350e1a1c4c2bb85750dee1ad48038ab10c3a3a94667870d0dee2ac47868f19847a3c5e52d82ff14e53c3638686f714f22b0c5598ac10616194c4ae8e8f15fa47c2752d01d21560c8413f8a7895633a942d0c5a105fe0b9c55845a195420bcc56142c7958208f4538410f8b42043c10786190b360b1c778cef11d453bf61e383b11d2d3bce38691f112ca438c17e8abe858f1864803410f8a6a0b1c08785751c0743740fa8d4995fa3d12087c2c70b42166c29a8d4921ba15e40fa8f45021e31da6a4c57702ee352473b820d1c0535262bb8535041a07d46a48c771c073af41c08df49a933f241c08e36858f16842cd82c71c063524778c1d11ddb14dc29a85331dfa0a64131801703453526163859b1d4618747c381d10ae63db429b85350a661c340f48f450e8e3d5c1688d4914ee2a8c37d866d04e23bb47788e9d07663cb47c04ef182521da26a4c2d11d4a352417f90e315413a8e5438f2f1559380e2d082c70b36380c0e84e4392aa08f44ae4e03858e3e5c38686f70b3615e429b85351c063bf408782990cf23a741318eed0232042c144812b12ad380e752827305123d5c3e98eec821f1c3401e810e858f14d438685770aea07140bb86f7200e18747518e031c86333c73b8ef11cb63a347388df507660b1a778c577200e187472185350a660e0430a83dd06ea40ea756c13d01353a3e83790a507663b8273bc5350e1a043a721ce770702414a701c70d0dee14dc7528ef11e323cc478b8e031de6390c1d9906f04e60a247f787d31e19390e770827305123ab43e98e8e9c073a3413982891c861f4c7014f318a6a14cc796c3db0c293bce29b853518ee44dc78b8f2d1fc209cc1448fbd0fa63bca796c22f164e439c0c84f17a14a09cc1448ff90fa63c5a78cd0ab04e60a247fd87d31e313bc656982f315453a8e38686f70a6e14d47d98fbb1f460b1c7788ccf1f5e0ecc751810f95fa0b8c8f8810f01153bc6752827305123e6c3e98ef09d4b2a2c53b82ed21c629e2163cad314f60bfc3298ab3058e2b422d0c5a11fce186488b81b103863a9410791310ae63cb41de8e0e9e5b15cc29a8a871e5e2ab488a8f2c9e5f0b9c7944f2d9e5a3cc41d88ccf1e5d44c638686f7160e1b9470e5117841e280a7f3c5a1222e16843868fe722621bdc2b991259eda0e0470d4fe78b421c34892912f0dee199c2cf8a04999f1c341ed8ccf07493a96567823f21c62fda2d0c70d0aea1bdc2bb85a10c32083c8978acf160e3f9c0d886e5222a3e941e3914b1d4944de1ed8fe28b431c342ba86f70b4244c412090e0a263438412190e314820c2450f45a18e1a15d437b907d225e06c42d08fe7222a3eec7788289150d168638685750dee44bc12285a10b361c4c87186b3158144be50389ef05fe438c4fa51259406445e0e18e1aa22b14dc29a870d1e2a3bf417182990172098a870d0e106120c0c8718b82a1c32eec17d90e31841401e38685750dee3f9c8038b06a1bb083c1068e9c9e2b14d42998f14a0fb00fc0bc5007950e0bfc1918abe9fcf2c1c55682ed1e53438c55f4f1b8dca2c1a78ac19f002a07aa77ec70d1df70b7c170806f03d533d629b8533053233d400b82669a8300a46a04ee98aba497a13ec63904f9047e02e811e9c970a2489b48098e3e20223fac5590fe937be1d891149a0302e468049df8ac6277a209c031082537ae18d912e8313156c0c44c8f8406323a6f3c08f23d9378e08091c887e70fcc89c41df840a077a0cac0e7032930962718c248f8f05448f0474d86521d320acc1590f8d1e460aa87909bc3087c8f44733817e1cca6efc467246d0f9604a83e49bab1444870484d909a08d411c8840909b2134119886a88a3158c22889de88c711142314dd19c9606dc0e08e1883bf01742e081de9b9712c41d34dc9815a035a3edc6950fb5370e2c385890e3920262508808883313c420c42958d020a526dbc1cd0ad6074a25cc399170a0f5a20cc419021212e26d7c7130e1a19348c1436f8a8214e42d8436386c60dec1b7903486c7398c1b18e549b53163c1ae4d918e361c4c28980e9091e35ae027814c832b06541524d59837e392a6a9cd531df609bc7744d53850a09c47a84d47812605321b6cd6b06da35641ba8d5286db35ac6a38e5306da39626b5cd911ab235ac6a94d919a8e393a6b5cd59070e40ca6a9cd5320a135661bd8d589ad335a413b82751e2935a677b828b1fed359e6b3900705163bf26b3c27704ea3ca26add03d04ee3f9a6acc38106d241f26a9c38706de40e26a3cd471cea0d9c7304d4786f20d8c7324d43a34605fc2b5922c9a8306ac92b80589a03050409f8cfb8c8a099267cc515012a053261bc49b186d338617382eb1315333617382eb130d331e2e9807309e6) (ReplayFast.packedGroup 6 0xa0434d86a102d60e3c3ad879f000a43ec1ce47e98762397c1b28e6a8b870b1c3938183034a05542a78603005205b43ad800521f635ec30f87e90fce16146cb900d20de364c8248fc90d3601842e1839da2a61f5c362839c8b0b0ca41b48dab1fa240546d6909520ee1a6c2e185851f3a1f5a6bdc54f034a00a40b687630e821d6c7af82c70e4e180c2eb87911af635fe02480589af743ec002900920623f046bf903d1af63e623c8c36906fe1e427cec6330fa93e6634d86a100c2454c1c5839d0f3e1b143eb4f23a0f60da48264b5b805205b43ad80051e462d6c1b990751f4208bc7e24b5b9f823e745ad90309e4700a40b6875f227a1d8c3cd836920ea3c8c1178fcd1fa60ec40c4912515a13c8e7d38f990b7e018479150758e1a298c2ed86f714e538ae7158f151c6e39c47339039845e37dc873815896b708bc0ac47f387621fb23c8c3b120e110560d281650a6a153c29981d10c2a2bf41e891a91eee44dc84886190fe638d47328e6f0b8201847918e590ae600f41a28e8b08621e443ad90fb0f660a4c1da8e8508d6117473f8e01082a39ea3c8c5370a9e05ac3c882771c022d6c7204f23806e0ec4882816c8fe741d48a5832d0a9e00a40b6875b21f605542e0806105260ec41da90390ae600f41a287f300920dcc39890b708d6117479180a9215d1fce845909308d6117478987f3210140e681c837320bd424689f915f21220dcc85e515f8712340a8a5cfcf06e63f6a83ad07506e6427a89fce671d120dc4740513986d23b22665cccb0eb544c67ef8fc906ce3f42897cedf1d7a0d9c7644e399c7238b4892c6510fd9445e76f8df506ea3b22866c38706f643326fbc5831bed445632786aaa1fb199c62b50e18cd62ada702ce0504fd42ae50a90aa9c0b043c70281f3041614d4299861515fa438455150eb9c6e3f241c08fdea1c30f7471b8fd106ea0da4866cfdf0ad23f227d6c3651ccd3e8e78a8e811cce0d9472d4f159e2a40ec1b990609e2b0da41bf90869c573e8c71583691f5938168718f149bdb05946f68e0504ea391278ad0cd1e1b3c547868abea19b438c855cf151405429626d89f6a1470d2c247501d80a206827bcd1251f253a7680e8e9c9dcf3de477382791e9941f62749172a0a720541534fb9848608dc7dc4fbd8d0228f63948452942b285412182370482283250acfbd147a08d450a502f80aa067a703ce070362386214ec051053940b670a81af1e6540ae7c681f91e813d5e7c586191f193cf68158f5703f23d0c1ba8f3c9d3b3d140fb8e9ca057386c0fc8e08a03b08440fc8e92a00f37b470e50059f0e07e479f4ffb9cfe433472a4ff99cd23a2c1b38e5c9fdf14d42998fbb0c293f9e60c823516a53f2e5c18235162d3ef611f823316713eee2008aa29f73177c5974fb3880e02827d7c71f0ca61a927d2c6670d653e6e7978a9d05562b027c0c2c5059216e214ec29d03413dfe1ee86149ec73d8c7bf8e0f06ca38427bfc37306fe3d927bbc3dd00aa0d727abcf931eae386a7b9c34d23fe2ae27b1ce151ed20da47b94f5f956608f45314f5b9eb627e2551c5350a662a8a73bc7271ced3d6e1a689fc9eaf0dd47bb4f2f855a0ad45474f2d9516176c53d4f2982a6114a78dc15108a512161a684849e2b3c5411e824513d93c564fa823b14c13bce34086a49c07168c50147b59f4a15f402387b5045e2bf47e54d49950e0ad48d68abe998f29e411e8a5a954746a430a4747817610ba30dc7130d6509fe29a85330c2a070604a809a821f0704107810f0382186c192870d154609fc55f83211ebe159c37b8f1b1ec509fe30d83250e1a09fc2b386f70e8e3c62229c4a508a614823a3c5670bb61b943a38f6284ff186c192870d1ebe0c8413f8ac30dee199c5608a79056e07544fa427f9ebe0c84192827e95470c9438685750ad61bdc5518abf160e0c84372902c95470c9478c85750ad60c9437285db205a1d1e1908ab28c373524107861b1e5215d42b385731ed61c3478a8b070df62a1c7518ef305fa25946638e03159d186e79682c51e5a352430d85730aea159c7b58e9b00620f1c10785370a6a0744776874703d23d547a1926922be323a30dcf2d1a92159c2ba861b1f0a083c2b98f6b0a6a44dc7bf83b11566074453d8eed05ce2a8a796cd490ace15d410785731ed6438c29a8f2f1d360f1c7964f2f8c363e1489b8f2d1c070ec47bf4d498e1a1bdc701820f1a922c1c3728f2e9a931c3437b8d49058a1c3437b8e03041e3cbc3728f189e631a043544f2f9f2a3874875837f1f1d3cb6559824513ed380e107870d0dee401c6a48e03058a3c6678c8ac29c07176c8718f191565352610790e31a92380c5018f0d847229ba701c245140e176c4fb4d49957e2b0c13fc5db156507060878d4903823c3429a8e031ec23e5c13f8321064a29e2786c56b064a14d4786820d03ea3b7c57e8fde9e1b40ac19087130d6a2b0481790bc9a93159c2ba8f928383043c0e08d491e1933d667a8f6c9e4f14cc30a81eb012a019c04d4e778d02187c35487fd0fd1352638686f70a6a15ac0bb90c71a9208340fa8edf1fbe39dc63b4d498ad614dc80390e31e322b0c53c828904e6194c793900515820b0433c41c1821e14d40e081f51e5a352486e4f2d841a15ac8a58ede8383043c0e08f0c9e2b0bfc5434f0da1fa3a947b64efd8f9e)))) (q (q (q (ReplayFast.packedGroup 6 0xe5e25f84d518ae19b451b40c3894a09240548235021e183c8718535018616ac12b862f0e520c245fd83970a321f243d38c030c061c4c8e2834b069a47fc60a43978e1a12fc26e84d5098626d46068c170212456489b84ba84af16ac2b8824b8c46324415f81d4818702a48718309143102a6087860f0a2e38ac08782490cfa02a425282b502a617bc394860f0e1a148417e87c90dee1e9c2b38575018607440de825703a9030e4a28f011f9102a6087867d0bde183c124872921c6185c3018ab5049621a44368779094a2acc7108ab70caa135419d85190f9a1f243db87a708ae116c8f591c50152030c1cb83510e613886386866d0dea12fc2778f870a3119f612490e30a6a1c3435f867c9bef038485146bf85fe168417e89691cee47c233ec10f0c1e0c5c394850721c6185c2a78603156a092c434886d15861de42528ab309b614643e487a723d647141ca834f0faa1afc33e87d6999f1ca432a84d51c410926871810f0c1e185c3018fd71fde2cfc66785ef094a0bec5068b3104921de43b390071bee2c7c0dec2bf037937de39486810d4a20043fd87d10f5e1e0c290813502660f5c6fb8296a00f1c347fdc64f0ded2cfe1f883f7167d3fbe29d85390a6e1c6c38c871305520ad41568a0d163e16ac0ea80df236a06540bb80ef0fa602c48c64ccf85f6333a7ebc72921c6043c3868a6113da16ac78b85ef0c5e0fa425286f70aea07440ea82bf04ad0a563408f31049e114c3fd81330f060a527e9c4db0a313f369108a009f9327e44fb8de713fd3eee35586a50d02168c4f84fa789aa13644af4f9d8d023e163948f1a95f73e1457d4f9980d607aa7c3cf7715753e163d38de69eef2e146f34a199eee286411a82331481286659e823f14313dde5398a0704722b0a626cc4d0caa2e4a5ebce9d15fa2f5a7b2cde31eab47ec6f34f3794fa3c9e6f38a829ddb082c7764e9d9d3a40aa5a3cb4707e22d5a786c08f0f6303643d84be38d022f8a778c65708b13bb67eb81f31f0d3b1677682331d893bb659b823f14253bae2d4862f0ada1aca773c3eb18a93246050809319213b1611a8a3a8f630d3434187b0942f285c11f82331675285e50b8235147d3a760f9820b1fb939de57e81eb1ce301ac04d4e4d940a2b0411c8a709c8f38540dd8e7e9c7329b411c8abc9c5306ec0d38e289c6342945004e2b9c0a2b641f58acc9c0b0fdc7024e239eee0742710d20f0a311e2636187889b5736ac11c8d979b2e298a6d5cdab13ed384e52d823913dd38161f88ac49bdb0fc44fc4dad83723e2a6d5ca0107da27e26cbca6507da29b26c9c1c3035e06e479b4d7f8aee15d483744e1a1b63a721e7c4e106760f3a6bdcfa5167913ce279917c9ad310242484d6781d60a9a546c5650ae2188c546479f8f3e1e441ba8d48821f438c0874c9b87fa129464f479f9ace1e7c64d8f949a9337b48034c9f8b3e39da64dc27905163d523c4c3150d061e2490a4c279c3209dc72047b18f620f5a546ca8d038606ec7094b5b801a0d72551c2eb12892a367c281b91ce91fa639685208f431cb428c479f9ace3baa3c8cd691dcd1a865ae8bc9177e2f0c5e2865509aa309c90641898b3e0622169d1e52429095e18981830552180c28381530a421f343e48eed0f0a1ff412b8a7505ce2a3212bc6810fae095c352827305a629da34dca7505fa25622c2cecf1ff5043e0878415a1562854786438b87020dd47b2410f8a66043c2b685350c2a15c42b281d503a2025438d870d057e026c0d185fd001a0054028808b19f2049c37c4189894a0e2a087c10f031208240f9820b02ca381429a8533082a07442c28afd01463ddc88b45858a6638dc7ef8375219a3f447bb8fd6882b14d42998615021e062410481f3041615a429a841515fa028c6fa8ebd07ba44e220ace37219a3f241b48fd707ba3f421c7cc1b1cee2f221c6c243046e167c59d438b8e5a3bf42904293a1c21aca140c37120750626702828105960a040c4810f1c0a2c147f78aff159e05941fb91ad157e054c149859b1de10a4e25287290a421f343fe82a90d560a1c543428183120c9455f8e05021e05940ea85ad160a1cac2cd85350a66185404a8fbb15fe054c2528acf07ee0a0429087cd0f420e341c7834b01420f6c3f48d491c990a062a781a5005205b43b187410eb605940ea85ad160a14d429986151f762bfc2528325157e054c04a872b039a060c2b3859b0c060fdc29087cd0f9202847bb83db05260a0457e869a8527054c252872b0a421f343d08d7f07150a060aa87910b0906261408e05059609fc55185350a6618541ed83dd07a21a841408e05034a043c2a7841515fa159c2b481c91c5606247108e4f1ca240e47164189806e05b43ad87630ebe43ec3cd913d20ea1e7c2df83b103120a4c56880611c711e7e711822f1c611a86087854f1c0a069455181650a6a14cc30a83d107ba0f6c35081d10ace15a42d68f2716b638aa350c5350a66185404a810f1c0a0a040e4841501350a06140827e8d370da41bf8ec5078e0ecc83b45c38a7614e48ee42818a6a2a8c89b8533021e059470281cd1eee07542d685690ace166c19283e9034a153c301861515fa0b1c1e88fbb0e4e3d7c2e182811c9a187c7388e8d1cb61fbc1d786a10fa214641cecabd047a29b2140c7270bae1fa47238c9f193639447168e5d00c2) (ReplayFast.packedGroup 6 0x194426b8e0304ae1c0c30c86ea9d1b299c11e8ab69c8f17142fd4c798c2631e271cc3e91c4138c632784769c43054c39782b109363816290841d0f99380e38f86510d4937de185895c9ba30cec82f4db781b2121220ec7fd083a193c9064d9790c2217c2a64d918dee2bd26bfd14903a1343e0708d0e9af70fa40504d698e1a1a9432786e10dee2a7a6acc86b10de1532677c41b091a1224074835c98570cdc1998488982f4524051464b82c60cdc325854c978f21ec43e854c9783049c0454b578e260384359863f09192cd61588f30883b1a0c06c870d0e261eec3c2841c9513037c436c2c301ed1f1e15a89ee8f6b1c04580849915e51c06252849d15dd1aae355849d092a2ba2355cae109462bca353cf7506d23daa326c59f1c05115e6d68e46883b120c5448409049a1932149c41b22b9095e35587010d4d043e6ac8dd08153043c05483e908ae2f1c05483e9021e115c67741778472299a054c0a921c6043c29a81770c4216ac2b5862523622f1460b41778f8e02a4871810f0e1a05dc11a8b3504ae21b4317840516aa2c545a08c2b16ae0a4c2ba86f68527043c054862f0a6a14cc3898e2317ae47fc24e8b4c82ef1f1c054810f0c1e185c29d85390a661c4c677825710da18bc2028a6d15b22b345428b01011e0ad4149857702ee1ed4572841d06b22bbc24e834d1d9e398a20ec0e122ba47fc868841d06ba486400a8bc085272b6430187131c4607548ff82bf15de0a4c54c47b58aea15dc0d285350a660cec32a90f1201e39741ba81c5207a1ed41ae804f013533be08780a921c6305e9108c079c722802546c71306b20d748ae9199002e3644230812501ad1f1e05490e3021e14d454686210ad618948d887c7178b3bb48024a8d821e02a48718535151a305c12b886d0c5e10145fa8b81183630ac60e8bc50aea19b45eb84a3180d2f165468c17021e095c31784050152438c5fa8b8110da306c6158bc5183930ae087862f0a6a14cc2f08653185615cc2ba8f791c4607cc104911715fa44c2615c5331d1a431c1ba8381212a35fc7114c17951a2f1e08780a921c62cd69108ec4951b043c05490e30f8f488455e4293893a1ec2054c10f0c1e0a4c3e3829307d2043c22b810f0c1e438c14981bd07d202a43898eeb142d0a4e05490e3021e1c4c1498b35034a08fc1198a8d142e16a45878b2f02ce2f1c2f08d7a978f186c2b985751ef12cd614980a9021e2cd45e385ab10da0bec22c4bc785262cd411a82fb14112cd614980a921c6043c29a8b350b56095c43684590612308c5e285750cda302c24f8bd6978b1c3437b4b35821e438c0548293147e16a450f861b0612199c50c42938152438c087871305262cd40d282391c9a16a452d82ff1f4a29ca59ac29302a61cbc054810f0c1e180c3898b35178a16ac12b886d08b22b74568808f05fe2c245e384b906960d348ff8af2978f12fc26a8c570cda2ba2436c71310d92f1608780a9166a183c14981530e5e145c87186030e2627e4726808f018612e425f8e31140e17bc87e4b358e2629c44f685a910db0b2c35a857503a90a4e05490e3021e183c301871314c22ad456085a915662cd48e287a70f920a4c4348fa5158521a63918fd285271c4c24f82928b871c4c67740a9821e183c05485c30f8f381411a8b3e8b8702a4871810f0c1e06f43e3810f0c1e438c2e180a8837b0fc455a40a98152438c43481bd047e08cc58741bd90d202a4087870d178a08d45e385ab04ae12941818b1b182e06f44368b0a982f0aa415890d316152f1e4348bc5046a02a45044bc581521ca4871810f0c1e180c3898b0f178a095c5bc8b77094a305c5c38bc7097e135462b866d16f5305e25287290c061c4c26d8bc78a321f243d391c506960d348ff8b7c978b438c0548a1e978708e452d4bc18116026a59ac34b1ee52cc626d8ab290d302a439490e3021e183c301871314f2054c52d8a7d094a14843e487a7238a0d2c1a691ff1501030e1a591ff1eb502a6871810f0c1e02a40618419047e1f1e119877987e22cc220cc5171b2e0fc411c8ab48187043c30790e301520adc394870d0c06030c11f8233166212942d18b2f06122cf42f790070d5620043e887af0a42146409a815109860f544b78b3504930e4427940c3821e02a415b87290e1a12942d180c30472054c2908f170f9a17bc3fe91150ded030e054810f0c1e438c2d184a5056e1ca45308ab501862b0c2f78ab31c422adc32a84d51855030e25287290e1a180c32986ab10021f443d787c70a3247144ae84d7098a0d3455b8abb08322ae2054d0e3021e183c12480a9046a030c2e1c3e9072e115e2d582570c5d0e5e1f88a348187129408780a9018617bc12482350c1e1ca487185330e1a0e5c2d5845705520ab46db81d50aea05dc37a84bf0a321f243d390d3177e2f040d191eb1bce00540268391178e170c04d84f309de1da222bc70d037a1de44348457178619b437b44578e5214643e487a70f9a1ff43db86030e2619546678c370d022f145e080e10676471422b834b1ad12f0e0de870d178621b633e86f690d312fc26a8c570cda19f45e147798e521c34301871317da2efc33e86f5097e14643e687c90f761e9c8dc91c51bee2fc233ec6810e52193c2ba86a5255607421cbc2350c061c4c51a8a33072e14643e487a7238a0d2c1a691ff1471)) (q (ReplayFast.packedGroup 6 0xbf456040f3a1c60c8c4b084a301e5092652e823913e106f60af815d039906560ca854d109a216a0cac85d04722112079c32321c62584306860f0c1602a4386819514da21ec43e8ad9178e2a1455e8c070caa1cac15a82fd12c603cc54c86810d4a20043d781bd159a21946f391eb04922bda0deca850d7e2af20cac32321c62584306860b01520b940de8a7910be296c4308d9702a608e44f780f314ea1a040ca82b110122a2a0caca750152182c3068d9714b61ca43078a7b10ca135428c8e210f922a043d384231e6d03ce38d87190e26037c15f82a301e6065412e80d1100e3baa0dec2e50646438c4b0860d0c1e182c0548713037a0aa415a8f2f054246d4530886f156a192c2a6825b154216846ea8abb156613046f183ed1ea906f60de832321c6258432a82e50e52183c05482b702a60f3c28e88650a421f343e487fd0f4e1a9461b868109062a54211881a8a3b182c38686be879f0c8c30780a90e26037c15f82a307e607545dc86251c56407a15bc6550c1e2ad415b8a8f0d022acc1f68cce856f21ac306860b10de1534307871301be0afc151864b0c82096c2d08dd507422a5c80c41bd8646438c4b0865505ca1ca430782b7079e06f40a98dab0a421f343fe8fba837b0adc54781bd0d02333c55943cf92c202a428e82e7079e1c0c52f451d856e1ca4306860f0c1602a43868a6110d621bc55a854d037a147455984d5199e146433f87c915721e9c2118de71575147635485a085cb1ca419190e312c2183430580a90e26255428e8a791b2e255c8bf87cd0ffa0b9415482b107e629d40ea80df236a1894077825d1e3a028a172c9570e52182c386830515160b94175869b14ee1a04352864f0df21bdc31191b1252213fa28ec60d0c161c34389851d05520ad479782a110de1d544ae451d8caa1ca45488ad512b2257434086a510021f447d3851c95ab19543948ad522fd2a46306860b0e1a1c4c15f82a115220b944ae4a9185fa21bc3aac7550a9925564aa8e1314f125563948655056e299c4aa917f15222b5617e87cd17c62a3a4aac95504722572548c60b01521c3417e886b10de1d548c14a67928a0bf44fa42b7856e0ad44fa496195ca1294305860f0e1a180c53f8ab702a6299c56a808f0e5225845718ac707da14843e487a707aa0e442798a9095c71afc55b4961956e0bf44b0486383723892191c2c7015229bc5828aff15ce0c8c55f8ae312ca1c3454382ff160e391c4314ae394de0c8c55f8aad85fa2a1a191c4a10e520c948d682a9057a280c54d8a87030a1a0432a86a50ff61e0c914832315592b1629f85450c292a5e55a8ab307262aea548cad5158e0e4c571417782ee27ea4adccef230521963078e2a90c73a8c37b81071779108e2118dd4903729745498a91152e1fa61f68de685cb0b943dcc7a112ae0bac53b42e58c1a182c38686a91b2e0b9417e881a85cb1c6c38687190e26460c408816102c60b923d0c2fd05ce256a3aac2f10d522a82381c23913e51aa612d8efa82ef05dc55b45f982860282241c86510c6460a172c2e5054d106e3278c56879f182c386810723e20b840b081eb04b60f3a1fac41b09190f3e0109182858f1c4c30b90e3082a0b1c1cec2cb0d6e03e407b8a890d724ac406e8587079d0b1e871839d0c2e02a438982c70b3e3b3c1fa852322e63c642fc8f5f0bb63a2485e837f093a41ac776845d22b90fd6054861721c63b3c163859f1d1a128c7af83431ba10fce8a491e723990e768718617082a02a4389839d05962a2435c80f901ee161c8f380dd079f068c0e6439da1c6331c1e783f301a603e4871839d058e0f3c1f980d309060ff41fa8f1909f6034c8ab812e87eb194c1fa44838936466477643f58e5a1c0c40087d10a421e840a98b3087e7438c66390e3073a390c0a883fd058e0fd43f487cd0e5a0fcc86990e31e5e380a1fad0e3094a0e721f9d0e30c2e105415f8ac50d020aa4721839d02a21cb43f487cd0ffa167c35443cfa1c60e7474683cf07ea331c8718617082a343c776849507fa0b2c1f98e4315122b1434180d90eaa120c3dc87c91de51d56204840b1baa3dca1f9c4950e5a438c30b841501521c6c38c815109b245fc06087c90f961e9c3aa83f3013601d48a4880d039a03ec87b8fa487e7023404a83f31ed50fd6871839d07ea331a7d2c71b0e1a1c648b581a3009a037404d814d01de01d407d80bf0241380e3fe90e3158a1a0430b84150e361c3438c86a90b36074c8b581a301ba03da1fad0e31d1a0b1c250872d0caa0fd47d288011c06438c163870321a53e963e88ef39f4a1e82701cac51e5e3bca381c617082a0aa415f86a50d022b121e7d0e31d1a0e7430b84151e321c0c6878eed07fa0e7426b84950f421f2c3d287c90f4e185c1e78f6b1f6602341f94703a1c6331c8718e8d1e320b1c70184a109ae0fd43d087cd0f961ff43f2870321a63cba701c4a109ae185c20a82a9057e2b143408e0310021f441fa87a09ed73dac55a4fd38b361aca7e4c5470c290f3e04a809b1ebe01d42ed83ce9f4b13547af42e582760b927c3c70d09f6199437a4f7394d608f455d4ac594ba08f454743f987f2327a1fac3e907ea0fec0508095158917e62e285f89ed708f453242a182be058c1504f178b9e2bf2776ca69047a2ae22d9c5870b653bae90c814c9d9f161c2d847038e5a) (ReplayFast.packedGroup 6 0x30c11b91ad18420c247e540d9818608dc09391ad1fce46b409380c3046e307c5e5868111f223dc05487131f960ab406c8249083a31e404a82930142129460483e9199e2fda124c0e10e1a1c4c2e2824922ba46645d784611bbe1bd2211c0c30152173c2e2919923ce3a7220ec7130c2a163c8ff40d9a35a049c0618237183e3f2c15686810e5223e447b80a91822126c2118c79012a3b3c20e809b01421f346bf83e90306391c90a910f01b1108e8d68127018608dc60f8c110936180c22b8bfe849317142e78545235a049c60f80c30152302433a8655049208440fc820b1d5645247a34127a442049a151c4a1199d049e1f980a90546147409391490845049e31286230c1639dc30680c30e361c3438c81d109c2120c0d1809901ba053409386fa8a3b02a4305860f235a030c38d870d0e321c4c60b8c912242168c28e85df168a0fac5a045df8c1e2cfa28ec60f018608d420c42a38152147415186250bbd147630580a90bfe0afc73b860d01861c6c38c820d1d52452428e86250d6e074228ec60b0c1e02a42ff91ad018614742d1841906062d1a35fc779166d1476305860f235a030c054871b0e1a1c6438982350a3a0a8c89086250832168a28ec0a9057e030c11a860b1cee183430791ad0e361c642ff8419041a14747548625229235fc35bc4830346021404080dd1a8e455c38d871901320534354c1230115177e05085dd828603da2e1c265054d168e8d8851d982e2f12284c337066211c2241c4e103a2480c0d1441b93920fac4e0441988320fdc1f88bec88332ff41f58bf487f323d447183ed11cd0f3e7c1820903e63b4c57e8fd4873b081c0fa8f3e858f13e49124249818602a412442b789b613145c542b5a33e0a9a150cb0b07f22c42124cfe103e607dc7cb91491dc106562ee85df172505de26e880c81b3146435284bf0835030e06c82b5018616bc2e140f389f61cea061c2b50c1a183c30580d901521c4c94781952442301c20c80c302ee0a4c331851d0d6e1acc24c82c30c4a0f3c0ce817b0739030e06c928f056a183c054860b0c1a06549108c070832180c24f82a1056e030c80b82488187180c38989f513da27e406181530e5e03ca15bc60d0e26037c78282a50c82467c31286b4854302a406c817b056a1834161819d251e182c0ca860f0c06106424f82a1058e092628e82b7049208e40a9872f0d06299429091af1b6d0b1e5ab862507390a8606c928f056a02a4305860d032a127c30785170586180c4f882a10a3a0b1c3128b5688a7296c11c8a78879f183430786030e26210442289f10542256c4fe439d9f06069c7d842c793ea27bc53382ff14320b9c8d891f913e506560ca8d58856b0364389928f073a105212ec3f1069a03ce354852081b30b1c05486030e2603cc15a8a71160a220c442860f23062b741498af301b2393412e8a9d24422c0424c845684bb460c38980df057e10cc8da80ef0c4a097406a92190141036615a80f30e2602a444182c7160a22148c1829315e6183c56e860d14e2180c19291ad05520af45028a9d033a061434180d9242a1e1c3de87af0b6e0d641a68485238a0e0c7d542b581e60b1c30190e3056a148c8b9852709d248841f48a6f082a2afc5838af9159e0c5c39585090d820fcc2008a9b15b61a048ec8de6856b438c07980a90e26120c305860d0b460f3c34d83f30d7e166c31280a10286024c04882b501e221ec43e8bb4856b1a6c389860b0c1a0f3c30786030e520adc0a986e10cfe0ad47158452856b0ad41588a748dc3054c3948ad7152a0fc434082b108a51afe306860f06b2180c21986bf14da2a6456c8aef011e19341f487b08d7f183430783590c061ca435f82b702a619341f486230a421f243d386e105622a4c52e808f22511b8633f87290c06141c18981530a421f243eb87cd0ffa1eec38686a51ad2193c37091b90dee2b7a15bcab507e20ada35fc7290a0e183430783590e1a180c55c8ad7152a0c4c0a983f10c9a1a0415885210c461f343e487fd0fae1a9432786e11b211aa65c291c48d371834307871305260384615848f230600641ae464b82be07422d1c4830c1a183c30590e301e602a43898c07079e106434d85a30c951a6e306860b01e602a43898293185606544359182883310646f6464b8a3a1834307860b0152180c15b81951c4209222d1d0e30a3a02a4079860f0c1a0d642db864d0cfe1834307860b015205ec32581950b460ad415c89ee8c9b028c889836c8b47054c394860b0e1a0fa431184530b461aa455889ef1f0e1e82325cab513ea0d342d18f750372399228ecab913fa08e45344483a1c603cc16380a914de2bfc20a8abf1d9e10cc54d848315e203848688aad12c9120e252888110fe180c22b8adb0c26184404a854d1c72028222bc08f07e21ec2219c0df057e03bc8f381d48847479c8ce43f381be10ca1e7c4a50e020a4c5e342a1940227b44fc8ded1e1903ce15080f3058e488458242a181e64884150432381624912172cb5b15190ade5308ab515723c3454742a181e60b1c054871b0e321c4c57382a1157e2b9c251888110fe2a1c32a82fd12ca2b3c1a1833b20c619cc33a91890a7e151420090fe85470fcc0ea42a1858e02a48d685b3140605ec251864d08ad03ce19190e301e6182c15089671cee2b0422c851d23f20b9c55742a188b2))) (q (q (ReplayFast.packedGroup 6 0x3c4056809906d907ce389809b028603c404680950e02036404980f703e6177c0b9815d243202cc8ae827f01222ed48ed91ad1b520d242c281f7071a10664d48978871b128c24e8b49047a316a0fbc1f7093a0e320f9c71b0e1a1c646e181cb0c2a173c113408da35a0364307860d244202341f480a1014618bc0a180930122013c044848521e603c420c81f306c620244aa41f386c612944d4841a811b15e415492210c1e0fcc06c8603011a19b40438083090a268428e867d18de2f4c5aa894118aa24fc350808f069a03c40f983d7092a1eac6328785019e2ed490a92190306015a33ec485011248843c3849d0cf9202624e85b31256128c5da8c588f0f121404492210c1e0fcc301867d0f0e0bf458a8b631e1a2e523c3c9c712e63c344cb467d974a0bf44ea451d8cda1214044808d0af2183c1f986030a3a116433e82fd09322762370c49912611a860a180db01ba028431289a28d371264499467d8e5e054c17e897713b209744e4451d894a1472336c60b07e61c3404d80a31d5a050c04980910c4a03c42ef803f02ba049c11945b3893a24b22bcc3f301ee050c06e80a1084618940e9451d8e56054c29087cd0ffa183c3868603055222148bc864f241a1a943408b6105fa2652119c22905c207ba093c0b10f0d0236910860f07e646b4301808d090a08cc60d8c130932049a119c08d090a488430783f3235a180c119851c890b0224306860f0e2646648ae91ff0166013c78e80a10d3618940ba8e228467023404180872442183c1f991ad0c06270425285b321ca03c407b80bf0552180c8d6860f13822684394860b1fc6020c04480750e361c3438c85b30466005c04980571e3a05340e481c501f61a848c1866d0af21194235887d096a121415b881b06160544601825d167919b633e866d179e21145ae46a18c1e1c34404866522f108ce154860b0c1a183c8d682330b5605d42ef45b391d622fc472845711190236910860b0c1a183c1f991ad0c061c4c04d80a3011a050c0498091009e189407880f723fe177c154815d02ea08cc3708c1b0932304a119c603046614762d9849d181d08ce30189c10a9a2ed428e91db0465147624d81f684671ca430186a10d021474119881a938323b446088e7111e127422b49ad8b2207424d4c2fd08b1268e2ef815d237d26862c7841d06b126662c7841d009e3eca4bdc5651d9d25e64bb823d13cd0b4e60f8c1b182626cc5e6872d02a20b4a4adc95b13c10a8639585d50c06054c29087cd0f0a25e41508ba7242a2d92150c23d054125e60a985c50baa180c35b82fd0bea15340c489991c42275a1c7cc190b3e0e3a4b2c71b0e1a1c646e18ecf0a6a1852432c23d10ca263215bcb87170225fc38f82b71019258660f8c23183626cc3968b911019256e11e897292b30304784424b8e361c3438c87132242092a4aacee7188d1e1e3c39218910b054c29087cd0f76221417f830512f6261c8dc8982910b22145b38bab23722e6a442c15305fa1afc4e5825d13b5220e27384d3187921f63368c5690cb0c1440684dd1725211618589929013180c242881b046620245ae481b92de26a422b8992901308cc1858bce900f0bf417f89ea8f430bf417389a2824f049c60d45b3966e303c5fe808f0b651e1e2a582628ef31adc4b5830516351d5617e82e712d91c0e381898d05d62dc2381c2fd05ce2682380c5411f911ade35b823d0d7d1b866098c010f622f3235fc2fd05fe25e235bc2fd05fe27a22efc71b0e1a1c642ef44238e361c3438c84228caf195c7474655a0d243141b3908e8c9b31ec60d823d16a918465d9823d1629177e0ea81d1057e108a2d9cbfd0f622f22270cc6d047a303a242cc15135a0c2c5be4483869a0f5c3d587a70f761f24634848483e7315463787b117a5049e59d8c131802115c5e6406380ca018c0a6404f809e0d7206cc0d9024e030c18f8a1703e63b1424180a101261054306860f015216dc6d4864c89070c7c20a84830c4612942704483815205ea1e7c0651781049e09381f381b2030c0548483204e48842d985df014210041728e47079e14f42c78e7703e5177e04c85268907030c05480a301361014048817b090513860618bd70b9e3a72241ce4709c2173c0f5443389ba290a093c12701b2438c20a441d812a0f7405043cf818602a41e78611012a39dc05083dd0bf607ca1e7c61506b2173c2e281f39e7a07cc1058fdf1fa20dd471b412781b2030c09390e3142d0e5e52b849914a5049e054817b21c6049a119c72902a23812093c60b0c1e030c76284a5024e0f3c30580c30c462f5a093cec5072e08cc35f40d9824e030c06c8243235a0bec7e542e58e2647fc1729172871b125460541f79826128c60240d9890602a40938ecf235a030c72380d91f720e347ef81f703e63b7c8a48f9281b3036405481271d9e1c4c21985df080246b459c8c1f083a12748b98c1123fe0b962c782e48bbf1c6c3868719182e02840e88093084745ac0d1441da35a049c05480d91d9e10cc5e5860307d210045ff808f0f623044211841c8b4747fc252849918e1036606c80c3048608d409382fb162d03661f980d884932e0c610830b1361036606c91ad04922cea28ecb7d17e20a8c602424981b2049c8d680c30c062ce459b8b1f161e0ab47dc8c9a81b30fcc06c82488907173c73b4249824e) (ReplayFast.packedGroup 6 0x8bc0ed4ad58876277a567c5bf073514a62b18528957f010c3bf4ab1a21615ac8f381cb01f12abe18e868b0e392ab62f591c0954b01cc6904a9780aa2a5a54dc5a90b4a153254ac0a921bd0a2e86581a284f309e414582771de91a9e7e08fc706ea38b21c5ca9507161a9a54bc59706b92a5670c8e0f06ce3842247c691091d09e677282791e952a4e29e85350b6d2a462b08d34951b38fc71e83651c7519463288ef08c8f139c26789888c87191c321871c89231a3438e86470921194e61a8b890ca630ca53fc56f21d929be2c681a08c7718f431d871c94cf07248c24a5d8aea19da52acd731ae20532528c5650b61293e2f9862e946f1a1c342854c946317cc91546b78bda1ada50cd0550d0a198435a4a138586203a508c6690d65283e20191a89407198435949eb84d634940d68dd293d31a2424742d386b20b4c2c9c5930e39279e6e185b08c83418c3208e82884f18fc21349e193c2279c53f82e71549279e17d82e916d9278655b90d916f5173e0b180db01be173a4a8c04106891ce663b873903d92526386862881d703ac3ed911913b2414a3f7c70b0d651e3e2d485a50d91178e2d385ab0d91031e06380c4841308242f180588e7301bc098460582aa06ac023873902d104de1c986050e42176c26786c10c3e1fbc3c787af095e04dc1ea4947928e254411e894890b342fc1ba90888c23252452082f9146107ce0f98610909f216442744638ac2118a3fac5591c951c9e01687f48c2b1ca430a43f58d1a0fd2242c727090925ee310897a93b718248e2432fa4960cba279c6cd09e50a4e346829293b3165c81745cd8b9a44da39ac5590e6904e62868138915715946f441d9915607624ebc3dd1b51161e31085869397091411e8a0e9393417476c83b32139271e6828c40938324bc49c840b1245112e405844d089610d478f49ad84722d0a4d4c4d109ba317a4b8cb2516660bac4b848bf847209145a541fd917e07f24d2c6230145268e607849d183526864e684a313c526762c8819c90b3216411c824516a5213e4278a3a93331cb477e8398917f22fc7a082051d3107f67ee8edb03fa3e324cbd19b01ed21f62c78f7e908b211443e499582a605444a4499387020da484949799b2638a47034977942228dc11e8a4e8bc7178c0b449658abe3e5215cc23b048a2232159c2b905662a3a4b0c6350cb9256e2208dee91371274251891c8b0f161c2b285b490b3306411d8b36909f295411e8a129093212442788f90476223a427c2450472226a424c859109208f442749558bf222dc0508cf9009d24c60238d40872f0e5c24e84a514a123ae27a8524917f07fc7534885910a4184837843720b122164428435089242d2442d0c1088242c243ec9af17b20bd455e4865898e30b2422c845133e0ba44b1484586020bac55540bd817a11da40dc53704c91fe65d785008847043421147a18de645ca2e7c2630a9643921edc71b0e32173c0f783db00d605323c4c4ef0de91e1e75c920b0ff20f241e290488f0b05840ae82228327012c0c9477985e20bcc4da46158e561852381c5c50bed1c060a985208d6f17d42a646a18fca1baa20dc0df08351a6e3958f288cfb1ca41f88f1a8cdb0fc47ce464d86a6015a320c369211108c604782308c2b1c7c60e46138ada17da1edc06f07b518464d78bd905f230722efc4c717e516ce2d989c305da26722d9c30505d62f922d1c23d199a1d545864423884612f22bcc50b0f111476320826287c302541f044e18e062e0c5ed82f113611216394872b1831108e25d84210a09107604980568837014421144199e2a3a021f5c30b18450f6e2e781ee871f33e4203436386c63c8c739438d9ce641341c090a885cb45cc20342d38b1e0d62073c09301ce015a150cc2b242109fe47383eb11c5092e17382fd05fe26920f9cce117d2267c1858b6e831305840ae8226811b036404681f303120fa405080a30126025411089650bbd062606c808d03e617142ea83f3235a1c6c38c86030e26092c03a8089044209fc3098095083a02848ff840124ee0f6c24281d50bbe074405f91070552006c00c818301f6062420c82a108350626169838f0e520b940c48c9f132506260a8818884ff18544b289ac8497036404681f30b8a0fcc8d6870d0e26026c756827f0286024c04880951d9e03c46d48ac50e0218542ef867923fe150c0b991db176a0b841a4858503ee0e343d0845883e7188c1258221014502360f983e90142050c04a8527235a023407880930e2626644b291ff07b6177c91a85848837256c17e861085cb26c40bb8bf683e7023438981f323fe1074172899883e702348d687131342106c04a80a1080207cc1edc3db0c9a168c24c8b4f047a304a1edc4a5093a13845a642b784921a6c4a04249894a16ca0f9c41b012a028420083db134203640f98083010e0224046871b0e32121405682491d9e0dbc29d90e5004a03dc0e48056849302fc03a91ad0e361c3438c8dc90b0a444c91a922708ca11ac0ea887d096a441c07d824908321cac35b877910ca1842124c961056e09242cf8f57050e42fa242c083010e03c42428ecf06de14ec872448581e2037406d89a30662161220dc9a101b2023438d870d0e32106c06e809300ae03dc8b581c50c2a173c112441b811a259406c81f30e02268438d87190bbe268c0ba80db2226)) (q (ReplayFast.packedGroup 6 0xecc1e28db31b9e499c6a882d103b209f42308dc4819348fc6e292591bb20ce4064831b063a2dcc130825f19fa151400e81ef1aae3542000c31b063a00046ec80ff1a76358207fc0011bb209ac0a28149027e03fc6a8815703ba1dc487781df1a4a15d401d825504d243e452a81cb1ba632c40c8c22f03210956168826b06362d620efc1dd000a1d6c07f8d510ab600dc0ff826f02e1077607f8d510b8209ac10182d103b9055e07f8d5119b2055c692818b991e09bc002875b2285055e66c8031078e03fc6a880011bb217540ab811923e633f20abc20504d634cc3a18005045e077a07fc0011bb2156c13581450636052409f831d0e2e49746d985bf0762095407f811704da3364095821900be055c03f8d250e861d2c8d190fb0f3a0e6c1a084a70316377c52a848d1b8a0a3c134840b16c109b618d925d1b66337c9198d25247207c4137832b24f90956018803719b2337c69240ff863649746d983b1000237642ad826b028a052409f923901fe33640ab8d252346062c52a828f04d20a0a0c5c1cb19620e046e9415780be08642df826f2286456c3ad876321f61d241cd807f094e0be46ef827d1b8903fe18d925d1b660ec42df80011bb2156c135818319be49549198d250a7a14d40f8826f19061d7c0d3913d1dd2154430b8dd30b6216d4005c6b10399000600084411b8a115467e80b3089e373c218800b248a3362005c00108823714372923f1ac2156c1e38219001636cc9338d510bce1dbc647400b800211046e28219078e175491f8d6104e618dc19485bf0e6900062ad8329063600046a8925d1b6616fc1d883bd19b200c43a6805f0f261e743cc90fb0ea21f741cd800b19fa0a242df826b01fe358491f912681ff1df40ab8637014e1f54398818b04a9002e3b2826b02ae320418886591a4a00fc9438d610c6e1f542be85810afe374c6588047001602ac07f826d0cb6197438f86df0dc612b43ec426d8ad605140a4813f04da43e40e58a548cb30c6c18e914304ee2c821ded23319be07c45718d248003051438b92390f2e123400083bd076236f46d98cb107020da46e986591b411e5e0598001078e0ec41e18cd91b66373c2588461249e151421640018ab609ac3cb8341045e000400287df16551e5e3cb913d165717040fc913496432dcc6b04b1f8a7e14dc2db4b1d8a2647ba52fc5370bed1ce63d791d482030e4c36281011bc6297c3e181350f5a0f522dec47b1b9611da210c10d084212da1fec5611aed04962e5812515fa0ff2092c5cb0b7a0494694863d05c207a21fed0d5219e480439c4295894a1cb41fe8294959f09ac0d78c8a94bf0e645d484ae949331f40514a0b933a458431646538ca6194462649cb91c6238401249ad935a28cc597823b17ed26b64e589ad149125b62a1853b0b612596615848d029a02cc90c47e382ca09e47f882751e1d157e2ad85550abe431a393c55512c9181621a84491dad0cb658f90348413151c29c85f6831f14f429a85b082d3460c314402784e204644be400784d60c6c18e80271a962d1c0c780c91aba082464e81af000e0b4458e8a0b051e072c6b74007800e009c11281688413063c0648d5d004e2d1c0038d9506361c6c18e8d8f0c5218645958b21049e2c5a0c7c0751a7d01f6016811900fd009e18d925d1b06001c6ca818f19a20ee42df816903e20cb46ae8027041201f46cd874b0fc644d2196c31b063a48f492c92871b12366c3938cf684130c6c92e8d83000e36540c78cd1077249ec196816903e209ac0ab8c9d004e011c03e874321f61cc456780ab014e129c6c48ddf19ed063e1358169043634640d380750192357413781f1000e36542ae816b0ec61d0464e8047031b00a402c416982d248cc69f4169800e36546a58b4703f20c6c52f831914c21c4417682d114e6357492c86f6800f0c6c18c80071da2352c5a381f514c2297c1738a5a800f04fc003821d0442352c5a38cd102d2357492c92871b3633dc0958289023225aa0b4ccd104d60c6c09f831d05a2076c58e8771051e43bc6b781691a8633dc095811912d905a613581cb193a06446c740079a32001c5a3821f19a205a4143826f1b4d05a668c802f04d6069c64e80470411001e68c81f106362d246a5925d0b96087c6c181ef19a20cb402f8cd1005e007413581a716963574137860502d2063c3ad80070ece06325a5c31b063a097a302ccd1063609bc586826b005e09bc128860519392d2668c831b03ae088c03a80c91aba0b441378b0c968f09ac1178d4a85b3037c18e82d8968b037c18e869505b31c7415382d91a012d0e3048f0c967f1adc37b45e78b82179a59cc9b7186a137c6174b3782960282021c577008643b2592c50f0a2a2c9459b8b39018a0e1c65b4b37880e3702598c5130a2a2c1a592cb371662363401e8b2516732cdc59890f31b192cc65988cb6966f06d466e4b318a2614541c08369018a2c1c6d24b258e3229fc3144b1fa112110483f4b15999605b2588c66b0cc61532585c08902612c1e2c58358960b11b40784aff8a8a19da036c06d07492be62b385b095e3044c36c82e095cf1f7c94443438ae60d0a4b0c3350ada2b9a36ac6cd09791b4608991c2887b1b4436a854c8693158421e86e7050e2582020c04106911a362c4868d0a992b9e2e4854c95c70a1c4ef4adb8d1245720edc20d05a2) (ReplayFast.packedGroup 6 0x224867809a882723d4209808906620cd4905890a882723642a585390a8e1504204c2e9178d0ff61cd83fd126e132448543fd87361354260890887c7183c1ef43bda44a0c4441a83bd09aa20aa1dec835093e0cc482e833b10550e6e0848b1886930cec19883330653419472b8375206d0c46417839b0622041c4698331066a0ca443b89050f0e438c47482ed124e17cc491823d11250ca61a483288737438c474808910ee0d2611a8892862322b4188892705fe0ca687188e88623152c29c83110cea0ca436786f8865314e42a583110cea1bf4492802306660cdc4698265025e04c469c8f4901da45142458921123a126c19488c5049e4004195c2871ea10ca615e83288623152c011831104c6446c469928f06530b9c47443118a96008c78282650d9e47c437d8de11db90c3e299853f0b4a05a214ad1d312a204b2141c2c301e909f63e38a0484f30c14019424b8066092c69b402d84f20a1c016427984f23bbc1398ee284f309c41448f5884db1bc438e42558ff21412128c4030c5d00c604a8403013d00be0178e9700623d9a017c02f006e3aca0d8c251034e06c2128cea103763a4211fc23f1785029e13c80a6848f287c514823d141108ae2e285c70e390866299926e842715b431f867683f7042436d41e18f4e276a0efc6610cce15320eec30b17bd076e0f8860083b322fc599823b181106c60d88e9a80db0254036418b8be60892004c2d1001207820c3c6f30c25059604a860f08060f8a0abcb7f16f204de1f78136823f037c80e411d840e437207fc0c30c51032634a8d66814f1f8c7b7407f8b3e0a5203ec2bf24a5016e29f85370b6100b6142826f1dfd009e3458a12800714d457f40018002001c09f800319fa009c02d802d0232047466c924b1b9d016e097924b025500b603e805b0e220c6c18c897d12d625fc01682e90df6321c2f9823d09c100b603e805b004e000c67e8001000e0c6c92586f319b2375c0168219190e01fc692822b228649743b18db30e92342a03fc001000e009c2348d5480fb009c0018cfd04e249646b0405b804e000c67e8001000e0c6c09f831900b6492c66c812b023200ca02dc00319fa0c6c09f83191b9e04bc08e8033a482092c3bc899a804f000c67e831b063a3764144807f1a4a00cc2b0802719061d6c3b087650fba01f46eb86e50fea2dd445d8b671636371491f8d61014e18dc168805a80fb000c67e8dd9051201fc69280330ac2009c03e8c830ec61d3c000800706360c6451580c90dce373c22e8dc5223a0c1417c8b6881934a046a88ce304d5009e03f8d25000633f46ec82890002001c38886dd0df21bdc2b780c92192009c22e8dc481931c4437b86f90dba01fc692800319fa37641448001000e0c6c09f8cd9025604644be84631b8a48fc22e8d61249a0b446a8407f800633f46ec82890002001c1358711027e2afc03f86f71afa08846a88cd9045e0464095896a80ff000c67e828904d601f469c8cdf1bae339c6a8407d800633f418d813f0632490c66c40038002001c0018d250aee469418d831d16e6358403e8dd904e6000c6928711027e0c646e786f90dce2dd45c382d105d635444c88cdf026101f600090e9000d000e000800721d20c6c18e8b731ac209bc00080070e2237640018dc508ca01f48b98dcf0df21b9c5d18bb709aa2e4a03ec001000e000c6e28465016637642b0831b063a2dcc6b0863704de1c4465d92451bae1bdc66c86e516ea00bc1fe818b11762d9c58d82510eb61d9402dc1871aa1000e6ec831b063a2dcc6b0826f0002001c13581450e221c5c18c8409091a016c6e78cbb08d6375c37b86e5042a2dd45c38ba317562a2c175840b000626445d8925d1a21016e2b084bf0dce0d2437c8b8716ce2c6c3fb8b75030a1d94174816a804f18d422285610066197450d8c828007354416881650002001c198826b0e220c6c65d846b1bae08ac86491230aba170492585330a7615a459f8dd91ba627ac31b86e50afa237c001400180fe33f403e8075067204fc09580010232358492c923f1bb211dc2268289130900060008dd700b635f46a882d100fe33f403e8075063604fc095802680ff01f403a80011bae016c6be8d5104d60c6c09f8319250e3584168822f161a2c8c139875505fe376409886f3165901f60008dd700b634e466c405d845e091a02dc0ff1a4a03246b080370ac600046eb831b04de055c109811f02e21d8c3a4879b00ba354492e85cb03de36cc007805b003a104c1d9843100fa01fc67e811701ad0176137821302e21d6c3be800500ba0b440f0827d22a614bc6e28db302b618fc22f84b1014a10b20abc1571a4a03246b080011bae03fc2b680370ac6336491c8de11aa20b440fd827d1b8a18fc233867682af34940648d6104de03fc01b85630002375c36e86f3023e336491c8de1190635443b082d103f61e3413e830f1b8a045c05984671e39047e6e78d250192358413780ff006e158c388813f04260f140b88ad508a21d8c6e28cfd0e92377c08f84bb24ce354207fcdd91a4a03246b082770002375c135831b247203fc66c8de117ce354207fc0ff0882371405984310192358401b80011bae0c6c10983fd0eb61d8c002874902ae354492e85cb03de36cc007805b0766035c08b807e82af076c13540ff8192358413b80370ac6084c1fe89df0eb6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c398877d00c2017c0ad8e331be60b3c92a428f86660e6c1b48ff320260a3c7d4439b86620ccc5468e49051e38920d0c01b0a82071c0d043518c2e189c843820b0b7e0ec4774434f805600dc70a43118a72004c87c42d1a05a069c43142918ac605b213fc1cb0642402a133c6071121064e8718076824b160c0c940f39e4a110c85940778046006c0108013139601dc47a80f31052054413383e9085a223c01183310026137428d87c90f4e09fc4788de711ce229c148812511d213fc06b833b12b10a461998095066a0f9c1f2808d109104960928901066601dc47a842d01e620a40a8826707d2137428d87c90f4e223c13f88f11bce239c04a833507ce0f9447c872d0e1a180c38987cf0fd619a437b85d51fa6187a13fc0f310520cd419b86d108ba2332079c88f062e0ccc13f88e707ca23e4303807711ea1cb419a8125120213cc478826711c6130c1f4842d0a321f242838515012a0f9c14888cd0d8a1f5c1de88fd0e1a03cc092890104fe239c28a809506660cd41f38291119a13cc478807711ea099c47184c307d210b41f288f90e5a14643e487bf0e260cdc47487ff091223b2148c0210026446c2e7920084ff0cd4092890109e623c413383e900ee23d4216888f0042151c1e88311119a1b3c8fc810705a2238c20381eb09f60a446f3808922f223a43d587b704fd0c464478335024a240427988f104ce0fa403b88f50046006c010801313960bce2618f6485a300842a391f9020e2c2c0f54291824a240427d88e90676238a133c07711ea0494480833106660cd41f088e707e2238c133882909e623c41c99097207e13ec19d88e884cf238c03b88f506660cd41f088e707e2223c0478609085a141c0928901062e152c011801b0662150419b815109ba146c3e487a707ae379c1a688f111da1b4422884ef05e6331413388e901f6068c460833b0e7a3e7c1488fea80ef0494480807911e2238c1998335069e0e6c092890100f223c4471888f06660cd41f48405080223e44738607011e0e4c6f387a90f4e1e943f3831105a220a42688077088a175437f83cb0c3e0cec1b388e909ea41ca168c39b024a240403c88f111c6223c01085470b7607bc46682d11ec90c46092890100f223c44718351062213243a288e887370494480888f00ea0d441638089081e23e21a8c125120201e447888e310521344188c125120201e447888e306660cd4188834f87c223ac473835111d10c46092890100f223c4471888f07d210044738de707261ea43d283cd06760d3c27a88e885a323342a5802306620cd41db83c51f860b441328fe885e70cd419b86d484ff10c425f8335066e193c377845b097a02fc94f4125824a0ffc199833507d20f841fc4125824a175418882f304fe04942ea83ff0dba00842a38335066e238c27e85e10da221bc0f7822884ff049413f8829111e0cd41cd84f111c623c42ed88f902ca239c7bb8440873704942ea831188aa0bce092827f1052022447185e110dd049620888f907fe04941f4831107f10496471841111f209fc414888f05e60e6c47884410f921e9c6f388e7081204f45cc812486230ccc19a83e285e71b741ff82f3094e13f4471827f10521104069831088830ffc47a842d10d10c461ff88f509b61c8c1888331066e1f2c3f28e310dd50bce4788337066a1b4417988cc8823238c36e86170412104413f88290a9614e41988335114e466c86888e90cee195a208c88f04fe20a4044840f846e21ba1ffc27f10520ff447888e307fe13dc474840f07be239c1a8c39306a1103e13f882907fe13dc47186dd11f208242ed88e90dba152c29c8331066e19dc44243ff91c61b74292922511f208242ed827f10520ff447884cf066a42841c9840111cd0c4619a83370d860c4213fc6dd04fe082491086dd04fe082419983e5081d09fe199827f081e0ffc1f288f8881f23d40a8872311c6139c4478335066e239c1fc83990f921e9c6f388f10da20be446643ff84fe23d40a888e309ce045c36e888f06620ccc19a83370c0e176c1fd899905f223343688501211a0d9c833427f86660cd419b82f9119a1b4420788f111c6139c44783d107263abc3e187ad04fe379a1efc333066a183c1ff83de881f239c20083e086a3238c473833106660cd419b8440869f0cc41998335208a41cc1b48e6c80f313ac2284077902e0c9c1988333066a0cdc22a84f509d623a4478833b072640c482490411d660d441a785d70bb2103c208807900ee1d5a22ec2f1114d115619883350f0e238a228c335066e35d2227c44f09ca137c490444f905e135c41a4445a2ee47ec3e24441867640c41a68ceb11d90bce17988a6877b0ccc1de442d866e129424c88fd15b623b2080c4c302010ff6276839a87ef19a428443bd8cf619fc8ff88ec8623233436086d111e104969128311077a438c0f683fd024a10b4198833707ed10b62a585390ced104e3448c2a88130ccc19a860f07cd0fde856905d088242ea1a4c333066e33aa0f6c337093e128c24a894115b624b2092c1ed0be60ff42a585390a8e1504092834911ea102446c41258be62c9436791f90df2049422243498662104c19d83f7209e189c1a4441391c621cc11a889083db0ff401085470df61b3c209849f085a07b4198905d21723f6419d820310e511161988337215a41742218f20885b) (ReplayFast.packedGroup 6 0xcb6910832c869f4a3c03b82ff11590cb61fe833f04120c9e193922306590cfe24a891e867b176c0248884865b0cc419b83931226246420585db1daa0ecc82c432786620cd419b83170bb6270476583c720810c5e1998335066e0c5a15ec4f709ea0af218bd09908fe41da15ec83d057a127441c42bda51e01dc17f882081fb03f424e82bc862319c48bd42bd81fa0d2412482bd126a13d444d42bd8d320cc419983350dba241c910892f0412176c1b7859f20d6187489740fd869203f415dc139126509e618588ae8273018417e88ae81fb045c011833100260cdc07e813900ee0c1417e830104f10a3e1988335066e426c1d9905a851b0cc41998435086e11fc81e427f86620cdc3028eb5086e3afa13cc8ad01ae22f4430844b0de608b209cc1170a96008c00983250272035c0be82bd04c505f60be8285034104e6947845881fb03f427a8139032503f61a480fd04f6045c19a833704fe2494947807705d609e4469427f822e0cd419b849312824a3c03b82eb04f2236213dc1ed123909e636884fe81fb0d2419a833701fa09e449486d109de235417c893484f303f424c814e84d3410423f903084970ccc19a83371ee211fc7bd414f866a0cdc49b86d109de236417c894281fb03f40a78941122e225c9478077049608f449e424b86660f92105c2fd1161053e07e8349029e12640edc915112a0cd40b2823d125d053e03b928f056d04e618282fd117903f62538117069212fc280816f128224b4485866900c203f42a585390a8e15040a7830105d62f1c46c86cf22f224f41f78139112d05be0b78499120d05be0a880fd07da05bc03b820b251e04e4499416f87da0e4c0a880fd0e5e0e643e487bf02de1e9c0ed416f85fa05ba105c077251e22720edc4af09561c1423f83d282730e4c18b8de70c12023c3d481390f82120425541c786660cdc7fe847f1fed068619983371e9e11fc7a6417d86660cdc77c847f1ded05be1a488ae82b7050438e4159806e158c1d7852b082d055608382dc8287155430c815907620014573412581a611ca055c2eb11450186947807680bf09e4125404b9392012c82183b71d6d01262a585390e8a19da00dc33100360ccc81a85390a82161402f80490b6e104c0308333066214e4024801b1caa004c0dc90f91ec501861998853069a0f944284049a1c601dc02f83330662161400d83630c4e106472a90350092083c190900b039607247b18fa10aba350202fc5390a820ccc19885850b6a0dbc909807700be0ccc198858506de14e42a085b5003609fc7b1832120161ac4459828720c5017e02f81f106660cc42c2836f0a7215042da801b047a09fc7b1832120161ac4030856120c501860d283330662161400d8e55206a01240e581c91ec63e8401485831629017e19983310b0a0dbc29c85410b6a151c2fd8419242601dc1078881047a2172025c3af078a3b3200dc54b0a720cc41998335066e0d8c2c2805f00360da4015907120fe012c30b86270832083c6f78431065a110c78891a30b5e19d2025c01b06d20ccc198858500be14e42a085b50396404c190832500ed006e02f801b06660cc42c283351cc639ac030833f067a0c440d281cb038e392471281250eda1dac3c58773227a02ac025836e81570ccc198858506c614e400986170c4e10642df814280c30cd473583371cf2017c19983310b0a0d8c29c854100c206942da817d0c2e189c0f88419015637bc8d191691bfd0186199805f0662161403081c71e0d018619a8e6b0666398c02f801b066216141b1853900263894092876b227a018430b86270832156c2df83b10287076c2f240618666398c71281250ed61dcc3b6878b0662161429c85410b6a0dbc0e58e490097012c03082691519018629c80130c0207c419a8e6b0a96008c13182650d160b3c1529153028638cc10d809a8097012c445405f80360ccc198858506c614e42a38f63069e0184168805f06d2389409287670eb614a40f8820b0832189c2fd405f80c20b4419883331ec6055402f81cd202609ec425415580c20ccc7d4833520e20cc47b18563069e16141b185390a8216c493b86170832082c2df83b1225614a202fc33106663d8c030833720fe0b441a785850d62422431a828700bd01861a7833106663d8c2c283630a72150419a833700c2072453385b50d62185c3138419041602ac1b49071065a37ba055c335066e39e4735895b1d05018619883331ec6158c1a7801b0b0a0d8c19a806106d206e4838901304f60d440b7836f0ec2222c3c5804a80c30cc41998f63066a39ac724827b06620ccc7b181b70ac60d3c00d858506c615040b7876111161e2c025927708320ec4454404b90961a642d782bb047a22ca00dc01b0a820a340d183330662152c146802304c605547b18061151a0cd47358563069e16141b185390a820a3c025827701563a0a0aac54b051a008c13183330662161429c801321f206840e5828e80c30cdc199836920fe152c146802304c63fcc31c833520e200ac198858506c614e42a081b900c20a3c02f8277211202ae35885b10cea49dc30b84310832082c6f7405f8ac60ccc19a9071066216141b1833706a205bc1b787610d321ac43ee805e80c30a3400d85410345017e196865b2111012e19b8e79015618e419a8e6b0666398c0aa8547064e0b44712816f0096)) (q (ReplayFast.packedGroup 6 0x62e044878481a305740b0818a813b004c06891db2432020404e41938026028c0508093237d05f63948f3082e30b8416e85d115f905be0fc8d44829f188c31d40f3889a202c22580f281fb254407840d786c603f406b837706ca398209cc2ff138504a600986d30dae2a6a092c277152103f606b8e4f06d6394a06bc373070a0dfc81940ab85f22e1a03dc4bd096e1b34282407980f20bfc17e89d080f32e8c182898480ef182422b406187023f3a024c6cf22f100be34082b10d49008e1f682f28037182412e40138026006a010c6a10f95004e1a48021005e018403b9173106a004c03c88b10616250a009c013005e008c030802122e62484024807b12850126030802122e6248401788350046004c2288937099a012203dc44f0091018624c806080f300841fb4061805e008419883371062018448e8471115e01dc334830b126901de15b802122e50186010849f22e624b2024c0d700420cc419b84471e1210e482b402f805e00848b9827b092a00848b9832d005f00841988337024900861a48021049205bc0f68921005e13ec1de402f804205bc1a48171056d0086910802f069200841988333009213d42748209244601dc030893b12720d342ed8f151ccd01de104833106660cf415d8f151f5901861998335072609a41a68078809300bc1a4802106660cd4024828f00c201ec1a68077067e0e4c134807986fe397a03bc335066e1b4403c88d305f2249a030c349092a0082024c34900421254017914504120d2401083fd022e05f449189270bb60a0409b807a805f00bc2a5853906620cdc0248061025213dc8a281c712090186415928f00ee0bf44544049921e0d2424e8020805f012428b8349049200bc030834901560a0c41840ab89320122030c02f01fa152c29c8331066e20e427d8671057900be0178539002643e42a5802300c20fcc13140618692012428b82b7015614e4009802f0c020d2407e80490272018424c893480c300bc07e85390026180405581390616018445e41398cd2461c367821d0ded02ae09c928f00ee0bf4055413988b20bc446e40fd809203f40a783490271053e249849b124904e648e84a1126503f602485170826126413d40498272012407e8349125a10c40a7883507360ef20a7c04901fa04e408b814f094e140209cc04901fa13ec41a88b105fa064a07ec02f09ee13d407e8349027220c449a830500ed03f627a80fc827314e40098325058a43e207ec47d04fe03f4488830b115103f629c854703b648842fb4049809203f409c81a1093a2494947807705fa22b20d0c0fd08fa09fa09cc49501fb0d2448e84a3126603f409c883081fb0cc4199833507fa0684494890707be0cec48a839320620dcc728404983da2482017c16f009200bc23e80fd049a0cd419b82b703da248478288c9041622c412788d90da214040699196841705bc01781ed1242012423e82b709f605c69478835041601da0b7c499009101861828060805f012407e802f092a05bc27a890482df093424e850b051a13a4487890912223c1429386c111860fa418a86832442488c486890304ce1c841a687090f5a276c448402f809200bc2ea81da805f0c9c0249221005e0c4403c833f0726125403dd223122500be1938049244209e407e85390a8e0cc41998335005e092c0b7831704d201ec2fb86f30ac61b7403c833f04de05c43b087dd069e12741b2865f20f10d3e1348335066e102c224909a864f012491084f5062308240edc33106660c4419382690772076c23f8eb0867b246c2ed891884d30cc41998335066e09a2193c3c7076205ba188c333062e0aec1d983651d910aee1988333066e416423f903a85030cc4199837d050109e6910827904120aec147883d106e13a42ed922302fa0c5c1c9882c857713dc1fe833f092a082423e8327124d09e68a284f5051d076e1988333066e3b0c1b28eb4838f19dc225417d906613dc19f416f86660cd419b8ec108fe3b2a024c34900430cc419a8337004224740b7892d02fa20c41fe91451252241c0d083df122a0e4c19d9041086e012482541a1a28a24d44838331066e24bc104833c82fb008448e84a3057505be010849f12390086010816f126900860108279106105be0b784f5056d05be0108831097e1a649478077060a24d427a84ef125a24a40b781da8043008449a81c70a9614e418840fd8a9614e41a480fd02fa20c401081a106220a0e0108282857b034c23b41a180420684141c935038f4a3c03b82ff115d068644d8932804313ec48e854b228a24b42508933251e01dc0118021002622bc17388d52236098c2e7886c82fb0d2407e827f066a0cdc1a8817d0862124c24b84fd1282250c368928f06de23620bec35101fa0d2413f82bd073605f4493834f124905f61a480fd04fe0af41a8854b0a720c441a880fd069209fc15e817d117a034c947812b00ee041c17688a282fb152c011817d04c6034c141417d834205f4143846d038d0ef64a0894311620bfc030439b8a9614e434c849b12420c46069831086df0bb403b435181fa0d2413f82bd09f607b4196c49912410af624c883484ff0af413f9145051f1254417427f857a09fc24a892684ff127415e827f051b1254482427f857a152c29c832d124a19bc13f828d0ca20a3a196c2bd066a0cdc1968503251e1b4403b82ed1049) (ReplayFast.packedGroup 6 0x84468443af898e137c62143ad8052143c2888428874312a421f8c2c84eb09d46868ced04ee33ca13ac9d31ada09d46984155805214440aa83a109b221921d0c9bb098226da0c8c5450a6e17ea014c029166e143c28a840680531c640c886290052145428883c507420eb46358d84875b00a428a8511078a0e840c880c5070232a20c8c0290a2a14441e283a1032243cc1e18d851b720eec3138db083230f2466a8627077e36c2014c5150a220f141d083ad076a0ebc01481910c4e0f248798d9883231c643158c6b1b0d00a61d783b70e3218a40628c6b19a600a469c8d1a805332840148de11a9900a6014851f06ea1d6c0c88780878b2cdc29e83c50b920f2c289851506b231ac6cf8ca906d236121e5c3c518d60f2a0c8c76703210f2e1e28627018a14f41d785130a2a0d646c0837519410f161e283c907960f0c6dc83af1b310f0e1e183b51b090f2e29a85490a8a43cc0b443c9879233941db8db887930f241da8cd4878b14d4288851520460e8c1e2800f21d90f161e28d990792334a1e2c3c3078a33920aac50f0a2205544e689bd099227720aac50f0a2230940aa8c2e878f26e431841f98b5e1ae435d81f903aa03e495886870d0a1c4c18a922a877b27643ed43b99772009c86b43338ad60cca004c6370ab21b942e0865d0fe200143be8008855b044c36c929105c201cc39b86d0801705740af800b03a101fe156807e83f316bc0fc43b386ca3b1a1cdc27901e10dbe0298d6a83d7199420f847080e701cc2e981ea86d704ec095833f8102021413c4333839605fa148c467249107962a1853b0b6d05862a1858d0b16015c01241358b5204a419a8114824305045a24037824602bc0328141027e04f409d80fb007202fc03a86170b4e16bc45b8a0f07d21014313862521e60d3c0f8914f039607240b08dc9235a10c409a81e1024212941b581e5006d07865c0830b135d04d609f8141027a46b46e485a70b5602bc09a88f3183a09ec148815b08da47d209ac431235a04f409f8141057e07240e582a903e216bc2d385ab015e04ec07d80bf0b36185c19982910c9e18ec2338121026a19ec33f8681067e4574463412193662cec47d8c0117f2054401284dd00ae04841a581e10ea504d615484a5147a095c1b5813502a24094400803712de182439c433398062f3c4da866d18450a46024824f022905868a788b70c4a189c50785a70b5605820f2d1030449058601c81c903960d3c0b08224806f079401b90611caa157449840378ac600dc4988e6b1bde3a020f2c36f1ed1058601c813f0246050409e8dc9069e02bc032813b02c20a44881839b00ae056c1ac84870666079408a84b509de017a1cdc33505b604521b7ce1500563e346f78f7c86d706947128fa11e6600ac12483690ec63ea43a0835d008a01621b1c6cd0ded08c6304823086a32c3c5bc8b5d16862df21a7c0650d510d2638986b4867f09a436585b0813b033404e41df8b1e164a009c01303bd0cf600986b6861f004c187433780262c4219ac01308790cce009868c82d3004c0b441038026040a198c0130bc50cb6009878e864f004c50c431f802628da18bc01315350c560098aac8623004c8fe42f780264772179c01318f10b1e0098c4a857b004c6d742bb8026486215cc01323b50ade0098bb48523004c3f0428f802646fa146c01320a90a0e00991828503004c408427f802644ca13dc0130d91038e00980e284f3004c87240e580260392012c013004909a6009854c824b18dc092426784ce12943704267927e1274495425d8e1a18b20adc13f02b5056621d815880bf0c7c02f424f8d9a1e22126c0370a5101de24c8076849300dc14842358e5e1c02104d28d159d07b62b1872683b71a14501418b87e2120a093c163024d006e24c801a82ab138c4d4410785ce1de2068c72b1669007e0f6816302c2041c8c3801f07d24624068818b05d2093450781548317438c0f68107003e0fa48c4823511e6238450783ed11c9055646b88d107da233a068c18b10e207b4083801f07d246240c5887b07f60fb443f8a0f10e9007e0c5816302c2041c8c3801f10ce438c104401f8492062c0b18161020e461c068801f21c6076a00fc1ed02c6058408391870342007c2a482c7141e438c1d284f302aa068417488e111e6239417988ee81a3062c0f6816302c2041c8c381a1003e1524433887f058e283c43d8875074a21c427982f301a10826104886a8317062c0f6424d91b6233c1fd88d6846b23dc47083fb11e50346068887883f3057432541eda1c6058c0b08107230e07e441381ed119507e60b18161020e461c0fc882305ce207a0fcc16302c2041c8c382eb05fa2282068c0d1020d07b617888a482ab08d4465410783f2041c0f890e302c60584181830d03da055441341f9820e0684871823511fd041e871816302c20934127888703f20c1416e81071031093e126824f1172062c17e883a849f1e1404482ff060a207a126d0e310d61e1487188ff0112209c18588a483f307e4435424b909a0682124c2370341082e07089e884130b9c42f41f985da219a0f6c86b11fe0bdc46541db90fe23dc17488da8343068442d90e3111a0bec44441a1a1c622340c5881d03420c1444f41a181a206820e3c16302c2461a0d0c89921c6068415c88468343057429d815f0a8607340e882cb0b61))) (q (q (ReplayFast.packedGroup 6 0x145401492a9018900a609680c6801f04bc098800f198600a41a18ca0801f051c0788035191a158409880cb001e2c9469e8caf0c6a10dc0a0865b0fee1d940a58035191a032c0078b25065e32ec6429143197d05060078b251a7a32bc21b81408263003c5928147005204c46504029867200a20a5cca100530d9401441418196143c2898b9f09362e72098c46b01e104b60a5812c825f052c1c48373018a00a4096d0f30135031e59880c6823714fc33a40c7818e368c014c029018a2cc4652837f1b0100a61be80288197046c01a80cb001e2c940968c8d192e0a14644846d016249140da8c84825b046c0078b25025a04bc065800f164a06d46278d630646336a096c12d07120312097c46d189d04b608d803518a2032c0078b25028e1ac42b3812d1a2a2c145dc412d825e0dfc096412f8236003c592812f08da0a1467f412f8ace314435880cb1772358a096c14701e2046c2b38c510d62032c0078b25029611b45dc92471abe448c04d411b806a046c69882851bb6032c6b68d0d0162003c59281b519d249142358d9d06fe330a08dc287006a046c68d812d0485046e143828919da003c592846b065e06d4664403598a200d462740cb8196051c139827104de046c09780f682373434698811b0e6504be097814702620ccc0784131825e349c6468b3106e63472097c00f164a143c2888201189e06d42368b29199104b61bf8c8c823735e41998d30822f00340cf40cb85523142063c0c719660da46c540c786e60d9465040a58b1a16d201ac3330e6500a66c583891941003e25f8141001e00a45858154805312fc052870f02821cec5cc80c7006a00a42878511078e126c4e340c78a2200a401a80c7014a1c3c25f86fb075a145494a86f9028e438c14a80f105fa07f44dd40c7818e12fc0a08b98818f144428a870f097e029437d92950df200a40aa92a1079606b46e38b131b15029601a8029097e050428883b71732090201ac50f005200d48718bf4806b143c0148b8d001e052c17e81051379003e014850f018e2e3428785110052031c61e8acd097e144c28a812f006a4a6c05280cb25624ae40c08131001e26f41d1811b0421032e2888513006a4a6c097850f0052031c61e8acd0a2a08540ff40a58a22144c01a929b025e143c01480c7187a2b3425f870f0a2a1bd41208c49019607fc8118b510dc636ec2548dcc806b04bc25f870f006a1bd41dd8241014a09d4065cabf08f2479c2b58732814b04bc38784bf006a1bd412083bb0322050413a80a5025a479c29b8c62814b1c648a4856b0c5100d6097850f0052031c288851518522b342898c39032212fc38c83bf022e04c4102926b084e2fac0658431014a005c01a8167148e48ac1ad8c47069a12746d140359a5a346c676803522821fb2102c4bf077e04c4097850f0a2200a40638c3d159a0b840ffc1ff042e0ea46b28d2d040a344a10bcb51042e0e82170c4bf077e04c4097850f0a2200a40638c3d159a145410ad02316a208541d041ff99ca332466b81ff095215ea108ccd50952335a08dc11b042104c60a092b1257204b2097c50f0052031c566812f02620bbc5f041318e1e0504170412f872e143c01480c7159a04bc4e283b901a612fc0a0824123f23784098412f825e0efe2878029018e2b341dcc307137904be25f8141025d0e8668f84a91a450e5e28884bf0a260e5c1dd8241074209d494d80d308e909d606982748743050469c929902590e5e38784bf0df10a562ef89a68487349c1438dda83fb1dd40d6cdb50952371a063c029097e1c3c28883bf07920f0c1e2829503fa031c95d8d550796347c37a92a121d2348c1d08cec818f144401483c9028212fc1df83c3078a0a540fe80c7221606b4096929d0486346c6918cc9075210ec6899297158e081469641fd83fa13045658167148907f65638167148506b625f870f0a1e144437d90e3155237848fc40c78a2200a41e483bf07860f140d6928f189e14440c884bf0e1e143c37d86f9155217bc063911b03060ee20d6c1910e3218a428785130792031414a8141097e0efc0148511078606443878515252a17bc0bd86f9025e4a8406381fd048606b41cb429583220efc1e484bf0052144414a83c2879705045158c6102590a560a58d7b02820a54387814b0796026c37d86f91a72189c8e880c6879732ac6c3837f1b7d0f261df814721a10f165c584c117110efe1df802912be0f1487189a6878b0bec1d643bf805214442638acb077e0c045f943bf8a2200a42638acb022e05544dc83af028e1c541df91ad075a3104522849b02ce03c406a81791a4d064601485110322045c1d683c5098e0c1c56543c58a1e0c1c56642418052143c28883c3187a31242658c2e8323064412042438a22348c68d87951a3d064662780d3005206441e283c9158e30c41218bee879300a428884c1187e2b2c1218bf283fb4a746e380290a22145487492b11b161e5421d8db5158e4a5c1d4902303f90f162878c4517ea143c1218acc8323313c01484bf0e1e143c28883c5187a034c61784cb032231221e2cc4f005212fc387851101a60f0c0c8c6fb251e064437c856d0ce90f0e1e184d70982310a1e1cc35098a30b2120c02912be26fc12189a7048246b44a543bf8592486a1ddc0290a1e14441db8c49187a134c4de43b7875e270c26289ba8423) (ReplayFast.packedGroup 6 0x8e4531440f8486491a205c2e1029e0a221dec3bd093e128c580435d85fe0bf44b442b385660d74580849715dd0d76207849315e50ace574840b15c9048e2d2835d029a031c0918018836729e4545830512ad06ae80b87b4835309ac0d581b30352322a157c2b315820abc54e41ab84d632640d58d16882309ac0aa440f8942102e24d8ae0877b2ba42528ae4876f077c007418594da2b64304818481930ef4064418596062af45368a0115de2a645558725030a15e209fc13f076d0c0e183897f0606264217ac2f512fd0ba6174830112f91026171810b07520b7a1ffcc03179e305403b8b3c87fb03842b7925a87f70fec4a584d512990fee26c843287f3288450e8a23144e28240118a2485030a04247826887970c6c0964361803e004c37b417980720842029c05301c20d8208bc17b02f214cc08b431187960c421fbc5750d650fbe0648a970fb50fb67408d0321790f9601f80ee8613093c190430785f60c1c18489b487c7004c30d43e197a230e45a08b4318510f7e2b8914887af0dfc1b98d5a84ff004413f43d3837206bc79a43d18bf203c21e6d185242d0f2e01c80f8879315ac81343c7857602821b4cb1716ca2e5c5a18ba683cf31cc0f340a78f22029c1b48d48869f00e41a74343868604ba107c58b091d050618d812f0282083a1d9c31f0d650e96031808a873b090c5d040d981b207fa1a6c1d503a615c4939400f801e0d7a1a4c04d03350c86146806302290a7601f8126851b02640964207851a081c2c2428d9d623aec1ba8df085070ae407842158b8e083e3698268841b2c743488268840f0df41d941f5807e03c20f4c0bb22c9079e6328c6709be273a0e7c1df06b907360e68f0b1c020da478941cd839a0e041b38dfc839b37ec1ba8f02829f1a4c3478268804b07c40e7814f004a2afc107820d1d7a07346fa41cf83e200948a4853515fa15ac69c8abf03ea083c87541cd86fe3b6a0dfc149014106c638d8628835b38cc7ed83811f89018635381ad00c238ba0d6c36706d238d20b8c31f0d69053e0f880251a724a648ce414b80ce05c40f34147869248aa054c6290152036414186610691047603483a5011614f4810818304d604b40718216813f15b42ff80738bde053c37681cc80a316c418f814a804b438c0a38207004a43741078ea521e63db2012c025028e081c31380731bc21a741ce81ad03ea0142039c025028e081c0f881b10b963e6408e809e804b01cc0a38207004a07c486e81f5041e3d146958f1715fa14f429a85d1029a16c2039c20703ea06fc6f0869d1c1201cc0d641bf840e051c2b281f11a9e06c20a3c20703e2051c86e81f5041e3d1457e853522263de20a3c207028e378434e81ad03ea3d0c1c08e08828f081c0d881f1028d06c60fa820d1d2506b60fa8f3a823b18848eb85cb23be01bc08e4165853a067c0d69202828f39c48eb409f942a189c04f4025840e07d4107820d004a3d14749869d1e763824039c37f1e8101ae0aa81a280a30dec7044025803e07c40128ed10b9607a40e7805100d61b3c2f7831f025e051c306832680d737e42b281be80a307c403981cf02ca0c9401285cb03d2475c037806b1bc20f1c06c8051023a0752028c1f101b2314c1068321040e007c7628a1700a237e40ff8191051a162434985950d2206c45178a39141a01dc51a41cf864a07c401285cb03d2475c00a8a15069a0f2436785fb0a6616b405481cf042a068a1e4c1f10bf90d3619280251bc207c42e5820d078e0c8410386a300a217ea0e6c15504d106fe35c86bb0ada0c7a08ec01f0b4e15940c8826880a315942b68e9b0d3e3a7a012c1f100e6083c1e38321040e047469581bf1e2e2bf403385350ba20094192834d142a28340b29221146a04bc10a8ec50d1228bc03b8a38804b07c408e806703ce2bf429e8207041e073470d8025007a33d2012c11d03e200940498051035a022a012c01f004a068c085825902e106fe0df8e1a869b0c9450a834d0c510f1e10381f5041e083479c8f611bc23a520c5c729094a19fc0c543c5998e2a1a158cf9b14ea29e41588458878747fc3da43bf866a12d21ddc7130c550ee629e81ee876f1c4425d4339867211621d6ca8507e229f21d4c1b504c504d640780270b1216da00cc017003200542d281348743009c17085b70b120a221cbcaf515be29cc5818077153d0dbe16b8228869b16dc5498201063607ba1a1c335019504a618d8129025d0ce6252849d17490cbe191862f21e6028a191c69d01450bbe201911085c30c7406f812c82230074088911f09790b66097800f13ad0136028804d02590b4e108812302590a5623692448427119c109400f801e0dba0efc00f03bd053e007814e8457003c115426d801e09b2145c00f12c90a2600782d88503003c248427f801e33ea13ac00f13cd018e007806284e3003c3214243801e18ea120c00f05a5085e007828a842b003c5574211801e3722102c00f1a8d08060078dc283ff003c6f541fd801e22aa0dac00f0c8906b600792008177003c05d4191801e263a0c0c00f0d95059e007828082ab003c8b5414d801e44b20a5c00f04fd051e00791208283003c3ae4131801e441a056c00f015904be007871c825b003c0a640cb801e190c3a340c7801e0dbc1ae40c5a4120eda01ac53f0a6e16d2014c49918b9003e0078cb30a26)) (q (ReplayFast.packedGroup 6 0x47ac3eb89ff072a18cc8c7818b0a6103660068023004a488406c85af140203fc201901713fa3d6c5838499202503fe012802301b216bc9108a01001a283c4fc807707e2082c7ad901081b300340fc80d881eb10341a640d9a44200341928023004a27d4500872f02a6105c20189f913da006c4fe86890d71023e0068325024101ce0c1811713d9004e2d7808f2516004c03981d280274a2c0d88012811f18b4047862e8027487c18781470302004a039c18304d617bc2f4807302e1023e306801f064d01de8d98de4801b009403b80d9039203fc01280f5080a188c03b818304d60aa40af83e908062a5c06c81c905960b1415f817b0bd217bc21c800d156a2a3c5308609011e1ec455c83fd0b09003601280f5080a188c03b818304d60aa40af83e90806036416582c5057e05ec2f485ef00e600342ca819704da07fc3dc810301da0daa006c18304d6057c0d1821704f6003475683cf0df10596106812e82ab029c0d940d9a1c6009401180f5080a100c1f4812102ca036208bc23123d61fa40eb839113fe4a444f982ed05d6281c279894481eb01dc0c1826b018603d40e482bf04ba01aa07ac077013f027c061c18304d622dc026409f830609ac8cf91a704ba055203bd0e3013e0aa4011802501860fa4201840502ca036415f8117151e21ac5308ac114f22ad455e8ab30d02129403b82a315722adc070800101e2434406780d501ea0aec87a4117880a00940d48a99150a045c17e8962822f00942028a6d08062b64304808f159a2c041f481a7022e166c06888010f5e0f546f3839109e62bda0d3c7b501c2069a0d4c3e9004a06a425282350f9a1ff40db81d1022e03fc69c85e91d5a39dc84287b8836f007c2cd862706623fec12b41a9880a100c1f48025153a29c456e845915a201dc17e8af312ce038408b8627034e08d43e48f0115f5069e86883bc822f00940e8811701fd03664f689ef059a27d44fc8a01011e182406c418b95461b1a0b2c2c3059627c44f689ef13ea27e44fb8a010e5e054c047860900ee0bf44fe894504160d2c25c84c309aa27fc8a389fa8187030c52481d1023f283c05080931bca047a061c0c3013e283c011802513da27bc16689f513f2023c3048fcd01b328140c582e713fa27cc34a80d88187283c011802524420b0c1658a0113e227b442089ef13ea27e403b89fd0d120b9c06189f3025218b204fd0e30552059404f8121057e009420283e9080605ee0d3810982122a3c5608a7915862acc34084a510d246047d7410982122a7c5848a8b072e2b4c34080e10546029c8688aea821305ec252823505fe04243e48a5b14fa29ec15687a71e4d05ee17f8458813f05941548025082e048415f8a0f2442166c04f817b034f2c0c54282ff157905ee30a84a502f62a3c5618ab51e620fc440087d110d22aca0bdc15302f60bfc54f8adf0d020fc434d417b94ea0eb47de412180460094090416580460094165812193de281c17f89f4823f0cbc06b411d92aa035a08bcd39253247da084c5a115160bb453b40f582760e9475640a786ba37dc561409f9582116417f8b0880cb0c7c5084023834a019404f81b70352008c2c680a701ea067c1a78eac8047027c0d28065036e0c9401180250212434c1574109834e38340d78f2a813f019401181a5013e060c2c6826b014e0a7c8c28b1f1526462c2b3919f0c4a04bc0c1826b0b1a469c049804d01360594901843303f5029e03281a522c1027e0328a0f034a009404f831d0f46037c88581090c4a045c04c90f3051a0e84144834f0242159c385829b0482029c2294117804a008c04f8109080a01940d281e52216037c08b4109813e01940508093063a037c0518063034a008c0f2910b004a4884084411781360244049810981e20b4415b83bc813f438c01181a5059901960d2843b013e10ec0d2811700c9022e1c582850399019621d8065053e008c0d2802513b2022c20283c30831022e21d81a513b2028c317869d06d9019621d81a51f7e060c135815f141e00940ce8349033614cc09e8ead00ca003408e9113011604248718413071606ec20f81b9084e0e4c737410f804a030a029c0df01e1008e0d2802300a6169408f80f7034a008c02985a5023e060c13582c301e229bc049804d069e026a029c023034a014c04fc117021d014e01181a505862674012862902f6069401182c314163efc0c1826b02be4a3c012819b0692067400b8ead0a7a14fc678834f013e08fa011c1a500461c6c1048d3f079210b2011c1a50876008c0db85a5141e014a0dbc3c92052466c1f24053834e265c07b90f300a63d8a0d3c1a7037206dc70f4023804a030c0114185883a0ada011d28f087606940a681850046092c1964023804a283c910928f004e0aa40d2910b05a21abc2d285a9003e04a419a8022830b1694507820b2332013c091809a8047061424c8ac915da2b5c553802314d110ee012897902f706940bd857101fd10e63da83c3086f1c2c10643a3863e0ecc376812e80e301c41d14433801a01341e786fc833f01340cf442d834a18a48ba8978884f2aec11c8a6a883f2ad411c8a6487a70f4c71381a71c2d104e2098ab2883310640e181bb1c2910660d285851cfe44ec6d6423f847e1e7c53c423f8f3e08fa081c01f020602648674103813604b40428102882f0094061862c8827) (ReplayFast.packedGroup 6 0x25240d88099003e45e437d8279073611b4169400b8be628c42d780ff0016186a082c00d004617cc0c4801301fe04140e58107811a18a2082c00d0be608b207fc5af01fd040e2598500815702ac5b440a9820e0772011c01f0026003408280890106021c011827901e2283c08f80990152072c0e2821b02ea487c4a481b105a60adc20e8241013202b400f83f5175e0d5c134867922020c82054c105002600340448083010e008c08f809907d2007c13c80f1017e283c03a90e30206000409680fb006e487c0e88a9723fe0484089803300be02a41ff872302ed040e00681050026008c50782252206040c0448083010e007c13c80f10a2e009409381c921e600dc08b81090e2e1c4413580070a5a09548de8563018a24c465a4127801a283c04490e30a2e487c0e88a9723fe0ce409182fd06160ffa091c4a5100e26ca08fc11f0c5d048628b813480470034082808701060224081801f002617ac110869d04f203c45078fe30242008c31381d124a61612011c517078e033c01186730a0a42ec84e905d214e0eac3294121801a021c041801f04f203c4110821f0d3a17c42f5808921c6145c09086270132188c0e8818324a609ac14082d3073a0adc0cb831504e211c42809291094a126402f8c12824309e407880a1037e0f1c09380b3019e19cc01482bd027d0416081801f00260034090822d039605cc0ba8d3f1d5a466c90f825121da026c078828b0122024c15b81048243004c081801f0a2e00342f585f1014634fc756919b134a0fa420186270246026c0788091012601b41a382b70a0a04840c8915122de04fc08241218a2e024400f8093056e14141a3806d21c6003493c8173057602cc09f8029024104fe21b915c826b14040628133a16e420c1ba8e7c8247007c0394121809602a2084c00d21e6283c04380830212026408b9199006e43d208bc517160e099c0148279030a0e6a084ca0f00ed04161ad80290b09040e1658013801a004c080d0e302020b3400f832d0d6245e2080c00d0be6438c3148949059a182c306836081ff0c3c314860b07c5008e25f80c50842008a068c0a30c4e0342009c013232903d6252845881b3283c879807780ee035a05dc06f03dd02a62d980a88047145c9028022805f02ec1474029893e12940144013803e003400985a90b4a1abc5078073005e1894313814101a202648798083010e09e487c839b044a2dcc88180f5056e2dcc35785a50a2e458402b835902462ebc12a82090a5a031406c40f58a2e141410882090a5a04fc1fd80d98eb20fe2068c00d233608b480d80f0805f169405181bf12aa43cc06b4013805e023c00940a9977e2cbc5f88b4317d9023e04786290c36468c91780f10076466a047c00d0bd6188c2f89175011e0eca009c02f002618a430581b1243e0c3c00686b3066e008404c8083010e0e6c13c82d2804308b40064013805e00342f585f1063e188c2ea840307d24a3c1d9864f00e6023c04c8083010e087c936869d073609e486b821315b6008423680130d7a04bc16f809f84120272009c09f12f23efc054873f00261612054c0c5071606ec0dc8e848027004c24c803300be30542738bf0802700cc02f815100260ffa04fc995013a4a440628013145a0ffc17e8952813b017c30840218a2e094c78e850505a618f42118007018a0082047cd3f0136466c1218091012603c415b867680e700340448105233602440498282805f00340c98a0f0c5e0974316801706461c6c0e7836c80472ce426b84d91385008665a83811bb9006e1fb90f880271c8c0108398801b006c1f9801b005e003419280250046004c1584023804a0034192802f00460ac2013c33b000d008e006801b0b5e074c0ea80f52456051c20d92b101dd006e01180251f9a008c012800d064a27d4017872f00e609f4012800d064a008c4fa8153004e027c20189f9152e082c4fe801b13d901ce0118025001a0c944fa802f13e20aac4f7402f801a0c9401280d9005e166c0398a0f011e10140d583f3013a2c0455e8ad901522a6204ec025005e01cc00680d9011e10140d583e9141e06f42d5859b064a02745608a8f156a1a040be8a3d0cfa1fec099895d0f060a5c16391e725050276012800d01b200bc039808f07d210140d5809d141e08d43e687bb0ffa06dc56e8a9d2372405c579409d811e10140398025013a03441f98a9881a3283c0478405004a027456c800d064a2af406c8b01005e06ac2cd80a981a220043de91b7202e2bba04ec07307e6023c20283e9141e003406c8325004a0422047c00d00e606f405080a30122024c8dd82b7013a1da2039c02f0b3603640068325004600944fa8a050e56023c03983e908061014312862713f227dc50084a502a608d451e87cd0cf61c1c3fe81ff04ae27cc327810106c627fa039c025001a0c9401189f5005e036450789f91f9a28142cd815307e228f454a8681230a04d44f8402f81b20034012802f03a607545078073080a010c0d58a970b0901ce31783df014500be06c800d064a008c012884113ea2814395841707d2100c20289f913ee28040a984a5011e148405487c90bde17a43bb87a7005e037c0a78073054900be012800d064a008c4fa80d9140a1cac0a984a50a421f343fe87c913ee27c4340802f02fa154c2ce89ed0c9e1e9c36e850d0626210c41f86091bce)))) (q (q (q (ReplayFast.packedGroup 6 0xa34044812102260f6c3144021801a007c00d800b063a037c02e828d01e202bc147801108060fbc8a7809901a22c1c010804700ad008600c856b044a0b6c010408f849e13bc23384b480f703c4057830905a5011e14f804680bb002c06f800d0022034400f8193002e01742f585f1029e0a9c4ec91a706460db202ec00b01be0044068862f07760a9c06191a6809700842b38048808f18940ad40219526006405d856b0449007600880d100160eec15a401b8022002c006801b0146466c201809b0126024400e85f3004203c41f78267056e00a402e4021813602440498ead004200c600f82b90255008600e80a3134a00342f9800b063a17ac8cd80110be2100c04d80911a5e024c756801b01a2008438582a702be067c54b853f01e247fc02e82b7024210ac03d4021863a04bc00f814e803b3ab4005831d2336006c00880d1243e2524153819f0a6614fc0b3401b80220344005800d0146466c31380190ad608b200cc3cd0b6d00460238011003a00c4005831d0d16003404480990106058c04380e3025a02e4147801901a2006c07f80b9011d00663128019025d00460058031003a012c068802102c61a2c008825b07ee05a2008c68b011e004400d408f8d164afc3594021803a0082025c047001600c4345801d02c6034418e800d0c4a04bc0da8129062e1744113827f1fc900c6068800b063a003406f87a3008e03bc01880430096039c0448087051a43e40898575009204140478a3314960c144a5408f8026036407a80eb011d041628080132412041408380f5094a201c51f4107a16e39f41c0905c820b041406c40138026041a082c0f501d612941f589b281d708e435f40d98a02036408286e7018a041a073c00b02c6037c023800d01a200c40258259013607d415d404b81be0c74073808700960a32073c0df0136024c04880f1007e200a025c0b9103643e2018c0470016037c00e831d001a042400e80ef243e011c201800b01be058c068831d001a00c414680b9051e099429f914f0532039c075835880630074077921f0016037c068831d001a012c29e85451d5a067c01885c281df011c00e80d100160c74006862515262c7c077856b0b6e461410083a101323f94008836f04c903be06f831d01de0426116828d01ff0b5411240ef81be0c740258d010519012e113804b0135011e00580df02c603fc006401d8016003400e808302c6021c07185f10bd6053c18e8109101e03bc058828f03260664311804682130034005801d0106058c04380e30be217ac0a782990212044618e862305120a32084c00b001a00740418163010e038c07fc193006302c4078401d8062003400580d10be2028c0b185eb029e0c74311812f003a06d42f980df01fe0b5c93a8222802707841828012820f279460e82fd176d041673e81c3216d0406606830b135503fe40a86db04ca044400890f924f100766979295003a447a06cce83217e0e0483140d187e6002a047c4a517f101ce05c812c808f04bc04c800d010e020c0448141066a09e417b80ad0641002e00f8047001a020c005831080db166410a404b812207ba023d19b001603da01bc0470afa05ba011c023006e2e041788bd8806f338417e8b6e804726bc670899e802725cc11c894e8017003401180130be600dc0418087001604242d581cb023e026400f822507360cc409391790df64a1423691e2806f004c00685f30046062407f8107039608b2009c0232442004c006804b0b4e01b40448083010e43cc162801f073609e401b8073051a0c6c0f94073837e0472036c0230096072c00680a30c4e08b2025c02300960b2c083404b804600340258087003e020c13c80730596438c91080130bd617c411081d10306494c135869d01ae1614311828100d9012e0118a0f003e01cc16592210026003404d80a31a7e3ab48cd809101260fa407882b70ce6141407e805d243e2524116822902e6440c145878709760d6c02583e080bb466c00f80f1056e03f491080730a0a19cc7568d3f141e438c00685eb0be2269469781f3032245448b7813f06b60172036c33900da0bf44d1406d93c612744ea405d8b0a012e4d0880903ce31fc63286510ca9008e00681010026008c871804b0c4a0b3400f807321c6488435781048097008c06c80d08047008c00f804b0c5e438c03640238046003487180892442004c02e899d12f229644a7830514750176314804b8046438c0068087010602249108013004a185c2f585f122ea087c507804b0132188c53f808f04120172047d26d003e0e6c05682cd22ea007c1d983a904260a5404789791f7e0e2c0dd81b91c823a147378e7b02b23962047ca2714b20c2c4a7404ba1c6097445b82e303e5008e009800d0046438c025862f045a01b604782cc8097004c0118073244200342f585f11d5a466c4d2809b01e20244049817f056e49e4025819104a60eca011d22102ba008a025cd3f1d5a466c078809b06920d1c048809300da25e415b8a57148e293428284a30095041600f812903e5008e0af897910a9004e009800d004617cc082808701060bbc00581090392047c04c801f04f20e6c198812722f21c5c0008291091a045a093c00d010e020c13c839b006e04b202ec26b000e14b493f856302da24c43af8c930ef6017208fc00d0016023445a4109801a021c04185f3149e) (ReplayFast.packedGroup 6 0x18402682210112023c0758ba10217059c07a409d811210744bc828f02160272075c9d9015b029c4bc807981ea01b617e816c809b007c008919b1d5a026c0498091006201e47568d3f233633e40264061803e00440f881a5057e01b4110821f0112020c043809903a2023c13c8183174209ac096812f24a60e2c03081670066056c0b582cf021644040b1875b0ec60a3c0028741008a454c0c681b480db007c0088ead013602340498091006202b401981770ae208740e282e30e1601b203cc0f10b0a0adc3398079027219442518c23100e1162056cead1a7e466c67c8011009b08640634019836a0e241bf9046802b34fc8cd8ead19f20b92008c019002a007c05785850022087c0448083010e026413c839b015a0a3c026841c8023007c2f685f523363ab404d80f10126024495282b724f2034436780eb00221254251897914a5006600a801f0bda17d40578585011a053c09f82210106021c04c81d104f20e6c0cc80ad05a604ec1478805032e006419e413f811a007c8cd8ead0446026c078908502e6024c04882bb056e00c405984e1027e05f40fb84950b45053e10e821f02ed005600f85ed0bea21f40a7801513b20b3406f80f1254a088c04c81b0802b053c2f6887d015e06048cd8ead057e00541c74181844207440c28180829f17b443e80af003e17d410f919b1d5a06dc166814f19f206e613682e4836f087403e40a5839202920dace5f1cde0d9c72841b38aca063c2fb41b188160b32061c0af01850056057801522e5027e18d809e80af397413b8e3a805f021c04180e50542122c02b8717005d06ae62484d118e906a612f864905c504ee04c920680a3071c18d85ed0aca087c0418087210a04ec09e88b702160a3c0b0841d10fa01420d3c5650dda09d2086c13b021a05820d1c191014505de15f809b0122024c69f927903a205dc367806a8333148c8b991450de2204c0354195811e184c00185cb044629743a2816e82ef060c1358ead02ed06460e084068317074416092528313023c10c856d12c21c0c1f3405d85720e6a001c08f04320174001417d92e208f40be410581fe19d2073c18304d617b42fa80e6809b021c0c1826b0bda17d400f80ad04220a3c03282cd053206648c3833d00320132073c10501cd061600f8055051e165c8b18425067906068b1911924a501f603e81d082fb2dec5ea82f1135501ae0e882bf00d5038e0f180e282f70744160821682ef086410b41718576026a0b1d29103c60e9a091c12302c605c41be83891ca505c60b1905106fe39d202ec05d174105be18c80ab863600ca054c46122b9017e08080d6806702ac019805f015102ae02f80ab006505b61858a4082d3461c842810b0a39059604982b6815f001c000837f06fa32e200ac01f0bea17b437884f909d605941db81df0812455c057801482cf04e4143838a820315940804163870a0ddc1c18e5881c7038c153415b83da15842ab906c82b32b6c88c82cc82a719e413180db01e1054670e82731c15051e115818682872e4c4c082f916d500360068f9104de400a0a0c14104e60caa0a0d00104de3e3a05cc0b904c504e67fc8993207a0dd48364115866a12f2074c27b0ded00561af800f002a045204bc0e9012e193209bc569008104d63558584802300440cf412f80e6098a095c325016904a600f833e824f162c0074123871a048c73f83791ca9048e1c3837b20bd04866838e14823f04bc0ef8696809b005408a804c823b0b5408a41018b1616d2024c049150d01e603c810116f504460888b7713020c145c9411781ce163c1d1411382260a1c1378ff082273dbc1398f4a818717b4061411182222fec18589a682230bf409c40b580161052039c0b500e504264c489911306263409b898081eb03d412340b9817202d41e58260820f16f423b8545073e10ba082c591074503d607a824504762c3a07fcac5048503d65c18239162d000e001861281df0c341808b86817b02c405e40eba29a0a02013c02701a1039e0ed833c818717d41d140a78186029c122894681b314f429a85b481a307644bb40c9880e0f9c5528af124b9030e4d88947047225d2053c947047625ba047c54514bd01ee23d847709d210ba02ec6ad04560cda004c2730011012e012814280930654796402180421ee2023c307014d008617d82e8803b13741d7401b803e0daa00cc4ef03d5004e012824c8023060c208400ba442002a006c28704e63d4a005c00b00223c14005831d001a006c044808701be004c2f980190c5e252431480f101320a3416985cd015e023c190804b0091006600580df0022034400c800d002617cc00580df0036021c044831d0a66159c024801d013201ec146401d801a004c2f9800b01be0072009c0d10016006c0068011004203243d180890672004c09182fd0616129461140218016037c00d831d001a017414680210be603c40578047129245e4025c2950df5011e006801b00160c7406f805d051a00842f9801101a2012c00c4021803e006c005831d01be01741468099080600340438089002203c41f780af051e0b4c01085eb0be2188c34e814f073a056c088810303320d0c23840218016037c02e84030022008490f82a7152e011c0218584808f003400d800b0f46022406880130036017401084030016037c008921f054e2a5c0068225063a)) (q (ReplayFast.packedGroup 6 0x1ec087813a8043014401080ed01aa00bc291816f074900be01080ed0596002c017871704d600040c181d1013a4574107846714a200f40b7402f8042035407683a500a1008616282cb00a20034005919901e248e406d80dd00f20084291806f005e016c8d0807a805f022c7d1802500910086154802f221200bc010804c805f002c05e40218016016c04c812f015200bc0128bdd09c200844228a8f00fe2a82054c6cf001602a416f40bd83a2458c1b6808b07d2009422c8a81150e2a144ab8a750d06167c7c240bb801604ec03bc12724a6074a01ac0ed059a014434c800d0862002c05b80350d62054c027828d19f201da027c007000249fc1bf804e816f02bc146812280af2a347b18057016e09dc1b28640815b21f40a640ab819e03b40288087010607c40068431001625b415b82bb03261074098816104d6001c93f852d0b6209242b18b5f0ec624c43cd8cbd0fe6329a02cc96d03a1012e0d68e6b1c4a39fc740822f009500ae015834107820162011d05f035a395483080231f41027e2c2809f067102a60e8818f15f901e6918807c807b00f405486fc80df002c29185fc80a3467406780d5003e05c2027cc95198204946454043942200f638591f508da1bda00ec00b0345003600e803d001a1dfc021400d803a003407b80dd01b60a3c29d911280870034095801d001a43cc0ea401d932e0036006801d01020214069839b034205740af808921e607444bc804f046e210200ec00d01a64672006c05101aa033c00680a1057614ec8764015814e26b426e884e80232c6c5dd823d170d0036028846508d6033c06a80ed14fe007c0b882bb00860034943806f044a0e92006c05101aa033c00f8171222614d42a78533008643cc15d807908d629fc37e846501da0044916813100c60e9492882b703e2003400e8ceb015645cc6758015243a02b419c82c9006502b61f686e90286264426e8bb68157002c09991730672023e16480f4803b002c02a801d07a602ac5168a211452176c86183891d0d003688985350a66010c87986fd02820034056801d803a438c05e401d803a487405d401181aa033c00f817105761bf41f480ed07e60b2c16281d1030609ac098806324a20adc05d8055243a33ac04f8459011e10040618011093a032c08840c3826612745d58b7d060a261a047c015011d02f6200815906b10046005835107da0da400886e3047a2c6a04fc0ad013d02de05b8e10815b02f406283730185027e008809f015a3e2a04fc09f04ee38fc1ba8ff2811f0ce40994015802a023a037d28701ca04c4037811c81cb48743e9853721d9032e3238baa818b309c74540c39eea424c13b8ff4817b0dc41c4809f016f38f413b8e68815b09dc7ff40ab9f6a39f44988f8880a3014407880db003e0374147919a80a34674879919d003e00f41cd806701e2036c8d5915705c201e402882c5157e029401682dd005d014603c913b22ae46ac17080f101b6467400f803d0736019c052802d01ba009402889ee814b06a40a9409f82420e241b88e10813b00943da408f93162eb42688b8c80f311bc2b99113233901ce72d8e3b001238b2030d06d1fda3f1c004906a800b02f4002404d808e0132002c0050751017e53e8a7b14b62a0c7b28a76803b007406289bd13ca133c4ee4051833625e201bd29105ba04f40654023835e00da00ec01d004500261018008809f002c42b40378c3200da01cc03905a501360aa830301de0552017c02116d20bd453c4029807e0842013c07304bd008e44181aa802b10a426184dd1311004e242872d183d004642c8e82800b0c6c12f40038006001402f82cb000600142b285b10b16035a002c1230007000c00281b3251e004404480ab03f9004600180051a7e07f2002c01f0006159405290e3000a004c0088083010e0264165827901e226b420e82b7004e0b4a008c003000a1abc69f82cb0b0e0042009c2cb0201001600181f10b72072c00a821f00461004936802904d6001c29680130ac61d6c498800519262c9c65340298aca25ec2d885890371008e04c8565014a01440438083011216c42c5897b21c6007c203813b100a043402681452472107415b802f000200a4011404d8aca16c42c4853f12f6069c136812d0262443405b80e5020e07a200ac97b0aca16c42c48d3f002309b400a400380224a3c008801f009a088410f80890132013c10c80610802000c03c83590112027c0438083058609e40ce809d051901e634480af22e6051c3594003811e007c0e882c1030609ac097800300661fbc16f4061809a013c04780990112087c110801f0022101c03080ad13b20624085406580f2029a030c09901120744160818b030609ac019812f2202058c16f870d0275013e00f80110bea17b402787a10765013e2f685f5003e0044027884f00c2161424f806501a10186008801f0bda21f4061404f809a088400f801101ce0742026c011009a01840c8840101360864027820705964a948fb811680c301342b88d3f003e00440c8809b00c2081c07582cb254a045e0538119039903ae27c90ce80c317b408b404d803e00440268061032210040ca809b043203d4027816680c3004402682230b963ab469f801f0bea0c7c0c8809b01ea02440f786cf05b2059c0c39172809b01347568d3f043205ea026c1d1003e039a008d0e30022) (ReplayFast.packedGroup 5 0x36008800b001a02fc02880051512002406f8075024602dc1f480fb109e029c07a801505fa004c406401180a60012004c3f3000b01440108083003e021c13c81f1001a002c188839b0006033c15b8193000a00247c08fe50b72036401a8225250a458420e81ef05b602b2004c05100420024002801f010e020c1cd80cf03260aec005800d062209e405b80af004e005c23680111f7e4654331866b22e60b9417980c8802f003402880210012086c002801f0106002c18880111f7e059c04791948023002400f80510042021c041839b001a086c002800b0622000c4bc91950592010c0324009800a01440108083003e021c1cd82b7008a033c0c9800b001a0c440018431044a05fc91785370cf200242c28fbf16be008c025802b038606bc7db400580a2007c010808306220b1416581a5010e0e6c15b8045019e064c005800d000609e421880170a46100400881750436071419980b7011a00cc948804900e200ac002800980320df41bf8e351d123a2c0048e40803301841c480731cb90046010801f00a2021c041839b019e064c00b84010a460c4416282cb056e002c0068003044a440c00c859b00b619e48d0907d002200bc0a0401182220044084830502ae2e0a00cc00b03a2044402a8fa30b0a00641da83b1006e11b4194403782ce04e43728010802f014400f802101060c4416580870736033c0c982b704f200340058407007a05d410d81c50666025c057808d006e11b42338049002d00de00680af00a20084041801f010e09e405b8311058a0e6c06781930016000c00280368057008c025855f070200ac85e83b1213d00de0238033081200dc0818470807b008400f8051010e020c1cd80cf0326002c203831105960aec15b800d00060894026829306a619e401e404d801600340108051003e020c1888003044a0b2c043839b019e064c15d8279009a435c031816115f1018e0e8916300790136005800d0042014400f80830622000c112808704f20e6c06782b70596064c20381a5057601340e4818f00b602ac20e9255250a0f7416d811e805f00bc1bf8112809b02dc05781d1004e458c04f402785aa009a00bc017083a0d5419083d9077d01260b491550ce1011e37e918709de0c8201ec08d01910086010923b00a2405c8a7812b00ee03dc2fc8325003e0c44034800d0016009408780bb0a4601bc02380491f45008600f8051004217e405081bf01e2018c0b2402f82a209bc1438e448043438c05a802100a22ac4006802f01c200f48cc402f80a200ec30085370a664ae4558800d005e03b401ec34f016d00be028801f001a002c078915724720e6c06d800f00d2))) (q (q (ReplayFast.packedGroup 4 0x46740bf91a3203600fc0148b8f0a6614d409e8091033e08a411981ef0e161fbc0719194801b001400a91d3000a005404c817907e6007401082cb058a0fa40058017080205e48cc80f101ba01e406d915705960b140068025014a006416e91cb22e612fc02f802d0dde004c03540178132001400580f101b6455c8cc800d004a029400b402182f2455c8cc82c502ba4ae48a4803b0a6e0e6c0a981e900ce03cc16e89e0803b03c406e80db0596002c147815f02ba016200ac005002a006e8cd80fc802b0074200802100460fcc002800b1d5a026c049801500360b2c1628025003245cc8b38026803319cc00c83c4804f12fc012801b05960fa48e5805f021e0064377840f00d5006600c81408047007c165800515623ab404d91ab007e479c15d85330166031c67580250269008600f801d08020b2c1f980050016026c00182291d5a02448d5822d220600fc0ba829d057602cc01191730a0604140104023803e2bc41dc81148043007c8b383b901d1006e6f2807c80333d8c1eb8056802f0f141598d52802b46ac0a980b10a8a3e64052401381fe491a008c0d1014e03d406081cc801b2bf40a5854501710026299811a800b0014069801b21a10016002800b00122a242dc80050f46003429180090016029c07a830b05fa01b459e823b1841) (ReplayFast.packedGroup 3 0x1da400183d08013000c0514007800600148e383450245000e0019239000e00143b48d3e800f00340f8800300020514002800b01ee48e41999287026e001c00780090b721a64027844906fe3302004c0f70d6200247ae400f800e051407b9239250e07c4000826b02921c5c00281a501363c7440980b30a5a457412485630eb624c43d98c95195a10d461d8079194500360018d3f000a474c05740038006177407c800502f2265a001c0050006474c00d4003a1c6000c00680b480070034002800b00060264041808702f20e6c8cc91570a8614ec00785b521c60042001c0130016000c11640138016000c006800502ba)) (q (ReplayFast.packedGroup 2 0x33492282cb000245cc01283bc8013000c0038089010202140048129069e081400f805c80130f44003809900060014004800b800e000c0408085003e0e6a004c1290071001e04d8003027a024404980308007001c00485690006001405080412355002600380030142024c04a8de501ad001e0038009000a) (ReplayFast.packedGroup 0 0x400180090632001c04480b48003002491d8003000e0224004800b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27543 : (runProg 6 (evenMask 217) (s27543,get4 s27543 0) p27543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [30] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h30 h36 h68 h72 h76 h87 h88 h90 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u94 := (R u30 Z1500 30)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27543 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R Z7626 u108 108),(R u1 Z4 1)⟩,⟨(R u30 Z1084 30),Z5204,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u72 Z2065 72),Z5730,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R Z2805 u102 102),(R Z6745 u68 68),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u72 Z275 72),Z4304,Z7784,(R u72 Z275 72)⟩,⟨Z1303,(R Z5334 u90 90),Z1303,Z1303⟩,⟨Z2193,(R Z5935 u108 108),Z2193,Z2193⟩,⟨(R u63 Z3025 63),(R (R Z6876 u68 68) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4552,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u30 Z1514 30),Z5413,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R Z2398 u102 102),Z6156,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3233 63),(R Z7113 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5106 u90 90) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u36 Z1834 36),(R Z5538 u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2609 49),Z6536,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3561,Z7270,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4136 u90 90),(R Z7673 u108 108),(R u65 Z30 65)⟩,⟨Z1121,(R (R Z5226 u90 90) u102 102),Z1121,Z1121⟩,⟨Z2116,Z5751,Z2116,Z2116⟩,⟨Z2886,(R Z6769 u68 68),Z2886,Z2886⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R Z4374 u90 90),Z7813,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨Z1389,Z5352,Z1389,Z1389⟩,⟨Z2254,(R Z5992 u68 68),Z2254,Z2254⟩,⟨Z3087,Z6929,Z3087,Z3087⟩⟩,⟨⟨Z693,Z4660,Z693,Z693⟩,⟨(R u30 (R u24 Z1617 24) 30),(R Z5440 u87 87),(R u30 (R u24 Z1617 24) 30),(R u30 (R u24 Z1617 24) 30)⟩,⟨Z2479,Z6210,Z2479,Z2479⟩,⟨(R u63 Z3266 63),(R Z7163 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z967,Z5135,Z967,Z967⟩,⟨(R Z1918 u102 102),(R Z5570 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2665,(R Z6582 u108 108),Z2665,Z2665⟩,⟨Z3654,(R Z7357 u108 108),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4190,Z7742,(R u65 Z70 65)⟩,⟨(R u24 Z1195 24),Z5267,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2144,(R Z5809 u102 102),Z2144,Z2144⟩,⟨(R u113 Z2947 113),(R Z6815 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z478,Z4428,(R Z7848 u108 108),Z478⟩,⟨Z1429,Z5371,Z1429,Z1429⟩,⟨Z2349,(R Z6026 u68 68),Z2349,Z2349⟩,⟨(R u63 Z3127 63),Z7001,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4716,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1737,(R (R Z5477 u87 87) u102 102),Z1737,Z1737⟩,⟨(R u113 Z2532 113),Z6280,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,(R Z7197 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u24 Z988 24),(R Z5163 u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1940,Z5600,Z1940,Z1940⟩,⟨(R u49 Z2707 49),Z6640,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3735,Z7444,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4260 u90 90),(R Z7761 u108 108),(R u1 Z213 1)⟩,⟨(R Z1283 u90 90),(R Z5316 u87 87),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2169,Z5845,Z2169,Z2169⟩,⟨Z2992,(R Z6849 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4518 u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1496 u94 94),Z5397,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2365,Z6092,Z2365,Z2365⟩,⟨(R u30 Z3184 30),Z7036,(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5081,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R Z5515 u90 90),Z1817,Z1817⟩,⟨(R u49 Z2550 49),(R Z6430 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3493,Z7236,Z3493,Z3493⟩⟩,⟨⟨Z1048,Z5187,Z1048,Z1048⟩,⟨Z2025,(R Z5676 u102 102),Z2025,Z2025⟩,⟨Z2773,Z6696,Z2773,Z2773⟩,⟨Z3813,Z7488,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,Z7643,(R u1 Z12 1)⟩,⟨(R u24 Z1088 24),(R (R Z5208 u87 87) u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2083,Z5735,Z2083,Z2083⟩,⟨(R u63 Z2826 63),(R Z6749 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4314 u87 87) u90 90),(R Z7790 u108 108),(R u72 Z287 72)⟩,⟨(R u30 Z1307 30),(R Z5338 u90 90),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R Z2236 u108 108),(R Z5960 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3050 127),(R Z6881 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4604 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u30 Z1518 30),Z5417,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6164,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),Z7133,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z935,(R Z5110 u90 90),Z935,Z935⟩,⟨(R u36 Z1838 36),(R (R Z5552 u90 90) u102 102),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2622 113),Z6546,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3579,(R Z7283 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4148,(R Z7681 u108 108),(R u1 Z38 1)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5232 u90 90),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2131,(R Z5792 u102 102),Z2131,Z2131⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z6776 u68 68),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4388 u90 90) u102 102),(R Z7824 u108 108),(R u1 Z415 1)⟩,⟨Z1394,Z5358,Z1394,Z1394⟩,⟨Z2300,(R Z6000 u68 68),Z2300,Z2300⟩,⟨Z3096,Z6944,Z3096,Z3096⟩⟩,⟨⟨Z715,Z4676,Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5450 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2509 49),Z6224,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),Z7171,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z972,Z5140,Z972,Z972⟩,⟨Z1923,(R Z5575 u90 90),Z1923,Z1923⟩,⟨Z2684,Z6592,Z2684,Z2684⟩,⟨Z3682,(R Z7365 u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4196 u87 87),Z7746,(R u1 Z92 1)⟩,⟨(R u24 (R Z1207 u8 8) 24),(R Z5282 u102 102),(R u24 (R Z1207 u8 8) 24),(R u24 (R Z1207 u8 8) 24)⟩,⟨Z2150,(R Z5813 u102 102),Z2150,Z2150⟩,⟨(R u113 Z2956 113),(R (R Z6824 u68 68) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z484,Z4456,Z484,Z484⟩,⟨(R u76 Z1439 76),(R Z5384 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2353,Z6036,Z2353,Z2353⟩,⟨(R u127 Z3151 127),Z7007,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z754 79),Z5062,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1763 u102 102),(R Z5488 u87 87),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2536 113),Z6290,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3378,Z7215,Z3378,Z3378⟩⟩,⟨⟨Z1005,Z5170,Z1005,Z1005⟩,⟨Z1944,Z5604,Z1944,Z1944⟩,⟨(R u113 Z2732 113),Z6664,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3758,Z7451,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4269,Z7765,(R u65 Z227 65)⟩,⟨(R u30 Z1289 30),(R Z5321 u87 87),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2179,Z5853,Z2179,Z2179⟩,⟨Z3003,(R Z6855 u68 68),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z556 79),Z4528,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u30 Z1502 30),Z5401,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2375,Z6100,Z2375,Z2375⟩,⟨(R u30 Z3197 30),(R Z7048 u108 108),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨Z885,Z5087,Z885,Z885⟩,⟨(R u36 Z1822 36),(R Z5521 u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2570 113),Z6440,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3500,(R Z7252 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R Z1071 u87 87),Z5191,(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2030,Z5704,Z2030,Z2030⟩,⟨Z2781,Z6706,Z2781,Z2781⟩,⟨Z3828,Z7589,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,Z7653,(R u65 Z21 65)⟩,⟨(R u24 Z1092 24),(R Z5215 u87 87),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2090,Z5740,Z2090,Z2090⟩,⟨(R u127 Z2846 127),(R Z6755 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R (R Z4336 u87 87) u102 102),Z7794,(R u79 (R u72 Z328 72) 79)⟩,⟨Z1355,(R Z5343 u102 102),Z1355,Z1355⟩,⟨Z2241,(R Z5968 u68 68),Z2241,Z2241⟩,⟨(R u127 Z3061 127),Z6901,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4620 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1553,(R (R (R Z5422 u87 87) u90 90) u102 102),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6174,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7140 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z940,(R Z5114 u90 90),Z940,Z940⟩,⟨Z1871,(R (R Z5557 u90 90) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2633 113),Z6560,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3620,Z7289,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4168,Z7733,(R u1 Z42 1)⟩,⟨Z1155,Z5247,Z1155,Z1155⟩,⟨Z2136,(R Z5799 u102 102),Z2136,Z2136⟩,⟨Z2912,(R Z6785 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),(R Z4408 u90 90),(R Z7835 u108 108),(R u65 Z440 65)⟩,⟨Z1401,Z5362,Z1401,Z1401⟩,⟨Z2326,(R (R Z6010 u68 68) u108 108),Z2326,Z2326⟩,⟨Z3112,Z6992,Z3112,Z3112⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4686,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5456 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6232,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,Z7181,Z3317,Z3317⟩⟩,⟨⟨(R u24 Z977 24),Z5145,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1930,(R Z5580 u90 90),Z1930,Z1930⟩,⟨(R Z2694 u100 100),Z6604,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3688,(R Z7378 u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4224,Z7751,(R u65 Z128 65)⟩,⟨Z1247,Z5299,Z1247,Z1247⟩,⟨Z2154,Z5824,Z2154,Z2154⟩,⟨Z2977,(R Z6840 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R u76 Z496 76),Z4482,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u30 Z1452 30),(R Z5388 u102 102),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2357,Z6062,Z2357,Z2357⟩,⟨(R u127 Z3162 127),Z7014,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z762 15),Z5070,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1772 36),(R Z5502 u87 87),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2542 49),(R Z6330 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,(R Z7222 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R (R Z1019 u68 68) u88 88),Z5177,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z1977,(R Z5621 u102 102),Z1977,Z1977⟩,⟨(R u113 Z2744 113),(R Z6676 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3762,Z7459,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4278 u102 102),(R Z7771 u108 108),(R u65 Z238 65)⟩,⟨(R u30 Z1294 30),(R Z5325 u87 87),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2183 u108 108),Z5860,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3013 u90 90),(R Z6861 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),Z4536,(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108)⟩,⟨(R u30 Z1506 30),Z5405,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2381,Z6110,Z2381,Z2381⟩,⟨Z3211,Z7066,Z3211,Z3211⟩⟩,⟨⟨Z889,(R Z5095 u87 87),Z889,Z889⟩,⟨(R u36 Z1826 36),(R Z5529 u90 90),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2574 113),(R Z6474 u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3519,Z7257,Z3519,Z3519⟩⟩,⟨⟨Z1076,Z5195,Z1076,Z1076⟩,⟨(R u36 Z2035 36),(R Z5719 u102 102),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2792,(R Z6721 u68 68),Z2792,Z2792⟩,⟨Z3842,Z7596,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4126,Z7666,(R u65 Z26 65)⟩,⟨(R u30 Z1096 30),(R Z5221 u87 87),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2110,Z5747,Z2110,Z2110⟩,⟨(R u24 Z2872 24),(R Z6761 u68 68),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4358 u87 87),Z7806,(R u72 Z383 72)⟩,⟨Z1369,Z5348,Z1369,Z1369⟩,⟨(R u36 Z2247 36),(R Z5982 u68 68),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3071,(R Z6912 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u30 Z688 30),Z4640,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5429 u87 87) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2475,Z6194,Z2475,Z2475⟩,⟨(R u127 Z3260 127),Z7156,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z963,Z5124,Z963,Z963⟩,⟨Z1894,(R Z5564 u90 90),Z1894,Z1894⟩,⟨Z2645,Z6564,Z2645,Z2645⟩,⟨Z3637,Z7298,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4184,Z7738,(R u65 Z66 65)⟩,⟨(R u24 Z1187 24),Z5262,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2140,(R Z5803 u102 102),Z2140,Z2140⟩,⟨(R u49 Z2932 49),(R Z6792 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4418 u90 90),(R Z7844 u108 108),(R u65 Z449 65)⟩,⟨Z1412,Z5367,Z1412,Z1412⟩,⟨Z2344,(R Z6018 u68 68),Z2344,Z2344⟩,⟨(R (R Z3122 u108 108) u128 128),Z6997,(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z741 15),Z4700,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,(R Z5461 u87 87),Z1712,Z1712⟩,⟨(R u113 Z2528 113),Z6270,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,Z7190,Z3325,Z3325⟩⟩,⟨⟨(R u24 Z982 24),(R Z5159 u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1934,(R Z5584 u90 90),Z1934,Z1934⟩,⟨(R Z2698 u100 100),Z6624,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3716,Z7395,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4244,Z7757,(R (R Z162 u8 8) u12 12)⟩,⟨Z1273,Z5309,Z1273,Z1273⟩,⟨Z2158,Z5839,Z2158,Z2158⟩,⟨Z2987,(R Z6845 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z531 15),Z4500,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,Z5393,Z1492,Z1492⟩,⟨Z2361,(R Z6082 u108 108),Z2361,Z2361⟩,⟨(R u127 Z3166 127),(R Z7027 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5075,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5507 u87 87),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2546 49),Z6344,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3467,Z7226,Z3467,Z3467⟩⟩,⟨⟨Z1038,Z5181,Z1038,Z1038⟩,⟨Z2004,Z5659,Z2004,Z2004⟩,⟨Z2765,(R Z6686 u108 108),Z2765,Z2765⟩,⟨Z3773,(R Z7479 u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z265,Z4294,Z7775,Z265⟩,⟨Z1298,(R Z5329 u90 90),Z1298,Z1298⟩,⟨Z2187,Z5868,Z2187,Z2187⟩,⟨(R Z3017 u90 90),(R (R Z6869 u68 68) u108 108),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),Z4544,(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108)⟩,⟨(R u30 Z1510 30),Z5409,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2390,Z6132,Z2390,Z2390⟩,⟨(R (R Z3226 u94 94) u128 128),Z7101,(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩,⟨⟨(R Z911 u90 90),(R Z5101 u87 87),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u36 Z1830 36),(R Z5534 u90 90),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2593,Z6492,Z2593,Z2593⟩,⟨Z3545,Z7264,Z3545,Z3545⟩⟩,⟨⟨(R u24 Z1080 24),Z5200,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u36 Z2042 36),(R Z5723 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2801,(R Z6735 u68 68),Z2801,Z2801⟩,⟨Z3854,Z7610,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,Z7629,(R u1 Z5 1)⟩,⟨(R u30 Z1085 30),Z5205,(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R u72 Z2066 72),Z5731,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨Z2806,(R Z6746 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u72 Z276 72),Z4306,(R Z7787 u108 108),(R u72 Z276 72)⟩,⟨Z1304,(R Z5335 u90 90),Z1304,Z1304⟩,⟨Z2212,(R Z5954 u68 68),Z2212,Z2212⟩,⟨(R u63 Z3037 63),(R (R Z6877 u68 68) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4592 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u30 Z1515 30),Z5414,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2399 u102 102),Z6158,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3237 63),Z7128,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z917,(R Z5107 u90 90),Z917,Z917⟩,⟨(R u36 Z1835 36),(R Z5539 u90 90),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2610 49),Z6538,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,(R Z7273 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4142,(R Z7678 u108 108),(R u65 Z32 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5227 u90 90),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2121,Z5752,Z2121,Z2121⟩,⟨Z2888,(R Z6771 u68 68),Z2888,Z2888⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R Z4376 u90 90),Z7815,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88)⟩,⟨Z1390,(R Z5354 u102 102),Z1390,Z1390⟩,⟨(R u36 Z2256 36),(R Z5994 u68 68),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3091,Z6930,Z3091,Z3091⟩⟩,⟨⟨Z702,Z4664,Z702,Z702⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R Z5443 u87 87),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6212,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨(R u63 Z3267 63),(R Z7164 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z969 u87 87),Z5136,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1919 u102 102),(R Z5571 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u36 Z2667 36),(R Z6584 u108 108),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3661,Z7360,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4191,(R Z7743 u108 108),(R u65 Z71 65)⟩,⟨(R u24 Z1197 24),(R Z5278 u102 102),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2145,(R Z5810 u102 102),Z2145,Z2145⟩,⟨(R u113 Z2952 113),(R Z6816 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z479,(R Z4436 u102 102),Z7849,Z479⟩,⟨(R u76 Z1430 76),Z5372,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2350,(R Z6028 u68 68),Z2350,Z2350⟩,⟨(R u63 Z3128 63),Z7003,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4720,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5478 u87 87) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2533 113),Z6282,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,Z7199,Z3372,Z3372⟩⟩,⟨⟨(R u24 Z989 24),(R Z5164 u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1941,Z5601,Z1941,Z1941⟩,⟨(R u49 Z2719 49),Z6644,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3738,Z7445,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4262,(R Z7762 u108 108),(R u65 Z221 65)⟩,⟨(R Z1285 u90 90),(R (R Z5318 u87 87) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2170,Z5846,Z2170,Z2170⟩,⟨Z2994,(R (R Z6851 u68 68) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z550 79),(R Z4520 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1497 u94 94),Z5398,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2366,Z6094,Z2366,Z2366⟩,⟨Z3194,Z7040,Z3194,Z3194⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5084,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1819 36),(R Z5517 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2551 49),(R Z6432 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3495,Z7237,Z3495,Z3495⟩⟩,⟨⟨Z1057,Z5188,Z1057,Z1057⟩,⟨Z2027,(R Z5677 u102 102),Z2027,Z2027⟩,⟨Z2775,Z6700,Z2775,Z2775⟩,⟨Z3817,(R Z7573 u108 108),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R Z7647 u108 108),(R u1 Z18 1)⟩,⟨(R u24 Z1089 24),(R Z5210 u87 87),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2084,Z5736,Z2084,Z2084⟩,⟨(R u127 Z2834 127),(R Z6751 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4316 u87 87) u90 90),Z7791,(R Z298 u102 102)⟩,⟨Z1308,(R Z5339 u90 90),Z1308,Z1308⟩,⟨(R Z2237 u108 108),(R Z5962 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3051 127),(R Z6882 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4608 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u30 Z1519 30),(R (R Z5418 u87 87) u90 90),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6166,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),Z7134,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z937,(R Z5111 u90 90),Z937,Z937⟩,⟨(R u36 Z1839 36),(R (R Z5554 u90 90) u102 102),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u113 Z2623 113),(R Z6552 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3585,(R Z7284 u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4156 u102 102),Z7685,(R u1 Z39 1)⟩,⟨(R Z1127 u94 94),(R Z5233 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2133,(R Z5796 u102 102),Z2133,Z2133⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z6777 u68 68),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4395 u90 90),Z7832,(R u1 Z426 1)⟩,⟨Z1395,Z5359,Z1395,Z1395⟩,⟨Z2317,(R Z6004 u68 68),Z2317,Z2317⟩,⟨Z3097,Z6945,Z3097,Z3097⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z4678,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5451 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),Z6226,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),Z7176,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z973,Z5141,Z973,Z973⟩,⟨Z1925,(R Z5576 u90 90),Z1925,Z1925⟩,⟨Z2686,Z6593,Z2686,Z2686⟩,⟨Z3683,Z7367,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4200 u90 90),Z7747,(R u1 Z104 1)⟩,⟨(R u24 (R Z1208 u8 8) 24),(R Z5284 u102 102),(R u24 (R Z1208 u8 8) 24),(R u24 (R Z1208 u8 8) 24)⟩,⟨Z2151,(R Z5815 u102 102),Z2151,Z2151⟩,⟨(R u113 Z2958 113),(R Z6826 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z485 u12 12),Z4470,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u76 Z1440 76),(R Z5385 u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2354,Z6042,Z2354,Z2354⟩,⟨(R u127 Z3152 127),Z7010,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z5064 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,(R Z5491 u87 87),Z1765,Z1765⟩,⟨(R u113 Z2537 113),Z6310,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,Z7217,Z3380,Z3380⟩⟩,⟨⟨Z1011,Z5171,Z1011,Z1011⟩,⟨Z1945,Z5605,Z1945,Z1945⟩,⟨(R u113 Z2733 113),Z6668,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3759,Z7452,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4270,Z7766,(R u65 Z232 65)⟩,⟨Z1290,(R Z5322 u87 87),Z1290,Z1290⟩,⟨Z2180,Z5854,Z2180,Z2180⟩,⟨Z3005,(R (R Z6858 u68 68) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z557 79),Z4530,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u30 Z1503 30),Z5402,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2377,Z6102,Z2377,Z2377⟩,⟨Z3198,Z7050,Z3198,Z3198⟩⟩,⟨⟨Z886,(R (R Z5088 u87 87) u90 90),Z886,Z886⟩,⟨(R u36 Z1823 36),(R (R Z5523 u90 90) u102 102),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2571 113),Z6444,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3501,Z7254,Z3501,Z3501⟩⟩,⟨⟨(R Z1072 u87 87),Z5192,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u36 Z2031 36),Z5706,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2783,Z6708,Z2783,Z2783⟩,⟨Z3829,Z7590,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R Z7655 u108 108),(R u65 Z23 65)⟩,⟨(R u30 Z1093 30),(R Z5218 u87 87),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2096,Z5741,Z2096,Z2096⟩,⟨(R u127 Z2849 127),(R Z6757 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4344 u87 87),Z7795,(R u79 (R u72 Z331 72) 79)⟩,⟨Z1363,Z5344,Z1363,Z1363⟩,⟨Z2243,(R Z5970 u68 68),Z2243,Z2243⟩,⟨(R u127 Z3062 127),Z6902,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4624,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5424 u87 87) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6176,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z7142,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z941,Z5116,Z941,Z941⟩,⟨Z1873,(R (R Z5558 u90 90) u102 102),Z1873,Z1873⟩,⟨(R u113 Z2634 113),Z6561,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3632,Z7290,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4172,Z7734,(R u1 Z43 1)⟩,⟨(R u24 Z1183 24),(R Z5259 u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2137,(R Z5800 u102 102),Z2137,Z2137⟩,⟨(R u49 Z2917 49),(R (R Z6788 u68 68) u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4412 u90 90),(R Z7836 u108 108),(R u65 Z441 65)⟩,⟨Z1403,(R Z5364 u102 102),Z1403,Z1403⟩,⟨Z2331,(R (R Z6012 u68 68) u108 108),Z2331,Z2331⟩,⟨(R (R Z3118 u108 108) u128 128),Z6993,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z727 15),Z4688,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5457 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2525 113),Z6242,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R Z7183 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z978,Z5146,Z978,Z978⟩,⟨Z1931,(R Z5581 u90 90),Z1931,Z1931⟩,⟨Z2695,(R Z6610 u108 108),Z2695,Z2695⟩,⟨Z3697,Z7381,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4232,Z7752,(R u65 Z129 65)⟩,⟨Z1248,Z5301,Z1248,Z1248⟩,⟨Z2155,Z5825,Z2155,Z2155⟩,⟨Z2978,(R Z6841 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z498 76),Z4488,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u30 Z1454 30),(R Z5389 u102 102),(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨Z2358,Z6064,Z2358,Z2358⟩,⟨(R u127 Z3163 127),(R Z7017 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z768 15),Z5072,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1809,(R Z5503 u87 87),Z1809,Z1809⟩,⟨(R u49 Z2543 49),Z6336,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,Z7223,Z3451,Z3451⟩⟩,⟨⟨(R (R Z1021 u68 68) u88 88),Z5178,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1998,Z5648,Z1998,Z1998⟩,⟨(R u113 Z2745 113),(R Z6678 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3763,Z7460,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4280 u102 102),Z7772,(R u65 Z239 65)⟩,⟨(R u30 Z1295 30),(R Z5326 u87 87),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R Z2184 u108 108),Z5864,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3014 u90 90),(R (R Z6864 u68 68) u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4538,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u30 Z1507 30),Z5406,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2384,Z6120,Z2384,Z2384⟩,⟨Z3220,Z7080,Z3220,Z3220⟩⟩,⟨⟨Z902,(R Z5098 u87 87),Z902,Z902⟩,⟨(R u36 Z1827 36),(R Z5530 u90 90),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2575 113),(R Z6476 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3521,(R Z7260 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u24 Z1077 24),Z5196,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u36 Z2036 36),(R Z5720 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2794,(R (R Z6726 u68 68) u108 108),Z2794,Z2794⟩,⟨Z3847,(R Z7600 u108 108),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4128,(R Z7668 u108 108),(R u65 Z27 65)⟩,⟨Z1108,(R Z5222 u90 90),Z1108,Z1108⟩,⟨Z2112,Z5748,Z2112,Z2112⟩,⟨(R u24 Z2875 24),(R Z6762 u68 68),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R Z4360 u87 87),Z7807,(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨Z1371,Z5349,Z1371,Z1371⟩,⟨Z2248,(R Z5989 u68 68),Z2248,Z2248⟩,⟨Z3075,Z6914,Z3075,Z3075⟩⟩,⟨⟨Z689,Z4648,Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5430 u87 87) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2476,Z6196,Z2476,Z2476⟩,⟨(R u127 Z3261 127),(R Z7158 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z964 u87 87),Z5127,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1896,(R Z5565 u90 90),Z1896,Z1896⟩,⟨Z2647,Z6566,Z2647,Z2647⟩,⟨Z3639,Z7330,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4186,Z7739,(R u65 Z67 65)⟩,⟨(R u24 Z1189 24),Z5264,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2141,(R Z5804 u102 102),Z2141,Z2141⟩,⟨(R u113 Z2940 113),(R Z6808 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4419 u90 90),(R Z7845 u108 108),(R u65 Z450 65)⟩,⟨Z1416,Z5368,Z1416,Z1416⟩,⟨Z2345,(R Z6020 u68 68),Z2345,Z2345⟩,⟨(R (R Z3123 u108 108) u128 128),Z6998,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z747 79),Z4708,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1723 36),(R Z5462 u87 87),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2529 113),(R Z6274 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3326,Z7192,Z3326,Z3326⟩⟩,⟨⟨(R u24 Z983 24),(R Z5160 u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1935,(R Z5585 u90 90),Z1935,Z1935⟩,⟨(R Z2699 u100 100),Z6628,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3719,Z7397,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z194,(R Z4254 u87 87),Z7758,Z194⟩,⟨Z1274,(R (R Z5313 u87 87) u90 90),Z1274,Z1274⟩,⟨Z2162,Z5840,Z2162,Z2162⟩,⟨Z2989,(R Z6846 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4502,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1493,Z5394,Z1493,Z1493⟩,⟨Z2362,(R Z6084 u108 108),Z2362,Z2362⟩,⟨Z3175,(R Z7029 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5076,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1813 u100 100),(R Z5509 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2547 49),Z6346,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,Z7228,Z3488,Z3488⟩⟩,⟨⟨Z1044,Z5182,Z1044,Z1044⟩,⟨Z2006,Z5660,Z2006,Z2006⟩,⟨Z2767,(R Z6688 u108 108),Z2767,Z2767⟩,⟨Z3774,(R Z7480 u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z267,Z4298,(R Z7777 u108 108),Z267⟩,⟨(R u30 Z1299 30),(R (R Z5331 u90 90) u102 102),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2188 u108 108),Z5869,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3018,(R Z6871 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z618,Z4546,Z618,Z618⟩,⟨(R u30 Z1511 30),Z5410,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2393,Z6140,Z2393,Z2393⟩,⟨(R (R Z3227 u94 94) u128 128),(R Z7102 u108 108),(R (R Z3227 u94 94) u128 128),(R (R Z3227 u94 94) u128 128)⟩⟩,⟨⟨(R Z912 u90 90),(R Z5102 u90 90),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u36 Z1831 36),(R Z5535 u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2597 49),Z6533,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3547,Z7266,Z3547,Z3547⟩⟩,⟨⟨(R u30 Z1081 30),Z5201,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2044,(R Z5724 u102 102),Z2044,Z2044⟩,⟨(R Z2802 u102 102),(R Z6738 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3858,Z7616,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,Z7630,(R u1 Z6 1)⟩,⟨Z1086,Z5206,Z1086,Z1086⟩,⟨(R u72 Z2076 72),Z5732,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u63 Z2814 63),(R Z6747 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u72 Z284 72),Z4308,(R Z7788 u108 108),(R u72 Z284 72)⟩,⟨(R u30 Z1305 30),(R Z5336 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2214,(R Z5956 u68 68),Z2214,Z2214⟩,⟨(R u127 Z3045 127),(R Z6878 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4596 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u30 Z1516 30),Z5415,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2400 u102 102),Z6160,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3238 63),Z7131,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z922,(R Z5108 u90 90),Z922,Z922⟩,⟨(R u36 Z1836 36),(R Z5540 u90 90),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2619,Z6540,Z2619,Z2619⟩,⟨Z3575,Z7275,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4144,(R Z7679 u108 108),(R u65 Z34 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5230 u90 90),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2125,(R Z5789 u102 102),Z2125,Z2125⟩,⟨Z2891,(R (R Z6774 u68 68) u108 108),Z2891,Z2891⟩⟩,⟨⟨Z406,(R Z4378 u90 90),Z7817,Z406⟩,⟨Z1392,Z5356,Z1392,Z1392⟩,⟨(R u36 Z2259 36),(R Z5996 u68 68),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3094,Z6931,Z3094,Z3094⟩⟩,⟨⟨Z704,Z4668,Z704,Z704⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5447 u87 87),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6214 u108 108),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨(R u63 Z3268 63),(R Z7166 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z970,Z5137,Z970,Z970⟩,⟨(R Z1920 u102 102),(R Z5573 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2678,Z6588,Z2678,Z2678⟩,⟨Z3672,Z7361,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,Z4192,Z7744,Z88⟩,⟨(R u24 Z1200 24),(R Z5280 u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2146,(R Z5811 u102 102),Z2146,Z2146⟩,⟨(R u113 Z2953 113),(R Z6817 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4444,Z7850,(R Z481 u12 12)⟩,⟨(R u76 Z1437 76),(R Z5382 u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2351,Z6030,Z2351,Z2351⟩,⟨(R u63 Z3140 63),(R Z7004 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z752 79),Z5057,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5484 u87 87),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2534 113),Z6284,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,Z7200,Z3375,Z3375⟩⟩,⟨⟨Z998,Z5166,Z998,Z998⟩,⟨Z1942,Z5602,Z1942,Z1942⟩,⟨(R u113 Z2727 113),(R Z6654 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3739,(R Z7448 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4264,Z7763,(R u65 Z225 65)⟩,⟨(R Z1286 u90 90),(R Z5319 u87 87),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2171,Z5848,Z2171,Z2171⟩,⟨Z2997,(R Z6853 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z551 79),Z4522,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,Z5399,Z1499,Z1499⟩,⟨Z2367,Z6096,Z2367,Z2367⟩,⟨(R u30 Z3195 30),Z7043,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨Z864,Z5085,Z864,Z864⟩,⟨(R u36 Z1820 36),(R Z5518 u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2568 113),Z6434,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3496,Z7248,Z3496,Z3496⟩⟩,⟨⟨Z1058,Z5189,Z1058,Z1058⟩,⟨Z2028,(R Z5679 u102 102),Z2028,Z2028⟩,⟨Z2776,Z6702,Z2776,Z2776⟩,⟨Z3823,Z7577,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,Z7650,(R u65 Z19 65)⟩,⟨(R u30 (R u24 Z1090 24) 30),(R Z5211 u87 87),(R u30 (R u24 Z1090 24) 30),(R u30 (R u24 Z1090 24) 30)⟩,⟨Z2087,Z5737,Z2087,Z2087⟩,⟨(R u127 Z2837 127),(R Z6752 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,(R Z4326 u87 87),Z7792,Z300⟩,⟨Z1341,Z5340,Z1341,Z1341⟩,⟨(R Z2238 u108 108),(R Z5964 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3056 127),(R Z6883 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4612 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u30 Z1520 30),(R (R Z5419 u87 87) u90 90),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6168,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),Z7135,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z938,(R Z5112 u90 90),Z938,Z938⟩,⟨(R u36 Z1843 36),(R (R Z5555 u90 90) u102 102),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u113 Z2624 113),Z6556,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3602,(R Z7285 u108 108),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4160,Z7686,(R u1 Z40 1)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5234 u90 90),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2134,(R Z5797 u102 102),Z2134,Z2134⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z6783 u68 68),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4396 u90 90),(R Z7833 u108 108),(R u65 Z434 65)⟩,⟨Z1398,Z5360,Z1398,Z1398⟩,⟨Z2318,(R Z6006 u68 68),Z2318,Z2318⟩,⟨Z3101,Z6969,Z3101,Z3101⟩⟩,⟨⟨(R Z719 u80 80),Z4680,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5453 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2515 49),Z6228,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),Z7178,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z974,Z5142,Z974,Z974⟩,⟨Z1926,(R Z5577 u90 90),Z1926,Z1926⟩,⟨Z2688,Z6595,Z2688,Z2688⟩,⟨Z3684,Z7368,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4210,(R Z7749 u108 108),(R u65 Z126 65)⟩,⟨Z1235,Z5294,Z1235,Z1235⟩,⟨Z2152,(R Z5816 u102 102),Z2152,Z2152⟩,⟨Z2961,(R Z6827 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z486 76),Z4472,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1442 u90 90),(R Z5386 u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2355,Z6044,Z2355,Z2355⟩,⟨(R u127 Z3153 127),(R Z7011 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z5066,(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R u36 Z1770 36),(R Z5495 u87 87),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2540 113),Z6312,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,Z7218,Z3417,Z3417⟩⟩,⟨⟨(R (R Z1017 u68 68) u88 88),Z5174,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1946,Z5606,Z1946,Z1946⟩,⟨(R u113 Z2738 113),Z6672,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3760,Z7453,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4271,Z7767,(R u65 Z233 65)⟩,⟨Z1292,(R Z5323 u87 87),Z1292,Z1292⟩,⟨Z2181,Z5857,Z2181,Z2181⟩,⟨Z3008,(R Z6859 u68 68),Z3008,Z3008⟩⟩,⟨⟨(R u76 Z594 76),Z4532,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u30 Z1504 30),Z5403,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2378,Z6104,Z2378,Z2378⟩,⟨Z3208,Z7051,Z3208,Z3208⟩⟩,⟨⟨Z887,(R Z5090 u87 87),Z887,Z887⟩,⟨(R u36 Z1824 36),(R Z5525 u90 90),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2572 113),Z6448,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3503,Z7255,Z3503,Z3503⟩⟩,⟨⟨Z1074,(R Z5193 u87 87),Z1074,Z1074⟩,⟨Z2032,(R Z5717 u102 102),Z2032,Z2032⟩,⟨Z2788,Z6710,Z2788,Z2788⟩,⟨Z3830,Z7594,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,Z7658,(R u65 Z24 65)⟩,⟨(R u30 Z1094 30),(R Z5219 u87 87),(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2107,Z5742,Z2107,Z2107⟩,⟨(R Z2855 u87 87),(R (R Z6759 u68 68) u108 108),(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z4348 u87 87),Z7796,(R u79 (R u72 Z335 72) 79)⟩,⟨Z1364,Z5346,Z1364,Z1364⟩,⟨(R u36 Z2244 36),(R Z5978 u68 68),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3063 127),Z6905,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z669,Z4628,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5427 u87 87) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6184,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),Z7144,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z951,Z5121,Z951,Z951⟩,⟨Z1874,(R Z5562 u90 90),Z1874,Z1874⟩,⟨(R u113 Z2635 113),Z6562,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3633,Z7291,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4176,(R Z7736 u108 108),(R u1 Z44 1)⟩,⟨(R u24 Z1184 24),Z5260,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2138,(R Z5801 u102 102),Z2138,Z2138⟩,⟨(R u49 Z2920 49),(R Z6790 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4414 u90 90),Z7842,(R u65 Z446 65)⟩,⟨Z1407,Z5365,Z1407,Z1407⟩,⟨Z2342,(R Z6014 u68 68),Z2342,Z2342⟩,⟨(R Z3119 u128 128),Z6995,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u15 Z728 15),Z4692,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5459 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2526 113),Z6246,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3322,Z7184,Z3322,Z3322⟩⟩,⟨⟨Z980,Z5147,Z980,Z980⟩,⟨Z1932,(R Z5582 u90 90),Z1932,Z1932⟩,⟨(R Z2696 u100 100),(R Z6612 u108 108),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3703,(R Z7388 u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4238,(R Z7754 u108 108),(R u65 Z130 65)⟩,⟨Z1259,Z5307,Z1259,Z1259⟩,⟨Z2156,Z5833,Z2156,Z2156⟩,⟨Z2981,(R (R Z6843 u68 68) u108 108),Z2981,Z2981⟩⟩,⟨⟨(R u76 Z500 76),Z4492,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1490,Z5390,Z1490,Z1490⟩,⟨Z2359,Z6072,Z2359,Z2359⟩,⟨(R u127 Z3164 127),Z7025,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5073 u87 87),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1810,(R Z5504 u87 87),Z1810,Z1810⟩,⟨(R u49 Z2544 49),Z6340,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,Z7224,Z3452,Z3452⟩⟩,⟨⟨(R (R Z1022 u68 68) u88 88),Z5179,(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2001,Z5656,Z2001,Z2001⟩,⟨Z2753,(R Z6680 u108 108),Z2753,Z2753⟩,⟨Z3765,(R Z7469 u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z247,Z4282,Z7773,Z247⟩,⟨Z1296,(R Z5327 u90 90),Z1296,Z1296⟩,⟨(R Z2185 u108 108),Z5865,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3015 u90 90),(R Z6866 u68 68),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4540,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u30 Z1508 30),Z5407,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2386,Z6122,Z2386,Z2386⟩,⟨(R Z3224 u128 128),Z7097,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z903,(R Z5099 u87 87),Z903,Z903⟩,⟨(R u36 Z1828 36),(R Z5531 u90 90),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2576 113),Z6486,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3525,Z7262,Z3525,Z3525⟩⟩,⟨⟨(R u30 (R u24 Z1078 24) 30),Z5197,(R u30 (R u24 Z1078 24) 30),(R u30 (R u24 Z1078 24) 30)⟩,⟨Z2038,(R Z5721 u102 102),Z2038,Z2038⟩,⟨Z2797,(R Z6729 u68 68),Z2797,Z2797⟩,⟨Z3848,Z7602,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4130 u87 87),Z7671,(R u65 Z28 65)⟩,⟨Z1109,(R Z5223 u90 90),Z1109,Z1109⟩,⟨Z2113,Z5749,Z2113,Z2113⟩,⟨(R u24 Z2878 24),(R Z6763 u68 68),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),(R Z4364 u87 87),(R Z7808 u108 108),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1375,Z5350,Z1375,Z1375⟩,⟨(R u36 Z2250 36),(R Z5990 u68 68),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3085,Z6915,Z3085,Z3085⟩⟩,⟨⟨(R u30 Z690 30),Z4652,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5431 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2477,Z6200,Z2477,Z2477⟩,⟨(R (R u127 Z3263 127) u128 128),Z7159,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R Z965 u87 87),(R Z5129 u102 102),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z1897,(R Z5566 u90 90),Z1897,Z1897⟩,⟨(R u36 Z2655 36),Z6568,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3641,Z7353,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4188,Z7740,(R u65 Z68 65)⟩,⟨(R u24 Z1191 24),Z5265,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2142,(R Z5807 u102 102),Z2142,Z2142⟩,⟨(R u113 Z2943 113),(R Z6809 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4420 u90 90),(R Z7846 u108 108),(R u65 Z452 65)⟩,⟨(R u76 Z1426 76),Z5369,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2347,(R Z6022 u68 68),Z2347,Z2347⟩,⟨Z3124,Z6999,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z748 79),Z4712,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1725 36),(R Z5463 u87 87),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u113 Z2530 113),(R Z6276 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,Z7193,Z3327,Z3327⟩⟩,⟨⟨Z986,(R Z5161 u102 102),Z986,Z986⟩,⟨Z1936,(R Z5586 u90 90),Z1936,Z1936⟩,⟨Z2700,(R Z6634 u108 108),Z2700,Z2700⟩,⟨Z3722,Z7421,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4256 u87 87),(R Z7759 u108 108),(R u1 Z200 1)⟩,⟨Z1277,(R Z5314 u87 87),Z1277,Z1277⟩,⟨Z2167,Z5841,Z2167,Z2167⟩,⟨Z2990,(R Z6847 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4508,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1494 u94 94),Z5395,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2363,Z6088,Z2363,Z2363⟩,⟨Z3177,Z7032,Z3177,Z3177⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5077,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1814 u100 100),(R Z5510 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2548 49),Z6410,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3489,(R Z7233 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z1045,Z5183,Z1045,Z1045⟩,⟨Z2009,Z5661,Z2009,Z2009⟩,⟨Z2768,Z6690,Z2768,Z2768⟩,⟨Z3787,(R Z7481 u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4300,Z7779,(R Z270 u8 8)⟩,⟨(R u30 Z1300 30),(R Z5332 u90 90),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2189,Z5870,Z2189,Z2189⟩,⟨(R u63 Z3019 63),(R (R Z6874 u68 68) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4548,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u30 Z1512 30),Z5411,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2395 u102 102),(R Z6150 u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R (R Z3229 u94 94) u128 128),Z7104,(R (R Z3229 u94 94) u128 128),(R (R Z3229 u94 94) u128 128)⟩⟩,⟨⟨Z913,(R Z5103 u90 90),Z913,Z913⟩,⟨(R u36 Z1832 36),(R Z5536 u90 90),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2598 49),Z6534,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3553,(R Z7267 u108 108),Z3553,Z3553⟩⟩,⟨⟨Z1082,Z5202,Z1082,Z1082⟩,⟨(R u36 Z2047 36),Z5728,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2803 u102 102),(R Z6739 u68 68),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3860,Z7622,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3869,Z7631,(R u1 Z9 1)⟩,⟨(R u30 (R u24 Z1087 24) 30),Z5207,(R u30 (R u24 Z1087 24) 30),(R u30 (R u24 Z1087 24) 30)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5734,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u63 Z2815 63),(R Z6748 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u72 Z285 72),Z4310,(R Z7789 u108 108),(R u72 Z285 72)⟩,⟨(R u30 Z1306 30),(R Z5337 u90 90),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2229,(R Z5958 u68 68),Z2229,Z2229⟩,⟨(R u127 Z3049 127),(R Z6879 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4600 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u30 Z1517 30),Z5416,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6162,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7132 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z934,(R Z5109 u90 90),Z934,Z934⟩,⟨(R u36 Z1837 36),(R Z5541 u90 90),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2621 113),Z6544,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3578,Z7276,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4146,(R Z7680 u108 108),(R u1 Z36 1)⟩,⟨(R Z1125 u88 88),(R Z5231 u90 90),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2130,(R Z5790 u102 102),Z2130,Z2130⟩,⟨Z2897,(R Z6775 u68 68),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z414 1),(R Z4380 u90 90),(R Z7823 u108 108),(R u1 Z414 1)⟩,⟨Z1393,Z5357,Z1393,Z1393⟩,⟨Z2295,(R Z5998 u68 68),Z2295,Z2295⟩,⟨Z3095,(R Z6941 u108 108),Z3095,Z3095⟩⟩,⟨⟨Z706,Z4672,Z706,Z706⟩,⟨Z1659,(R Z5449 u87 87),Z1659,Z1659⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),(R Z6216 u108 108),(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,⟨(R u63 Z3269 63),Z7170,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u24 Z971 24),(R Z5139 u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1922 u102 102),(R Z5574 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2680,Z6590,Z2680,Z2680⟩,⟨Z3680,Z7362,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4194 u87 87),Z7745,(R u1 Z91 1)⟩,⟨(R u24 (R Z1205 u8 8) 24),(R Z5281 u102 102),(R u24 (R Z1205 u8 8) 24),(R u24 (R Z1205 u8 8) 24)⟩,⟨Z2147,(R Z5812 u102 102),Z2147,Z2147⟩,⟨(R u113 Z2955 113),(R Z6819 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4446,Z7852,(R Z483 u12 12)⟩,⟨Z1438,(R Z5383 u102 102),Z1438,Z1438⟩,⟨Z2352,Z6032,Z2352,Z2352⟩,⟨Z3149,Z7006,Z3149,Z3149⟩⟩,⟨⟨(R u79 Z753 79),(R Z5058 u87 87),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5487 u87 87),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2535 113),Z6288,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3376,Z7201,Z3376,Z3376⟩⟩,⟨⟨Z1000,Z5168,Z1000,Z1000⟩,⟨Z1943,Z5603,Z1943,Z1943⟩,⟨(R u113 Z2731 113),(R Z6656 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3756,Z7450,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4266,Z7764,(R u65 Z226 65)⟩,⟨Z1287,(R Z5320 u87 87),Z1287,Z1287⟩,⟨Z2172,Z5852,Z2172,Z2172⟩,⟨Z3002,(R Z6854 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z555 79),Z4524,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u30 Z1501 30),Z5400,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2368,Z6098,Z2368,Z2368⟩,⟨(R u30 Z3196 30),Z7044,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨Z875,Z5086,Z875,Z875⟩,⟨(R u36 Z1821 36),(R Z5520 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2569 113),Z6436,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3498,Z7249,Z3498,Z3498⟩⟩,⟨⟨(R Z1070 u87 87),Z5190,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2029,Z5701,Z2029,Z2029⟩,⟨Z2778,Z6704,Z2778,Z2778⟩,⟨Z3826,Z7588,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,Z7651,(R u65 Z20 65)⟩,⟨(R u30 (R u24 Z1091 24) 30),(R (R Z5213 u87 87) u102 102),(R u30 (R u24 Z1091 24) 30),(R u30 (R u24 Z1091 24) 30)⟩,⟨Z2089,Z5739,Z2089,Z2089⟩,⟨(R u127 Z2840 127),(R Z6754 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4328 u87 87),Z7793,(R u15 Z320 15)⟩,⟨Z1343,Z5341,Z1343,Z1343⟩,⟨(R Z2240 u108 108),(R Z5966 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3057 127),Z6899,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4616 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u30 Z1525 30),(R (R Z5420 u87 87) u90 90),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6170,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),Z7136,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z939,(R Z5113 u90 90),Z939,Z939⟩,⟨(R u36 Z1844 36),(R (R Z5556 u90 90) u102 102),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u113 Z2632 113),Z6558,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3613,(R Z7286 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4164,Z7687,(R u1 Z41 1)⟩,⟨(R u24 Z1130 24),Z5236,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2135,(R Z5798 u102 102),Z2135,Z2135⟩,⟨(R (R Z2911 u88 88) u128 128),(R Z6784 u68 68),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4400 u90 90),(R Z7834 u108 108),(R u65 Z437 65)⟩,⟨Z1399,Z5361,Z1399,Z1399⟩,⟨Z2319,(R Z6008 u68 68),Z2319,Z2319⟩,⟨Z3106,(R Z6977 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z4684,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5455 u87 87) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2518 49),Z6230,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),Z7180,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u24 Z976 24),Z5144,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1929,(R Z5579 u90 90),Z1929,Z1929⟩,⟨Z2691,Z6596,Z2691,Z2691⟩,⟨Z3686,Z7375,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4212,Z7750,(R u65 Z127 65)⟩,⟨Z1236,Z5295,Z1236,Z1236⟩,⟨Z2153,Z5823,Z2153,Z2153⟩,⟨Z2965,(R Z6839 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z489 76),(R Z4478 u102 102),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1447,(R Z5387 u102 102),Z1447,Z1447⟩,⟨Z2356,Z6054,Z2356,Z2356⟩,⟨(R u127 Z3154 127),Z7012,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z761 15),Z5069,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1771 36),(R Z5497 u87 87),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2541,Z6326,Z2541,Z2541⟩,⟨Z3418,Z7221,Z3418,Z3418⟩⟩,⟨⟨(R Z1018 u88 88),Z5176,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1950,Z5607,Z1950,Z1950⟩,⟨(R u113 Z2739 113),(R Z6674 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3761,Z7458,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4272,Z7768,(R u65 Z237 65)⟩,⟨(R u30 Z1293 30),(R Z5324 u87 87),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2182,Z5858,Z2182,Z2182⟩,⟨Z3012,(R Z6860 u68 68),Z3012,Z3012⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z4534,(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R u30 Z1505 30),Z5404,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2380,Z6106,Z2380,Z2380⟩,⟨Z3209,Z7052,Z3209,Z3209⟩⟩,⟨⟨Z888,(R Z5091 u87 87),Z888,Z888⟩,⟨(R u36 Z1825 36),(R Z5528 u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2573 113),Z6454,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3517,Z7256,Z3517,Z3517⟩⟩,⟨⟨(R Z1075 u87 87),(R Z5194 u90 90),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2033,(R Z5718 u102 102),Z2033,Z2033⟩,⟨Z2790,Z6712,Z2790,Z2790⟩,⟨Z3831,Z7595,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R Z7662 u108 108),(R u65 Z25 65)⟩,⟨Z1095,(R Z5220 u87 87),Z1095,Z1095⟩,⟨Z2108,Z5746,Z2108,Z2108⟩,⟨Z2859,(R Z6760 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z344 79),(R Z4356 u87 87),Z7799,(R u79 Z344 79)⟩,⟨Z1366,Z5347,Z1366,Z1366⟩,⟨Z2245,(R Z5980 u68 68),Z2245,Z2245⟩,⟨Z3068,Z6909,Z3068,Z3068⟩⟩,⟨⟨Z671,Z4636,Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5428 u87 87) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2454,Z6186,Z2454,Z2454⟩,⟨(R u127 Z3259 127),Z7150,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z953,Z5123,Z953,Z953⟩,⟨Z1875,(R Z5563 u90 90),Z1875,Z1875⟩,⟨(R u113 Z2636 113),Z6563,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3635,Z7292,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4180,Z7737,(R u1 Z45 1)⟩,⟨(R u24 Z1186 24),Z5261,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2139,(R Z5802 u102 102),Z2139,Z2139⟩,⟨(R u49 Z2921 49),(R Z6791 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4416 u90 90),(R Z7843 u108 108),(R u65 Z447 65)⟩,⟨Z1409,Z5366,Z1409,Z1409⟩,⟨Z2343,(R Z6016 u68 68),Z2343,Z2343⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6996 u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z732 15),Z4696,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5460 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2527 113),Z6254,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,Z7185,Z3324,Z3324⟩⟩,⟨⟨(R u24 Z981 24),(R Z5158 u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1933,(R Z5583 u90 90),Z1933,Z1933⟩,⟨(R Z2697 u100 100),Z6620,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3710,(R Z7389 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4242,Z7755,(R Z139 u68 68)⟩,⟨Z1260,Z5308,Z1260,Z1260⟩,⟨Z2157,Z5837,Z2157,Z2157⟩,⟨Z2984,(R Z6844 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R Z510 u90 90),Z4498,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1491,Z5391,Z1491,Z1491⟩,⟨Z2360,Z6080,Z2360,Z2360⟩,⟨(R u127 Z3165 127),Z7026,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5074 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1811,(R Z5505 u87 87),Z1811,Z1811⟩,⟨(R u49 Z2545 49),Z6342,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,Z7225,Z3460,Z3460⟩⟩,⟨⟨Z1023,Z5180,Z1023,Z1023⟩,⟨Z2002,Z5658,Z2002,Z2002⟩,⟨Z2756,(R Z6682 u108 108),Z2756,Z2756⟩,⟨Z3769,Z7472,Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z256,Z4288,Z7774,Z256⟩,⟨Z1297,(R Z5328 u90 90),Z1297,Z1297⟩,⟨(R Z2186 u108 108),Z5867,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3016 u90 90),(R Z6867 u68 68),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),Z4542,(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108)⟩,⟨(R u30 Z1509 30),Z5408,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2387,Z6130,Z2387,Z2387⟩,⟨(R (R Z3225 u94 94) u128 128),Z7098,(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩⟩,⟨⟨Z906,(R Z5100 u87 87),Z906,Z906⟩,⟨(R u36 Z1829 36),(R (R Z5533 u90 90) u102 102),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2577 113),Z6490,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3536,Z7263,Z3536,Z3536⟩⟩,⟨⟨(R u24 Z1079 24),(R Z5199 u102 102),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u36 Z2041 36),(R Z5722 u102 102),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2800 u102 102),(R Z6731 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3849,Z7604,Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4134 u90 90),Z7672,(R u65 Z29 65)⟩,⟨Z1112,(R Z5224 u90 90),Z1112,Z1112⟩,⟨Z2115,Z5750,Z2115,Z2115⟩,⟨Z2880,(R Z6767 u68 68),Z2880,Z2880⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4366 u87 87),(R Z7809 u108 108),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1376,Z5351,Z1376,Z1376⟩,⟨(R u36 Z2253 36),(R Z5991 u68 68),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3086,Z6916,Z3086,Z3086⟩⟩,⟨⟨(R u30 Z691 30),Z4656,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1606,(R Z5432 u87 87),Z1606,Z1606⟩,⟨Z2478,Z6204,Z2478,Z2478⟩,⟨(R u63 Z3265 63),Z7162,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z966 u87 87),Z5134,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1911,(R Z5568 u90 90),Z1911,Z1911⟩,⟨(R u36 Z2664 36),Z6572,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3652,Z7355,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4189,Z7741,(R u65 Z69 65)⟩,⟨(R u24 Z1193 24),Z5266,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2143,(R Z5808 u102 102),Z2143,Z2143⟩,⟨(R u113 Z2946 113),(R (R Z6813 u68 68) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,Z4426,(R Z7847 u108 108),Z459⟩,⟨(R u76 Z1428 76),Z5370,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2348,(R Z6024 u68 68),Z2348,Z2348⟩,⟨(R u63 Z3125 63),Z7000,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4714,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1728 36),(R (R Z5473 u87 87) u102 102),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u113 Z2531 113),Z6278,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,Z7195,Z3352,Z3352⟩⟩,⟨⟨(R u24 Z987 24),(R Z5162 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1939,(R Z5599 u102 102),Z1939,Z1939⟩,⟨(R u49 Z2706 49),(R Z6636 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3733,(R Z7429 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4258 u90 90),(R Z7760 u108 108),(R u1 Z201 1)⟩,⟨(R Z1282 u90 90),(R Z5315 u87 87),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2168,Z5843,Z2168,Z2168⟩,⟨Z2991,(R Z6848 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4511,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1495 u94 94),Z5396,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2364,Z6090,Z2364,Z2364⟩,⟨Z3182,Z7034,Z3182,Z3182⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5079 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1815 u100 100),(R Z5514 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2549 49),Z6412,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3491,Z7235,Z3491,Z3491⟩⟩,⟨⟨Z1046,Z5186,Z1046,Z1046⟩,⟨Z2024,Z5662,Z2024,Z2024⟩,⟨Z2769,Z6692,Z2769,Z2769⟩,⟨Z3810,Z7486,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z272,Z4302,(R Z7782 u108 108),Z272⟩,⟨(R u30 Z1301 30),(R Z5333 u90 90),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2191,Z5871,Z2191,Z2191⟩,⟨(R u63 Z3024 63),(R (R Z6875 u68 68) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4550,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u30 Z1513 30),Z5412,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R Z2396 u102 102),(R Z6152 u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3232 63),Z7106,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z914 u90 90),(R Z5104 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u36 Z1833 36),(R Z5537 u90 90),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2607 49),Z6535,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3555,Z7269,Z3555,Z3555⟩⟩,⟨⟨Z1083,Z5203,Z1083,Z1083⟩,⟨Z2064,Z5729,Z2064,Z2064⟩,⟨(R Z2804 u102 102),(R (R Z6743 u68 68) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3861,(R Z7624 u108 108),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27543 ok27543)
