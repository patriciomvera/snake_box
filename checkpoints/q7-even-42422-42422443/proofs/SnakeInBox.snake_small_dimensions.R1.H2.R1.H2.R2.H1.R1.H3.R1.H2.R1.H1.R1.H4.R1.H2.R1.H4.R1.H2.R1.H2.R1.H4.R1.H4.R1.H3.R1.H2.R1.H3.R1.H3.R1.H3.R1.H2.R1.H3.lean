import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s28878 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112161125400643) (lf 9003074072938827055186) (lf 57349)) (node (lf 1400875) (lf 1008916274136809488) (lf 1400875) (lf 1400875)) (node (lf 958485) (lf 9298276005921082507318) (lf 958485) (lf 958485)) (node (lf 70926621024345) (lf 666609713080860684) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 11476770955) (lf 927831143905607708) (lf 11476770955) (lf 11476770955)) (node (lf 2039989) (lf 9298059816646293913624) (lf 2039989) (lf 2039989)) (node (lf 1126021967331803290) (lf 8265123242996786741326) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105591) (lf 846758100785922068) (lf 2105591) (lf 2105591))) (node (node (lf 810733705035423890) (lf 927848738104918074) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 125907840344261) (lf 8265060165114212745244) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 107764957872164) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 972880879511109670) (lf 3178789) (lf 3178789))) (node (node (lf 103914386186381) (lf 1135024766928781398) (lf 103914386186381) (lf 103914386186381)) (node (lf 8634058123378647646346) (lf 100067638247478) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 1062926485121237000) (lf 16040911055) (lf 16040911055)) (node (lf 3277139) (lf 111063291478076) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1335431) (lf 10939269136) (lf 1335431) (lf 1335431)) (node (lf 129754989936780) (lf 7379400274593406222360) (lf 129754989936780) (lf 129754989936780)) (node (lf 8191327264458147414166) (lf 9298276008120105762874) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615731) (lf 6936777489418304241676) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537246859) (lf 10939269166) (lf 10537246859) (lf 10537246859)) (node (lf 7010609527555859234970) (lf 9298275989428408090648) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510190621) (lf 105014769737770) (lf 6510190621) (lf 6510190621)) (node (lf 8658034801) (lf 7969939277134040809492) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429642899) (lf 112163272884288) (lf 14429642899) (lf 14429642899)) (node (lf 127007486189767) (lf 1116978477548830748) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781959) (lf 909832140035276850) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 1098997064119549990) (lf 3359023) (lf 3359023))) (node (node (lf 778267) (lf 1135043458626453624) (lf 778267) (lf 778267)) (node (lf 130305886822541) (lf 117659824472128) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846332147) (lf 6979616776) (lf 16846332147) (lf 16846332147)) (node (lf 3514795) (lf 7748524331441874059332) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 837759151089598488) (lf 2483200005) (lf 2483200005)) (node (lf 133603213615283) (lf 1116976278525034520) (lf 133603213615283) (lf 133603213615283)) (node (lf 8120967257) (lf 1008926169741606976) (lf 8120967257) (lf 8120967257)) (node (lf 16846119099) (lf 111060070252556) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706439) (lf 12080930880) (lf 13892706439) (lf 13892706439)) (node (lf 12685107357) (lf 1008905283047260188) (lf 12685107357) (lf 12685107357)) (node (lf 12987084341976450662432) (lf 134153237331976) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3293443) (lf 103361072824356) (lf 3293443) (lf 3293443))) (node (node (lf 119307280507029) (lf 918844288233209928) (lf 119307280507029) (lf 119307280507029)) (node (lf 40136939708425) (lf 1008906378532012078) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 13288333382) (lf 16846266603) (lf 16846266603)) (node (lf 3391803) (lf 7969903260431649685546) (lf 3391803) (lf 3391803))) (node (node (lf 1318945) (lf 85766202163216) (lf 1318945) (lf 1318945)) (node (lf 1071978770998050958) (lf 1008918478797406284) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104664576181) (lf 1062947375842476040) (lf 139104664576181) (lf 139104664576181)) (node (lf 3342701) (lf 1062957271447568452) (lf 3342701) (lf 3342701)))) (node (node (node (lf 40133315338245) (lf 1134996726496591896) (lf 40133315338245) (lf 40133315338245)) (node (lf 134702859460757) (lf 837753097870065688) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709622395033) (lf 9298140907827865796680) (lf 123709622395033) (lf 123709622395033)) (node (lf 1153060609606975724) (lf 1062930883167944724) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14161207443) (lf 100066497396790) (lf 14161207443) (lf 14161207443)) (node (lf 1441222253865320508) (lf 981870486714056732) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1990885) (lf 1098983321835044876) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 15838576676) (lf 3457297) (lf 3457297))) (node (node (lf 12550643867) (lf 112161125695564) (lf 12550643867) (lf 12550643867)) (node (lf 50033081294923) (lf 1117002666804314158) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314408012) (lf 15838576703) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3342661) (lf 882803390479368242) (lf 3342661) (lf 3342661))) (node (node (lf 303139) (lf 119858847760400) (lf 303139) (lf 303139)) (node (lf 7852466259) (lf 136351522422896) (lf 7852466259) (lf 7852466259)) (node (lf 7986798647) (lf 13556596744) (lf 7986798647) (lf 7986798647)) (node (lf 3539321) (lf 8707836091368343273546) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 90119) (lf 138549404860483) (lf 1099008059235991656) (lf 90119)) (node (lf 10994736881380318601250) (lf 1117004865827602448) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 65426915254343) (lf 1008908577555349562) (lf 65426915254343) (lf 65426915254343)) (node (lf 13872496543863466164312) (lf 7969660049559096819724) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 13624500363) (lf 981891931620196380) (lf 13624500363) (lf 13624500363)) (node (lf 33539064487979) (lf 918817894384107544) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389402715) (lf 9150593984532266614870) (lf 8389402715) (lf 8389402715)) (node (lf 2056439) (lf 7748515297854340235284) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 1008908582051905594) (lf 1237015) (lf 1237015)) (node (lf 918844288368394372) (lf 7896134290838605381660) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852564517) (lf 778276) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 972885277557686310) (lf 3309861) (lf 3309861))) (node (node (lf 103914386137229) (lf 1117012567442522202) (lf 103914386137229) (lf 103914386137229)) (node (lf 59928551710789) (lf 102266661503034) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132323242088) (lf 909808493555515400) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490135) (lf 129754989428796) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597579) (lf 112163272884240) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594852366) (lf 8264843990133075312664) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1777753) (lf 1117002666804314176) (lf 1777753) (lf 1777753)) (node (lf 8255332443) (lf 103363488743436) (lf 8255332443) (lf 8255332443))) (node (node (lf 13758472325) (lf 112161125400622) (lf 13758472325) (lf 13758472325)) (node (lf 9224227823600260169882) (lf 918820090991198236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1024029) (lf 115461539487826) (lf 1024029) (lf 1024029)) (node (lf 8657969217) (lf 8707836061681529323540) (lf 8657969217) (lf 8657969217))) (node (node (lf 7896026202252887867526) (lf 117660831105088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 127007083520135) (lf 12080119854) (lf 127007083520135) (lf 127007083520135)) (node (lf 66528037642313) (lf 909830485197799484) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506479) (lf 97867943788586) (lf 3506479) (lf 3506479))) (node (node (lf 1319063) (lf 837753097467133968) (lf 1319063) (lf 1319063)) (node (lf 129756131049612) (lf 136351522422848) (lf 129756131049612) (lf 129756131049612)) (node (lf 16577880243) (lf 882798990016725000) (lf 16577880243) (lf 16577880243)) (node (lf 3228003) (lf 115461874925636) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13221601413) (lf 918817891967852568) (lf 13221601413) (lf 13221601413)) (node (lf 8929061901273753084066) (lf 900818891721736216) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120901657) (lf 1135030259721961536) (lf 8120901657) (lf 8120901657)) (node (lf 70926889558125) (lf 9396092940) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1224996691971784712) (lf 109964250480712) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16980091061) (lf 819740898383806492) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564909216) (lf 882810539720867852) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178761) (lf 13153894436) (lf 3178761) (lf 3178761))) (node (node (lf 14563877013) (lf 109962102440008) (lf 14563877013) (lf 14563877013)) (node (lf 57730333745221) (lf 1135009369000722478) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846250187) (lf 111063493050442) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 115460130095146) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 1134992876326060048) (lf 6509830173) (lf 6509830173)) (node (lf 63227757748243) (lf 963883582035247182) (lf 63227757748243) (lf 63227757748243)) (node (lf 1135043461982863588) (lf 945859281344233480) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3457393) (lf 115462009143366) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740205143286557491204) (lf 107214464581660) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 65424633258023) (lf 918817891968090136) (lf 65424633258023) (lf 65424633258023)) (node (lf 1008925627905540248) (lf 1117002666804641864) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054703804) (lf 9932423188) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1220629) (lf 927841589735833654) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 1134992876326354972) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 846758100181942292) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 129749620686884) (lf 3293461) (lf 3293461))) (node (node (lf 12550627467) (lf 1135019269370642508) (lf 12550627467) (lf 12550627467)) (node (lf 99740291179273090748661770) (lf 1008919572671741998) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726093) (lf 16376127604) (lf 15906726093) (lf 15906726093)) (node (lf 3260743) (lf 134152364916786) (lf 3260743) (lf 3260743))) (node (node (lf 1400995) (lf 138550545711120) (lf 1400995) (lf 1400995)) (node (lf 679957) (lf 7527109351664846848054) (lf 679957) (lf 679957)) (node (lf 16712130775) (lf 14093533192) (lf 16712130775) (lf 16712130775)) (node (lf 3539325) (lf 14093713490) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620666875920) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772115115) (lf 1135030259721961488) (lf 15772115115) (lf 15772115115)) (node (lf 103367511432038939215052822) (lf 9298059835337991585850) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130805) (lf 9395535884) (lf 16712130805) (lf 16712130805))) (node (node (lf 42332338626571) (lf 107212853608476) (lf 42332338626571) (lf 42332338626571)) (node (lf 32439015923739) (lf 963853890657894424) (lf 32439015923739) (lf 32439015923739)) (node (lf 745501) (lf 1008926170815397978) (lf 745501) (lf 745501)) (node (lf 2023663) (lf 108861583835156) (lf 2023663) (lf 2023663))) (node (node (lf 5838675991) (lf 1116994973108994106) (lf 5838675991) (lf 5838675991)) (node (lf 1630279) (lf 8265105201110486532124) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1564710) (lf 16443547845) (lf 16443547845)) (node (lf 3227943) (lf 1062958370958917670) (lf 3227943) (lf 3227943))) (node (node (lf 846764701413228684) (lf 123158389456992) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 59928551710733) (lf 981886985428484154) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200706664) (lf 81370839941128) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3277149) (lf 9002956967253887303740) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1089541) (lf 123156241842192) (lf 1089541) (lf 1089541)) (node (lf 63225878470707) (lf 98966247424024) (lf 63225878470707) (lf 63225878470707)) (node (lf 5973401625) (lf 981896874993221696) (lf 5973401625) (lf 5973401625)) (node (lf 16980599027) (lf 107761535320076) (lf 16980599027) (lf 16980599027))) (node (node (lf 1140973579) (lf 123156241842222) (lf 1140973579) (lf 1140973579)) (node (lf 68723570860061) (lf 1134992876326207516) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 105014769303560) (lf 778331) (lf 778331)) (node (lf 17249018081) (lf 103358119854116) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143619751945) (lf 123158389325888) (lf 18143619751945) (lf 18143619751945)) (node (lf 8486466157489772093634) (lf 123157382692910) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 13154902084) (lf 1925227) (lf 1925227)) (node (lf 3227955) (lf 846770195413827626) (lf 3227955) (lf 3227955))) (node (node (lf 1269911) (lf 963853888912556048) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339945998) (lf 963880283500363848) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9224480056519836713138) (lf 972870983906312200) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3211625) (lf 134153572876356) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4764803079) (lf 927848735823216664) (lf 4764803079) (lf 4764803079)) (node (lf 12685058227) (lf 1008905282778824728) (lf 12685058227) (lf 12685058227)) (node (lf 66526426767385) (lf 8265060189303468556360) (lf 66526426767385) (lf 66526426767385)) (node (lf 8389566525) (lf 8707836057283482812428) (lf 8389566525) (lf 8389566525))) (node (node (lf 5570207763) (lf 123157382692899) (lf 5570207763) (lf 5570207763)) (node (lf 1564735) (lf 7379535384781250838556) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 9395757068) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 1062957271447273508) (lf 3326217) (lf 3326217))) (node (node (lf 3959660571) (lf 1135017065582231619) (lf 3959660571) (lf 3959660571)) (node (lf 119310502125765) (lf 117653516058670) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941613) (lf 14093639762) (lf 1941613) (lf 1941613)) (node (lf 3473729) (lf 134151828045866) (lf 3473729) (lf 3473729))) (node (node (lf 4362346513) (lf 7516569616) (lf 4362346513) (lf 4362346513)) (node (lf 133605092909203) (lf 1117010367412633686) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135041812513980596) (lf 891820483057057800) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3178869) (lf 134153707094086) (lf 3178869) (lf 3178869)))) (node (node (node (lf 2885787659) (lf 878304192388087836) (lf 2885787659) (lf 2885787659)) (node (lf 11437512784544503480342) (lf 1116976278525181976) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794139) (lf 8265123241897275113548) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 1098959680723795988) (lf 1056879) (lf 1056879))) (node (node (lf 10182728842672787832836) (lf 1135007172595253302) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 680003) (lf 8043681221830785957916) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 9932890132) (lf 1990851) (lf 1990851)) (node (lf 3522841) (lf 909820588183601190) (lf 3522841) (lf 3522841))) (node (node (lf 33537319477269) (lf 1135020366734786638) (lf 33537319477269) (lf 33537319477269)) (node (lf 129206509478091) (lf 1117012562409111598) (lf 129206509478091) (lf 129206509478091)) (node (lf 16980484301) (lf 666609712007053320) (lf 16980484301) (lf 16980484301)) (node (lf 3195211) (lf 107764756545596) (lf 3195211) (lf 3195211))) (node (node (lf 1315106069256880132) (lf 918836583665713168) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 729157) (lf 7896107283534492270646) (lf 729157) (lf 729157)) (node (lf 16577781975) (lf 16375513096) (lf 16577781975) (lf 16577781975)) (node (lf 3473791) (lf 129756868477016) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335429) (lf 13087703056) (lf 1335429) (lf 1335429)) (node (lf 1941675) (lf 810733705034432536) (lf 1941675) (lf 1941675)) (node (lf 135804250415303) (lf 9150503897146556252218) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114393) (lf 9395552268) (lf 16712114393) (lf 16712114393))) (node (node (lf 9887797105876965343236) (lf 13087703086) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 94905178124558541550600218) (lf 9150593950447406153752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794701) (lf 1135030259722092640) (lf 794701) (lf 794701)) (node (lf 2105473) (lf 118757188632596) (lf 2105473) (lf 2105473))) (node (node (lf 10268893319) (lf 109955995164736) (lf 10268893319) (lf 10268893319)) (node (lf 98530627489893313900199942) (lf 9298140883638609985564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274535) (lf 891806191083634730) (lf 7047274535) (lf 7047274535)) (node (lf 3195179) (lf 15838576678) (lf 3195179) (lf 3195179))) (node (node (lf 270359) (lf 136350381572208) (lf 270359) (lf 270359)) (node (lf 7315496973) (lf 1135009372759359546) (lf 7315496973) (lf 7315496973)) (node (lf 7986896947) (lf 103358119837704) (lf 7986896947) (lf 7986896947)) (node (lf 3375457) (lf 1062952873401057340) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 878287699444989976) (lf 4630585349) (lf 4630585349)) (node (lf 11289920815357025861650) (lf 927825091356901400) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526426882121) (lf 1135019264605519936) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315739) (lf 9002893890470824935436) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154239499) (lf 100067639058486) (lf 3154239499) (lf 3154239499)) (node (lf 1423205656064114716) (lf 918833290499686428) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1827035) (lf 778248) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 846774590507466788) (lf 3195139) (lf 3195139))) (node (node (lf 10330573011789929414664) (lf 136350381572160) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8486466157489704943750) (lf 900819985864507438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 1062957277017636932) (lf 7315742763) (lf 7315742763)) (node (lf 3473719) (lf 107763548586026) (lf 3473719) (lf 3473719))) (node (node (lf 1237135) (lf 1134990677302771728) (lf 1237135) (lf 1237135)) (node (lf 131405532717199) (lf 1117002670831239240) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389599349) (lf 909824986230177800) (lf 8389599349) (lf 8389599349)) (node (lf 3195245) (lf 9002956971651933814852) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13355901063) (lf 1008913529116033048) (lf 13355901063) (lf 13355901063)) (node (lf 134702322573461) (lf 819738699360550936) (lf 134702322573461) (lf 134702322573461)) (node (lf 136903762043081) (lf 8265105225299742343240) (lf 136903762043081) (lf 136903762043081)) (node (lf 139105067245757) (lf 882786895388770324) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10403094675) (lf 136351522422819) (lf 10403094675) (lf 10403094675)) (node (lf 516143) (lf 9150422815860589019164) (lf 516143) (lf 516143)) (node (lf 942115) (lf 945860934504169484) (lf 942115) (lf 942115)) (node (lf 3293453) (lf 13556596772) (lf 3293453) (lf 3293453))) (node (node (lf 6107389979) (lf 963882483530252364) (lf 6107389979) (lf 6107389979)) (node (lf 118760746303684) (lf 136347495432238) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129722662989) (lf 14496292952) (lf 62129722662989) (lf 62129722662989)) (node (lf 3178821) (lf 103366038880306) (lf 3178821) (lf 3178821))) (node (node (lf 15100813469) (lf 12080119824) (lf 15100813469) (lf 15100813469)) (node (lf 1089990970752647314) (lf 1135026964945403994) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147479) (lf 107759119400968) (lf 8121147479) (lf 8121147479)) (node (lf 3424633) (lf 13556842570) (lf 3424633) (lf 3424633)))) (node (node (node (lf 5033385995) (lf 918820090991108124) (lf 5033385995) (lf 5033385995)) (node (lf 12282405017) (lf 8043681219631762702360) (lf 12282405017) (lf 12282405017)) (node (lf 138003407855819) (lf 9150593979034708475980) (lf 138003407855819) (lf 138003407855819)) (node (lf 974959) (lf 97866467393556) (lf 974959) (lf 974959))) (node (node (lf 99516339658901) (lf 900827140340645946) (lf 99516339658901) (lf 99516339658901)) (node (lf 1728707) (lf 9298059818845317169180) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 93464864047140) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 891816085010481190) (lf 3440927) (lf 3440927))) (node (node (lf 4093878285) (lf 1008923977362178134) (lf 4093878285) (lf 4093878285)) (node (lf 129207314800843) (lf 136347495825454) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 891789696731021320) (lf 7584210991) (lf 7584210991)) (node (lf 3359055) (lf 9002893916859104002108) (lf 3359055) (lf 3359055))) (node (node (lf 56628540203047) (lf 7516717072) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973254165) (lf 8265060179407863906358) (lf 5973254165) (lf 5973254165)) (node (lf 2039929) (lf 1062968266563715080) (lf 2039929) (lf 2039929)) (node (lf 89620398759960) (lf 134156257230956) (lf 89620398759960) (lf 89620398759960)))))) (node (node (node (node (node (lf 90117) (lf 113260637044803) (lf 1062968266563846232) (lf 90117)) (node (lf 32438747488267) (lf 1117002666804314128) (lf 32438747488267) (lf 32438747488267)) (node (lf 7852302357) (lf 900822184887844922) (lf 7852302357) (lf 7852302357)) (node (lf 113643749955258445950943320) (lf 666609713215078412) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 13624254603) (lf 927848736091652124) (lf 13624254603) (lf 13624254603)) (node (lf 2039961) (lf 7600977376260437671960) (lf 2039961) (lf 2039961)) (node (lf 9224371956382669815962) (lf 9150593980134220103758) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 8707709960891962720276) (lf 2105583) (lf 2105583))) (node (node (lf 810731505810817156) (lf 963872585778118714) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 112713432342661) (lf 918820093407363100) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 111063492804644) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 1062952873400696870) (lf 3195173) (lf 3195173))) (node (node (lf 88521223348365) (lf 1008926176385433690) (lf 88521223348365) (lf 88521223348365)) (node (lf 8634058124478159274122) (lf 927841590876684342) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407344877774) (lf 81366276538376) (lf 131407344877774) (lf 131407344877774)) (node (lf 3359063) (lf 115461338054716) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597575) (lf 13086752784) (lf 1597575) (lf 1597575)) (node (lf 25841409253391) (lf 7526974227183351070744) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061571222) (lf 918844280247222336) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615723) (lf 97865930522636) (lf 8389615723) (lf 8389615723))) (node (node (lf 112710479093899) (lf 13086752814) (lf 112710479093899) (lf 112710479093899)) (node (lf 9224227824150620029098) (lf 98966515859484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389402653) (lf 105015306608690) (lf 8389402653) (lf 8389402653)) (node (lf 8658034785) (lf 945837292588253204) (lf 8658034785) (lf 8658034785))) (node (node (lf 12282159239) (lf 113260637044800) (lf 12282159239) (lf 12282159239)) (node (lf 113812943986823) (lf 1134992876326748188) (lf 113812943986823) (lf 113812943986823)) (node (lf 135255904018630) (lf 12819251250) (lf 135255904018630) (lf 135255904018630)) (node (lf 3408175) (lf 134148204068902) (lf 3408175) (lf 3408175))) (node (node (lf 188431) (lf 702645106632753168) (lf 188431) (lf 188431)) (node (lf 129756131049668) (lf 119858847760448) (lf 129756131049668) (lf 129756131049668)) (node (lf 16443662547) (lf 311304) (lf 16443662547) (lf 16443662547)) (node (lf 3539297) (lf 7969885260326791331908) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630683653) (lf 89620398735384) (lf 4630683653) (lf 4630683653)) (node (lf 133603213631667) (lf 1134990677302951960) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288921) (lf 1135026961187029056) (lf 6510288921) (lf 6510288921)) (node (lf 2072701) (lf 8707773006888699510796) (lf 2072701) (lf 2072701))) (node (node (lf 113259295359110) (lf 12080144448) (lf 113259295359110) (lf 113259295359110)) (node (lf 16980091067) (lf 98966516400156) (lf 16980091067) (lf 16980091067)) (node (lf 141302345441441) (lf 860268902083624972) (lf 141302345441441) (lf 141302345441441)) (node (lf 3318163) (lf 1062952873400696868) (lf 3318163) (lf 3318163))) (node (node (lf 14563877015) (lf 963880284506996808) (lf 14563877015) (lf 14563877015)) (node (lf 57730333745223) (lf 100063074762798) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 13556768842) (lf 15906726091) (lf 15906726091)) (node (lf 3178813) (lf 909820590197129258) (lf 3178813) (lf 3178813))) (node (node (lf 2214830105) (lf 900805692213133328) (lf 2214830105) (lf 2214830105)) (node (lf 1071978770998018190) (lf 112162266546252) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028069) (lf 882808885621522440) (lf 139104933028069) (lf 139104933028069)) (node (lf 3285391) (lf 1098986069003403332) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852274697) (lf 1135014318682636312) (lf 40133852274697) (lf 40133852274697)) (node (lf 1098981675319574676) (lf 7527109335172172431384) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 136904298930329) (lf 1008916275210747976) (lf 136904298930329) (lf 136904298930329)) (node (lf 9445872513900345131196) (lf 1098959680723779604) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013756563) (lf 107214598045750) (lf 12013756563) (lf 12013756563)) (node (lf 11806492703664705601568) (lf 1008892084880932892) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876163) (lf 105013292859412) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 16375513124) (lf 3490065) (lf 3490065))) (node (node (lf 14698127515) (lf 112163273179212) (lf 14698127515) (lf 14698127515)) (node (lf 50033081278475) (lf 1135017065582231598) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788191944845590604) (lf 15839256684) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162439) (lf 115460666966066) (lf 3162439) (lf 3162439))) (node (node (lf 319523) (lf 123157382692880) (lf 319523) (lf 319523)) (node (lf 5973368853) (lf 138550545711216) (lf 5973368853) (lf 5973368853)) (node (lf 7986667575) (lf 972888576092618760) (lf 7986667575) (lf 7986667575)) (node (lf 3187075) (lf 1062960569982451786) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155655) (lf 83565232717840) (lf 155655) (lf 155655)) (node (lf 10994736874783047434250) (lf 1135019264605519888) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48934106488855) (lf 102262098100282) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872528070710259417176) (lf 666609717644263436) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 7453250302387237781643) (lf 1008895937198424092) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 67624059232307) (lf 9150503878454858579992) (lf 67624059232307) (lf 67624059232307)) (node (lf 6510305309) (lf 1117010363386036310) (lf 6510305309) (lf 6510305309)) (node (lf 2056431) (lf 7969876226739257507860) (lf 2056431) (lf 2056431))) (node (node (lf 1677910035) (lf 1008913531397734458) (lf 1677910035) (lf 1677910035)) (node (lf 8412634141899923931268) (lf 8043708243428550230044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 12818645028) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 107759119400998) (lf 3326245) (lf 3326245))) (node (node (lf 6936696433977169445004) (lf 1135026963804553306) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 42336231399437) (lf 900822192135667770) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662171752) (lf 9932275720) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3539287) (lf 134153036005436) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1335443) (lf 113260637044752) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594819598) (lf 702645112269930520) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510288983) (lf 1135017065582231616) (lf 6510288983) (lf 6510288983)) (node (lf 8255332411) (lf 7969840193544191967244) (lf 8255332411) (lf 8255332411))) (node (node (lf 13758603405) (lf 112163272884270) (lf 13758603405) (lf 13758603405)) (node (lf 1548349) (lf 927827290380156956) (lf 1548349) (lf 1548349)) (node (lf 8389238813) (lf 105012755791880) (lf 8389238813) (lf 8389238813)) (node (lf 8657838145) (lf 9002983966861419020308) (lf 8657838145) (lf 8657838145))) (node (node (lf 1253401) (lf 119857706909760) (lf 1253401) (lf 1253401)) (node (lf 127008023109831) (lf 109963242962990) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044900) (lf 12819333180) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522863) (lf 7231970447087142141994) (lf 3522863) (lf 3522863))) (node (node (lf 1319055) (lf 83567178874896) (lf 1319055) (lf 1319055)) (node (lf 1062962225558880396) (lf 138550545711168) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846315731) (lf 891806189405683720) (lf 16846315731) (lf 16846315731)) (node (lf 3309923) (lf 118760409858116) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221666949) (lf 918823944382414872) (lf 13221666949) (lf 13221666949)) (node (lf 8929043885775664726162) (lf 918833290231250968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769417) (lf 138546787516480) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926889492541) (lf 129751768203276) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1224996691971768328) (lf 112162266964044) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 139100905971869) (lf 7527091322972686172188) (lf 139100905971869) (lf 139100905971869)) (node (lf 140752589668512) (lf 1004410478438940684) (lf 140752589668512) (lf 140752589668512)) (node (lf 3211529) (lf 945863679390810148) (lf 3211529) (lf 3211529))) (node (node (lf 972865490711134356) (lf 109964249923656) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 48933166948361) (lf 109955995140142) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846250155) (lf 1062960575552520266) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 118758665027626) (lf 3375425) (lf 3375425))) (node (node (lf 2214797329) (lf 100059182383120) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020456222074355730) (lf 1135020367875637326) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298276040563618513076) (lf 972880879511109640) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3482023) (lf 118760544075846) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138699) (lf 819744752848519196) (lf 1138699) (lf 1138699)) (node (lf 65424633258007) (lf 963853888912883736) (lf 65424633258007) (lf 65424633258007)) (node (lf 1117015867454570648) (lf 1135017065582559304) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1153060609204256956) (lf 945837291111497748) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 15944596496403) (lf 927848737836482614) (lf 15944596496403) (lf 15944596496403)) (node (lf 565315) (lf 7527172387765978988572) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 882810540257738772) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 134148204068900) (lf 3375385) (lf 3375385))) (node (node (lf 14698111115) (lf 963883583041880142) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233316286277107722) (lf 1117005965339246638) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104127590605) (lf 16375513183) (lf 139104127590605) (lf 139104127590605)) (node (lf 3293511) (lf 8707836078174203740210) (lf 3293511) (lf 3293511))) (node (node (lf 1466531) (lf 900819985864507408) (lf 1466531) (lf 1466531)) (node (lf 7852417093) (lf 900819985864589366) (lf 7852417093) (lf 7852417093)) (node (lf 16712130743) (lf 14496235528) (lf 16712130743) (lf 16712130743)) (node (lf 3359103) (lf 129756465823826) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 107212852920336) (lf 1106053) (lf 1106053)) (node (lf 1053944578863022218) (lf 138546787516432) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311441748167) (lf 8043699252721969889338) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130777) (lf 76972793561100) (lf 16712130777) (lf 16712130777))) (node (node (lf 15944059559941) (lf 1134996726765027356) (lf 15944059559941) (lf 15944059559941)) (node (lf 67623924949035) (lf 9150548914451132366872) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389353549) (lf 9298167939321234718810) (lf 8389353549) (lf 8389353549)) (node (lf 2023615) (lf 111060607123476) (lf 2023615) (lf 2023615))) (node (node (lf 3691175955) (lf 1135009371618508858) (lf 3691175955) (lf 3691175955)) (node (lf 47834058006599) (lf 9150548916650155622428) (lf 47834058006599) (lf 47834058006599)) (node (lf 134156258156740) (lf 860285396771553322) (lf 134156258156740) (lf 134156258156740)) (node (lf 3309863) (lf 14093533222) (lf 3309863) (lf 3309863))) (node (node (lf 846763051944411276) (lf 1117015865977405536) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7315497029) (lf 1008908583192756282) (lf 7315497029) (lf 7315497029)) (node (lf 8255348851) (lf 1062930883167813640) (lf 8255348851) (lf 8255348851)) (node (lf 3293533) (lf 972880880585080892) (lf 3293533) (lf 3293533)))) (node (node (node (lf 872488965) (lf 10939662352) (lf 872488965) (lf 872488965)) (node (lf 63225878437907) (lf 819738698689396760) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332287348809) (lf 1008918473160097856) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980599019) (lf 7748515293456293724172) (lf 16980599019) (lf 16980599019))) (node (node (lf 1140973575) (lf 10939662382) (lf 1140973575) (lf 1140973575)) (node (lf 68723839311901) (lf 837768497206870044) (lf 68723839311901) (lf 68723839311901)) (node (lf 778327) (lf 105015977410568) (lf 778327) (lf 778327)) (node (lf 141304157634784) (lf 311332) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 48929945329673) (lf 10939662400) (lf 48929945329673) (lf 48929945329673)) (node (lf 7896134315035445444742) (lf 136351522422830) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449976939) (lf 13154115652) (lf 7449976939) (lf 7449976939)) (node (lf 3326259) (lf 8707709972986590625834) (lf 3326259) (lf 3326259))) (node (node (lf 1269903) (lf 981868287690473488) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339913230) (lf 981894682009878600) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2007157) (lf 93465468026888) (lf 2007157) (lf 2007157)) (node (lf 3309929) (lf 7969939303522319876164) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4764852231) (lf 963859940656201752) (lf 4764852231) (lf 4764852231)) (node (lf 12148170901) (lf 98966247964696) (lf 12148170901) (lf 12148170901)) (node (lf 123709622509769) (lf 918844282663174216) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389500989) (lf 9002983962463372509196) (lf 8389500989) (lf 8389500989))) (node (node (lf 3422773267) (lf 123157382692931) (lf 3422773267) (lf 3422773267)) (node (lf 532543) (lf 7527109337371195686940) (lf 532543) (lf 532543)) (node (lf 876647) (lf 12818939916) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 1098986069003108388) (lf 3178765) (lf 3178765))) (node (node (lf 6107144219) (lf 1135017070347386952) (lf 6107144219) (lf 6107144219)) (node (lf 118760746303684) (lf 119852807749678) (lf 118760746303684) (lf 118760746303684)) (node (lf 68727060930667) (lf 14966997074) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506497) (lf 8707836073776157229098) (lf 3506497) (lf 3506497))) (node (node (lf 6509830161) (lf 136347495284752) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970954113218) (lf 1135024765922148438) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982748852) (lf 13153894408) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 3277173) (lf 972886378143219782) (lf 3277173) (lf 3277173)))) (node (node (node (lf 5033271307) (lf 89620667170844) (lf 5033271307) (lf 5033271307)) (node (lf 16577388723) (lf 1134990677303099416) (lf 16577388723) (lf 16577388723)) (node (lf 8255135819) (lf 9150566957436944203852) (lf 8255135819) (lf 8255135819)) (node (lf 1056863) (lf 6936741465019331723284) (lf 1056863) (lf 1056863))) (node (node (lf 86321931657363) (lf 102265520652346) (lf 86321931657363) (lf 86321931657363)) (node (lf 1614019) (lf 8265042150715703230492) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 14966489108) (lf 1990819) (lf 1990819)) (node (lf 3277083) (lf 11408850982) (lf 3277083) (lf 3277083))) (node (node (lf 33537050976269) (lf 1135020368882270286) (lf 33537050976269) (lf 33537050976269)) (node (lf 113813212455051) (lf 123152819290158) (lf 113813212455051) (lf 113813212455051)) (node (lf 1135037413930598604) (lf 76968229961736) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3244363) (lf 7748515319844572790844) (lf 3244363) (lf 3244363))) (node (node (lf 1315106069256880132) (lf 1135009369000722448) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 958553) (lf 900819988549009462) (lf 958553) (lf 958553)) (node (lf 16577781943) (lf 115455700910088) (lf 16577781943) (lf 16577781943)) (node (lf 3506559) (lf 134154915053656) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597573) (lf 100066497314832) (lf 1597573) (lf 1597573)) (node (lf 1548429) (lf 6715317487938654404632) (lf 1548429) (lf 1548429)) (node (lf 119311441649815) (lf 9298077849736501100602) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249018073) (lf 1062926485121449996) (lf 17249018073) (lf 17249018073))) (node (node (lf 9887797112474236461066) (lf 100066497314862) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 103916399648923) (lf 9298167903037351002136) (lf 103916399648923) (lf 103916399648923)) (node (lf 1024097) (lf 9298276029010826690656) (lf 1024097) (lf 1024097)) (node (lf 8658067577) (lf 9932963860) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282175639) (lf 112155286831139) (lf 12282175639) (lf 12282175639)) (node (lf 98531217785703672605851654) (lf 1008892085954936860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 12819185706) (lf 7986798631) (lf 7986798631)) (node (lf 3244331) (lf 16375513126) (lf 3244331) (lf 3244331))) (node (node (lf 270351) (lf 138549404860528) (lf 270351) (lf 270351)) (node (lf 130305886871749) (lf 109963242963008) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255332403) (lf 107756703219720) (lf 8255332403) (lf 8255332403)) (node (lf 3440993) (lf 1098981670956892220) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409392645) (lf 89620398587928) (lf 1409392645) (lf 1409392645)) (node (lf 92487031319406406267060242) (lf 963853888912736280) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 48934106505241) (lf 1135020364117164096) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846315707) (lf 108861046964236) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154239495) (lf 102266662314042) (lf 3154239495) (lf 3154239495)) (node (lf 1423205656265465884) (lf 927840489754443804) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1827031) (lf 12818645000) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 11945787428) (lf 3219847) (lf 3219847))) (node (node (lf 10330573015638421454856) (lf 136352529055808) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1646665) (lf 927841584031383598) (lf 1646665) (lf 1646665)) (node (lf 8255266859) (lf 1062972120760156228) (lf 8255266859) (lf 8255266859)) (node (lf 3506487) (lf 882798992432857130) (lf 3506487) (lf 3506487))) (node (node (lf 1564823) (lf 85764994203664) (lf 1564823) (lf 1564823)) (node (lf 131405532684431) (lf 1135017069340753992) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121131109) (lf 11945787400) (lf 8121131109) (lf 8121131109)) (node (lf 3244397) (lf 972885278631592004) (lf 3244397) (lf 3244397)))) (node (node (node (lf 108861718642823) (lf 89620399128600) (lf 108861718642823) (lf 108861718642823)) (node (lf 12685058197) (lf 7379517368183718068248) (lf 12685058197) (lf 12685058197)) (node (lf 119311441666201) (lf 9150548940839411433544) (lf 119311441666201) (lf 119311441666201)) (node (lf 141304224719085) (lf 9932406804) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12013707411) (lf 136351522422851) (lf 12013707411) (lf 12013707411)) (node (lf 1564859) (lf 900805692213428252) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 105012756545548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 14093533220) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957988797898440714) (lf 981896882039767116) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14497161414) (lf 138546787123246) (lf 14497161414) (lf 14497161414)) (node (lf 68727060930637) (lf 14967046232) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195205) (lf 846774593460338738) (lf 3195205) (lf 3195205))) (node (node (lf 15100813465) (lf 109963242962960) (lf 15100813465) (lf 15100813465)) (node (lf 8929206034056095482002) (lf 123157382824032) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 1098986069003108360) (lf 8121147447) (lf 8121147447)) (node (lf 3449251) (lf 129755928952906) (lf 3449251) (lf 3449251)))) (node (node (node (lf 5033517067) (lf 918823944650850332) (lf 5033517067) (lf 5033517067)) (node (lf 1499289) (lf 8265042148516679974936) (lf 1499289) (lf 1499289)) (node (lf 1126021967331868874) (lf 9298167931624653324364) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 909407) (lf 7231970434992514236436) (lf 909407) (lf 909407))) (node (node (lf 99516339626117) (lf 918836589504331834) (lf 99516339626117) (lf 99516339626117)) (node (lf 1613893) (lf 7600977378459460927516) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 97862910623780) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 909830483788398630) (lf 3473695) (lf 3473695))) (node (node (lf 85835946946058649289785356) (lf 117658683834454) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8634058124478226456770) (lf 138546787516462) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449960495) (lf 9395339272) (lf 7449960495) (lf 7449960495)) (node (lf 3457359) (lf 108864268189756) (lf 3457359) (lf 3457359))) (node (node (lf 10846928735012479320070) (lf 136347495432208) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7852466197) (lf 9298077847537477845046) (lf 7852466197) (lf 7852466197)) (node (lf 66528440393833) (lf 1098997064119549960) (lf 66528440393833) (lf 66528440393833)) (node (lf 89620667195420) (lf 8707836095766389784658) (lf 89620667195420) (lf 89620667195420)))))) (node (node (node (node (node (lf 286725) (lf 123156241842243) (lf 1098997064119681112) (lf 286725)) (node (lf 58827831894059) (lf 1135017065582231568) (lf 58827831894059) (lf 58827831894059)) (node (lf 1761367) (lf 918836583665762362) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515496) (lf 7231790286609372577804) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13624270987) (lf 963877533110681628) (lf 13624270987) (lf 13624270987)) (node (lf 136351657132184) (lf 7896125281440327368728) (lf 136351657132184) (lf 136351657132184)) (node (lf 794715) (lf 8265123247394833252438) (lf 794715) (lf 794715)) (node (lf 2105567) (lf 9002857866071852417044) (lf 2105567) (lf 2105567))) (node (node (lf 810733704834072708) (lf 981886984287633466) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 125907571875973) (lf 9150503880653881835548) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 111057050353700) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 13153894438) (lf 3227941) (lf 3227941))) (node (node (lf 103914654638229) (lf 119857707090010) (lf 103914654638229) (lf 103914654638229)) (node (lf 1679437) (lf 100067638640694) (lf 1679437) (lf 1679437)) (node (lf 62129856946281) (lf 846758097832804360) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424599) (lf 118759872987196) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1204363) (lf 109962102112272) (lf 1204363) (lf 1204363)) (node (lf 61026049810471) (lf 7895909108658213191704) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061472918) (lf 1008916274136809536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615707) (lf 8707664920497642422284) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537246853) (lf 109962102112302) (lf 10537246853) (lf 10537246853)) (node (lf 9224227824150620029082) (lf 819740897712652316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1024077) (lf 107764958093380) (lf 1024077) (lf 1024077)) (node (lf 8658034753) (lf 9002956945263654748180) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642887) (lf 113262784528448) (lf 14429642887) (lf 14429642887)) (node (lf 127008023060679) (lf 9298275991627431346204) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 11946156082) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440943) (lf 1099008059235991590) (lf 3440943) (lf 3440943))) (node (node (lf 86441664369572614215221262) (lf 83565970915344) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 112713499443340) (lf 123157382692928) (lf 112713499443340) (lf 112713499443340)) (node (lf 16443662515) (lf 6979633160) (lf 16443662515) (lf 16443662515)) (node (lf 3162467) (lf 9002902928456405270596) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630814725) (lf 107212584779800) (lf 4630814725) (lf 4630814725)) (node (lf 133603213598867) (lf 837768496938434584) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120901705) (lf 123152819290176) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084845) (lf 115458116829196) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1224988445433233416) (lf 109963242962979) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 139100906021021) (lf 1116991674104348700) (lf 139100906021021) (lf 139100906021021)) (node (lf 140752589668568) (lf 860280996711710732) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326211) (lf 1098981670956531748) (lf 3326211) (lf 3326211))) (node (node (lf 10805780629) (lf 981894683016511560) (lf 10805780629) (lf 10805780629)) (node (lf 48933166964745) (lf 1135007169977434158) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 14966931530) (lf 16040943819) (lf 16040943819)) (node (lf 3244349) (lf 8707773023381373927466) (lf 3244349) (lf 3244349))) (node (node (lf 2214830097) (lf 918820090991050768) (lf 2214830097) (lf 2214830097)) (node (lf 1728595) (lf 1117004869854494796) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 891816085010481160) (lf 139104933028021) (lf 139104933028021)) (node (lf 3375473) (lf 9003074065242245660740) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9739988966106397196292) (lf 89620667023388) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1499191) (lf 9297996766251510611992) (lf 1499191) (lf 1499191)) (node (lf 136903761928345) (lf 9150593976835685220424) (lf 136903761928345) (lf 136903761928345)) (node (lf 1153060609606975676) (lf 846758097832951828) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14161240211) (lf 900827140072210486) (lf 14161240211) (lf 14161240211)) (node (lf 11806492703664705601568) (lf 85769423683612) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876131) (lf 860280997248581652) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 1062964968028782628) (lf 3522833) (lf 3522833))) (node (node (lf 12550627475) (lf 1117004870861127756) (lf 12550627475) (lf 12550627475)) (node (lf 99740291233317385855918146) (lf 1008918473160097838) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429788193594314358860) (lf 15838576735) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3211591) (lf 118759201898546) (lf 3211591) (lf 3211591))) (node (node (lf 352291) (lf 12080513040) (lf 352291) (lf 352291)) (node (lf 680005) (lf 1135043457619820664) (lf 680005) (lf 680005)) (node (lf 16712130803) (lf 1062960569982205960) (lf 16712130803) (lf 16712130803)) (node (lf 3219847) (lf 9003074068540780544074) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 89620398407696) (lf 155659) (lf 155659)) (node (lf 10994736881380117200906) (lf 123152819290128) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 65426781003847) (lf 1116994970222854202) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710125199448) (lf 8707529812508821061644) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 1155085) (lf 1008913529384468508) (lf 1155085) (lf 1155085)) (node (lf 33539064422427) (lf 9298077831044803428376) (lf 33539064422427) (lf 33539064422427)) (node (lf 745549) (lf 1135024762163953750) (lf 745549) (lf 745549)) (node (lf 2056415) (lf 882786897804951572) (lf 2056415) (lf 2056415))) (node (node (lf 1677910023) (lf 102265521045562) (lf 1677910023) (lf 1677910023)) (node (lf 1026930679425286276) (lf 8265069172313467502620) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443613413) (lf 129755190755364) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 1098986069003108390) (lf 3162407) (lf 3162407))) (node (node (lf 720662262378037388) (lf 1135026965952036954) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7315497035) (lf 918836590645182522) (lf 7315497035) (lf 7315497035)) (node (lf 1657395039200723052) (lf 945837291111350280) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3490139) (lf 7969939299124273365052) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597587) (lf 117658683621392) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 9150287705672744402968) (lf 1466419) (lf 1466419)) (node (lf 5973401673) (lf 927853678659469376) (lf 5973401673) (lf 5973401673)) (node (lf 8255266875) (lf 8707709956493916209164) (lf 8255266875) (lf 8255266875))) (node (node (lf 918820095354028164) (lf 117658683621422) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35738222026781) (lf 1008892084880785436) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492374438240419868) (lf 105013292728328) (lf 12839492374438240419868) (lf 12839492374438240419868)) (node (lf 17249050873) (lf 1062930883168501780) (lf 17249050873) (lf 17249050873))) (node (node (lf 13745439023113) (lf 119859854393408) (lf 13745439023113) (lf 13745439023113)) (node (lf 118211393151111) (lf 112162266251310) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282160193960349040712) (lf 12617244732) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162419) (lf 7453331375972059414570) (lf 3162419) (lf 3162419))) (node (node (lf 1564833) (lf 918817891967762448) (lf 1564833) (lf 1564833)) (node (lf 129756131000460) (lf 918844287226576968) (lf 129756131000460) (lf 129756131000460)) (node (lf 16846315699) (lf 909820588183601160) (lf 16846315699) (lf 16846315699)) (node (lf 3342691) (lf 13154189380) (lf 3342691) (lf 3342691)))) (node (node (node (lf 107762072780933) (lf 918817891968114712) (lf 107762072780933) (lf 107762072780933)) (node (lf 8929061900174174208146) (lf 927840489486008344) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332287234073) (lf 1135043453861691456) (lf 53332287234073) (lf 53332287234073)) (node (lf 8389566573) (lf 134149814779916) (lf 8389566573) (lf 8389566573))) (node (node (lf 1204243) (lf 113261778591822) (lf 1204243) (lf 1204243)) (node (lf 16980091037) (lf 9150404801462079504412) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564909216) (lf 891817738975625228) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227913) (lf 972885277557686308) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 1117002671837872200) (lf 1269787) (lf 1269787)) (node (lf 57729259970569) (lf 112155286831150) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 14093533247) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 11409358890) (lf 3408193) (lf 3408193))) (node (node (lf 4362346521) (lf 4295344144) (lf 4362346521) (lf 4362346521)) (node (lf 133605361377491) (lf 1008923976355545174) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863540) (lf 103361072824328) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3506545) (lf 13288407110) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1006739467) (lf 878301993364799516) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 1008889885857677336) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117012018962432152) (lf 9298276015816687157320) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1056891) (lf 972858889278373908) (lf 1056891) (lf 1056891))) (node (node (lf 1677893651) (lf 963870386754863158) (lf 1677893651) (lf 1677893651)) (node (lf 581699) (lf 7600959364060951412764) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 909832138022010900) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 1099008059235991588) (lf 3424537) (lf 3424537))) (node (node (lf 14698373275) (lf 1008919577168183374) (lf 14698373275) (lf 14698373275)) (node (lf 99740291233317385788735498) (lf 1135020364117164078) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484325) (lf 129755190755432) (lf 16980484325) (lf 16980484325)) (node (lf 3342663) (lf 1062947375842918450) (lf 3342663) (lf 3342663))) (node (node (lf 160531180961796) (lf 1008906378532012048) (lf 160531180961796) (lf 160531180961796)) (node (lf 5570600981) (lf 918834384642506806) (lf 5570600981) (lf 5570600981)) (node (lf 16577880279) (lf 851976) (lf 16577880279) (lf 16577880279)) (node (lf 3383707) (lf 134154512400466) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 10939121680) (lf 1138821) (lf 1138821)) (node (lf 1548459) (lf 1135043453861691408) (lf 1548459) (lf 1548459)) (node (lf 135804250415315) (lf 8265060181606887161914) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956283609) (lf 1062926485121433612) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 42333143965709) (lf 1135014318951071772) (lf 42333143965709) (lf 42333143965709)) (node (lf 67623924883483) (lf 9298122867041077215256) (lf 67623924883483) (lf 67623924883483)) (node (lf 6107537437) (lf 1117012562409291866) (lf 6107537437) (lf 6107537437)) (node (lf 1958079) (lf 909808495569223700) (lf 1958079) (lf 1958079))) (node (node (lf 5838921751) (lf 1135014320964337722) (lf 5838921751) (lf 5838921751)) (node (lf 56630687948871) (lf 9298122869240100470812) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 846770194809847850) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 14496235558) (lf 3326247) (lf 3326247))) (node (node (lf 846764701413179532) (lf 1135030262339436640) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5167947789) (lf 102266661896250) (lf 5167947789) (lf 5167947789)) (node (lf 7852679251) (lf 1098959680723648520) (lf 7852679251) (lf 7852679251)) (node (lf 3342685) (lf 8707836083671761879100) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1409359877) (lf 136350381572112) (lf 1409359877) (lf 1409359877)) (node (lf 11289668611578869858322) (lf 83567179055128) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 66526963769431) (lf 112157702848576) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599003) (lf 7969876222341210996748) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154255887) (lf 136350381572142) (lf 3154255887) (lf 3154255887)) (node (lf 1423172670715281436) (lf 98966516006940) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 778319) (lf 111063492804616) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 846770192460890148) (lf 3162371) (lf 3162371))) (node (node (lf 84628054144109948558278664) (lf 7516741696) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8486430125394151096454) (lf 138550545711150) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255283307) (lf 14966882372) (lf 8255283307) (lf 8255283307)) (node (lf 3359031) (lf 7305793452179133595690) (lf 3359031) (lf 3359031))) (node (node (lf 1564827) (lf 1008889885857349648) (lf 1564827) (lf 1564827)) (node (lf 131405532717255) (lf 1008916279774150728) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867123) (lf 1062942977795899400) (lf 68727597867123) (lf 68727597867123)) (node (lf 3342697) (lf 945863680867319876) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4765048839) (lf 963877532842246168) (lf 4765048839) (lf 4765048839)) (node (lf 16443154611) (lf 1116991673835913240) (lf 16443154611) (lf 16443154611)) (node (lf 136904298930391) (lf 9150503904843137646664) (lf 136904298930391) (lf 136904298930391)) (node (lf 114852675792889672658419772) (lf 1098955282677825548) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5570453523) (lf 123158390014048) (lf 5570453523) (lf 5570453523)) (node (lf 516155) (lf 8264979100320919928860) (lf 516155) (lf 516155)) (node (lf 942183) (lf 9396019212) (lf 942183) (lf 942183)) (node (lf 3195149) (lf 13288128548) (lf 3195149) (lf 3195149))) (node (node (lf 3959644179) (lf 927853686511222860) (lf 3959644179) (lf 3959644179)) (node (lf 118760746303684) (lf 123151745286190) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129722712141) (lf 14496235583) (lf 62129722712141) (lf 62129722712141)) (node (lf 3522881) (lf 1062942977796407338) (lf 3522881) (lf 3522881))) (node (node (lf 6510092321) (lf 138546786975760) (lf 6510092321) (lf 6510092321)) (node (lf 981902380672499858) (lf 1008926175378800730) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 945863679390810120) (lf 2023543) (lf 2023543)) (node (lf 3252619) (lf 115462277578826) (lf 3252619) (lf 3252619)))) (node (node (node (lf 5033287691) (lf 107212853215260) (lf 5033287691) (lf 5033287691)) (node (lf 1107989974220161174) (lf 7527172385566955733016) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6107521051) (lf 9298140910026889052236) (lf 6107521051) (lf 6107521051)) (node (lf 1007735) (lf 93468420816916) (lf 1007735) (lf 1007735))) (node (node (lf 99516339626131) (lf 107214866481210) (lf 99516339626131) (lf 99516339626131)) (node (lf 1630403) (lf 900805694897848348) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1062954525352886292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 846774590507466790) (lf 3490077) (lf 3490077))) (node (node (lf 1946329101) (lf 981902379597906006) (lf 1946329101) (lf 1946329101)) (node (lf 129207314784459) (lf 1117015860944044078) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 846753699786227720) (lf 1957999) (lf 1957999)) (node (lf 3293515) (lf 7969876248729490063420) (lf 3293515) (lf 3293515))) (node (node (lf 1315106069256880132) (lf 112155286831120) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 729109) (lf 9298059833138968330294) (lf 729109) (lf 729109)) (node (lf 16577650871) (lf 1098993765584617480) (lf 16577650871) (lf 16577650871)) (node (lf 3539327) (lf 15838576744) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138823) (lf 102265520603152) (lf 1138823) (lf 1138823)) (node (lf 1941693) (lf 6862891440528599253016) (lf 1941693) (lf 1941693)) (node (lf 118211661586583) (lf 9298167921729048674362) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284696) (lf 1098955282677284876) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 9887797112474035109892) (lf 102265520603182) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 102816351084699) (lf 1116976278525575192) (lf 102816351084699) (lf 102816351084699)) (node (lf 794653) (lf 1135043453861691504) (lf 794653) (lf 794653)) (node (lf 8658067569) (lf 129752305074196) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429659287) (lf 112161125400640) (lf 14429659287) (lf 14429659287)) (node (lf 98531217821732469624815622) (lf 9150593952646429409308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 882810542271004722) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 1098993765584617510) (lf 3309867) (lf 3309867))) (node (node (lf 221207) (lf 138551552344176) (lf 221207) (lf 221207)) (node (lf 112713566560397) (lf 112162266251328) (lf 112713566560397) (lf 112713566560397)) (node (lf 7718199347) (lf 108856349065224) (lf 7718199347) (lf 7718199347)) (node (lf 3473761) (lf 9003074060844199149628) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2483134469) (lf 107214464548888) (lf 2483134469) (lf 2483134469)) (node (lf 102816619602099) (lf 1008889885857529880) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526426882073) (lf 1008923970718318656) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250203) (lf 7969885229540465754124) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301985295) (lf 102266661527610) (lf 5301985295) (lf 5301985295)) (node (lf 12685107381) (lf 963869286773473308) (lf 12685107381) (lf 12685107381)) (node (lf 1827023) (lf 6980100104) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 12616957988) (lf 3227907) (lf 3227907))) (node (node (lf 10330573015638421438472) (lf 138549404860480) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 48933166964805) (lf 963870381587218478) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181262891) (lf 909835982755938374) (lf 7181262891) (lf 7181262891)) (node (lf 3522871) (lf 891806191687614506) (lf 3522871) (lf 3522871))) (node (node (lf 1564815) (lf 98966515712016) (lf 1564815) (lf 1564815)) (node (lf 1071978770998051014) (lf 963882482523619404) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936103172250681444) (lf 972875381952888840) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3260781) (lf 8707836088069808390212) (lf 3260781) (lf 3260781)))) (node (node (node (lf 13745036271623) (lf 1116976278525206552) (lf 13745036271623) (lf 13745036271623)) (node (lf 16443220149) (lf 7527091320773662916632) (lf 16443220149) (lf 16443220149)) (node (lf 136903762043033) (lf 9298122893429356281928) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304224719037) (lf 945837291111481364) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14161191059) (lf 138550546030716) (lf 14161191059) (lf 14161191059)) (node (lf 1564855) (lf 918820090991345692) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 1062954524816015372) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 14496235556) (lf 3375377) (lf 3375377))) (node (node (lf 10537361555) (lf 1008918477656555596) (lf 10537361555) (lf 10537361555)) (node (lf 14497161412) (lf 918844280247222318) (lf 14497161412) (lf 14497161412)) (node (lf 13429788193594314408036) (lf 1564776) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227973) (lf 8707709977384637136946) (lf 3227973) (lf 3227973))) (node (node (lf 123156108116120) (lf 112162266251280) (lf 123156108116120) (lf 123156108116120)) (node (lf 729171) (lf 1117015864970772576) (lf 729171) (lf 729171)) (node (lf 7986896983) (lf 13288128520) (lf 7986896983) (lf 7986896983)) (node (lf 3473785) (lf 134153975529546) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9597722763) (lf 918820090991370268) (lf 9597722763) (lf 9597722763)) (node (lf 2039991) (lf 900803495874592792) (lf 2039991) (lf 2039991)) (node (lf 999919527894007962) (lf 1135019264605814860) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 115457138689183988937637950) (lf 103364025614356) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6641530511650192507012) (lf 918841538850160698) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 5167980613) (lf 7896125283639350624284) (lf 5167980613) (lf 5167980613)) (node (lf 7047258181) (lf 105015977410596) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 12616957990) (lf 3490079) (lf 3490079))) (node (node (lf 86322065875085) (lf 117660831318102) (lf 86322065875085) (lf 86322065875085)) (node (lf 8043708269824413548682) (lf 1135043453861691438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449731119) (lf 972854491231649800) (lf 7449731119) (lf 7449731119)) (node (lf 3490127) (lf 7969885255928744820796) (lf 3490127) (lf 3490127))) (node (node (lf 10847144907794593103878) (lf 138546787123216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 958533) (lf 963870383332311094) (lf 958533) (lf 958533)) (node (lf 70926621122665) (lf 129749620686856) (lf 70926621122665) (lf 70926621122665)) (node (lf 10939293742) (lf 9002984000946279481426) (lf 10939293742) (lf 10939293742)))))) (node (node (node (node (node (lf 548869) (lf 10939662403) (lf 9003074076237361938520) (lf 548869)) (node (lf 10994520702000933650442) (lf 1008918473160097808) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48934106587207) (lf 927843783054721082) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872528070710259515480) (lf 81373255860236) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 11476885643) (lf 981874339434151964) (lf 11476885643) (lf 11476885643)) (node (lf 1531963) (lf 8265060162915189489688) (lf 1531963) (lf 1531963)) (node (lf 6510305357) (lf 9298140915524447191126) (lf 6510305357) (lf 6510305357)) (node (lf 2105535) (lf 107762072190996) (lf 2105535) (lf 2105535))) (node (node (lf 810733705035423876) (lf 981891933633462330) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1026932878649893058) (lf 9298077833243826683932) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564549) (lf 1564708) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 945863679390810150) (lf 3260709) (lf 3260709))) (node (node (lf 103914654638221) (lf 119859854573658) (lf 103914654638221) (lf 103914654638221)) (node (lf 5167996997) (lf 1135007173736103990) (lf 5167996997) (lf 5167996997)) (node (lf 70926084186217) (lf 882786895388639240) (lf 70926084186217) (lf 70926084186217)) (node (lf 3473751) (lf 12617318460) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1335435) (lf 112161125400592) (lf 1335435) (lf 1335435)) (node (lf 61026049810447) (lf 8043483061248158040088) (lf 61026049810447) (lf 61026049810447)) (node (lf 9076798001593970114710) (lf 109958679560256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 7231970430594467725324) (lf 8389615675) (lf 8389615675))) (node (node (lf 112710479093893) (lf 109964249595950) (lf 112710479093893) (lf 112710479093893)) (node (lf 9224227824150619963546) (lf 85766202310684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 630813) (lf 1564767) (lf 630813) (lf 630813)) (node (lf 8657969249) (lf 972858890352525332) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429905047) (lf 117658683621440) (lf 14429905047) (lf 14429905047)) (node (lf 118210990497927) (lf 102266661453870) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642341) (lf 891816086688284732) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 6936777505910978658346) (lf 3457327) (lf 3457327))) (node (node (lf 1319067) (lf 98966247243792) (lf 1319067) (lf 1319067)) (node (lf 1062962225558880396) (lf 12080513088) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880275) (lf 846770192460890120) (lf 16577880275) (lf 16577880275)) (node (lf 3195235) (lf 111063828348996) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10000375941) (lf 900827138058944536) (lf 10000375941) (lf 10000375941)) (node (lf 6863008549520194945170) (lf 98966247571480) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5973286937) (lf 1117015860944044096) (lf 5973286937) (lf 5973286937)) (node (lf 68727732019261) (lf 118756651761676) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1224996691971784716) (lf 109963242963011) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12685058205) (lf 1135006072613863452) (lf 12685058205) (lf 12685058205)) (node (lf 123709958062240) (lf 860285394758287372) (lf 123709958062240) (lf 123709958062240)) (node (lf 3350935) (lf 891820483057057828) (lf 3350935) (lf 3350935))) (node (node (lf 119307817394325) (lf 1008916280780783688) (lf 119307817394325) (lf 119307817394325)) (node (lf 57729259986953) (lf 918836583665713198) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 945866985240674378) (lf 16040943787) (lf 16040943787)) (node (lf 3277117) (lf 9002920928561263624234) (lf 3277117) (lf 3277117))) (node (node (lf 4362346525) (lf 1116978477548142608) (lf 4362346525) (lf 4362346525)) (node (lf 6107619411) (lf 1135019268364009548) (lf 6107619411) (lf 6107619411)) (node (lf 139104664461493) (lf 12616957960) (lf 139104664461493) (lf 139104664461493)) (node (lf 3441009) (lf 111063962566726) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9740205138888510980100) (lf 98966986522652) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30239992635415) (lf 900803493190172696) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454570696) (lf 9298167929425630068808) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1153060609606910140) (lf 882786895388786708) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14161436819) (lf 918834390481076278) (lf 14161436819) (lf 14161436819)) (node (lf 1441222253865320480) (lf 1116978477548437532) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1925351) (lf 860290892853379092) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 1098993765584617508) (lf 3277077) (lf 3277077))) (node (node (lf 14698111123) (lf 1135019267223158860) (lf 14698111123) (lf 14698111123)) (node (lf 99739700883462732043010058) (lf 1117004865827602478) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980484331) (lf 15839518828) (lf 16980484331) (lf 16980484331)) (node (lf 3227975) (lf 129754318340146) (lf 3227975) (lf 3227975))) (node (node (lf 417827) (lf 136351522422800) (lf 417827) (lf 417827)) (node (lf 958547) (lf 837769590544482358) (lf 958547) (lf 958547)) (node (lf 16712130791) (lf 1098989367538040840) (lf 16712130791) (lf 16712130791)) (node (lf 3416479) (lf 118761349382226) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 83567380201488) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 1117015860944044048) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038939215151126) (lf 7527172404258653405242) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554777) (lf 882782497342259212) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15944059559947) (lf 89620667564060) (lf 15944059559947) (lf 15944059559947)) (node (lf 67624059232299) (lf 8265105198911463276568) (lf 67624059232299) (lf 67624059232299)) (node (lf 1024091) (lf 9298276023513268551766) (lf 1024091) (lf 1024091)) (node (lf 2056383) (lf 9002893894868871446548) (lf 2056383) (lf 2056383))) (node (node (lf 3691192343) (lf 107214866874426) (lf 3691192343) (lf 3691192343)) (node (lf 1026932878448541828) (lf 9298086840443081441308) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676933) (lf 134153237332004) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 13288128550) (lf 3211559) (lf 3211559))) (node (node (lf 846764701413228692) (lf 123156241973344) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5167996941) (lf 963872586918969402) (lf 5167996941) (lf 5167996941)) (node (lf 1657395039200723048) (lf 972858889278226440) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3178845) (lf 945859282820808764) (lf 3178845) (lf 3178845)))) (node (node (node (lf 7158066364012550996100) (lf 119857706909712) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32439284424723) (lf 9297861658262689251352) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120901719) (lf 963882476215304256) (lf 8120901719) (lf 8120901719)) (node (lf 8255135803) (lf 7305793435686459179020) (lf 8255135803) (lf 8255135803))) (node (node (lf 1171471) (lf 119857706909742) (lf 1171471) (lf 1171471)) (node (lf 68723839311931) (lf 1116978477548290076) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 12818087944) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 1098959680724336660) (lf 17249050849) (lf 17249050849))) (node (node (lf 48929945346057) (lf 123156241842240) (lf 48929945346057) (lf 48929945346057)) (node (lf 127008023044231) (lf 117659824472110) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282196222757368004680) (lf 105015977771068) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195187) (lf 103365502009386) (lf 3195187) (lf 3195187))) (node (node (lf 1826977) (lf 927825091356721168) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 927851486481334344) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 11408850952) (lf 16309182643) (lf 16309182643)) (node (lf 3178857) (lf 129755526299716) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2617319431) (lf 918841536568459288) (lf 2617319431) (lf 2617319431)) (node (lf 8929061901273685835922) (lf 963869286505037848) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769369) (lf 7896125307828606435400) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329366077) (lf 972854492306014220) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3422724115) (lf 119858848358490) (lf 3422724115) (lf 3422724115)) (node (lf 1135011022429913244) (lf 9297978754052024352796) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 843877) (lf 909832137485139980) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 107759119400996) (lf 3293449) (lf 3293449))) (node (node (lf 1946378259) (lf 1135017065582231587) (lf 1946378259) (lf 1946378259)) (node (lf 57730333745161) (lf 113254932676654) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 14094426194) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 129753781469226) (lf 3440961) (lf 3440961))) (node (node (lf 6509830169) (lf 119852807602192) (lf 6509830169) (lf 6509830169)) (node (lf 120410953375891) (lf 117659824685142) (lf 120410953375891) (lf 120410953375891)) (node (lf 1117027414004498612) (lf 1098981670956531720) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3539313) (lf 129755660517446) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1812045835) (lf 837759151358033948) (lf 1812045835) (lf 1812045835)) (node (lf 11437512784544503578646) (lf 83570400428056) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454455960) (lf 9150548943038434689100) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1056887) (lf 1062930883167961108) (lf 1056887) (lf 1056887))) (node (node (lf 1946361877) (lf 100066497790006) (lf 1946361877) (lf 1946361877)) (node (lf 614467) (lf 7896107269240841109532) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 12819005460) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 846770192460890150) (lf 3490073) (lf 3490073))) (node (node (lf 1286173) (lf 113260637323342) (lf 1286173) (lf 1286173)) (node (lf 120410416455883) (lf 1135024762163740718) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 134153237332072) (lf 15906676941) (lf 15906676941)) (node (lf 3162443) (lf 7305793462074738245692) (lf 3162443) (lf 3162443))) (node (node (lf 160535408844834) (lf 102258876825616) (lf 160535408844834) (lf 160535408844834)) (node (lf 7852417045) (lf 7527172402059630149686) (lf 7852417045) (lf 7852417045)) (node (lf 16577880247) (lf 15838576648) (lf 16577880247) (lf 16577880247)) (node (lf 3441023) (lf 14496366680) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204357) (lf 12080930832) (lf 1204357) (lf 1204357)) (node (lf 1400973) (lf 702645107840745496) (lf 1400973) (lf 1400973)) (node (lf 119311441748119) (lf 918836586081779770) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249018101) (lf 846753699786440716) (lf 17249018101) (lf 17249018101))) (node (node (lf 81000833945388945089052676) (lf 12080930862) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 94905178124558541550665754) (lf 1008889886931681304) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389353501) (lf 1117015860944175200) (lf 8389353501) (lf 8389353501)) (node (lf 9445859000902036996286) (lf 115458653700116) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10268893331) (lf 109962102112320) (lf 10268893331) (lf 10268893331)) (node (lf 98531217821735768226848834) (lf 8265123215508996046876) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 882810541734133802) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 852006) (lf 3162411) (lf 3162411))) (node (node (lf 270363) (lf 1135030264486920288) (lf 270363) (lf 270363)) (node (lf 59928551661581) (lf 1116994974249844794) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 2550431752) (lf 7852679219) (lf 7852679219)) (node (lf 3318163) (lf 9002983988851651575868) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 138549404860432) (lf 2483101701) (lf 2483101701)) (node (lf 11289920813158002606098) (lf 918817891967942680) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332287348761) (lf 1117004865827602496) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980598971) (lf 882782499758440460) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301739535) (lf 138549404860462) (lf 5301739535) (lf 5301739535)) (node (lf 1423205656265465914) (lf 900818891990171676) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1843423) (lf 1564680) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 11408850980) (lf 3187075) (lf 3187075))) (node (node (lf 10330573015638421454868) (lf 13087146048) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 8486466154191170060422) (lf 100059853537326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 107764958167108) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 7453367404769078444074) (lf 3424567) (lf 3424567))) (node (node (lf 1826971) (lf 83570400100368) (lf 1826971) (lf 1826971)) (node (lf 113813078204559) (lf 109963243290696) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131123) (lf 846774590507466760) (lf 8121131123) (lf 8121131123)) (node (lf 3178861) (lf 8707809066472044118084) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355835527) (lf 1008895936929988632) (lf 13355835527) (lf 13355835527)) (node (lf 134702859460787) (lf 1135006072345427992) (lf 134702859460787) (lf 134702859460787)) (node (lf 123709622509721) (lf 9298077857433082495048) (lf 123709622509721) (lf 123709622509721)) (node (lf 139105067245805) (lf 846758097832935444) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10134659219) (lf 12080930928) (lf 10134659219) (lf 10134659219)) (node (lf 516151) (lf 837755300114546716) (lf 516151) (lf 516151)) (node (lf 942187) (lf 14966423564) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 108858631045156) (lf 3244301) (lf 3244301))) (node (node (lf 3959644171) (lf 963882481382768716) (lf 3959644171) (lf 3959644171)) (node (lf 13490503876) (lf 7516717102) (lf 13490503876) (lf 13490503876)) (node (lf 68727060930661) (lf 14497079384) (lf 68727060930661) (lf 68727060930661)) (node (lf 3547567) (lf 9003074050948594499626) (lf 3547567) (lf 3547567))) (node (node (lf 10805813401) (lf 102266661453840) (lf 10805813401) (lf 10805813401)) (node (lf 1089988771729391762) (lf 1117012566435889242) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147507) (lf 972885277557686280) (lf 8121147507) (lf 8121147507)) (node (lf 3375481) (lf 118760812511306) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2885902347) (lf 900827138327379996) (lf 2885902347) (lf 2885902347)) (node (lf 1499317) (lf 7896107267041817853976) (lf 1499317) (lf 1499317)) (node (lf 104576584825607806998102042) (lf 1008918474234003532) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007727) (lf 6936777493816350752788) (lf 1007727) (lf 1007727))) (node (node (lf 86321931657349) (lf 900822190994817082) (lf 86321931657349) (lf 86321931657349)) (node (lf 1663171) (lf 9150485866255372320796) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 105014769303588) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 882808885621522470) (lf 3359007) (lf 3359007))) (node (node (lf 4093878293) (lf 1008923975214694486) (lf 4093878293) (lf 4093878293)) (node (lf 120410282221707) (lf 1135030259721961518) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211023) (lf 882782497342062600) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 882808888037507132) (lf 3342667) (lf 3342667))) (node (node (lf 30239724199943) (lf 123151745286160) (lf 30239724199943) (lf 30239724199943)) (node (lf 7852466245) (lf 7896125297933001785398) (lf 7852466245) (lf 7852466245)) (node (lf 9150697582724241866934) (lf 118754235842568) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 10939293712) (lf 16375513192) (lf 10939293712) (lf 10939293712))))) (node (node (node (node (lf 1204359) (lf 107214866432016) (lf 1204359) (lf 1204359)) (node (lf 1941645) (lf 702645109048705048) (lf 1941645) (lf 1941645)) (node (lf 9076798002144061571270) (lf 1135009369001164858) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 93467883945996) (lf 2056315) (lf 2056315))) (node (node (lf 9887797112474236461060) (lf 107214866432046) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 138001260109995) (lf 1134990677303492632) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389402701) (lf 105013293342740) (lf 8389402701) (lf 8389402701)) (node (lf 8658067521) (lf 134150351650836) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282159251) (lf 112155286855744) (lf 12282159251) (lf 12282159251)) (node (lf 118211393167559) (lf 9298167905236374257692) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911047) (lf 891810589130145842) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 118754235842598) (lf 3326251) (lf 3326251))) (node (node (lf 221199) (lf 1135043456478969976) (lf 221199) (lf 221199)) (node (lf 130305886871693) (lf 113261777895488) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 294920) (lf 16577896691) (lf 16577896691)) (node (lf 3490145) (lf 108864805060676) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 819744752580083736) (lf 4630618117) (lf 4630618117)) (node (lf 102816485367955) (lf 83570400280600) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510288969) (lf 1117010363385823296) (lf 6510288969) (lf 6510288969)) (node (lf 16846250171) (lf 891789699013197836) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892706443) (lf 12080119843) (lf 13892706443) (lf 13892706443)) (node (lf 103916399665309) (lf 981883685282988060) (lf 103916399665309) (lf 103916399665309)) (node (lf 1843297) (lf 129755190755336) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 972880879511109668) (lf 3285391) (lf 3285391))) (node (node (lf 10268893333) (lf 138551552344128) (lf 10268893333) (lf 10268893333)) (node (lf 57729259987013) (lf 981884780365135918) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 13289119814) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 111062083518506) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627507527822) (lf 837755296490422288) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 999912930287337614) (lf 981896881033134156) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028083) (lf 97863514603528) (lf 139104933028083) (lf 139104933028083)) (node (lf 3309933) (lf 9002983993249698086980) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13745036271621) (lf 1116999920173121560) (lf 13745036271621) (lf 13745036271621)) (node (lf 16443154581) (lf 819738702581776408) (lf 16443154581) (lf 16443154581)) (node (lf 136904298930377) (lf 981894677446475848) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104664527037) (lf 81370840072212) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12013723795) (lf 837769597188259894) (lf 12013723795) (lf 12013723795)) (node (lf 1441187619047702560) (lf 927827290380304412) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1925349) (lf 1062972117002059788) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 852004) (lf 3440913) (lf 3440913))) (node (node (lf 10537361547) (lf 1008918479804039244) (lf 10537361547) (lf 10537361547)) (node (lf 1663051) (lf 1008916274136809518) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144652) (lf 852063) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3293509) (lf 107764085456946) (lf 3293509) (lf 3293509))) (node (node (lf 1335331) (lf 117659824472080) (lf 1335331) (lf 1335331)) (node (lf 5973368901) (lf 1135030263480287328) (lf 5973368901) (lf 5973368901)) (node (lf 7986896951) (lf 972886377069330440) (lf 7986896951) (lf 7986896951)) (node (lf 3506553) (lf 972888577166475338) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10403029131) (lf 918841536836894748) (lf 10403029131) (lf 10403029131)) (node (lf 1482905) (lf 9150485864056349065240) (lf 1482905) (lf 1482905)) (node (lf 1126021967331868826) (lf 9298276018015710412876) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105595) (lf 7969840197942238478356) (lf 2105595) (lf 2105595))) (node (node (lf 702645114753925252) (lf 927843788759089210) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 97926681079912863791333380) (lf 8043699236229295472668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 103360468844580) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 945859281344233510) (lf 3522847) (lf 3522847))) (node (node (lf 103914386186389) (lf 1117010368419266646) (lf 103914386186389) (lf 103914386186389)) (node (lf 8634004080183119200394) (lf 837769598329110582) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 76972793364488) (lf 16040943823) (lf 16040943823)) (node (lf 3539279) (lf 891816087292264508) (lf 3539279) (lf 3539279))) (node (node (lf 10847144912192639614982) (lf 918844280247222288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565269) (lf 1135007169977909302) (lf 565269) (lf 565269)) (node (lf 66528306077785) (lf 134148204068872) (lf 66528306077785) (lf 66528306077785)) (node (lf 112163272884259) (lf 1098993765584797778) (lf 112163272884259) (lf 112163272884259)))))))
set_option maxRecDepth 524288 in
private def p28878 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12e423d430785e60c1a1c1c2f707050df617b837c86f70bdc1bd45d383d6174a1dfc4bd077d0ef625e83bc878712f41e1427585ba09d21e9c2f907a50aa616d82a885470b6c15142a185b60a82123c1eb048d092e0f5824a87b70be41ed43d585f20f5219bc2f5066d109e25d8426884b12ec21244238976108a127c1eb049d09260f58248849b07ac126421383d2084a19cc2f506710cd617a833486630bd4198433385ea0cca1bfc2f706fd0e0617b838087b30be41ec441f8976107a210c4bb0841120e25c848288ff12e423f447d897211f2240c4b90901405617b9014898f12dc26344c5896e1312265c4b7099542ce17c90b28e2f12ec38b4f21809640d2786c1371ce31e6c376c7db0dd939b67368e711e420fe478650c988c23c7624d8bdc8f131e843c447378fb61cda735ce6b1e393c260b581069d4307ac31b8631049d3a2e74583e107f60fdc7444e8b9d420fbc1f58e8a9d433a842018fb29e0f18d433243d785f20f5a736cf071e12100c7364f0787f60fdc7334e6ba19239ac2018f06a1930fbc1f58e66a18f100c1f78fb4a18b18dc15150c3a15a3b2c1f48e58898312bc26050c1889211042178a8e9b231e6c3ecc7db0fb135d66e68d7f02e636426b8cd7502ee05e46b84d759b0a05d46ba4e8f9d1e3efc1f18fb8a17f1a04344866087af16bc1eb50bd897617c419284249e3b39c478e83ed1e1942ee7428f9107da3de21ebc0e707ad42e617b854d09e9132625b846103b61abc26442a585b60a9238fc7490e3d42de06e83d8a16b12ec25b846aa16712e425d83d2846f079c11b50b185f203741eb50af8c6e0a92856c3ff07ca397260ccc37160a0ab460c505185f20f5a3d9c7b30d9f1e5c3674721a0a21c82855c0b504551b1e28d859904d2136c0ff86c70f590a9e16d82a6a1530b6c31b82a6a14f05840c850a589fa14ba851c1e500e208327e9cfd31f760d1c7d14fd3869a0d047e950a1823a108a81dc2ef0a7a40ec38d509f834e06c40a5475f85b616842d282a28e37079403d820c8e231e5c3af46e98f2e1ba2370c1d30d4e12bc2bc82d9016a0a1c3cc879d0fda1f2c37b87210fd61b843e4909d0456031c064858d0b1e080428c804f00e200cc29c84f9041a1c7438d87970faa1b043d487110022136c0ff81130bbe069433e814d0c3e0a9a84ec57905b202d411442e38d3e0b8a84dc5010c9e158a84cd0450e01425e84186ad0d2d1cb63f1872ca12b42547d785071ff1425628085031f61424e27a85bf0ae509be16b826ea1231b2c3ad506f85a641ba847c03905fd3ca60f281e71e5142361c98faaa117020c1be508982c6057c1be50878e9642163f68720a10718cc31884f4a10315142c1507f81060dfa83dd07f1f5e41ec7d3507fa0fe0e2c1c48e4aa0ff3f6c1cb8e40a0fb18d4333507b87220e24718507981060e0283bc2cd0cd141d66e98def072e35ea839d0731f5e0e54725507387260e6471850718ea61e7e3d0879ea0df0754173506d8c5e056414b506b89720b6c3208696832b167c27a85e70b9d064e0c981a70329411e26d90470ac507ce27f81f2a0d3147402a831ca0cf07c4832c0670fcb1c0c365c7e50d95418e0f0870103e541860f8905f8ac241763dd8704a0b71e0c3f686eaa0b319341cc8562a0af1d8c3ac50478f6e1f8c3d241ef83c207ba821c1e1007a07d281fc2ff0ac61d743ddc7d50f751b0e3af86c320671c240f8501982ea02723b7c76f0fc61c023bac5ad0c8209323b2c50903e91c5e2fa812708451b9e38386bb8f861b9a35bc60b0acb1bbc3d087de820f18d423f4101820e005c08044cd896e133226ac2f709a915862b284d10ac119ae29b838d0ac513562a6808906fd0c3e31f82a28613134c296400781b2035c0df4005800a40cc81f803720920bcc018830f006e143c7704005816a018405b90330cd640fc01b800700060c241c2839d1db214dc1b487750d861c74002872e86130bcc01890470e5e086c0028ebd0e2e1c6435b86bb09aa1d9476e90431daa0d4418447d185e60c2226ac7d10f5e13e432785ff0a5e13542de466b806e3b7a334c6690cfe19aa38ac1eb04b240621e0c4bd07811b1e3638714a0ab1c4c3b5c7970ed540e681c8716a0a719f42c787eb20a31fb43e2504f8fc61dba826c2f3061d1d8e35b8762a0971d8c3f187aea0930e84770504780623b8c81ac2f3206941163f187168ee341043b8503d8a7240f2002c005000614e41054781823a06fa35fc6bf0f01410e00380010a2e0c6a3d8c6bb0f61410635d87648e5f085c75b430d85e60c32387c70f0fca1cba81fc039006e3b2281ec7b70ac540ee1b4902f0e3940e63f187b6a06f1f9438750358a220c3a819c03700663842818c0db020940be3618774a05b1c3c3f28718a0571a84303470d8fc61c32398c73120531f5438d50278a3214ba812c0dd0209408e3ce90218f961b82091c121024a00ba08fc123023e00ba08bc119022e00ba80fc63502c611fa80ec0b501910b9616982e48ba7094c06d824a8b9b174c27085cca037110c220842b1525406606d85a50495405e0d481b1032140560af81630701404e0d581b30321377e19f834d0692377a0f8c1e103e140461e38958a0170124805500f808e0412700d00d201e00cc01b8e00a01f40346c1803d1ae1403601a803b008235ca805c39d061d) (q (ReplayFast.packedGroup 6 0x126c89e8bdca2931f3c8a3c75505cd44f60ec80610322058c2478bd6958b2f84562913ca28b02dc0634ac597521aa404689e7158a07145998a55228740843a882e6a27b2f845d486a9227a2f14562806113ce02540e28b3314aa2ee436e85512283421484e913f8402088289ed13d17ca2b142b88061227e12745ee513f8d5e19a41d686670a2218c42e7513d89522b1289dc55b177144e63c18799098144de0ae815f005d44d6087813aa2670ecc1a1858ea263168c858512fa0421be2896c7c50b1944ae0b090a8a25314442e751278d021a2433351258db61f02891c2130441448635786370ccd447e2f68696a23b0d8488dc57d076116a62d48696a23315f411451178a5e44563d88702a1931d4c3cf84c0a05f40bc37d5063807e027278ec63f054d2f4635a9062977302d42bc87f4972f0acc1714a55816a031a46dc51106191e0625d878089b703dc079802e80c3136c1668061178a12945f240619e3a136c03088d98d5e43c2030c9e700c207445d446d580c60322030cbe117ca1a741c284db02de0aac5d490e30ea61d2c3a886e3210a1f0c0308a55166615e487e8757213a1e842c6858f00be018c03885570a32027429787b10da9018626d8f1d03b22f845f2869d05562ea487184c70ea21f0c3a590850ea61b8c1608b970c4e0b4c1c2816f11b62364864845717722f442598b330af243f43ab909d0f4216343d3806100e2081428d85570bba027436d86fc9e3b136c1668f1ca1eb058c8745067a0ce163278ecf1d17c939c62608e710275136e5f089e7158a136c2538bc489b743d45ee84db0d5e2b145d486a9055643943a986e30ea21f0c26581db14aa0e143a590850c860b0c5cb8b330af243dc3ab909d0f42163c03182050a3213e42b1852f0f621ee287acbe121ea279a889c35f076143d656286a70942072425782ab175243943a9879f0982136c3218ac505560b0c5cb90f51665444602487d0a21f1bb436f510d8e161d82885d0230981442684286dca20f076c2665105817a0eca87ad0e50ea21f0c3a590850ea61b8c3548151038e0b4c05a8579045208ac87b90fd0eae1b142c782050126013c09784f9069e158c03486d10f81136e5f28ac517520b3c4f38b3317c20a1c1558579016a43943a59085045608a43a887c30ea61b8c0e3869f05a6236c46c90f521fa163c3ab85530aae428c28c804f0e32411481490370e02136c0ff81ef0c42177c68487a689071904241510381de04da880c5e3022a104286dc57721b543fe05b83b3068e163a87ec0b521f143ee02380aca1f30b9487080c6a1ef15e487ad0e521261632879c50f060d43c60ec84caa1df058c24050ed8aee0ec2875c3ef1f5143a61b78480a1cf14148658671a0ba158a2c8c16d0c8212022c5c5910ce2162a872c1c721c71aa417250e18dc61d4a86fc6ab05c943763cf8728a1b702dc1d850d9843a435e10d83aca1ab408406450d38f86163a868c635090142ae2bb83130765424e3aa87cea11f076c23084cca0cf40fc26050598dde1d4a81fc79f0f991fce3f980c8a077408c064501d8d821bea747c1a50f551fd6063858d0fe71b943e747f1863e10923f7c0b701911fb607385af04991fae009801f02091b8616d86e08fcf143484947e385d640fa363c1e30d8d1f6e01b90668fab3a2c74747cb8a0241623e4c07b20751e8616c90aa85c70b4c171479785d6423a3b2c0410ec91e3628481f083e707840f9423583ce08d20f6c1e103d90b9e16982e684530b64114420983ca0822106c1e50419082e0f2820a86db0bbc1b6475783a2407218bc2ed062d0c76176831c84e30b5c13841ff83c607fa0fec1e303f907ee0f181fa84570b64115436985de0da2103c1e5040d08ee0f3823a8473079c11c42e185a60b8216fc2d305bd0bfe17582fe86330bb418c431b85da0c6a1e5c2f107950ec625a83b08def1d5c37b47558eae1d5239ec7570e791cae3ab872a8de31d5c37846e58eae1b920d2c7a103491bd63d086f48efb1e843be47498f421e32371c7a10dc51bbe3d086ee80231d24008470b8e921c2a36dc7490db51b463a486d08e671d2439946c18f2e1b023c9c7970f251b663cb86d88f871f2c3e4477b8f961dea393c7cb0e4d1e163ed87848e831f9c3a047a78fda1e9a362c7ed0d891e0e3f687828ef31fb43bc473f8fda1cfa39ac7ed0e69056e3e1815a8fa71f0c3e947918f861e423a3c7c30e8d1dce3ea87728e8b1f543a246d78faa1b5a37fc7e30dfd1ad63f186b48cfb1fc433e47ad8fea19f23d5c7f30cf91ea63f7867c8f4f1fac33e44db8f52136a3d2c7a709b51bfe3d284da8dfb1eb426d46fb8f56136a0d2c6fd03491be637d81a48def1bfc0d246f38df20692362c6f70349056e379815a80231b1400846c18d82004235ec6bd00211ae635c80108d6b1ad400850cf875a0e020fac1e10a0207d2866c04b20990a5e16a829685330b5414c4477896211da207c4b3081d10462598410876712d41d9436785de0d9a1b5c2ef06d50d9617783649e1312e478450c585b64312083c4b9020d428625d90a0a17307a485c50af85b642ba85bc2f9216d41be355906e8e3714f438d508985ee4222845c2f7211541e617b9078a1971414821477583d61dd2836c2d520d941fe17b907ea0d30bb4834430f85b60c3a805c2f720150c2e179830a88f7) (ReplayFast.packedGroup 6 0x14648b750a38a2e0d1c29750998a7207c484c90a29a730e5c17f4d2b8bea462a3a2c1f105721d143824d1d858a45da68bc03d006e35da675c20f02d20a82652c0d5047232940f84ce584b245e264fd0370e05082635282e524c6181a0adc15b0412327a664c5090b2e07c411b8ca58e5a1c0264fc21b199108260ad821b04112dfe30c8b2784ba17324ebc38919b922f612e91ce8dfb142c02281f082b7056c695464ba4121eaa11ac50d0ba1056e0ad8cc904130ffc6614207871214dc2b141719a22078c16d81f903ee1bf435a853100d6084a0adcd072492081c675815b249234740678041194a34440f182db05a20b7410b8d17051222f45938b8916fe088c13381f7236a1c0435a89d700ee495a0adcceb00823474652821f1a7214140f887010e121c1c38290450e5a1ba43dd92510e8e033c68882d1051214e40b88239046a0824106864b0c8e16641338225044601dc3d591f3034a070c0ad455d826601a20b8c0cf1a220b4414485390412083411c82b7057208d42ae8225044601dc2cc859b0d5205c41338e8e840f348c022850b03e21c143dd87070e8e1c0439690450e160ffc103821719c9081e1448c9f0412081c26b9267801a08e264fc28905d6087c67a8539193e08340068234993f34440fc826904ce088c1128289193e078c1688539041a1bf403b859b0ca6157415b82b90d52071c747415b85121d1c15a81cd0d3e0b9c3a9874b034a1e9c06980770c4a056a8f9c2db01e20acc8f952658c321732931c7550fc11cce11c87330df94986352925f8c0e451c3f0525d8d4a0b9a92dd24707b1496626f84ed0b912fa65658bed055a2fa292bc1d1225d495638681fca4a70b6c16e85a504aa0922928c2171a2d493e2ad87f4a49b013c034524985b60b74924825322c9492e0e586a1177149266778d3123d20fb46a75247802e00940565205873e4812922c5390f95482e90591d8a3ff47fc3e052438dee1e2c8cb510da21a07ca90cccc52432333a920c5170a5948fe04e91250cd548f638e86d923b1483e020920f195948ee2d19050a473194c9015237808a00e46574d3789da084a680cd3709fe13f46804d379a6e142c68546f38e6e1bca91ac4e70ae548ce1a690a48f0f1dec3c351fda3fa1ed2918c0d50d6948a62869228a45f04448c4922d8aca04da390d1c10e421e82915c54320fd48a62e484ed0ae5489e0288068a44b13b42e551cd82564732911c013003e040a910c65f0ba1487e2aa86fea43b01c404c521ba3fe1bf2361c6c305fd486616d92178a9a02241095215806e07ca8a7d14f0a5d484e88a852ca42314e437f43698a7a0da2907c037006a338a906c0172099482e0ba8ceea22f13fc88b81f2a41312d405e81a4a40f14246b752058a8641e2901c50503e241743355201803a02b28ffc70b03e1157e2af87c123fb1c2c0f751fb80e647e638486d901390c5e28b8316a3ef01ec29e836aa3eb01cc04e51f384fe29828f8c70723df1f4c2de51ed8742413235dc6bb0e0e46d28f5c5a30b9147a616d82dd23cf039c2d7824ea3cb150c2b951e3809241328f0c7bb0ab9477e1d0830aa3bb169412451db855a2e628ecc0710139475e14491d58a72428a8e9c6d70e09474616e8149239f18641424ab3956a2acc1578ac6a39b17e414251cb868e145c028831ca393104c85851c781ba040a8e2c5a3216d470e811919aa38315e42c65197887a465a8dfc2d50c4e1e9a8decb9b055e2e2a8ddc6a921f3074487c51b98eaa1eb28dbc3d1084d16a62d685a8a36b01040f651b38bb210e430151b18af2163a88dc0bd223546be08e814aa2d7074c05b916b098146b61a490a4a35701a48d4c7e503e1469e0b6864108fd4696358919ca347076c8d0c6af0995467e0a88627052d46760ec84cca28b074c8a2519b83a613028ccc5e3022a09c28cbc1110bb2103a8cac70b0df9464e11685b304c546463e1867ca31f110421f8a7ea31b05dc0bc8e08a317049c2134e71839e39c28c4c5d90c0d461e07280e1037d461624f84a1090e2c625fbc10f02222fda8c1c6a3039e113c738518185b605840df517f82c20a9a1bac16306ea120289ac063226906160c28006a2fb012c081474d85321d34172517b85321d363a0874c97c32f8417f512b858a44aa86fc1d521bd42be0b090aea2f316942e7517783b2429a8bac1d1213a1aa4842874b05cd45ce0e2869d012a44ea896c7a7225945c608a85e3034a1cec137512fa25e031a8b7c04f03fd45b6031813aa2d70ec48b4c77b0f39459e05582c1214d459606d8246a2c7049c2125161823a10928afc2f905ee11f28aec161031d456e1bb816b090144ce2bb86dd0dc61de43e69132a2af0dbc8ab5159822a178c74751578cfe1a0c24081b3078145560a48100a2a7013c28c901ca2a306cc240514f8f621e928a6c3b30762145c817836aa297055414b513d8db61d82874c20d009e2f96360871c97c314bc3adc7b10eb52f763478666978b1bb43a782e6975318d48744b3382c60642562c4df09da173a4f3c45307a5162e3e1858a80c3279c5f28061158a23645ee80ab09322f124f3cbe117521a7c562806101562f1404689e703a244ec5994bd783ae0642030cac5227a01845e288d909322f72030c8d917ba01842b88669075a14442e786310b46199c342901f090a2f5a89ecbe5158a))) (q (q (ReplayFast.packedGroup 6 0x2e529c6c54506fd4e2e03f807d037d458622d9160a713110c2238c64824f049c9af8274a70f0d346be5385804a03fa98ac1e903d624ac98a88f2a6eb4dd43755383821209d29c0c49f09122efa9bfd2f50c110d861b08fdaa6fb125c618537b8d36070c22480ef0b724dc239dd2e50e761cd437787d7026e100430353798efa1d4a9bbc3cd0b610b8e0e382b305c6498c9b2537582a61b129b9c4e909da160a9b8c10f0bb648b29b7c1a908454db62ec91bea6d7011c07e5369806e419490a52c78b024b1a9b3c24105494d9634d85b90c0d027e294809ea6c7011c07f441f8846107c0928334a6c30be417a841ea6bf07ac17c85af09e94d762218111227246241f78f0c9daf3b5c1a08ece8cdf048c212460d8b46173a304c60d0cde18229a9d35316b54d6e0b183d8a6b3058c0c6533f884a4cfc20f53578362109a9aac0ef15454d4e2dc8b58a6a3044409a522da45a181a9a7c6a309814d367a6834d1e714d2e0938274a6930454207533989024ce29a3c0ef15851b4602891cb0da2019a9a2cd7b1c920d347184e718d4e39c2939c76b24e54d0e1e3840ea6174c2c6318451192d4d062299162a67f04841ec52d7a5ae3ec2738c10f1ce14cf60d882748d97043c97246b98d961ae299dc5d908214ce685b90a0a66f1a9c2605335821e04da999c48d18813f4e39b82709bbf3f4c6ef4ec7869a0d1c76353319b3e3b241a68edea65f145c88b532d863e160a995c6450f4d4ca60b6816507b14c9e1ec8422a64b00dc90a834700a241922b2c13b0aca181a991cc9f03e1495692a8700a64337bc7fa83471f9d4c7e1f58f48a63b0b1433346c3808a1b0a8f0d1e10e0949ce28e9272a63706a42665033868a3f3214dc0e305351dbe01e9033013506663b7836a827b18343ef86ef027304f40cc8138a5331a8c94c53199dba3b241a58d9ea61b4c3454e8443192d4c5e5388443188d4c560b682a8a627498c17246b78bb61adc89a531188be1184142530f974e4be45ed530d8892110454b4ddf9bee377c6eb429b85360932985c44d089e31a28c7c443231d4c2674683fd1d5d4c1e2ed810f1d1d40b635181cf089e13020fed02d03f91dae389876b20d14c161c987e2a6070e441d852f983aa4be2980c45722c14bfe01a8d9a9e1b3c3426052fd86261042314c62906d54bee06d824aa5f31aac86490dea533112c94c84c0a5ef1864237409f8bb6182a04dc09f0006026a848c03900ce1e5e8488796a5374a6c30552f58fb21f1a7b6c2891ed94bce2cb80cf04714bbe2da86fe846f033c11b52d38fae181a8d4c037235146b627e91ac8abf14142af4ca58b3a3292917c43d245d45c62599170a19f151486747e38a061f8a968c5ed25dd429603890a48e4315e43905135839644d287bc6a921ed43f60e890fca59f4b4c96850c181c64b3a80dd0c1203544e621a9138840f140c103520985b2482288ec0bd223929560e88a54a5e3142c97852a3894e4a8a68bc0451a2d46de2f691b6a33f0ac48cf51d184be47425cbc1c7172d2cce0ec8b328ecb07843b2501f8972407a978c04505fd3c3e28b85191e1d4aa627e92a8a5df13cc2788123005e0c9c21252ed800e04121b9c373017e0efa8b1c5f522c54bae2d282550b9d4ba60f092e78d6a1c040f652e58bb609ba971c16308fd4b860ec84c6a5bf15141c152dd8d2a1a4425d8125084a4b6e02b81bea5b310fc2218a809ba3374496c92d3068e3eb296cd2d11ba5374696c92d11ba14b669698f9ea5af3f4419f8ff6a5ab14640fe52d3869a0d047e652d19bda0cfc6ee51a9a3520192967c1b7036a16a41264855839a04da429c85310aa13d2966c1c703a207344d152bf886a4afa965cab501de291a964c2ad1579406e80d8a99203610c464450ff8aee02dc3a987510dc61df43e190ff01914b1e2bf84f4a2af0dbc8ab84cb034e06ac240868b07814b1605b857707654b0e341868b0cc14b06356861ca57f1a8c8c452bd87aa138490642378b2e08da89cc6a3039e44e48cb52bb8a22478a2e5c5a50b954ae68c487830fad4ade3b58708a427484c0f852b58e1a1b22959c25301b64ac60238102a443143491050b58c3242d2368c6d10ed94abe01b804f2355477e287804923bd4ab6024830ca423079427c9210a14b05e404e475b8eb642928d6c349235a1d6c17f52ab809e1f6a954c34d0f2d4a9e28c852ca27b44f417f50b5829242d2885d10b01914a9606d824ca54712dc25c8491093a31c2950c49b17b14a7e144871aa53b169406d825904994a6e3ec87a88637015428e831aa3db012428791eca5333644305405380a61ad294bcbc11572122c5df43a187423c8294ac50f21994a4e00b83d4a52302242a68382a51f1694126528d897212f41be837b002a137c826528b84ea0a12944c0db0205446605e911881a303442ca901ca50f1b5c36652858d5215dc0e89283a1a60b9a81fd03f0b1d4a0604c86d70d7949fe35482e0a1a7434c3a850b38b4642ca93ec0dd07a949ee25c84bd24f3150c1bd52778d5e467293ac64102da0a9a530c2b305622982939c05503f949c611c873123a940ce36c9032a0c31934830526f809649a69348d8aa4db18d423d526b8a860dfa934c3ef1be1495e2a68380a3e7012c28891f2a4a30a0423751f387d20f9c74f51b58a32013c0fe518b8a2e0d1c028831aa2f3) (ReplayFast.packedGroup 6 0x7449e4c6a527920b9a9edc6ab27b550de33c860aa0b703bc218813720b6103a9edc1d527b550d62f385e509e950ce17381a30e9e1bb48b6513583a22f1489a53bf8ace4efaa18c5770b19450e0e89143019150be08885d90d4a0b9c3a786ed0f0a1f6442a919707de181a99dc111087a4ceaa16c453063e0d6a8b6c1cb22d9416682c93e2a8571a9c8cd54298cf2163aa13c5bf258150962f48424a83f0afc8bf537f8d62117c26252f581f6029c0c951b18a860e0a290c5210d2d464684f818c9a3b0ea41d28c8d8a1e0c3262ec461098d2e661f283fd1ffd2e460e8940096df14a49bf938888ef076423b84c6969315e49c444778156076423b86af1a3a0b342b88667032218cc0af912288ef118422b84630156076426586990cfe459c5ca8b9117320aac86c821d07520d7c0308c5d13d211dc5d5874983a20b9223bc7530ea21d243e18b6f08ee2d246089191183d31760b192e3031a42c407b84e106192dbe6468c5d16de464629491b088ef2f643178159078e11da5ccc46300c211845f18bbb16660764265869908ae14a45d58b99166a2f4c5ec82d30af246c425985d90c5e46425cac2c701f2064a5c8c1d922ce118422b846301560e142e69427283e2e540ec84cb0d322e445948ba10b724bd25c8c16f0b72509415582af091e2ccc5c84b9583b2459c0b78385174e2e542dc82af2849507e0ec916709961a645db91bd283e2caaa13c46300c150967268f8b042a08747a88ff91dc600f48659423a3a64762a0fd41f17162ec42bc936d0e954bd6294857925ea46caa10c1d10d5243fc172541f9736276c0e890e2a7131a849c4541d8fb21b7a7c7d143018d37267b98f8f069a3722a0dc04103e21b9e37380f0a7a307449e8541987d23ed2a0bc5a307a55056294860aa81350247e152f5a5ea163aa09c2cd273315c433450c980961f423a6c6a127311d0616486688e471a940ea906f089643220cbc6a90af2065c114819b033e1d320cbc723210a1d043a58299032e438aa08d1192236503e3be8728a5cf076c2318f9f8d62133261dc1e1009e4b9a603c2f51f3d2b7e56f8c07056230ea604c2af16452b5656a8c0895c312742428ae0a80f083ca0353fb8a164fea9e3c1cb278d4e9e35093a6a20b15f488251b78c6a43ba857c121236d0dd631e837498b70b14857473383ce1cca62ccc5918ca10ac62d4f9f8a3e13d262cc44118b1305e61a8c17055a2c0a093c1270e2d0cf619e8f9f06863eb27e6cfab072a391a19ec33d06923f32a06c7d51d160fe41ef8ea4a8170e1c72054099ffe0fb4757540782d24f0a9fbd40727ee398aa03c3eb08063972a02cfe91f920d1c6f44c15855a3052849d09327c5500e9ee86a9039a45229d0cd2b08d54e7e9d0939ea803424c87153ff9af20cfc6bf5093a1264f721b4c07b06d14fb600c93eca7fb0a246524f099e1249aa6fac3fd07ca37d202ac05520391f963f281ec8a0f141c77553fb8a0613f47744fc189fe14142858fc0a7f33b841c48ed89b2b4fe46c38d8d07d636529fcd3f908060fb46fa53f99bb60fbc6ea53f787da3b9a9facecb1cb20fbc76953f3878e03bc74b53f1882637429f7c25f029531662178c58a7db00ac0f580ff04c54fae02791a8a69b11bc233811d084d29ee62c843114f5400662a844118a13fee9a68dae9f8b371c7c3834d1ee13ef61da90809f6f3fec7de8fc507c23eda7fdcffb07be0fdc8004ffba00e0fac7fd4f1180a2013c78853e98b2a16f29dec5af27794f9e0208d86a72b14140f8518f8082480a886c039221a4aa2549ca93231d28a65149394a1a71aa486990e4a7bf4f9c63c53a3839a4f8a98bd31708924f7a9cad3a327294f9e2248a86a7cb30745fc53d18d4a4f44173539da30e0f529ccd3370a5240fa9c4c5290b1d463e9ce84490862316a20fc6910a3e107c9cc485783aa073442b4a99a31e4e2453d844515314f8e35482e6a7c3142c36153df888229b29eec6a90b194f6e864906ea7b30d0471f53d7a712463c53650678d4e419a9eac519222d1626354858927a7424c871525fa75616c260ec6a50bb6497a1aac2f505e60d52514d3a3039a071c5144ad5983a0abc1598ad4983b30741568b1e9843093c1314ad998420abc1598ad898432c941568c20a65b147c99649fd937e27f29e8d2630c114f3e02a81fe93df15c433349c181d204da4dfc9bf13820ac44f753cda17a13d29e5c7270e714df69be8c38937f0abc15989bea793498c8c453bb8ae24eea9e3c1cd038627029e2c53f0ae54f0e15e82a6a783075426053bf8ada13d29dec0e707b14eee34586830592199a9dcc1a709954ede196805aa76b14dc823538988924e229d9cfab1fe20e247eb53b18032009c05653af8646016a900c013240138f671e83471c9d30265718c09056231229d6c2af15a54eae06e80fe95a30abc56853a988260d5a9c7d38f174d1f2614487c8a74f1a8c3528c44a0cb00dc83281eca74b37ac7e583471fdd4e8e0ea81c9039e287a9b6c4b326d94e869d08349069e370a9d0cf77069637329cfcf931eea0d346e5539d94ee10bc53f4a93888e11142168a9298831244620539b9bd63eac1a68feea733147c198539798962b941588c0a97e304440878bf08cdf4d84337539594da070c57153938956125c63850918a0642429c8caa305662cd29c7cac3055a)) (q (ReplayFast.packedGroup 6 0x1aa42bc87a10e421ca41cb86e314a923961aa88e5125a24c4140827f129a0d8442385db039a1a9408782e70e9e1bb43ec88550806181a498c2f31bae0bd47d1892d06aa0a0413f8ecd129a0d844238fbb006e07340f987010ec650bc8e5492d86aa2322494c6b1220d1e5e3cb8068924b14749e749219d560fb47fe48e38d12198a1b0c361127e0bcc17b88e311eb15c41d148e386c224fc936892d091a2482451c429281921d605a884583a6031a37bc08d018d0d861b089310dee21d4a68848912590d8637b887505e60bdc1b0882381560e921b0c3610c862484a4789370d3a228c17982f720f6023489d882286c31bdc43a884512425344496864305ea0bdc17c8937291e156c1b0892528d224a41e38fea908b11dc42281cb10451bde37b81c510451bde47a93b912761a6ca6d94e929da228c16c94dd094624c4a7887ad02a253ac37b94ef1252044408a884504f6238aa78c4b1096a24b48ab8924a9cf0474a7348f585f20bdc47a8483092224b2a77c10905ea0be469594e711c6043c42254db85ee0be431394daa9db228c17a82f70aea15f41de8924a9d7228c05a8822a7734ee42518930a7734ee424b892ca7731ac49dc54e9924224dc45191731045539e17a82f908ae10824a2c2f705f223e42418944a9cb1a848c4486d90da34ac442526d85ee0be493654e38aee419a6c6c4a90936223243bcd8d10ed538608e8420a9bf17a49b054dd85ea0be42ed85d911c634ac494474d88961d32a6dc8f50c4a120c49654d9836206a40c7445d85f210fc2238445085a21644c9845d12f1535e05583aa9b1b20e4179881300c63634a6ac3e907ca361aa69c1db09954ee69dc915e9b1b0bcc17c8d8d07fe3752a68c16322bd533e252848d131944268a291092231533694787ed01c6041a0aec15d01ea063aa65c5ab07a553262dc94c788924dc2a62d111219206328c0c1d72301530e1598ab2a3b7476c559535983ae4d62a60c4a9160152fe7d58ff308063a626a5ce9f07da3fb21c5c3970716352a29fc53f0a821a5a093c3250bea049aa5ec5a30ba14e5e2b7856909e94d1e1638192983f4d1c5294c099ee20e547144ad7a72e302456b82b3183d30261568c08a44b137c91253fb81ea0b1c1314fc1824252f2768c5a307b13b3e7e093fb1da213e4767549da93a3922a5ec5e9084548ae74683fb1f850e7e1cf922aa9771104619549b85ea0c94090842307a213d29a7c0a12709499e06c949aa3e70a24933820ca2d31f448f9830688bb04742f4845d084542ae05b8433215645a4a15478783a64d3a1d8c5d9087a04442bb80b707621e1c207534b8bea4d2a3adc34d0eb64aa291ed23d23a952e6108863f055152de35784cc8793014417887630d6a0f248e554b5a87a0f62a0ac5d908725052379c10f0de61b2a5dcc1c5012a2ee2a59c2ad21c940e62b190390e3552c626f84ed0ba147fe8ff91e4a95f02ac0c8548b80e605e41c7809ca3af522c8eb51138ea61df42bb80b7222602dc3a987510dc61f0c0639431295b02342a883a8a23f12ec88f524f8d3a493a065c4e10ae50316062819b019550a6350874f0ea21f643e194290c1552ae16b810f0ded52a605b91baa2f70ab4872815122f54d9e31d9366a94f137427485d0a94b15e481fc6a7207e50aaa4fd49f1c99528ea1f8bc6909f248448e802e9097213c425802e827304e45e2c1cd1789528627f81eea93f3ec41cb8ff8a93b3eb41cb8ff48a87150c1c0549b8d120a92a4cc689084d525e0f482208a0f13f42835495872e3b82a49cff11fae0e447235491885e112454a548f89de138c2b9548d89ba0cdaa45d0450e02432aa44c03b02e60272a2cc1cd03a226d28f2c5390ac501560f180548d87143c8f244d1873a5162267c50b06961b0a0fed48909a2133c0fe820aa91307c492a870109a64114105511589fe485488a90a2a4ab49540f85071a85641c49f1548782c607640c7548580c604d29bad375026d05aea2d8511098e13140d386b123d611fc33f84c482cf05ac0b3522d81de11249165483823a52060eb814aa8cf11bc235831f28cd51fe9de8716a8fb0d44a375467a8ce0f0a1bcc63909ea0de4240547b82da19041525479835a132a3f8c5e908b21fc2a3bc511201551d62548c56a8e714342b9547185623012a37c511060d51b62c0832b0785059e0b3802ea6df3e7c2f4936ea8d70c842c083c2a8d30ef41df869128cf06e42135151877a0efc3459150890705b4241463d8e164e5231cc6390c7a13d2a32c04b0619518e00c802b01fd4e1600a9384a8c31ac4262545f8d5e1992a2ec03d0f190db625a84b100f614f41b64c81896a12c425984af190a0c7c640545b8d5e1312a2cc0490159515e2f4861ca8ab007c07f52b7a56e0c5a1b3c4b509620d9aa29c76306310d9625a84b10a6e0d9218bc4b509660c5a1b3c07306cd4f361798301279951463b191caa89f014418c43cb8b3a0f2aa26d04500ee08340aa86b486d714dc1b5544b8eda51263859214a88f1174a1252578b7e170c9634f3585ba17ac34b46b788a21ada76bc08924ad3b1e0ed84c685970b2c3344da99e6a3cec1a38da89b3b36747638ed69b3b36846cd833f1b3951162f88424a88716a41245441977650fe2dc8060a87b16ac2d38696a87717b434b85ab084d3b2e1f38eca8b3f16842cf8696a873) (ReplayFast.packedGroup 6 0x46dc4c344e38bc6251a1aac0b722150be6827836885eb1a2c33242f3869a3cf2174c1cf0d46176c087873a805b12c4411401b8046006a014c0390f2d008e17982f506ad006e00d84f110d213bc442835305d2008c01488fd0ffe257c41482c50f0e22ac3708962805325ac27840238046204c00d888d110a0d4c3c3879b0fb213c427788710c6e1a8c434887f09d60bd417c88a70ae24d34161868112fe198a011c0230922220a011c01b06a6008c23388a6804713c417982f70ae20e9c17a82f90046047421386890d0213c4271821b042e00a449f86628053006c277888506a6242c47c890f103e250c44f402380360d4c23788a6803713c4434802d004600a400d835529ce192c47a884a8c970bd417c835509e21abc32584531275208e07793748c9713c4434864b11ea2502325c35529ce006c32584f124da221401684e310c6208c07f885301de21dc248898690ef0bcc29483e51d19218e2778885121e218c40f464b89e223d4325486380c625d2429c02d003603fc43b48238c6e1abc1628c5b03b205843328ce5031d192e1aa94e709e22364429435589e221a417a82f911ea23644ac864b10462554429835510c62502429c86910fe00b401180290036212c07f80ef11d5208e27888f5110621a446c887f02a6192c4ac926d10a6221401680230052006c17a82f7077e22ac4b18829015e0b640e2882312820d5442581112485208e44282f90a523fa2325c8692022220a278c82305f20bdc2778915090626342788981078e241c4cb864b05ea2404431c3131f9113c64118889112a241c4cb84f109c6172401682f30036539c43180ff01de24a44754889904621a46f9482389de12a44a9848f110612a4411888892a70bdc17c848329a221c24a2c4531fe5241e24d89068c47188c31087a4920f0be417b84ef120e24524a1c5292949220e43484ef05ee0be447e848312b5192e27884e30b920bcc17c88830c9613bc44282f705f216e448a8997120f120c5e8464b8c96214617982f51ba1192e44282f505ee0be448094690c960764428490189e2138c2e484ef110a0be4480835512a6250c483490190d213bc442802d00360bdc17c89010b7224544b4898110c6120c411898d01fe4fcc44a490189e2138c2e482f305f2220e7d883e51fd9214643484ef12aa459c480464b85ea0bdc17c840528d2539c325897311064dec428494392860f1c4a24d8d8bb6181a4bfc5b30c0d241e2dc8fec90d321a41c2897f094a3632434c869120e0864246912b24da129c444493fa5d64312483c869070a0bcc17b907b0052006c10b912b015921a693684ef091a241a41cc6890cc913be442893f1bb220e427884e30b9216e41798fb105ee3f741c284e309de0e242b98ff89073376441c94d110d2123c4ad49a183964dc2434c823107322146ec869b13420d4c2758361055e21a441c81cd26264d92434c27f134221a2755c49b1bb3268449f88951bb237ce4b4882385e60bdc4114dd9927e26846c6c89529a2533a5e8c4851319268649f84a913410d56230835493430bdc17c8491093a26344cb915f132711ec4c4c1a7130719fc26544c9896a13224bfc4a7095225a249fd26d127d1ae635c806892fb1a844bcc5290d6d25d617982f90a5237641f28df292d70bcc17b857129ad24fe4b5893f11b223d4246849110fd25ae49f88d9111223d4253895a92cb5264235493f91ea24fa4a6c7a70c5618b48234947878e4d2247ac2f305ee23d249fc93f12be12144ad493f891a12644c14937a096428a494ce9f07d63a1a475c2f91d2d221617982f7110a0e8c10f83a4910b2594442926d091a2622442c965094a2682436c1cf1e19217e05780c690b3074c81d42bf857e4572429c4b3096225d2325c2f505f223ac695896a89d70bd417c85d90bb621b2264c57d0c951176055934686a710a41a9842909d6214c49484c908ba21644cb445d899210a4275885312521174446926d0922260a42cc42909d6214c494845d1b19214e27584291d8e13247db8eaa899310ac755445d885213248d2845d08524694214842b085a0d544a344c989d6132442948478aee5002264c42b108e534421789931312132424789a090a725fc275842909e2138c17982f91f9611144bc8943099211dc4c085c912f913ae21484f109c613bc2758bd1127e214c4bc8859234a476a42cc93f110a13bc27584e309e2214c01682f300360be407f80ef07e20f747444847885a10bc4a6435385ea0be421081a926c21a0417984cd06a62164214893729be217c42351db889225fa398c59d0e6111761aa845c9f9711044bf445d88ba250a5e8c4bf09e2138c27784eb17a2110c4294fb7885e264a7d1c6a90b1d3b360ed94b6927f24fc218842d108d217e4a3844f1299216621494df10b21134228899290b310a449b94df10b2112c42f4eab885213c427184ef09d63b3442984471d553b36766897908520d544a1844525ce25fa766c429087e3aae1aa894292fb25f4a4789590ab63eda5e8c42b0862216249fc42906a924ee98d8420926f0bd417c94e08e63035414482390e621c6a03ac1610541014e03a80529263078401e807317a124b60f085050a6e486a472d4c323b5229e17982f51bbe0d5417a893111ca09946f58edd1f96142c01c81f10e021c349f08051124a1f6c1b0894b114e)))) (q (q (q (ReplayFast.packedGroup 6 0x20844398933016a0714353909d0e52421437187c5018e21948e041a1800a07a40ea81a11022223c05a8579213a1ca484286e30f8a031c43293dc83430014156815121be1d2c842873f053219dc316862b045202d405d80b90fee068211dc1eb03d2027c862800510de242447981c9103a02d44868579213a1ca443f86e321be05e406341a183d23ad40f58f271dde077c7988da70a3213fc01b86fb0f4a1b0481b822f22dd05563a982de813f001404f893d133620dc2bc86a903a2068204fc4c9013e07440e6880d04fe205a04fc4c90d3e07ac0f482e7013e187c33b86270546243443f881c813f132434f82e7013e09fc11d8155102d08ee002857911ad055643f88d6816715e443f409f89921a7c173874b000a027c05981550af2068643f82e682ab068447740b3800a07ac419881b0af24d2c438827d105a20749b68834813f132434f82e701661d3c3ec8753000a05540ce8833101a043c904882b102e0a0441a809f0c2a209421e844f105a50b4418419d85ce21fc00280b505ce1d4c16c885b021e069490484af096625bc4c7897b228650b4031894882ab001416c867b0af220cc42d80b5021e0692059c74f0e6e132400281eb03d206740a682a1016619e42bc890d100e0abc0aa8157034223bc13882251d6a19546d341a184ee235a059c1eb03d2053415081a1033e1d2c84284c90d3e001416c822b04521e9c28d888d1122178c2ec85dd016608ec38782911b6e45bc64f88948e1f237c13e8910847707ac6cc8eb922de1c3c11d40b3855e02cc13b88de84770a44069823a912b00dc0f64891905a21fc4bd488d8e9642140cf8005045201dc11581eb03d20534150888d0fee2074157815505223ae432a8db6911b07ac9a5874b210a067c002822b05b21a7c0d087a70a3607a40a682a110fe23bc486885b0bb609a41578eb91b6e3d6c01b8063222d21fe3a887c30ea61b8c00281e927ba219452a44c983d607a44108933112213240a682a111e605440ac8873125621fc599849b125d132644889330d3a00142bc8821016a223416c81eb099223849a5827d04f6249c49c8843096617640888e8e89932244499869d000a15e441080b5111a0b64460827f0502210c49c810f0bb64c1c26484af0966248c4978927285a25e448b48919042072c421827f1181223630f86250c4e4c52444c74b210a1d4c16c80b503a21e84442c26d0349220e34f8749172e204243bc1d910ed21fe34e8005011a02ac89d891c8d8f0a5c363829890ef1ac42654655806e30ea059c65501660acc433485790ae24bc0e7884290e307ac0f482a305421a2499e48698aa20882432c55110c7023411046c7840a1b1a429c11d288d2146221884290970b5c0f581e91eb23cbc77e8291108f0a4c13382691d1d20ee2ea8274902b02dc8a147fd91160ab448447e99042207415688108047074435480228e3b07449f14719a69611b22c5c58b0fb9195646088dd055e22ea0fec1fd1102224c439855b0417074442341fd812a07140fe8577016e52a4927893c83fb12ac4b840c5855e1d22002c005018a082c43282cd282622a424c848d03f9082e06288970592082a2acc1eb03d20b0c862420b818a001433485711152128424a81fd916222bc0fdc6af1e0d031645b80c509522192062c8b7112e0b1c24d84a5091e22c445488af01562cca002c8a1000a22dc06282b3055e2194059889c818b22cc00280c5116e16cc45086a903f6219405982c7113a212c31386550fd21d5493f41fb800a12a445b40c589e613942e840b383d607a41608074800b21440fd88b3102a219400284a71151001645088530d521d243a986e30dea07ac0f490c5113a05440e386430ffa0e142b89497011a05ec077883b04f6226c8dd80c5016202cc00281fd006a07ac0f480b10166082c7778f271d6a033c61d420b83d6077c29c820b10d21c743db86c123ca08bc2828eb883f722cc16681fb0aab15c4055949683f7228440a88530d521d243a986e303d6316c44e82cd0ffa077c0f488a910c6525c04691bb018a02c4059800503fa15642aa88690e0207c47588eb51d72082c38e87190d8240dc0fd486983d6077c0f490450e1a1ad41058eef1e4e07ee11781fa83fb07a47818ec303fa3cca431c8a910a60b3410f81931e423022429c5b3114207ac0f482ab218a2274156889710ca171445a885304fe20ea429c8a1039a112440a907128724f4445888ad0a5249dc22988a490a30b2444b484b83d215442ad8221015622a2154c16d055120f635291428f07073c22184c086270c4c3bc8783076619e497e46158bb6043c37687370fb204dc365860701d2464a04fc451013d183e30786150d2d20a604190fa8ecb146427f852e8dcf1d9402086e690471a44341861c903f179c29147d59d161f5445189209033086c0c7433d867a377a409d0fb235d1ffe7f6859d1ed1015628e80548e7714e401c87e28cc70fcc1f883dd1f71192e24884a9093a324a278ce2902ea39f2154c1eb03d219041544361838e071441043538d524a0a17bc2f71b860d1c7bb42f786820cfc6e64023a1fe4f8a00dc2f706c21aa4755802306a6229c00d84f111aa232440c889908c602d441e8063228513c6140801a89df073482c885489d71aa489a42f790a2252c1a988a70036117c4c882f7093a126c2428891133a) (ReplayFast.packedGroup 6 0x399472b8e811b0a0a4c27f804f0d8e1e9a059c0050342066c0e280b5013e02ec35781eb03d2431416c80b3269608ec135890d130a25ec0a886350966199413886c50e960b7a138c1eb269625ec27984e50212044413a885b0bd609e42e7423b83d602cc9a580050342066c0e280b5013e02ec35781e9218a0b642588153047615e435490e30e9e1d4c3a587d9034a042413a85d50bd61e9c317891112060444a0a8841211e23da11dc005016a0b7c0f5934b12f612c400282d90ea60694088827b10b502ce00281a10336071405a82d9047602cc258815304d623bc4cc86a504e21d2214ac87f21c502ce11d81a10336071405d80b3013e1abc4778999130a1a942ed86350e9219943a785b30fb2181c214945a847706840cd809f01761abc11d8551052a13244c286350cca171446b44c9a1ee001214ac23b0aa200140d0819b21ee027c24a857112c108ee0d080bb013e099c14a8985047619a214ac1a1033609ae0e280b38166438a11dc09f0b8a09ac0a884b10476235a135c09f0176099c0f581e9218a243448284b102a608ea133c6af20f902ce0598004847707140cd800521c61d4c13580b505b2069411d826684d74b9c05d4267800a15e40e2819b21c61d2c84287a1016a08a43aa86a903d607a404f90c50c860b640ef8841107e1fe4102888903f2211c3d68eb91eba09ac3158806847702ec04f810f022223b422a945a8343066c0e28005016a027c05d86af03d607a4862867b1266068410f86690cce449c2d9861f0c6a24ac258823b11c2099c49c85c51181099e49584b1000a15e416c84f300561a842ed930722b23a3c42189270212115c993423b83d64d2c133827d04f6249c3ef8939108610f4a7241a1838a027c00281e9044215442b8891d1772025433986a1047624e413e88e0833707ac0f4809f218a066c13f81a084d700140f4838517724ec443441a183420ab40f581e9013e43140cd827711c224cc0e28843021e0a0449c86a10bb64fb42d9922c844f132c0e4c1a904e906860f581e9013e4314479890d000a07140cfc57910fe4f8a0cdc8bb055a230205dc0bb10e6127449741558af2424a05dc1eb03d2027c86280bb0ffa00140cd82ad121a15e40aa419b817607ac0f4809f218a001444785790ffa05563f4887f20dd02ee0aa819b017621ac47086ab013e00140f484a111ce15c4110808d21fa206a05dc19b039206840f581e9013e4314113886f04d623cc00280bb04461aac0f581e9013e431425088fb0ae2088404690f9103902ee0f581e9013e431400290df09420a643a988fb033e02d405d80b90dea1322135c1eb03d2027c86280050af22432113c19b039212bc0d0800505b207ac14a8ef5052209ac2bc82271266437c138c753034a043c46b827f10b509ae0f582951dea06841498291000a08140cd81c9095e0b64138851b04561af43948727034a09ac33e451b8336027c00280b50a3615c448e84a11021146e00281a1017a3ac404f8643004e07a41108f030a0a146c2b187b70f82413c38583690dfa3bec2688ef68a3707a437d822084e307ac14a8ef5045e08c40d08293052200141018205033612bc16c81e90d56437c14c87530e9602d405d86f50f4e178413882211e06146c37dc3852761146e7588505033607240d0809f0c86077c82387fb09922002138ceb1013e077c2a88571043e09c470b803d094220049404299a1be421c115429583420014101820503360724257809f0c860b640f581df044a088c0fc86fb1d721c3c35590df0e96146c14c8151052a0e142b887fb0f4e3d742ef88078a0a411a28dd0df0ea607ac75c800503ee0724257809f05b2077c0d2810f0226201c2a88571043e388401e8f5b1b6e13fc90a91a90e02146c40086b4900f07ac75c8f5d0a0a07a4110808d0d5636dc87c91a88e1f072425789330d4e212a37dc0050446089425782d905221af442341c983aa072443946bd8d561a9c499419b9116066c002892f1062263c05a91ba8337027c0f4808d044215c44ae8095106105560cd8831033624bc445815512ba07ac0f4809f218a24240d08005012a4ec470b8225131e21fca59415583d64d2c4bb84b3038e07a404f90c5121205440028571106202d40aa8267813e001416c81eb034a0424133419b83d607a404f90c50336053433d82990ae2088404690df0ea61b8c35e886f102205648a288871752220235ec14d03d607a404f90c502a2054c40e8905228a2ea447f429983d607a404f90c5053223ec0a8887a853307ac0f4809f218a19ec355819f053243e404a839904e119ee479815110e5146e35590f9012a09c214cc29902a2204214cc1eb03d2027c862881c8337001414c80b51042001414c80b5102200140d0829921be1d4c37a8223017202ec05a819b0992128400280b5104d132675881eb1dea027c32181df03d20e142b882211e06023429c850502f61fdc2b180cf00821eec35e427183aa09c40024299813e0a642b88551000a13240ea851b04e309c4447451b800a128487b8960899321cc250891c853309f425781eb2696027c00282d9224e19a413a827b0b66042442b86c50e961f5c86f8927257e24e2138c5792801099e89382748477001405a82d903d6385c7108267225d068611d81a1125e222c0028831131e427484394b2834308ec00281e90342)) (q (ReplayFast.packedGroup 6 0x31ca1591c10b1e013c01983990a7213e41a785630f6e1efc822870d0d9e1b648ea917900d247640a894aa80030aa40fe83611246077c0e980050d4e12bc2bc90db258a08c488e800120ce11cc23a8558800300141b181d3091611cc23a8001228a102c810879d266d000617781d3000a02d435384af0af2027c15582d90002529499b835509f21e640198051210a1cfc3d3923d0d8e08aa000c3110d4e12bc002857905b207ac21480010b1e414c3e687c50baa10249049085021209b4115400189f2145c1a1866b0f6e1efc3dc87630db21ec48ec852f000210d418e436386c6074c05a86a70af242748848729210a1b8c3e2848b019247042c7803309f248fa2acc429062200142bc82d903d61c842c6912d0f9a17542049209021209b61368275084a23b2205c1d3000a02d435384af0af20b648a2912f0dba44cc20590850f4e08ac136876a84630d8415481fd1246436c0ef80050d4e15e42ac87290f9a42748e0858f09f20e341184559800a248c0e980b50dc6031c06486a70f3e50ac86d92c500e60e3c1a2842b016a15e42ac87c5210a427411591f70ee241a22acc5792382163c1b58771239508c68fb904f207907f624d81df800a0aa42bc809f05560b640ef823106c202d42ac81fd12da20144978995096a1aa45c891bb03a21d24a10855b0aa61d4c3a586e30efa42143ab90db258a427411587fb0066013c0398851013a18940d241fd8ab20d841548231013e0aac404888110e607f435481d10e92444c43d48098ab20aa41b0809f058e202440dc0050af2027c15588dd1182232c2ad8b909013156404f82c703b200ac00c84770156040c0c688dd02c6123c4674625a89a1b4a2acc231013e156416688808ab300141b080b5055208c42bc809f0556189443986a9172246ec3a48551011a1d4c3be90db06be0e441d4887a86c308c4408809f058e205a118c005055215e42ac82311056207440488370d3a054400280bd096a027c15581eb06c2208417287530e96482484291bf021208ac2ea826d04ea206a404c09f0cf70b2440b4231800a02d41548579013e0aac1188643059219ec86986a9172246ec3a484f9012a024c3a9874b0dc642143ab909d0456013c8f285190f6e1efc3dc870d0d9e1ec40ff82651006508446648038a5e4734034467b813e08c416488c084630aa42ac816f013e0b3c11888f3127a248c33d869d0c4e0714401827f1085200e25a8005016a15e413b88e104d60a0449c4231813e05bc16782a9055600140fe80b50af2077c86986a9172246ec3a484f9011e024c3a9874b0dc6421439f8757213a08ac02785390a320a0413b827f101220cc40188ff11d2467c1178231203920ce00280b50af21aa404f82ab0e921d2c842822b0ea61b8c3ab804f213a1df48dd8093011e2e440e281df096a508486d92c505de20cc0a8814f17ca4752419c005016a027c15587490e964214115875305b206944288841106620fa428c10f02221daa404c1c5000a02d40ef891312e22024823899f11e221840a884b50c5609aa2acc16f0ab2027c15e885a906722248df4625859a027a154c85112de21944cd888f000a15f425a88d70c4a2614154890d0c4e05444998833111e0714002857d096a027c15582d903d61a7c44187530e9648243d381090baa222413a88ee8c4b20cc4478005013e0aac16c81530c4a24cc34f88830e961e9c444827711dd219604f82c911ad216e43388dd013e0b3c42bc2a9092e233a428c09f058e235a425c117029520d602c92da905b05b432091a707ae0a92412d20507021524333480d818200ba09dc1a30275201e05280a102451ff621592f88ff703240638051006601cc034928701391fce0e580630fe64e223fcc2cd03251fde02591c68ed71dac492455d806a1572290c51f0a41006e00d93968fd3006c9df437980360de231cc01b0c71059e00d81668fcf006c89b47c1803650d2399c01b24ad1c3e00d92c689b7006c26d46fb8036425a37bc01b0fcd065600d81948deb006c841411f8036047a08bc01b022d048e00d8122805f006c01744f5803613d2368c1db18b91b0e29491b28d7b00ac00c81028ce708bc35a4607819e165c39945eb88d60d6a2f2c69d227517860e882e6818b1a7c06245558af23e8a28dc6a12829141e0ea907089a31aac9e044c98a16141a14ac1d528b10a4e04184d0851b11549b7427987361b0a138c5e5284d09ae16b93068343073c9ae419d868e1b420cdc2d722e102ce06093ae813f09ac04f8827033a1264418409f834202cc04f819b04d6258446c8499131d09ae0598555013d08ee22b9276834324cc04f8821016608ec93b892f034209ac2208283127109ae428892e8477208421481a1033a24ba0d0c1d3000a15e405a81e92856419c3ce855120421bdc110419f91b211aa0cec0b311b2027a0cdc1d1033e00120bdc44f205a18543cd40bb8af20d4a059c0b3102202ec002888f0af221cc0e88294817702cc43381eb03d2027c86280b310de2044439888f04ee21ac35480050af2074413f9175051a0672059c005016620cc2bc81eb03d2027c862881d02a21fa441083610d5252cc3a9874b0dea066c05d80e902f60234110855121ed02ee0f581e9013e431440e81510fee09fc05d80ef1019066e059881681771cfc00282d903d607a47398ce91cee) (ReplayFast.packedGroup 6 0xc94291442b8856110c2188c3c913f0d341a38fa107ce3e9244ed2b500d1226e71e8d7c9133073c4d548978c724dda394c72920a12256592849b163917ce29083348bdf17cc2f784f4912718e4448c167090115262a48696911f11249b2488d8d421a8c63148898c22185c34b4887869e0d0c6bc45f78bee1a5a442c1d70315220e6988cb3069a34ba179cda911060bcc6d54883867e0d046d948699b8e220c7c342f785ee21a47b74883868e3dea440ce4f270e38d243fc5230de921ee0d988738356063a438c40508d521be50485b9141521ae28c8ef890d33dfc1a68dc4848b091427a48678cb6167a432c511297921864d380ef1379216e0b3847e87b7007c1ed48578c7211ea428d1f903d9213e32986511ff1210e34784809083469c90b46558caa01820ccc537033120fe2d4824a9077042454a43838a920e0a41bc6530ac120d629c903890673f9c7b28f4b1f0a1cc47eb48319e32194c77e482f9dc2194c75e482b8c72120232ac655089610e45e6437782ce0ddc04548278d2e198416d82ce82d305a4410c165005d207693a93bc8aff06cc84490150afe0f0a40dc4fb204d205e01281028ed71dac0be81be8243108c8508121020520464948ea507fa3a22404c44922050df61bf837d0a9211fa402c50503dd06be0d788348a4306bc290460f835e183a401c1af288514fe0d7853e900306bca5a47fd835e46023f1c1af27391f360d7943a8f7f06bc9c547b9835e50f22cfc1af0b3d1dc60d78f348ed706bc97645a9835e16a20c2c1af03091ca60d791868df706bc37d4007835e001a34bc1af0d2d06fe0d781be8d1b0b340b18bd68d0b03bca63442b94da10ac5354473a30a11ca33dc6b108aa515a17cc2f90e0119565da84351761167638187b1248108e62ce82388c5f11042178bcc8c4b00dc88b455994f612f6215844314ed12ee2158a4e897313a42e744b785de4ed2244c39727c111d601b924c86c3193c3f1435597462e942448baa82b3056457c41af835e0d541ee83e919e642d46ad4355835e42cc6a941af8d0a1a340d783550cc106be0d784b70972192c1b08485091e2c7a1b0c4b9096e192c58c849b162d0d562b88354836f010488b41af835e0b1c0d782cd06c2123c0db84b717bd0d860db81af096e12e41638bd4836f06bc25c849b090a0d840db82cd18850d8625d84b9059a321a0dbc1af05561ff20d7c355035e06dca5743558d1a1a142ac83610cce19941aa90b308ea12f22acc355059a0d8223ac1af036e47b494a818c86c30d8425b84b908ea31c42478c7a897b354c1f28d3488eb126c2428c7488e7102c583848915fd102e24584a318e910260028bc686ab0d8425c835506c712742428afe86c30d846a283871a6a0d8c1b08d45071e47b466b4361a4f60d821b1c3611ace0e346a24361897212f4845928d06c234ec1cc8cca86c30e4c1ca8cde86ab12dc25c92a31602123458b426d87b2168c318866484631f44183801309ba0cd2117c0ab032505665688ada8213298450e82af143d03262208443148100ae22484431905009e49b91ca800b4e045e0849317a9000604f8027000219ec41b4001804e000404f80c9058e0af4164802b1226224c4cd815103a2001405a809f05560b640f585790d52439411887530e96259c842873f0f4242740ac898b096241b431781a5108e1e9c084883b11e1056635480050af2027c155836f21fa52b45c840c9804e001405a8001013e0aac46e82cd0586230443388bb03a2235c2bc86a921ca08c43a9874b0eaa232c84285710f42086c064826d119d032631780c88057027c164893c804f027c0138817058e204400084a3106212ac24b882722ae20ba013c0270002027c01582c702b2223c24b898522ae128c4c74159813e0004013802b057a0b1c0ac886f094624248ab84971209056634e80050af2027c000802700560b1c05a82ab05b207ac313822f06c2074487187530e961d5484287a10952221c2588159034a1e9c1aa81090baa09d4435436190e6125c495422f804e027c000836f043a086c1d4402b800a02d404f82ab11ae23042bc869d03a2438c3a9874b0eaa42143d0802b058202ac45d86270192233c1b783a90aa22e42064c00505b207ac25881590f4e06941aa85d5021209d445c402b8c86027c167885710cd009e00280b5013e0aac0f5802b0042009c00c8361119620044b082c7057a15e434e887b109e23ec0e290e50c4e05448bd82030ea61d2c3aa86e3210a1cfc3d0919f019212cc68489570eae19549a5822f11cd0326313800505b207ac8df81a506aa03221b0c64308120d841b14409813e0aac00288d7058e223c49980950d3e43f21b1c0050af2027c15591730ab62e444394361813e0b1c40d4355910a1eb2154c6350cc10a6634e855b23810a361ec828c84db0dbc1d442318d52027c1558005012a43f2115c6d323b107f690a80370e021c24381870d0d9e1ec48bc82651005077e9a58284819317549c188e68003027c155800505b20aa42bc81df095e1a9c0fe8361016a074c0648001172246ec97c90df05320e643a9874b0ea21b8c84287c30eae42742aa8033009e14e427c8519069e158c3db87bf0f72411438686cf0db21ec48ea917900d247642978151108e1bca064c1d3016a1a9c25785790efe1de439586e50f321f1484e822b0192))) (q (q (ReplayFast.packedGroup 6 0x38d424c849d09362ae42b88ac69c6b2b0425484a717be15c45e04e2f85460a842d593289c434ccc6194e1791da12342538b169c2b00145ef49238932248a5fcca87266a2fe264cc16308f92a6e54d8c9912aa2dda5c8cb1f091e2c5a4c2cb911309228e3448691114538161298df3903a20426efc499091a2f526ecc19102be136a6e2cdc5277937360c990a72549371693a87ec924b41544924dc39e723d7c7d387311f5136de00694889b67476404e80731e5936ae8508da98d121a4434988a291d334c44748d569b4f2eb424c8bb49b330f9c7d9481d903a479a6c6c21d013e0864486927523ce098c28685a323d648ec19287e8921b4ef448683d88a870e142a189949b0b072c4ab46118a1a18442a5853f04e130566198c151601256e31f895a9afb50248638ea307d63a323cbc039009e1e5a6bcc5390a6e3cb26bbd1e70c824ef26b3cf39263e3d426adc5611aa7417440240a7814e028c08b48819102354c6bf83491aed354e1a5834f1c6d35167f583ed1d3931d635291348bcf179c63a486b8a2e21aa060c125018134ee6598cc10c9e32fa3ded1ef0f7934de6c784031bf5030606093b691bb06c40d988dc9a6b17848708a549a5f4f7c2218441151533cea0382a3047e0a9c01781b10366016a674d24726d5327e64f917899cb1efc0564cdf8f720f4a66bc2112785332e56a844115a1066e05a819a95b31414830492d842a24b2317c62f00c12996030844108922942466cad50212113c56841098212233453982ad14c92b4656c8ad0990f14448f54c83a42a327c8da4c758bd20cda638c083070531760099454886710cc2268a4e988715e48334c3f8e1e0ef261ece1502e6398260dd3e305ce30369d38c9691c3192c24d88e097272e4c1578bde95a32b4460682b11899267e8d3899e960f306c61c82ad160d30ee32190e6982346f45dd483b94d62b64217844910752f9686193e11cf60fa47b9492f922a24ba5ebd3f727e92a5627f85192425265654a899497a30f841fd8e5c979b2f347ff83e31d5d2f361f083fb1d452ec601e93d494d729ac217843114e129ae61f844914d5235646a8eba975314248044b91a7c22aae76d83eb1dc5243e2bc8577155509c6138851f121d2c760bc81771c092b4656c8ae6915b196c32b88ac952b0e54a0549598362256253fc09f0312518a53dc63908fd061e34986870c3906060c38181037d24de06f893694f3228437a48a7800e040a408c8110802229a530c6b10d5e173221bc9e3134e10dc4ef454597b6294c21b8bce86f715141bd4a1d976a4f6c5cd4a098a8a0e024cfd2e3059d263676494951c212586984898d12c115269b9859e8a8b15142a4499d87064b7c3b8499b9d664f847824999a44a51ca4cbc7030f621d924cace31071e3e9a2a5d4b128e5151e2a585471111264626e9234931f3f9c7f983ef1d3126361ff9308931731a453f94031851261e3568664915b0b74456427184e21fa24c2cfa907ce3ec24c0c6a117710a7614e897f9a6e093a4bdcfbb1d4e100c8024979893a126c57c492182c224824bbc6890cfe18724baced728f6485a4b9c64f20bd0e9e90b83a680ab033c038853900a925c61f28ffc92df13fc3b7490f8d5a243a0f4c1e901ce479c107802e92db4b4485e801a92d71c3c1e149698036259e344868b0a45258e23c83a492c310047e1495f960631f41598c34819713b4065495d9f2e100473f495b847a0a8a4acc1a903151a160e1868480a70bb402949578d3653224aac1cd02a925260e68948928f070c4a349538a0a4792205c4a1081524ce3528d8c8d871a84361463b8c7624ca4a5c001005d24c62599158805b070c01646f385de24c226cc2d70de50f2626c83c883cb0794a264949885e50ba4a3c11120b5068635181a0824f049c8b1494383ae46420dbc519036d250680d8d56927f30dc2dc8c38848b129458f4165805e0594122493da3ce08449af493ba97630da25ec43f097924e662484a51865229e1f488a71f71091604f8245054d24de07181be92670904151492fa98231ea122c211048a0a92496d21726ce42e2495c7b910ad24a60918422924f0ab46084923893630e2490c0870425245624c8914923b2adc5cd82b31775245e091841300b5245624d849d160d244e0dd84269223197c04f48a391461a5a487c7c11162195c34b490d8b46098a485c64f1be124260e382e6920f1a2c333480983862022482c0f501f600ba481c40307de3dca480d1e103e123fe74c8edd1fe2463c7eb48fd8096347247dc59711f30bbc4964893864a0c9c44948f782ce11f2421c1b5108523d60d8808b023d23ce13183d70fa923c61538165107e0a8a477c50d0b9123b61b18c7109222c021b1c49906c523ae2cf85c891d30d246ae45f18be2148a473c4f5114317c445048e1890a2c6246fc4dd09d2172246ec05b02cd235e76e81331cb50156176805491ab165c77148cf9dc238441c88ed8919b042451748cb80b61f9a2d4c59f0b52098a464cab709422ed2460ca811442125c53c48bb98464f6c62848b98096323245bcfb121d63a1a45ad2d1293642ba305c6a10c1522ce9aa8a3091631f0430e48af835e0cda171c5db05c522b62f786969157116ca4148a991524ffc1a693d8915338bc71b83471aed229e1ff8810914b150431d84f49147447c2f884f49143) (ReplayFast.packedGroup 6 0xc410c821d05ee381410e8263043208743318e2f04da0cb654c8ff307fa3eaa136c66301ba0cb4357826c865b395c56b8ad1124e14a473b42f780620d72070c10908922b42018c219043a087c070819302920bdc19680310bf209f430d85d321e2087410c821f00ea064c21488e511522aac7e28ffb1a2e13240f887090db223d45c993450932429247ac5711e0e377a472c46901ba09b42098dd1176a126c5dd454394922cac5db8955173500c60c98149202605bc142846f08da099416e81d916664d2c00393bd1b9a040c01888d901960e1455584c903e21c2436c85431ff647649a2432d85ee087410f80e103260524214821906760cb42fc861b08be11643ba88a98aa22aac68b84c903e21c0c3d88b990a5e1454454809f0ada1bd433245d3a2ca174c2d6917e912f2e945988a5112aa2f6a318c09f0ada18c23bac193013e0374136927d2162058c27484e1019616ac0c8882b21ea06b484087b8865b0cec0c981492026405c0b7828504ca0b74196845303b22ccc3f18007020600c446c84cb0d0209d46e680cb070a150e55584c903e24f8438087090e1a1b6444b8971173247648bc8ef2865b099419d819308d64d2c06d8dc502061dd4695801500620c7c8d8899513362aac26481f112e2327c5cc42f7843a087c07081930292404c80b816f013e086414080fb05ee11bc23681d9166606440af87e700b60cb448b91b1132a2aac68b84c903e21c2436c871112e22e6495488971b664764a458f3685ef038410e821f032603ec1408149202e027c19d854305ee23940ec8b330322057c3f380b3236226544c248e585ee0cec21485511153261445484a509323122454c98527b6129454d42f783260bdc2298b3324f9150e10e821f01c2064c12982810292236423593a90ada027c53c86650d021a0c2d888a10fd10bde9d4846a85e7388424c848518610386179915505ee03842a18219043a20447178e891f8a169e55988e50adf12a45d5454388be38d2070c2f705e64554214896100c2038413d8e3508c23a242948b8517c62e9c1718ac281c3087410c82f322aa20446e282f7043e0134142934b08da150c1e983d50b4e038413a4543843a08644088dc51c5e027c10f85430ade15a44b185ef22b621fe08f82748a870cec9a58811078a032c82880e104ea17542a18c09294636722a1cab311ca04244a38ba085ef0bcc8aa821d0432087c2b685710ace150c17b8283102221fc357845708f2199243fc46727e2369a17bd155009a027c17b861b0c26261c345868f0dea18d429188110d6f104c66f42f7a2aa0bdc40846318cca1a2c43f45438ace15b410f82f322aa013410c821d1022150c17b84611c69150e4c3845908f318d4a6542f79b8a027c14282dd0bde09d49a581a9037223d423587e308f2517a179c219043a087c2a8828104ee09fc31882f70a860bca275d42927450bce21482f31556345c0f684c90e121c444548b1912e22e6495484eb112e12a4247876f00c6289a179c46d1c5e104c35b82f311532c54254848f15e1150e17b827f04ee086410e821f0a85227e15189890541150e702854304c5225e71c83e71c65150e44b93850676150c4c244c98992142427f8fc2912f4ea493e42f784ee086410e8e73043a0864318827f04ee0a0410f825318ba225c237846d24ea10a42a882f71556345c0f687090e061b6438887b1115225c45cc889f145e4aa427f84eb09523a3c8ab83350a2a284c2958ae7145a2b344e3869d2269284e29485b915ae3de2275ca13189a2a8464e8c0109d62852509c52917fe312c54f8c75142528be25384a515d22c8c4e48a2f09d62b3a454cb151b324bc449384a91c4e476479542f7a4ea027c2a8841508260f3435b8ea50036148c2ba8be705e70bdc454817905e52f9e58a898b0b723674084815905620acc9bd8be69d4b3a3ca3a82f702f222a235bcd9905ee4b5c0848ad715a21a842dc8529094e272435b8ace9acf299c56d8c2926f62faa58acc2b16c631ac4aa8a80912f317419d889708a62c541c2915706ae0ce427490b113092c5622980cb2162114c19d8985094e12945748b25145e252458a4897813e11ac6b383570ade1064192889700353a2e9ab847c9acf11ac6b3892e9b3b3b149f08f789acf4e144ca926b063e0d5a318c27f04ee0a0410e8219043e15c42b38d9d0d5e199431886351ce64e1485b8381132a3a2c7478aab1a2e07b43808709209e1c446b34e8f95d62c145118b03138a25f45654d67932a359c4b88b9909224aa48fb8fa69d170cec4c24d9d8ada09fc13b8281043a027c10c846b08de29e4332868311421fa46ce8e739c0a098a6cec6650d02094c9d485b094f31a2c53c4aab955639ca179c8a91b3a4b5c1798d17284651726fac45f08aa0cca3dcc7b921612e665cc8df49d132eec740c4a9156d39de73b83f107e63f0a73bd00507fa3eea739cecb1da537d67da83e71f852c6625284a7091a2c62493c1590952249c6154d99894a129c57c49719bea37541f38dda8eeb1dd497146638cc625c41fe8d9892e3198c4b88fbe9ccb087472b8219043e38d403a81d70322058c6ef85711726397624292a09bbf377c5df84851781395e72b83f107e63de272bcf9707fa3dd271ec717203529165228a57055e291a5c9cb93174909b6783826c9c5f49d49de8e2e9c6b)) (q (ReplayFast.packedGroup 6 0x2be26e1c5b9164136ae13b826319e6093a6d3c3e307f63e42208c43d0bb2044495c84109b3b21cc2784d999cb63b6c1f78ee2971f2e3c9648ba09b0b2af450c894915692c8674f83e91fd92b9e590890f15362b9a47ac25311e920ae93e81631055360e6f48edb1f9244547f4424781b6040c082814504f6459c1234bc380961fdc06e814502920c34082835b03222f0c0b1832724f9327e2f7811e880f3be42038efe99372b443084c939fe632261f38fe692cf259c27a4355846a0d52475c40111d5228e359846b1146109a63dc0bf07850cb619680608acb176c087856498eb0b6c1234c698d161a44129925e98a34e149d58928989331245614c4d83b2062a488cebd02f2384244ad1f103dd15b69868895262d09c62b3856d258224441384c4b95ba288c5818955155131265518ab512aa2862604d0b7084d20e641c89c898033a1c74d834d1b152ffe030943f1311237646e847e97e7011c07f827f201d12560d584ca86ef31ec24a8c92824b42f499f866f037204941bb4befa026405c02d4be780ae030a439c17702f2381a0b2c09f242e02240b2457f878615fc4394895852a424a398ce7d1cea39e474987311d2d073e44a849d0952326a0bdc1cf02f52f0e04f8dd912851636350858c94772a448e08a3a930301845988ac117b62f044c089e2977307648b34b9384a651ea5b7c1ab1f3d2db6923936296c300e40218d8296bb17fc2de4b1d98862e9a3dcc3d70f72098a572cbc313ba2e742838bc0959f09fc9284acd814202940174ab38142029450ac1d709b6212a4cdcb8b17360ab455b436386c6385a415d0b124fa13a4415496188260f5a47ac149251123b613d827d03bd23ae1fe8e7a91533a141ff8f7883bf077c2354867836606ac0c5411f902e040c08f80db04e90d269cd886706920d3c6e948679f5a0d2c6f6443988a210e4512483996462ba40118b0e901b15dc2bc8adf121e0acc5b64617975e276c5cd820b176d18467c38dc71d7a44547bd45d38a920b9a2c5d3db15ca243c83345498c2a1d3a2a1cba3090e2e9205fc0bf1019107e387832a85f33fdc7d8834d1be10bd634182f4846b4f6c5ed815516610726341852282b31a0441c4031806205640e486190432087417c939f27360a0411a875f13364b9c8d2896085f300c40ac8551050218641ae8542839300c40ac861906ba107c0e482f8883f15c401881590b8a186430b821d013e23a4308833c85f351842b885511846314c5ae8c5103aa05520e4c03102b2185c10e809f0ae2171430c821f05f218446e881c885f334c41ca8cd2839318641ae85c528c2369a0acc0310432087410f81c90a9214342e4875f0b9a097c914838523d60d74975858b02b24e7c474833d26323fec475841f076a0ebc17c8dc28b170e1435992e102b24e7c9cd844515a105661ae81588a9300c432d81c9043a14342b3857106ba027c10f85490b82168c50a84c50b163f3445d458b98b236ac54c45498062196c0e484c50a1a15c41ae85b3043e173c12f87f904ee09fc54c8a2927363f3456642f98ba60be437e41c98a9200c410e82190a1a07242e4875f0b9a097c914838523d616cc10f85510b1518260b98e5e8b1710a40c981591f8a2b4456b85290b1618220acc19317ca430c9f08b1d02b11526018850d0392173412f9229070a47ac19d90c327c23ea41f48e86839300c428692eb043a027c10f85710ace196c0e488a90b9e065438c85a30292534c3fc934d0a9206d46988cd3072a041c47645498a1a173c2d1865b0cae219c2a483b5132a11ec47648a9839200c432d86570ace10a428685b3043a027c10f855104be170413b827f0ff21fa4237846d099636a40d685210d2e37442ba88f511522acc6134acd9846315460e8bee839300c432d85670a1a4bac10e809f06ae2b340ca8acf099607249884acf8062143410e809f06ae2b342e785a30676087c5678d3119a647441ca8b15a7c2430a567c0310a1a087404f8357159a173c2d1865b0cae159c2b8821f10ce152499683b508d6265423d81490ff223b2566c65b0cae170413f87e90a420c940d684cb08d51c6638c828495672fac5338adb0d421a1254dd2cd212529e67849278945f11142168c888be32dbc56b432b865617c250ad39b1427111403045438506150a06fc0df084d271e09f81be8977110c25d499b887e2e4a4c5d34b1b8a1c5a4c4cbab130f2f4c4a48a56930b269c4ec894913bd205e00a881692ef4d2c6e28d2a92c714a474d4961888e042247acb6118d215e44c548e5888a111c45bca7115420acc51648a9a59a1a9417390930e9e2fcc30a8a7c9103098c40e87d48eeb29d462a8c5713fe36145f745d39fb20d346f044c9903a36546be82f7869a22da136c5ff27a908ee28c92548063087417b826d006208643318e571c5e08ec8d28977130e2e4c1ae8c11087e4e6a11dc21f043a0bdc0188663043209b46e284c903260a140eb819102c649f485b8e65047611dc06544c9a02e4d2c13a86810ee90bde17b826d0062086410e86631cae38bc9c784c912ee261c2d344c9843a08643318e2f1cae087c2a884c90ae2174c4b080610d4214a455b8b2b13b62ee45d645d3843a08643318dc502020514a5b8e6489932474559817911010cb62178449149d09b6018828104fe09b41ae92e1065909b613f82770502) (ReplayFast.packedGroup 6 0x169c30b41cf921a373412341598062049c1cd808b043e23f2093c08b21e600c2092d26f1bd1032e54f8a2b056629ba045c0df04320874018850f0116032c2b885690da2049422f845300c226242548d84824b518426284c7050a19fc0d38127054e0d52065c08b01be087410f80310a1e05641a8845f08a64c442309155209a005c0e780cb20a204920e7c0010ace1abc2f78630824b01844c28d85039e04945de41cf812a381c72683ef1c89056606f8ec7039e032c4c880310a1e15cc9e2827901160cec06f8219043a087c2a882f50bf21ac45b785410b4e18742f490cd209a3804009801706724144597830f179a10c42038a470a320562187cf7d1b963afc7c98f010a3a189217ac031039e022c06f8219043a0a142878573019641344c58017061e0bd4126430f861e0d5619685a717fe3e5a0e7d45b01bd049652589491739022e06f8031039e022c214835108be1184092830304ee037c0188279029a086410e80010aa20e3c12383550c7625a467943558336326a123cf8b07ce3e0a0cdcad702121a844068a9b0b1a4f1c4fe8adf0f8e02dc30a87f502f22b220a6c3bd077e1a0c24a412581be022c230845308be00c41a88429039e09e410c821d0a1e15449e2857301964a541de812524ea256c78e814d04c60f5c116819b16320d52092d04d04ee0492045c27f0115049600b804b1841022e01881cf04f2037c10c821d043e000428782470ad20c0c2639461098a069c0d586810cfe4f0c04583e3116a04921f1c277071e0f8c24fc8431f090f8e41d8c92871f4eac40e826286ab4df456e4247843a00c428781cf0ae6037c10c824705eb3c740d384c6848f00c4287904d002e08748668263039e032c13b824e839f037c3578571043a00c428790cd209a098c00b866504ee3a820cdd2cd0336073c84993a30d5215dc2bc874f16d6185459d41cf839e360c64a83c71915073e352894905ce15245fe419b8336424c2bb85791471066e5488a5f147e066c4db4159979a056488b8bd11dce0f8c7314159889210bc4d881d10c021124217914914750486722838f1fa9037e018850f043a086406f8307061a012c1178e350502098c13f8277159e2a6440e8c9281bf087410f80df0326073c71a40df81be048423280310852073c0ac8279043a087c287855122fa45545e180d9193206440e08354824304840e78246824300c428780df00020bd42b487c10606073c10e821f0aa20a0c5e18121112e12ec64942f5839e00c428790cd048d073e14080df843a037c10f81cf16d1091e10e821f16d1037e10e81cf00620bd4181856902b21acc13c82190a1e091c1a8827f04c600042358da9093e1a2c28a82771b56207406f451589d216bca348582893f36a447385a90b5e244a123c21d039e0bd42b4849f04fe098c1ad932d048d127e10e81cf043e00c417a856902b2086413f800104c6064c18186b304f2143c1238da9024a18ec24f412589ea0c94092424787ae38e20e7c03105ea0c0c2b480010a1e073c2b681490062143c00082f50ad20c0c0e7821d043e1454348868b17860d6c60382470b611456018850f00020bd42b48303039e15b409f8145070a056435982790432087410f8515202603cc3fe81910a7a25b4860882b0c5e20ca2b6cc9f05091456018827904320874000850f020a036c06c82a10a29073e129803105ea0c0c2b4815904f2086410e821f0002143c3e686910d161a5415181cf02920d442f5856d1146405c8778c0891474eac07f80d7114515b60a484e918d2404c1df8582839f0e1413c8219043a22c40e78ad119962b5c56a8fef0a4a12142b647cd80620bd4181856902b21acc10e821f0002143c478814906a217ac6d487cd0a4613d23e6d0af01fe405c3e681b5035a0642478c25300620bd41818569070a056413c8219043a000428788b10a2a0a8406c827f01fd22c61818219043a087c2878b9501ea405c809853d12da406c41588328a7b057c0454515893e13d428a853d08e242dc6498ccb10870fcc7c5453d9e5215b46658f591d7a3e2c797853d1f0115b67948fd71e963b747f98f650a7b0bbc29e91f70a12165c817449f8d66127c0e788e115a9073e6ec81ce893f13a4421892a85eb05643598219043a087c018850f278a15cc713819305ea15042d3856d08522b942788ac1093e2b1a2b6c21d043e389c0c982f502b2086435980310a1e4f142b985410ad90bd60ac86b30062143c2b9821d1c4e098c17a821f0326032c10c88b124ea0d8a458d20d049d15062a082db061e0bd4478456d8b4e376403042f585ba09cc29f4159843a0004018850f0ace056417a86ad11620d4431842f5843a087c2b880310ada4a540c984290aa20bd44c08ae527b6128455a42f5806215b42b89295043a159c287815905ea0d44291821f032609fc131935f08d6519c53c8e8b06c52cbe5d08b2f179e2e3c87b8abc96d3064c71a456d843a087c71981930ada38d2487ce21252d15b613f8277043a087c2a88e330326098c1ad8d8d131e4c3480d856d063e15dc4878579093a2da26c6c0e71b1938e680d898e9c6715c4713d2950061388624384a1157d385e1e083bf0b020cda5b7c45f16de0f02702cb2108020f9c74b4dd99f0a3e1c2ff8f8a8c2f3e1c27880610c2e14a45614dcd924e2b4456b85291fd20fa474d48399072))))) (q (q (q (q (ReplayFast.packedGroup 6 0x260686e909c92db027c403895892cf00c449bc967011624da4b3d07712ce1444491496792ce1fe24b4c27f08d5259e83b82cd1e42012c05590130236316c4adc3a9242e088208dc5a504b2046c944494d936a29b451e9175152d16a62d485051fe9250606388450a950a5614a82e69273325c6238a0f22ea2dd249bc57121e515fe2bf907e91c71a044714931974a24ae2428ba2924702ac052904c8c0b1a9430249018a0a240248bc6372639244e4fa8b4d186e30d44528a68921f27fc627943918a924362e2846c920f105c0df42f5813e0bd247ec28108d923c601e91fb208523b630c92ea91cf476489291e48843109421086810d12120440048e181f60132465c58d0e3922d62c2894c91631e740d190d4915b073421e93c8914b02d42bc87f29147072c03184510d4a50cc8a146dd816e1fbc18986dc913350940d48f9e912f424c3a986e30efa4c0c06348958a720832428c03f227a418a423d3d30aa90e2e1c589d7199d210e2848894907f3ebc1c68fa690771a0c4834839a11a3fc2401c69704e6200a415cc59087e28ba20dc0372355016620d8058904b096c5c9482188762c4a40fc2d705a62faa0bdc6a302f520366e78f79069a3e6a3fed105281e44623faca210566299a3f4d18d1cfe05d471547cd8cf24a62185d48d06151f0619a8453067117be57085ee8a3f147c7de41299be23fdc1a38fd080b30164094476b868e38ea3afcaf715de10f451047318bd24b02394c46b275211ba20bc4170e511bde03980711e890f6e1ed8338822b2fc453b811514b51b1e0bf89c68d672eec5db855b175919d61ee83f31fd9199622282e28a43148419b465ba7f23b2231dc5050b5918c66c8860a86d701cc1b546179f9e37bc77093251fe9180628894648973137425c45ef98822b8a2f5c2a7084d16c63438bdc8b5b16a477485011dd516a627f84fb09f23bb22c6c5292851162e0f893951751160e0df8937010d0a9604f82a52972259a2b3c5852655121e14a84868a970a542a581cb13ed152e14a848714d9143e0508a1489d32e1c8808bd28927248c49c448783a62262239cc75107d0df61be847c81fb05fc07e43238026007c1914409812a28621c7d2cd143d00160028e148117087404541c98d020722002c409000a121c5ec41cf839e2e9206fc0df08e62c0458f8493162d0a861508ceb10410d5608191c7071d09c61388bdf094a2f02138c49909362f1a0cdcf971f1a0fbc73f4121864225aa045c21f0432154400080310036143c045857107360484140827704fe097c12a88df0b9247ac3af885703361cc41fa883283370d44214819319363674398840707d205340cd8f82824300c4045839b0ae2143c00d85cd10ca186400094a710ae1734a30856c8117006c000812101160a0413f92290cae196c2e087e906b6131419289410a41022e10f803100363c840c981210a1e152c2b386570cb609c42e785a306b613140458285213e11fc1b1408b8b9e168c274854b0aa200044568fbd10ae022a138c01b000200c4287854b0ace065432d904d002a087c790819302421bdc1ad84c504e20c840da837f21a20d8a090c21f0062006c790850f0432154400083510c3248a482692eb0ace196c3fc8015002e160c13f85c10fd2162c1bf84291e42367462581212476114c514835482431cc41f481208b170cac4b5849508d5160e00d8619006248a428792eb043e3c843fc865b0ace00040ca8227262238d22c0c4ff03f9089e11388ec8a5f13fc8fe852e8ae7265ca5043558b160d522b6ce5d17be123c5ea440b98f21214639429d8122017497440df8816037a043c08705390ba622082e88657160419545698c7e335a2a0c6750d8d14f616a88468a3b004c48b451589c222d2278c0470ed512ee0418824883f0b5c498440791c22e421aacae316360d5458643e381564d8a191c32318f50efe01e8850877b1f9c0c8438f81ae109a1bbc0a900990d562bb8a9a82374a9497d811b0ff90bd680990171196064211ac23516522c745d242a78d0236a20e7c1d313b1056604a8a5481bf4e4c1bb408b921e260200dc0010062087c10e80df00360764045839b20264b8411790170322012c68e87e706a2016a093c45f2349022e00d821d043e00c494a81928037037c10c821d000200c4287808b024e0e6c2b8801b0bf21ac4a3084cb061a11540d580131c2e37d414081590b4e18420acc6b10996069c153868b103e229200dc1270ae200c41cd808b01be086410e821f0a1e056400d94d31d8e0c3433f84570026073c17a8e7d08023e2a17ac5a71c5e0a9c0d98e1706a9073e13f801b8aa200c4287821f043a086406f808b024e0e6c2b88159039e11b417a82852696371400d82439f060fa473e401ba69615c400085a70486006c20f8355964250fc4398838861f27f44df89f3055a272217ac21f02b23804018812707360e1410c821d05ea38a46e38ebd1f0e13c46d991d324290bd610e8159011600c409382630aa2143c10f821901be0e6c2b881cf08da000413b82f51aee1a2c2d6801b06560c3a17ac21d02b2098c04585510062143c10f821901be049c1cd8571039e11b40008277103a0bd431d93c3003606cca36830f90e62b9c6e1883885eb249c5688ad7164214a42008e9a839f131c26281a7035619fc34182a709020f041868017039e) (ReplayFast.packedGroup 6 0x355c2ff81331ad2097c67741c7996e022c6b18d0721961c043b18d110676357427c92af02562ec42fc850f06b634fc43891ca82b710c464740eb838e4f1c1c7401181d6004469883ff195903ae008820701d6087465f40eb802232bc0ad8d3109120cec47489f307fa3302014c4fd17c100460ad8d311a02081c6ae8d11069a1464027803905d6078c16e8215043a0e2c6868cf7072e26c403892a90eb600a442887610bf204ac00880eb050a096c671438b869a12246b1420780623574698820702b6023416d8221242e0e2c27e8d1105ba16c436d91d104be23a414293e102561e5c65746db89fa0d841a692a927c21d8467e8ce31a061b6c039948886c332bc6598cad06c232d22d8cd31246e344428c85f90c3246b46ab436182e623c20adccd30742056a103c207249234c46888d0702b648dc1d08cdb198e337467082210a32165c10088f92431081e69882db011a218c90b838b040e35b4686910d197d081e698808d071600fc1b08d31011a0e2c37e93e10e121c1444186d90f76081c6a4834d1969081e68880730a6e081ca44909b0b6207fc69d43619a16340c67e8d0f195e0d3429b83609643033c0784b1f8b464722589c43108922c4a58ec4132475242635489089637487404c806d04512c1e22c835a854f0a9c4944ae795ce3a0c0bc8e0c8f67013c57f85ff0f652bfe1a7855c8f671ecc40d4aef85ae176c94d47bd89f6161c2fe87bd0ac12ba6209846c95cf05dc0ba8e2c8023023c02e80109207240c85d4ae587ea10041f48ffc92bb0fd44ae4a77a08a1cb453b4835851220d253bc59723e500d653b8e5b006a367a570cfd30e492b7e164822095a742fc960453f89ea1bd429f866693cf0e6472440bf810a02fc1bf438d871a3f62409c11d0f7e204a348d48713cd183e9c280ac8043007401044f389da13ca278c3a109e105a604f81688a970bc430741998a0a0662118c351046114f635782a8890f15c451742ad8d220ab2071c54b097e121a043c0e3010d0a46148853c959341bc60d451da8c6314208fc6bd023d14561cb8d448043008428e44f389e614521dec09f0779249627d8b5c8c83249418d416d82da19049e14ab3858220b2458c8b123052a6e0259024838f070c0e281c713550f6e20983da8bef1abc22985f69523477c0184a7993c64f6c4ec4a77806e01046c5488d911a31943558c2894db29b4354869f18f929b661a869d1871297e8e1884483330e4403990cb033214dc1c888f1092e439a52dc3850fa128ee0288037083607c43ed91150b3a072c38086a1245e51420ffc03703e61c0c3d884ff0a320d3491981ff1343112495741ff8a32013c01b81f30e021c340ff87030f621c2436784ff069a48cc03392a7255e1a844d0476b9af61dac7244a399ec23f0c9798e8c93ef06cc80a8e1693e7052412f92f7020223649324923824617aa307c1e72461108601781af02464b7421045738d021a24348860e8a1f1a1ca3c43a18742143c69883fd1ad1143e34381ad099615cc287814914fe06ec0de8693008e11bc235835100b6109c06e89f72755143e2b981ad0d0e133451c827f1aae06ec349850f084618ba287ca3913e603745f98001037606f402389230a1e138402d8327216128e60d68687099a27cc6ab857303761a4c0238a7f2036108c628842501ba0c9c4fbc0a1005d27ce34381ad099a355c2b9868f036a1a4c023830d15321f4441584e1073a4ce22b9c04705060a0408089f3067617e46888d5d0ae6341a4f9c0ab0fa116c66b7864f1ad90e864f983a10a22248c12f81010506173410d85b093e734c48e883f11aad27c609592af196d18ae3158bab059a2ad2315c2c9058e2ba2119c62b0466452a4e3c001156522d60eb909f031d184e74883ef1fa103f606c80fc82d305a485445d38c2611b2156c68104e611ca0fdc9f703f6174c45a82ad04fe29a245ac5d314c609fc4fb45d393e207ec0e189f70502306445a827717d20aac15689c7181e11442e949f193ee09dc4f98c16938f022c4fb8281183230144f889c7182a113c2838c16938f27dc13b8be9021e0b5c1408c1903f6271c58382ab04ce304c224802d016a2d1a517c031011643ca514c913184522d63508c1683f707ec4e247c78d520b4c2ed91b90e3907ee56e81d113ee305c1408c1914522c0451781fb0b6622d4575852911464e242228fef14461f1c22b87d90d862bf245ac9c7160e1abc56e89f7211e288c22492610bb609dc5f441fb95ba305c15589c7160e27dc1408c1914522c0451786af0d5207441698ad310f221f40fd8aff09620d4c29485250a4e2bac8478a23274611244a490930e962bf445a84530bf63fca514ca29183128be2bc8aa89453271450ac4410a0d27f628389c493ef2e7455c82ad171927ce5f48add138e2c1c15589f313ee099c2488c3093ef2b7424e8c1493e727cc60c89f5011625f461149f385022e724ebc08d227d271e4e393ad15b9271e1599470828f0a1c90b400b80160174a0d4141828e050467249bf8a224ab24d8c3972121265e28c81fd89fe013c0fe47e5a14649048c591cb0762489a23ac7e508e9264600492548b3b13fc90a83470b391b5e27f834700a2106a158c07120521b5c3dd91d5013a0ac48f2498b8a7214dc7a3460f8d2e183c56281949313512c8c54985958a173c0ca85a31251)) (q (ReplayFast.packedGroup 6 0x381235bcab709222eca34bc52b084d1a562b5851111b21d04349d1a302011a3e70c83971e31182670986091d811a1e2d986688023004440945f7802217da29fc0110a7d15ce00885728843004421046738022229a0a0c0110281192e00888028a430044290462d80221b1a20bc011082d160e00885828c4b004435b45fb80221ee22f9c01119bd16c60088a088a8f00442a34181802206021bdc01106f5167e00888ae8b2700442f94581802222220d7c011035d14ae00888008a1f00443f144fd80221efa239c0110b3d10b60088780830b00440c2440780221bea003c011000d0fe60088696837f00440df43f78ab2111c2168a8e87b70d3c8194115822a314c61184ef14e90e860088906871f00440be8905030606ba1c5c35b2559096612c903086c3192c203434d8a0a47fa16ec1cb0da90b6e0e88577016e225c38e41c383864cd2168c74d0a521f32150c6cb232624ca11dc4ff047509ae9c88b2884470fdc1fc8e9e840f05248e3400385121414329853905721d0c3a390450e0e083400181f0838f01043a241bd87260e1c7ed41bb9f060f947b841b794c2132a0dac38d1dd106b64cc801a8153027c10b80a90541061e1a68ff480cf44a41ab40118022341a032c0730a6e454a008c18700ca004403386010a220b6c956946f1976483c655838509fe07c438486d9035a32c490b821506c106b600880670c0232b40ba91d8830f019492980110a22019c956946f1aba485438486d9006e18040d68cc3030e33b4103948b19ea087467341ad8022144403392ad28de357490a87090db213fc1c2803705b606b4663817523b223c468992171a4106b603380110a224ab466980cf09fe00440338511061a005ca378d11009e180434781b50de6061c2408ed107d2351a0c3d2150e121b6401b81c6812f00dc1a793d480cb35a46ae8cb7035a341c1c58187006e06dc0de8347012e0194688851903e21c0438387030fa61ec429582230375081e1038cc2837700446778d3f1a9e05243fb84130375088e03380111a22078c178859527d21bfc2a98c8d1ac50816a3284e1239101961a381b7006e344402785190716485438087090e0a1c0c38686cf0db21eec3d89179236a0fbc295820500ca15e416893a3044609aa168c9fb05022762135c4290e9e1d2c3c2908522022c6c6668cd9082606ec4ef422380ce296c00842058af2018c10282230e3a45d40e890930ea614e437187cb14a9088e5388281148d0816141820384fe018204bc1ad037a0d1c68381b71a22013c1c585290bfa025c90a91a90e021c348bc8429040609fc5d387230bc22f6c3a784570f0a44045e7420394de1c8c2878a96812f17f40d681bd0a52341c0db8429006e34441c5818700c607c4380870d22f2043c04b89f902e32f1442a40979a2200dc0f887010e1a46d48bc872d0e1617f4027851902620b442cb80cf25e605c4177800f012e088c1128202812f07c438486d92432019c00880ef0fa20e1404b41719a22078c37f86b502e215ec102862d02ae02e4650826a85a304c4688803703e21c043869179236a17ec2fe804f0a321b2c39c87350e6e1c9c3a582e7126a0b442db8d1103c61bfc2bd8229017203b435a42d19a22078c16d822505a21bfc1028c0a85a30b442c985950f5232a48f48ca2837b341c0db8429006e344402785190716019c0f182db05ba07c43ed93d5255e1c0438185f90bfa04ac0e5870d0f620a148bc91b5254e006c0de838f0d961ce439a87270e9642749d182011806246456f820525de30aa1c7c0e91a221c348da8579016a45e4396804f00ce078c11680cf25e6098c10a82c7040645d4662891915b6023c35a42039a22329c14841bd821e072c0338d1103c60b6c27781371806246437590850e6a427497282030ce506de68885191aae0d3c0db41ad9a22146468381bd196e06b46ab81b78bfe18920d6c0670022477c1d081870d1e1a1c0d681b5071e198424081b719ea193463084cb090a319a0dbc4291a22013c0468d0707160b7490a87db036e4abc38085f90bfa04ac0e5870d050a45e48da80b50436185436f80c6837b341c0c381bd1aae0d3c65b41bd871e0e8490780670022477c0de8cbf196a193490141bd871e0d1c0de438f80ce00441ce87d0837b06f41f38d4e837b1a3c0da801100ce120434a81bd061a34fc1e084dd09c20f6a1c5c4ff240d06ee033827f11f9061e28781bb002e0e2c0c384290022019c183916909c232dc50e8d5d1a9e0d1c82884131a7d06ee00886950d0e0e2c0dd816f00921a3c16d869300360e3c90b882704410e3e008804907510e2e0c38067159d06ee0c381bb07160a040c3842905ba1a54343801708e600440258067196e341c50e8cef1a46357427f80cf14f2018ca0d41bb802e1a5434382dd025609fc23980110096341c6b48cef1a46033c37341878022012c03381bb035a355c0a5818715310e2e033846e840f066467641c7870a0b6c90b920b1a35019e6838cb70a1e0cec6888d5d0a32081c0e383a1241e14bc9d381ed09fe1c2436787010e1a09fc10d804f255e45e48da8067016a3444027850f01c6071c1d0808d067633bc4a0855d0c2a1b7a103c1c70742483c19d8d1105ba357427f93d50bf227c414241c799a632dc0458d11009e0cec0088d631aba341c27c851917624abc2c081c706a2) (ReplayFast.packedGroup 6 0x11c214868f036e4eac69985110c02402c2638c8114fe317447b41b78102009c023818902fa027c1c791c71a66009c34785110c02402c0db847d1901020618b8d4080af0c5c013868f0632168c67880472162015c19f834109fa020408e841d1a4e06249d54341804e011c347800101ba00bc12f82588237000406e8047005e096419f93ab099a0e3c340866e8103009c34785a32162011c18b84b500fa020c040811b09fa107468f8d191a7a0e1c3e4433f83b607649d54057804e1a3c00080dd238a011c02b811b067e069c0c1900f04c251ec1a0802f010602041b287770e3e1c2c37e8cfb19fe341494f8cf886cb009c0408083095e0d948688ad486cb34a41b68d148683009c90083851a12133c65c4057804e000406e8047062e01f401780571a810cfe013868f067e06c412f84f0867f009c34785a32162000402381bf085a4d3c091431987be354218bccb91abe0cfc6998319062e1db219fc33f0d1e14449568026867f0cec01380490d1e144465c875b23da40d480587671aca0e141b28d4284b31fac11892228237046c12c4027867e35941a08cf1004e1a3c1f28d510b460d9c130922086cf34b466a8179004e0f946a883f11ab20d04678868f0b4647246a082fb072a143c684802719aa12d4259850b25e221443ac800928a50cfe013834119e21a3c1f883e51ab235442d191c91a820cfc6af434187fe009a19fccd5004e00fc19f8340804f1a3c013833b1a6618042888cf11abe0c3465c8367002e0d1c6ac8d41163a1da21b3ccb9069e357a0c6c16303b20632013c02719aa1a3c6998cf106ce05d4281946f19aa05d4281868f096a12c4259865b0f022c2c584845302d51e0666a8175096650b457e83990116359232dc175096a12cc2578b0d16220c7c6a08cb90cb63422281c68f0a2212d425884b3095e140c1818781161a222c58b8b1106de224c8a847818d1e14449bf812123d61da61f48d508a0712d425884af15da2bcc8ab8af086cf4d1c0b78cd519e21a3c3b48d5919720d9c281465b9abe512c3c04367870a1e443c78795209e1c2c1b3865b1ac91e4634784b1095e12b432183e90f71140ea3e8d090a06357a3b4c3f519e1009e66a868f004e34cc7908601070a0d4465c8d5f1ab234243b486bf02de1efca2487948ed3097c34746bf95360f2e1ee8d50862f1c2c90a8d08804f350434784b1096612bc6998f21070a357c18b87690ece1afc3c8877306ce359427c87971a5a09841e5816f095a190c2e685f9004e32e21e5c04b0d1e12c42598a9b04b204146a88d25019a0f2a3dfc68f096212bc25683dd0c861ee64328d508f2f12c425781790ca612b23c0c3170eb632f21b2c77306c91d86056813f028a13f23adc4b50966513a379c1410c1d18f631e876c8d1f35ac684868f080233c2347c3f31ab20ff469983e71aa21a3c6a0820586a20812347c4b51abe262465c465ba1963422281d215256e35021a0c50306810d9e1c2839b06ce350a287c33f1abd0e5666a83951a65140e82b83168683140c69c4319896a12cc0288341063104d603182dd221e04d223bcae10f41118e3478f0487833e647b68f54833739f46d3819a8703257473e4331a57a0f4a118c75b0462521c10d9358846308c43ad86f308c2115c23188d908ee05bc09583c10a1e00c43b083d707aa0f4ca0b80cd004a13b484a838127f60cc45d6941b0cb51d863b086f311b2118c13f85cc8ec304ac23b86f308ae11843ad82310a1e0f0484a8d9517ae4abc735450fa8de1f448b4801707aa36646f48fe90dae3f221e0cdd106664a4c3e843339ba245a4a02418b842a085c490818a86633a7c600944084631bcc230845708ee075c1988231298a1f4418381b302be058c00984df0702385a198c75b0de6115c23188d903ae0cc40c9818d26b206cc2878b2710210cc637981d709961a0c22b875b08c6236423b8333035e015c0b1850f06620f0480a925910210cc6379833300ae115c0eb81af02c6143c230875b08c6236419888df10210cce379846108ae11dc199833709ce27dc0eb88190eb7052437947458026007442547438e3a4de4962473583a23e3a37dc1d70002271c05080a5035e05f442546f79e2201a2379c1d7098d1b9e14185cc8dbf03e4a408119213e075c16389c7031519ee188835a88f30e2c1ac4227805e0f3c42d41218ae21abc11382c9000211e42e0867b2776048495684c506a2148a090c2270dbe1abc2b882c9224e000423c85c10cf614fc13388d905261314a6984cb044206ac948812128da243236fc5710751089e23c82270c32516a338c5050ce207c2319c6330cb2448a291d1270a4614fa363ce010dee1b9c0f887010e121c3436c809d0d8e45e436f8e6e8dcf13fc73083e91dc910e621c875e844f11e4357867b098a534c00085cf0b4a15cc113828488f31b6c23c452b931e2b941f98e9e88f31abc29584c508a61b9c23c85710cc11b9e46c91a30dcd14ae33d830d002e23648d186af0dce15c415492c30a551b9e0808e048b1707cc2c546df82ea386a24ac49512d51b6e2b887408dab276c5cd8bb729522eba363cd9302ea360214bc151052d1a564108a2c8cf714442b587410d5e1b1c34a92c305521abc8d182850cf617cc70246c78ad614443a086af0cc21a5431b90bf060209f413d86c704ea1c6498d46c78fda))) (q (q (ReplayFast.packedGroup 6 0x848f191ed00fa13dc270828104ee09fc19d821702de030c1ec80df04c603a4001c24702820f9c0018fea828337c47e88ee314763fda001cf491db6000c7b140df91ea093c15f917f03b22592061c0f504c602b69de8e04805f02b40249035005d02b60249247043e44448f1903509c200843a083d901be11849b18e0480fb00848888049066e478c26f9079005e01f40c18ddf08c209640a68817018619ca03ec02f0042478c27091ed2222086c3348e050d2215b2017c02f00920504080402f804238148f184e124b5008602480210de6008486684e509c20cdc88892951e4203a4024808d0852058c0db81830312085c050802f216203741d08b0708b6114c20a917d015e124c03e8277103901f6071887f15924f6c3a787530dda1b8c5fc8941141a28442ad8616805f058c971837d0cfe1a2c8788323120a09c2010c21b013e44440248337044e008490080ad248e059c47b889100fa1a242d590510742458422981dc8043444419b82270436027c0248c99236e058c050887b290e43bc0c7867f0d1640d40eb854308d60f3c010802e8a872c1c2fd8270844f086c024833701060a4c49b887b290e402c81a84df0afe1a2c971822707ae098c1384227813e008411344dd868e3a6a19bd47d06a20c1c26e87d100260cdc20990c91c09148614391228a37010491c43418f120d02287c64d1f1113f67038e87072e3a7201fc50511e100e601f8039008a35ca27dc4fb09fa2882234c4cb08d1140e0889342886b259c893414b8222072c03186dc823b047457e850315ba052c580843513fa2c0a0a5cadd0a06052c511811d15fa09ec565842f023a2bf428186a50296288c4e281d105ce1d3c3ec8b030a362bac23087850cf644020a5c503023a252457e411d8a06052c575811d16021c8c56e411d95ba140c08e8a2302962bac45189c48297140c4e2850f16022b740a58a23089e141c581450f95ba052c96685030d4a0b9c3a887c30ea61df44e2942d15f602dc202887910fa2c0c2878577286243b494292c50e6a14dc29285270622472c03993410ece410456587730f4a18a4257450f938a2c0c354881515f5140e582828115710d662ab8553229d052e56e814b0a062c120a5cadd0d4a27140e882e70ea61e7c08e8b010882466a08ecb03138a0474a168aeb088a232a08ec9c516061c743a9877d03b6115c08e8afb258a008c1888aeb06b253840a5827f1535140e58192e71602140c3d18755138a1aa43a481fb055621e443e86e11551140e08e89c510a60c44580874315f61fc4575843f09a113f60778a4889f703bc55b44d981160882266c53705de13ec28c81e30dfe1c04a50446788fe041ca538638879b281439a8c2a876b1a9439a43798d46297a1b4c07d00ae205a1a2c8871c7e0d146bf431796be34d4500429b808e1d846744273806e4f9a12bc46d29a6119a126c1bd107d07ae31c847f079a0de2073c65f03d60da41ae80e704fa140a073c25709fa039c139831681cf197c0f5821b01ce0da42d282570536197432c83d7020e0b0c1268025003e133429083ab20f60cf45d640e78bea0c5c1b4916304ae1c5c3f685a501ce0f642c883b50cb219742c9801d271a197c2e7851121ad0da6281827b0cba0b0c32c82570c9615d4a66865f0b4a093426c80250a0609cc2d8861903d6086c8398215003e1fb494e816104ca10a415585b30c86150c1b48dd11a56243c5ce43699d9e41cc2c983af0a1e3b3c70090c303e21c143dd8701209e03ac8398ffb1802244c4a98369183e390c36385888a87197c0f58ecf04ae0b0c10d90730fda4a7428182650676143e70090c327c207c4380870d0a1e3eb48bc8f048a1f53546ea450384ae13f616191dc89b3435c0f5c21b04ae16940f585110586093412494cd002e00942e7903509b20ea2278c0370ce1136632e86590ee21ccc4ce4161859a0582266c5a503d6433c96f85110e1d12d62148e3c82c3058425a867f09b213342e387ed203e23640558dde896b13c426685c702c212cc3f6901f253a236433381930d3202340558a65096913c62d284cd0b8e058413d824882c344ac0b084fd04f61c5427844fd8966133446c912b0a22085c1d6820120e634bc27e89f5186630d448f8b4d123630dc370878689fb4f6c5b28a0722ea31da278c2171109136648b929d0325133e811942a899b12cc97544b5896a150c5ce44b5a7b6278c69a8b308967121c16684b18d5a245c2e28283096208842a38213102e064a258c0ab0b8a1ab483e88d91bbd009e0138aee895f009c3e3442d804e159a148c0270521107601384d887e3009ca5543df804e46fa1e5c027225d0e5601387a8870f009c37c41a5804e06921b6c0270d890d9e013867c86cb009c3d64341804e1eaa18cc0270f4d0c5e32e865907f106de0c48668822f236423740a391d622a203fc97918ce12a45794057827e05142784027862e350402b807f1a66009c347804901030d4446d405780ae0ffc678405780ae35643478b1f07ca354203fcd5900af0fd46788057004e060c023814527560f2a02bc057010210a401380a3000201fc08b817d035e136a08bc057014600040138047085201fc08b8d3308521a3c9f786be80ff009c347807d010601fc2169131096212cc257847d098e3212051c0270d1e06dc9c280a31e4234ca0dbc081004e) (ReplayFast.packedGroup 6 0x2f52122c1af07760ce210fc31f09a9084e84289d70451081e61482b315ed077e22b93010d02441a062c231018906fe2bb86a722d506de5d68bc113ba2cb422580b506f106b6003948083230c0c27993cc83070734104417f9afa2f5c9ea8e6a82fb2454122892e82bf01d4a434141a8de43cc29e413f8f4243a4114411f846209fc5d2411580060d5a07cc8411dad03de5b19175185503ce0b881cb17d630ac4ab8c2881b717fc42140af8a1e3e2a03ac0f30306011c0038281031202bc25994a701b6471c0818fc10bf20afc0be8217015601d4790835d0692167c608861081eb19d464940af81e60a040c18047000e19cc06d91c702063f0405792e1011a324c2a2843708561aa439a40f3800e4d3c06d92e1030603d406e8189013e05f40038047238e097c1c7835b15324e944468905011a03dc091842101e603040df839f015e3e144278435079903de07a80dd0312027c0038047238e09dc1c780db25c20d6c54c93a501d242c4270838b043e20e41f1811481eb011c00382bf01b64b840c480f506d20a1425a80f70b9a324a07bc09f086a21fa07ac25f01b6062404f80f501ee0e3c1ad40f7800e4d3a07ad2e1000e2a6464940f38312027c023838f0cdd036e06d8183000e011c079846b01ea001c142800709961a0408f40f5800e4d3c00380f501ee0f8c00140f781e6036c0038189013e0e3c1ab846c81e703dc30c81b70c36011c0c1800701560a0408184cb01e503de06d8183000e03dc30d808b08d103de045846c81b7062404f8183000e0284403813f01f2036c07b84550e320e3c2138681099503de09f800708de04fc05580f681b704fc0038047040e494407c80ab2696104c09f89f3043e06dc001800701d211546e880db0ee904fe02388f508b2114c0558003000e077c07a8189013e2b34193835681f3001c95940f78306186c26585f9000627cc21481890002028454881b701ee0e3c13840f79ba218444278c67140a30ac2838c6a81b72a444f981b70156001c06d845501e60a0495840f381ea09c206dc001100e001c07980f501b61c62079c9f3070a000c0189095000202340c1817d159a06dc0df81af015e37444f9814901d211bc265869901e630a439a8a0281e705042dc83cc817f4964131405780021d1201fc8b5000f0a0c07c817f000e121c0d6400782fe00fc09f8149050603cc07b80f901d208c40eb8001000e015c37d835b22223b3c19e8567086a19a42128ac5175a20ac05f93b2800f429c0c8822102be001c3348ac52245001e0af85cd0426137c27690cd000e198a0bfc03f03ae0c8c8b380ab12b500fe0eb8001031205fc258857f035e136c042803f06460ea201fc231050605240c48001096205fc0eb857f035e136c04283a501f205bc7909295059a00fca5183f329250e961d2899506920d7480088ba8aff0b34191828301f217340a480e906b615fca2085671ff213e47fb457f94264e922b3c5cd0acd00fe7fc8fdd1dc600fc726450390ee15fa272c4e5158900fe1c8803e887710c4281414b8876052a279c5ed09e5151e31f854681bf1aa406f45b192ce0582139c04504e5105e288860c837306e420b45ab88be17da216c58708590d161a2889a8963051431644178352105a157c2af1d1a0f9475142af87fe506211ec7252139069614c85e50f8a02348a04113834a044c546849b150d06960898a8d018a12a408e41678bae0c62062ca69135a292c5448a370af20b4c0d28a7502262a3434e82c7047a298c31382af018a065c3a5820106321364046827702ce2974a1684b0847b0b1c51b8a89047a13641009174847b0b1c5448a370af2085ca0f80750c3e08f452e84af05022a2a0d2ca89135a29a438e87510f8628dc5a481a5151512c62f18a84822729a4544811311b2047448487530dc626b4258808d14aa28da258c1a509620a1416489ad145e29a45448221040245d451b44b184ee292a0d2c2811495044e5348a8720de1d443e187530dc61e7c54484d1034a047416689670cd226b451b84b10eae15541a78112834b127454341138af229a40e88a8b022609942d58352822715e405a8a6903a20b4c54586a51092213452e871d22ea450c39a84af0ea61d2c038853b006642143d081f700d21ae4364811303ca06922d5c579016a1a94292871d22861cd43a58033210a1e84027889d22dd137626e8e90899b064c26645938a2223b22c4c45b06b90b9617290e31819091625382448aff4b9c0804567a88205022a3c2110545150e09f8145037d00e601c8d171b3600cc70744e5820212cca5844cd9b3a0472249c2270dfd0196177806480cf0d6c1ab8067206a17342d1812127410dc61b88c3e887316dc26643cf869e1eca1d0c34f1035019601984f900c90e1e1c3872704510df630c88ee8647022c45c8030857f094c944407d829201f212cc5cd287e3a7a123d2112821089e2eb86210b6a1a6c18c92d2831f11548d2416794d22a244d694a9150505360228b608087010c02092fe81cb27645d38b29294a2e9206fc6a50d3e3272061c4390d2a1d7a047c03b0d7603c404792e880fb036c129917c805f264c23e40218d06132a003c0e526b5000e0249035066e00bc10d9111004201f40d481b929b24a54866800709ee13841ec821729b223d4074833b02de000a03ec21b005e012481a83372222)) (q (ReplayFast.packedGroup 6 0x12c646810312b64322079c6012192012c646946509c204141d483852196439c38385390e8e03cc7a88179028e0ae2079d0cb0e0e1d1c384879321920e146ad90e70a72135ca3284e10c02210c0a280f30a5203dc5024145870a10a485b847102f20aec9ed84ac820b39347088e491c9620141f387011c8a1d8c10290b11c7610148e58d7a8207040c066804b191a3fd486490490c023fe4a3284e109ee07bc380876307ce3fac10290b11f9e10148e58dee82070334864839d0c020e14a3284e109ee040c771839d1db219ac3db876304d23b7c10290b11daa10148e58d9e8207201438287bb12a6158c29b82171e7d03f60668601009643241c2946509ee32346e38f8b1f0e3af47c492150e0a1eec07e81031c520e743358f8082073e2404690e709ae210c0a485f907ce11bc2368f83067e104c17a93aa81fb18040258c8d015d03d63268f8a81e73fdc1f38fe8819b180424f804b061a13dc3e8860101d203340798281050600c428181031f82156421983f681e703a4300804b0fa20c3427b80cd003603cc3348203057e2a6454992e115a203fc933851c81e703a4300804b0fa20c3427b80cd003619a44278441088a19d4633833f098d03361c2801b1e2a3fcc76e8fef1fe2193ca508d5b0e021c142c3870d0f76158c26b8deb1086013c8bc85f90a52106c8328265021e19a407940678082019c07a80cd1e36096c01883e11e2503d612d803101fa03d41f08eda81eb03d407e85ff012e00c41f08de881fb03d40668ee308fe37c207ac01b1fea03347fb8edf042a086c7a684371c91036627c8ee0819b098430085110852012c07a80070002041401280d9028a150c066835a81eb3c8413080310a22012c21480fd020213948be86bd102e06249708467054e061480d84b30ba2168400d858107520ee496f40cd85062c9c25c85cf130a1974122847280cf010406680671fde3c5476e8ff30c020cec28c825b03fa37aa033c21500fa096c018801b00ce37c478d8ff901ea3d42033c14904b6012c30088bd0c32020403340f58a72079c7fb8fed1dc61ffc31d8519242a0bc48ca40cd8082096c01882b701ea0334134c3e71db503360a4915500ea00c400d80cd07ce3faa066c5090096040c066816f00620f9c7898fe91a9a3d8c7228597007a0e64865864d077e3324380876f15b2439c47387bd001209a438685850a6a0d9496a872b213903d612d80310b6603d215bc25b006201f464442438a7229da10ccdef1216371a0ccc133164101060cc80411e72085c10c907283333b240208f39042e38c410a8f711f5a06640bc896e8333010479c8217042a06647d39217050e11647d682191f5e3b2471890cb0e0a1eec2b085870b0a3dc438387470e021c3415b8213048511660208f39042a08647d786531ee1066610c8faf1d92010479c8217033238c2124c653038d086602082191e710106020801b1f5d01066e984591c623b2401b82490a72141410d8f710082094c12f81f11ebe3ec453b87008083092422c8e3100ea011c7648037008214142348fb11f5a4854380870d1e0a45e413287151ebe32948128fa888d3092422c8e3104363dc403a8ec9006e010429c878d0e021c1482287bb041a426c035838521f5116676480370082141484c42499ba601047648fad242a1c0482291d51c6211a47438ec90a0a01043298177038d010623a84591c620104023807504a640c2020ce8700823ec423a828707de3ea43f6827723cd010623a82871d92141494e85a51f5a3a1c020825504923c1413281f10e021c348bc8dd288eb11647188f5f051211a610d8f7088b311640468551040208842348e8700e23b242a890cb0e121b6423a447f8a320d3c0fe44759d9200f40469073203111a67d8825d1f5a3b246e98f050a3207f419d89f3069111667648437807a14140f887050f76491221ac71322dd0a860e6810f13820a82215cff71fd20fbc74d44258c263f221bed4bf06fa3ec41fd8e86884718d48ad4421858e0882109c0b50bc21cd4109874a883312f41fb43cf94a203bc56043cd806e11d21ddc5db0c0a498c92e43a58bd611aa0d9c1b30356260c23f439f8aee0e7a021c0431cb10e862bc839f8d42163a0c0c1810cd100460ed845700210b0e1619120873702ac3fc438f8832174a13cc66d0cee163a00dc08b003508be5608485157d030e75e8dc71dfa320c7c340318fee001c54d401b803600c4141827f090e1732018c01b006218048ef850d0002030c2438279045e0a049a391eb11be215c1b0422f803600c4a37860123be154410e822f1b3a31221c5c5ff0741079e0f081e71d750df611194be84eb3b746cf8e5b1dc63b7c1e78eb284873eb478291b51ba5030e517801b01162a4401885710c02030c43b93470b99030e51780310736006c04586010ae22a44286827504fe0a0412a825d23d6086444f837d0d02090c26381a9084636740618832848718042148d9d04860c3c4938ad115ae042446588a5154d0df600d8a2f0a1a022c018857104ea095412e8219113e0a048f586010b661314214837d08e615d412189270be22b4213ad26528c23b1c26384c50b960a140d4868104e90de646c86928053146401442598c8609621b4c4311d310cf619e84b300350cf62599076822b04541ad4339800e250a193cdc71f0e0d3c7c243238922) (ReplayFast.packedGroup 6 0x58446c801104ee09fc95d85c50436023400d863525c641f43948699031105360b080110b8e0cac0a6816303d50536008827704fe058446c92bb0b8a086c046814d159e06241a4888c829b00442e085c702c20b9413f88d904ee17142d9821b00360c7c23c842906fe1a640b480e300360bcc9ed814d036e2dd450782138af2084a0dbd3db0036498460e867913da084c5a0416981c60bcc20593db27c905362468c9080870534139804282c300442e092470436006c0b4826707b21abc0b092bb0976006c02081bd03f606ea0b4c21b0036449c008821704ee09fc95d82550b8a097c01a80410036086c41d92011d9e02341b186350cce1a640c4872928ce05a20c4c34906ba091c54c93db062d05a631a864308f6041c83f81b10a62139c213833506764c147b38feb1dc23d3c9fe8f8882c3004412a821b0041004610d801b1076086c00880210b62491c15685a5049609ec14d9201042e05a402492750c6e16041fc86af0436006c162833b12ee0c7c845835d008209343948b14804318dc10b82a2802300840b080110436006c1339247251e4d2c14285bf0519058600d821b224e20ec95d8021248e4a3c046934b02c201040c4828300c206dc17e88c88313473c1a4899b031105864508589050a170c1674021926e12cc46c8161050a00840304161803605849a5402180ea086c046803f115610a40db8a1d05fa0102000c001004103ce00080f2870f000453d4191800206421b8c00106e107ae00081ea86ff00042914379800212521aac00112090d0e000853e867f0004491430d800223da184c00111b9029e00080a685eb000449442f180021f9a172c0010e1d0b3e0008406832b00040ca41b380021bd2091c001024505f600084f482b752440ad8aa0805f0e1428891eb00360bec04f8f2107323fac1f48e9c8033006430c80031e422c9c266401980063c8400c8b7f0325008628891eb24b20e9200cd0350032005c00a833728de14440be8b1926fe00bc8f5925911be0dfc0d98a7b0786069c01042c588de51fa145c8b120590a261d18c71075908262dc85d9085e08220c4c101031109be5db826f059209bc63582c7051509be1448c6b04de236457a801b04ce124462f426f84de29f4631844327b6309a144c2890936318a145c4a915e90a26144848f18bd0a262548af502bf057c599426f84fe2eda130cc5b058a16c4334423b821e177c18c859b04dd081627e8403293d01960f18064833f154c249415780ea20a20a2cd4b07d6100c74b41319dc6100c72d40af909e02ba07ec2612749036627f80d881ab006c04f8e1105f64d1483993e0813f027c70380b107ea391a04fc0b11c8e38c403380cd01ea012c045809f0676392c06a85111e420e14708850503de1c143dd856323ca134c29b8e1f1c820224724852f0bf2097c07e8379130a18ba06ace4d01ea38c4066808b1c9614040588e471c2207bc38387d307c2391401882531c46165c4928e48816302c471880d5019a0d44033809f01e71444025825f0c3205248aa85730b9a0d540cf40d59c22381c0588d7b1c9203cc0278e1881633844724823b1c9a0514722859505e214247188e2301aa04c47038067019a03d40458e2906a2392c0f788431af638ec38085fd006e014499286d70b3a1d8c6648ca525d2072c2c291cb02ae0a2c058841e828b39342848e31078a39240a281311c0e0334102808b1c76392c0f78d7b0a2e1c043848703006e4c9411d87630d9e1ec43f288fb1c4508ee718813100fa381a0a2c33b019a1004703413188023932079ce31201a07cc38187b10e0e1d1c38486cf0e0213fc288801b0c3223b47258e2305ca01a43ed80ef026204b40798e45059e47ac7148643038e051415d828922ea08ec70c40f38e5a3344079854b02ae02c41e542e586761dac46d8017163a0fa472242cf8266391c12e8619082d0afe030930f05a216341728ba4856f0b641c342a7800e4d62130c3db1bba0d0c6f6416b86764b3c06684dd1b1500be017816b23d6115491d410d812a2ada085c10b021a1b02123cc2517d630a40bd8a66848b240c73e42398472376c6c383fb1bad088e4bd8223245508e61118d368407085473a41fd9c220e64770418989f639f20c2c2cf0b4e39f20a3c11301de0472081cc4329c62d3a07bc067019a022c33440c38116040c0a380fd1f163e246e3833b1f0e3af401b921501ee1c046ec876306a201f47bd8f59018621ac176918b0b2e23e412340f781ee3e1a0a3cf87067603a475e81471f0a0d447bd8dc71f1213e43438a3a828f3af419d8dc71f123e1c01b84f9028e445c22492af1df9051e28c8efc828b13e41848900820b0a0c08041039f0e371c75e80370bf20cec07bd3d51df903d606680670082190c07b83510206022c7c480f501fa17e4308410381ee040c00d8619109d040e321801b01fa213a07bc0cd0082019c04580f70ca6022c08185f91f0a371c7c38ebd012e20c2081c08b01ee03d432180fd84be173207ac84f01e903de7c48ff1109e097c01883dd1fd503ce06a8238819b019c020804b0c02323407e884f0082019c07e80cd0c02012c864838528ca13846468103075204140798ff91dc251740bc8707077e1d1c03882b9028e3d3a079c0cd0096323408186010cd203f4a3284e101e63b8c07b83e71db600c441290b681ef)))) (q (q (q (ReplayFast.packedGroup 6 0x2e9c02b809f0036276435780e5211e516c09080410746291c22983e506be0ec45d040e5800a2ad42538b9c81a7015c22f86b1211e001496581011d31015e02b8b9b01a6001455a89d9174e12a41ff8bab0026018429491a302023a6a02bc0d300ae001455a84a91756048402040d3800a073a02bcb9b000a015c55a400581a62e944ec8005148e2e9c04f8443037e0d7c07291b709362eaa072c93101a7034c5d0818f000a291c5d3809f0aee276405b806101ca1fcc5cd40e581a62e8422992e081a7039446c8bab01a62e8c2028ab31712189c16a8ba70d3a001452384310222027c2bb8135078a040c1a0840e820703940028a47013e27642ec80610206469209acba711b22eac34e8163000a291c04f857713b211f4971835f0cfe436c8ce877b06ce1764030810388be052c5cd40e581a62e8c0028a47086227645d3809f0aee2e9435381bf0f060d7c3cd8799236e1e143bc8bab258a0c5407283c5081a120c1ef8b8881cb027c5d389d9174a42ac523811103960ebc45f88c32272103c2ee810306b20392069c4711262034c43b806081a70f1c0028a472272123c5d288d91755027e5cf809f01a604d4a16845f25ce049c5d08a47259604041b44135839e05bc09a849b174904d65d5862b0595034e4ec8b9b0026034c00292e70439034e4ec8b9b148e034c358844721e24b2c59480b5026a043c13e8b8081a7291c4ec8b9b174a113403182a9174d027e5cf809f00c2050c09b8a47174a40b43ce90210f3242143cd87d90e6e27640e5828b00be1e8c5d381d703021a8445f88c303422e8418f8b29046a0b6405a857910ea1e84114820100e2034c5c09179269634ac4bb87130fda0aac08582c1059e21b2069c3f105d208ec14880d324e104de5cf8061013e050c52381d706762e9c35089d9285a2e8409b8b29050a09943208eb31b461c8478b805f0c7a462a09bca47022227640e58ba700c21a8499d84110f1650fc3788bab026e236496541d7889e10f45d2942d1741050e04f80610286075c2208ba483af50b42178ba08287027c0a18060830340fc99b86790c61050e0a1873d030200140e7c22f15690606095833b285a118413d8ba11bd62e048cc83cd1db9050e4ec8005156a07145d386a10f461f8499b8ba5211e50b423086af1742006c7f88d55175617648c4860b0c8a16141b2409f80c22e9c4ec8b9b0286027c52341438a521a8422881430f9e1f84a1b938882871b9437882dd034645b204fc0611736027c5d3852923462eac2e6943f1fed027e5d382ad17490016118800480af2e7404f89d8807f086c01f40058286001c0eb800500ae271a0a1c339000b2e940028b9b039e2764214846508b601845d086a30bb213043cd879d0fb240840a1936523122eac2d981810d1a24aa0c0c08d10be0602154c1b7016a2ca2117c49d1749087655a8ba509462eaa009c2cb05921ab400d810505520cec19e82830202004c1178731104610642f9898e80270a0c117821d06760cf4165810505be04843e8811304364b0400985e708120d1216fc33d020204141be422f8506006c10e833d05960414117853d05ca040422a84290556044c10d82df2596287c04a8e0685bf044c07582df0e9e1e142538a25144e138c13e8a1a843b190c1658063043a006c10d80d5042a024c04a8d9f1b5e0d346f7421d843a0b8419e82d128b62b0210ec22f0596115410e82e58242436210ec2cb05920874031833b067a041429e82e5066204943e842e582560404031804105fa04740778d8a85c30b2c155844d25f2018c140827d174e39c45c0409f85fa027a168c2c9059508be16582c908520cf400d82cb0556041435686610c6a17bc11792f906450b3e1e792f925950b2e082801b0cd10b163548212820b186408242bd82420c1a082d45b0209046600a8118820b186408285f905060af474c8e5b1d36362c04b8e68820b17142598104857b171425992cb057a0f3a15fc05f24790af69ed84b30b8a110c141849d143105a615e8168814b0294470418180360602153c07517e5029e26f80a6853b006c165426180360982125c3470fc906b601b829c826b072c09a41198cae18ca07ec33b066502a610d80a8814f13b41b8400584960cec0028007035a520c08c80a701f9092e002827f0462001c84f9483110a0aac141833b0caa092a151c98b0ce1001619d8005067a10a413f82310036001c12582ab05460a9c4df8668854f01041ff8c00854708c419e824b0556001c0c9424b80c24c3c15f93a70b1a0b840e7400584fe0a8c00280ab000e064c155833b050609fc2e684290462006c030824b261e14a47fa864d1fed00161188003054e0012151c283085209fc932833b05f201842dc824a81fb0d2415180fc855b073c16842a380920c2a04fc095013e4444020429ba5960962146c01b044109ce267884484972eec5f189e911962eaa0f5c949179106de42c942a83130c0c1bb4169a6ce15a40be41158a36086c7c5402182c21714008896902c21714008827f08da0cec13b88d90b82086c00d826707a609542e3825f004204540b4832105ca06cc2d54169a576422c12681fb17c90586a2d827f0b8a004480d92bb04be3a640a6c3ff008100460b0801104be171495d88d9029a05a4845804104fe006c1268d2f03122b3c394833b162906261ff8e9882d3) (ReplayFast.packedGroup 6 0x3ce00180d500ce23648d181011c020cdc06c8081003641340798d990856109409285a905da014407b8391242a052c38087090e064da43b186cf0f6202441e4824a81ef3a747fc83ef1fd503ce009806723462b1489481950b4a019c35784cb03524a2a073c0670d5e14f426584b90a22105c0d3838681b3020419d82fd00820af43e8833709c2005c07e814107b1004e040801b00ce236497382cb08be036410d810101ce004c43084fc81cf040427d84fc81b3019c46c92e70202006c082853d08aa117c8b48337066203f427d8e968103019c040937f13ba004c5d6408180ce46840ed88d9023a00b408981a9034e0704214801b09222efc08382670a7a0f1407385b32516175420a894724c231ba03ec0d51d3a122402040678036019a03cc1730571019e03c80670d5e2364a2d94d3099606a40d582c905a20b0c3a08667224e171c0d9807d28d60dec040824d206a478c08c4081822604740fd80ef04be39f203ec5c70cce06cc893825700fa51b41bd824d022604740fd80ef1cfa47140dd407da8de1f4419b90bf2586005c34b407985a246840d5945b0242019c35786db059217042e38667224e0d0c144946b28da095a033c01b0592099a029c97303e900d60ff8e688007019c0248081000603cc01a400380060e748f6807d01b2086c0298def1b16378428d8dc680a7086c06c807d00ce26fc19d8049010216cc001839d23da10a4046859300a614149ca87010e121c0c3b186cf0f62037403c8f7b1d22146c7e34079a44e4c940e5807881bb3f647c3851b1d3501e6997918b2396490405b85d920565074063405383c23a746b08fdb1fea3f3c7b3861705de07cc02886d7019e1c0435a81cb025a014c03c40d9843647b40338edf01b2000c824839d1db20e1475e882f0b263aec41a872e80fb019c024808101e5019e17d8003073a0e148f680671fba3fe429b807d01ea3b8c2788df080fb019c74f91ed1ff2000c1ce8fdd022a3b8a033c15301ba0124001839d05f6033403380c301ee47b4055814900fa3174054830d06c2117c1f38ad11e263b6c7f58fd508723fa206ec00301ba05241f1415382a605662008e5a82a7000c1ce91ed0b52054c32684011d26354c335415388023a7203fcf870ca2194c804403f96c630ac502826f0e3a1d2c84287530dc600fc633807f150208c457c857922ea1e84141827b04fe31b45fa891d03f207dc0a9852702ba056462b415d985600fc633807f150208c457c8951140a253c13783850e961cfc3a986e30eae295403490f682a731b46158a05007e319c03f8a8104622be40e29441077501fe03f8c6d089230ac03f8c6d177609bc5b18579140a1c743a590850f421d3c3ec873722ea1aa405a81cb12a209dc5fa8933021e1b2c0fc84af0b7605c4148853b0c0d00fe01f8c2b25b24f6a01fc03f140a09bc0e98429266e1e8c3aa906f185501fe1408bba807f01fc01f897880ff12fc19c807e82770734173874f0dda04ec8a140d1887a0444456919701a213ba0a8c25f0dce04020a7c04f15fd052e0f0851709f248542ce921f0e01050e32687cb09ae210a09fc0b50396107209bc1b30a9e05f209acbdf0ab62f6a08fcd9f1dc63adc1c9864d0e75015e0828056821b28d408f8aa680f301e41e540f1a4821ebc3da87630e16472c83481f11b2d03960b986e90db236dc0784085810a2f9a04fc39106d500ee0ba803b23b1019608689da805b027c03288d9023a00b46178137186e039408881350f161bc44044135826e30dc0168c2f01ca01942ec9197078a04d4083843b186104d60d3809f23420192072c11304fe0012032c09f027e04740ec8c39000a123c61882c7290e2ccc0ae82a6805b00b413b8004805b027c5f68b4d005a236406280e5184650b46168c3514da04d4087857d13ea30dc2ed8477039630e405a82d7127e255c224888f0aca03b411387df0fae1f74371877d06321f0c063911b04f20194a184135813e0394611802d08a64692072c09f005a063c4fa809f005a031403181cb11b230e45f68c370d36114449f8564805b30d408e8bed013e050c3578137005a30dc61886a1026a044c5148685011616cc29e402d823a050c4fa8b4d016a2fb404f8137186e00b422b80e4805b0b5c089810f089200b20a1c11d027f12a461c41378502001209ac457220d040e223948481cb3b3404fcb4d1866027c08989f5123e246c61a84430af202d416c81d3266e06dc62194a504e61e643d1805d00be421484e87a10a7201c407280d383ca034c11540e587e20db48bc810b0e25034e05a8151029e04fa04fcc33013e30d45a6857913ea02d409581d31236247c99b81b718865294139879909f2421439f909d0f42146402780690e9a0a0c61b40698a7201c401980690d721b2436690450dfe0ac41198894813f0a0c49d405781162b4a002c00500ae0182002c005156a040c5d280e50add015e04f89d9174e04dc18892c50efe040c5d280d30852015c0028ab5038a02dc3588135148e4b2c0808431174217a413e8b810c3a0fc408294b102a606145d1932d20d504de09b8103174a034c0308449085e291c0ef8ba0826f040c5d280d3085204d4523843111322e8209ac103174a1ac484780568207001424e8ab481a7001455a822f00ae0014069806101ca2eac2e6943f1fe61184080829a81cb)) (q (ReplayFast.packedGroup 6 0x4b4088802300ae004474c845304b22f4a028c0510e3a01a202ec0710045014602b8013158600442548be28067008c02b803326fe0182019c01300ae00440198be309522b0a019c033004601a402b801100a2295c5e98461285a01945e540518046015c368801300e500ce0098057002200cc5f18a53158610bc171827b170900ce034871d0e9e1f6401985d9085e4d92019c0690e3a1d3c3c284050046015c0088a5708c210bc13d867b09d1004e011833b00d2015c1188033075e50b4093806100a201742dc8a4f002650e202ec0570046049c028801101be01842e6833b00d250fc22493d102763b8c4cb8f1a80a3015c0118033024e0184a1682310022261a019c05700d20744008805d00662f8c5e586a90e9202048898bc6806700cc02b8231149a017c030802325c2114c0f5403380be018434f805d02de008c19d806903a20b4c05b8083041652a43a4855b0ea61d2c3a886e30efa1f0c3f790ed258a0e7c01980510ff647d428b86d30ec60c742ec842d1159020e02f806100ba015c011806903a24b842298209179d017e02b81270045017600d80570022017c02e8bca80bf015c118806903a2004402f8be314ae1aa40408bc722264e8a040c05700222f8c16d806880bf006c02ec057002221dc2e6884e8047008c030805710ee017c011806100ae4b9c02e80738952286202ec08100d2017481087510e39017602f806900ba018c3ab84a91545017e02e802300c20204354806900ae00449738a5700c6017c56380ef088e04e202fc87700ad017602b80111776008c03086b121e23a02011c0690102074402b8011010602ec0118baf0aee02dc02e812b04622adc48e8b9704161b543a980930dc61df43f790ed0766489c364904f092e027a02ec0690106008c5d780b7010215dc46288c701761aa40e882d314921c7440a83530e86424c1da874f0ea61d2c02f805d0a4e14942a987850efa43b403980d12396410431181670f49008e04180690102228c06280231499031605d80830102015c118827b00d2008c5c18665157502ee04180690102015c008803f00462f2a041c0690102074402b8011010600fc451852914ae08c405d80570022020c0408069007e14a40e888471669020e04086a900d203143a4874f0ea21f643e180830a524e2433c85f9287e1114301408380ae020c1188ab709562eb48ab84971765020e2548a49118a231c04086a900d203143a487510f861d2c39f90850ea61b8c0698b8b0c4e2cac2bc83a123820a643ab90fd032e1e841ef85270aa60174041854081a729240408069018a0a1c59586a90e921d443e1874b210a1d4c37191c105321d5c87e82bf21390316034808103a2015c00882b3018a2adc6088bb90d66055459540c580d202040e880570022228c29480c5046202ee05d826a818b0acc15580690102015c008801b03a228645228bb9018a0694518408184de020403080d314a6228c03440d3810209bc13d805700222f8c1188ac300c219945c2408180ae4b9c137805714a6111c034806300222f8c34f813a80e34dfc02b406980ae01a4358801113d212a487889bc80d3015c00889e900d2269c118807080d3015c03492e100ae00444f48071895226f2034c06113ca01a44ed8529085213ac00240698852018402b801113d2114c2e689df287e176400d884f03060012033c20f1295019633d874280af015c032849b010201c4551806500d2001426887a30eaa075400d80d304e227a42b680ab25f20aac033835f06de06fc5e540d3800a0cf492e8060810301942428499093601c403480050102034c02bc0650882018421f84430852126c038805704e22b1c05580d880af0cf402b8ab681b32b1c19c8a5681a702d40ea857909a206dc81f8c4304e61e6401984f9210a239c84e4081803626f44f489dd13c20b3413080ab06ea108c8914071893a0192034c00500d2019435589e503a601c48a387a280e3018422084d080d301a41418a5280d3019422193da80cf058c0c9847d00620eaa032cb3100ce278c5ed80050e3a1d443e1874b0e7e42143a986e303a20b4c032833b11a2234c2bc80b50eae45d42aa87a114aa00cc10080710a7213e428c804f011a0a34040806901060db4087810b0869020e3d0804f00e200cc069408193c604d404a82cd1581019e4f18bdb000a1c743a887c30d524704598406580ce2f6c4f180050d5201948a14067976a2f6c4f1806314a20a0c03080050e3a1d443e18b491661019605a8b3080270cb4524942d14990046008812121b200448d081ab2346516c090838500ce1abc46c8101002615c41d183ad04ce199c41d808307060f0c3128e970202300415790c329aa4f844cb8e66802700449cc86af00ce00448d188d9002615ac9658c1f0d52218410988b280270b2c25c81b313dd0046a2d806711b2468c08080130102006c3578065008200440a28515158a035426581bd034e041c83c401180ca020400d80d920e6236492380112475036603280d900ce23648d181010102006c29e8091248e0f5422986b681230814020406581b2019c46c80130102006c00180d501ce0244198845300c9024600180d500ce23648d181011c020cdc06c8081003603cc2888d990856109407e926905da014407b921502961c041e4809126d103f61768d831fd637a47f685b70295) (ReplayFast.packedGroup 6 0x20b49484023853e006c237802300b2016e057803e80b30a1c2d481ef0e0e1d1c990812910d2193c02d402380b20e3c28f802307f2130c2c14065866e4c8409488690c9e035403c816a804b051c08980850059005e146921704ee006c00b8015004a093c2708064802f0a3490b8277003625fc891801709be01961d4904c80bf2b9c0bb864f1d3d016e6ce82b88063001412982550036028413b85130062029402d87d511e622044b6893d03d20cbca22405b8062029400d8253008609542c587010e1a411413b9095000e0b64050822d00be016c1228d951cd605fc6be8a9522f20f3495586a10bb615e4365813f0e721cdc3938395213a0a3c29d80770419016e40e85af07ae06e4209821703d2219c02d405f806209fc140825304aa028419d846f290e4ef46e880b705ee029a018c01b04a6010c12a858b0e021c3413b9095014208b402f8065044639b411c8881152a4f548bc83cd25561b2c9e5803080cb0d2402fc25304aa09dc13f8281000e017c008806501920804051881107ae114c137803f1ace0acc068d1751385028e12982550142028a064c25304aa09dc0508df280cb017c008825304aa09dc13f8281000e028419d846d00ca032410b84c8819308fc00d825304aa144c13b80a1009a0a34043820f02d2252c1978dd080cb0cec8f380711cfa20341f78dc880bf094c12a82770142017c10b8df280bf09fc0ee842904ee02841468087159e0cec02f820f0191017e050828d040209dc13f828104a6095400d91e70086162c380870d212a001c6ca8e6b02fe35f49558a9522f20f34162806500bd0326129804d047e252c0d78356818b091c137888d22ea0a5450180130a9227aa05ec08702d225fa05bc9611af9029e4b08d9481430944002409f877e0352038c92715a20c3c56b88a5021100c6100909d000f01c4008800716b60284003809f169601c40088b5b0062001c038801109522d6a04fc09f000e01c40088b5b16ae273425f80bd014e2d649a980b716a21b0c3ef86ef018a12a408640c58396018c9a840b7800e2d5c0538b590a5201c40089353017a027c5ad869d139a12fc05b816f018a043205bc007014e01c40089353017a02dc064845702a23fca064c007139a2d5c5ac852900e200449a9809f16b61a7451a80c580c604f2053c0b7000e01c406280a716a2063c1408100814f001c4e680bd018a28d40e580710d62027c05340c5a5ce01c205ec071000e11142238b5925ce28d205bc005000e2d5c04f828112c62d62053c11102061bac0538b4f22ae43c45a98491154d029e05b8312813f001c038801116b6027c050c4a50059027e04f80e9000e03bc002845d154d027e003809e8063123c553803116a5027e0198a3480e301c424d8071000e03145ad407196aa001e002827f013e001c05e80711479027e0508007017a2904118809e8143001413f80c90852028497080a6819302842dc8007000a00cc00981d124c2176c13b8a32814f001c2548a1681430044003800504fe290a003c005017a029c050800700222df49d1874f0dda0344558844901de070c06440d1800a0b1c05080070022029c05e8b7d27461d3c3ec87370dda001422482a1019309dc5a24007817a04ac03880a7000e4e8c3a787d90e6e1bb400280a101920b2406840a1817a04ac03880a101a612a455640d3817a04ac03880a1014e001c9d1874f0fb21cdc3768005058e034622482a104ee2d02050c4a901a607340958005091e034445184490b72252493085d50bb609dc0028aa5167e2cf459c82c7290e2ccc22980fb0142046c17a40d1800a02f455780d116e1034e00284a91376034424789ce81a30b1c0af409f802202f455784a916f9001e5ba8007013d032604f8b7680e301c404f40a7814e2dec0088b73018b0014140827f00e1029e0198a3f017a2de42dc8005089227440e88277183a2d0a04fc09f014d02f614080048177076497a83bc814f126c5be4007800e1274557400780e2001c1cd849916cd01c600280a7059201c2053c0c927b5027e04f849b16b628545bd409f800a274c24d89d508822734164809f04ee272a04fc1d50036176c343926081270bec07a408b8b521dba042cbf714da05c2041c669109e36745928529164502069858a9c803f117c00888df08a648eca0b801f22ae1f0203dc44514cd00c6008808b015643c41d68b33031a19fc1638031133d01ce00d8dee80e32d6451a817b04ee2cda034c01b227e01964c0942a80c34c3498b91750191017e9d380e3262e31145aa8615047901765bf85ac80af3c6477093232369014618f8373014e0304195835706020c0c0be833f07a2252a019c27f0009008e1db80848027008c4d980131346122c24b89b5002226e2011c9b7006626e434e89a50af211c400989a31016203c01189b5000a26ac07582b3172e43dc42387530e96155c2ad85530efa421439f811322ae26bc05e91192236080403d816d229a26a431083df0b320a5a019c011136a008e009849d1345004e0028023002626e414e825f0735004e00982c7004602ac0088b331372123c4d940238226008c24c89b4804700444dc84a50225004e24d89b4800b001402e80570022173402f803300c2008c028874f0dda004c224894910122b1c2dc89451579017e019812b00260404019805d00c201a40d1883d025e))) (q (q (ReplayFast.packedGroup 6 0x246e380271b4a37f46bf800b04be37fc32788050e0a1eec38387470e121b6401e8505002a36fc8eb839902f21f2c41b809b013a0aec26991751321002e00480270056006c6fe8d751afe00540028263100a1c1c3a387090db2002c6e340278012006c6f7801b005600240028031004e097c00a8deb1b7637c410c802e80770fcc6f8403181aa0e64015802701aa0024a5087050f76371c41b8587000a097c38387470e021d8c00d802b0012371c17d8da3043203340bc82bb06760d44045881506363772013c0d50056002400294a10e0e1d1c38486d91b8e00541318d710017002c1438399007a0014140801b013a01ac891853118764962005c6530571002600d80091fea009c002800900620e64002800900563e1c01b81ed0e0e1f4c01387050f761c04386800b04be00341f98ff6801b3c7c00690048063393c1f98e5504be0fd470540278012279c21480050056002406a800b04be009a006c505006e426c029864f09a6135c299853522de00342de4027803600dc0f687050f761c04386807f0ac2439c26985330a6a3fdc78b814322de00363508026801700ac0048f87006e07b4382850501aa0ac42828f8700363a6c7a6887301ba194c0e380890a9a1482004c01b000a485438187b10016002412f800d1fe23c641c58ff8805f165c06d400980160024002802b04fe0a0400d801504c6003427f8037005e3fc4008805701c64c5c0aa930c801b00241cc80d4801700241c28005242a1c0c3d887070e8e1c2436787010e1a13fc01b802b05f6006c00a83370016098c864833b00b23c4402886f70fb63e2407a8f0f1e32025429691b512aa0aea005c385066e001490a87010ec609fc140801b01aa00bc008846b080a472c1cc8fce8013002c015800d0011003e7818f9d07163e52004c005006e006c004825f1fe20d3c78c826d1ff1002690a87090db21b3c3748037002a2b9c007809d00123fc457f8e9c801f394471281991c190036005802b05f60034028801b0056001490a8f8904be1c0c3d887070e8e1c0438684ff05f605e40458f19015e033428c91b505760cec162852c801b485438187b10e0e1d1c38486d909fe00dc00d8ae70326047414683a9000e485c14380b10ede02740068f891e323a74a0d82b50a32018c4aa852c801700ac00d80050016097c90a87070e8e0bec06a80af019a439c061853102f2027c15c806b0a41002e018800f242a1c2436784ff0056006c06a8d9d051a1dbc0058aff099a0ea490b828704923e12018c02b242a39f438287bb0e0e1d1c380870d09fe00dc06a8d9d1cd20ac43b791b5106e194c8ba82ba801f00c4002802b05f609fc0c980eb242a1c2436c84ff006e02c46ce809f23b21dbc0058007001a003c037806d011e04b415b85790af6157a018c02b05f639f490a87050f761c1c3a387010e1a13fc00d80b11b3a39a43b791b5106e194c16282ba8057086c002802b04ba37c4002825b005610046c5402b800a097400d825b1c02162c38187b10e121b3c0338031009e001412d825d003600aa018c03b13ce019c01d800504ba006c12d8e010b161c0c3d887090d9e0e64002825d04b601dc002825b0061019e002825d0036096c033803b00b30bec1cc80b0809f400c75683fb201100ae0158f251d3e053c803402b880200aa01dc059000a097400d825b1c02162c38486cf0b5209fc1408015007601e47b48f23200a395474f804f0266033c2ae844527d62174047407980760164002825b1d360fec7f7403b800a097412d80851d3e006c700858b0e121b3c38187b100b201e436c803a810b001412d8e0100b21004002825d0036162c38187b104b63a641c58e6880f300c403bce9f1ca6053c70e4031880200c202cc00500b2097400d825b00cf3a742008ff880b30014028825d0036096c700858b0e121b6402c8e9f007700ec10a8f5080b3100402c405f844a0a4202cc00500a2097400d825b1c02162c38287bb248a080a028c2fb016100c6701838b1c1100ae737838b1d51005e38d8fe2802b001400a821704a209dc40e803100060954129852a802b0944003825304aa0a0413f8277051a021c00b802b00361d049a3801506b614ac9de83d71aee087c2404015851a080400d80310b5207bc3838747060e1f4426f80150702448c143806701d609bc01f805900be06944e1402b802e09dc128828d010e080400d803104aa09fc1408253000e01dc0428051189a00aa028c03104ee09441468017050209fc03b808504020954129801b000e01e4008802b86b60c444c7901b261a4c5c02882c50ffa00ac00940858606479c1eb820f0422048c0c84079850209fc13b8251051a005c03b808704aa094c018830106060d6c011819b01c2263a03bc201003609542d481ef0e0e1d1c129800704a21d049a3852b0702479c143806704de00fc6b3805f01a1019e00d80670fd2213c15c406791ca0c9a032c0df05cd016e05a80b90131008e011832902d10166137802d22ea27fa011c23f00cd005e129934704a20a340188255002e09dc13f828104a6008c2c880ac8047006c12a8741050e00c42d481ef0e0e1d1c01180f909aa0f5c060832b03d224f4182801b00ca016a011c35f003609543a0820f047e09041008253000e00c40118351060202f40e4805908d601440578d9d28222c3a02cc45306f2) (ReplayFast.packedGroup 6 0x31f2006c011025600341ae804b01fe4e1407080d70a8e06440ad8a6b05662c4a006c22112ea00240038011119e0032009c25b002e0084140827f00264f5c00382c504de02042258a968043005c12d8011005e085c03a828104fe00b40108006805f004400b825f04b608841008007050209fc00a807f005a4b843fa80cb0a5222da00bc25b002e00c403a804704fe00bc3074031802e096c1108201050209fc01a8012802f002412d82530022005c10b80750da23af444f8108802f004412d82210402001c13f801501260d7200ac013153e45d4539400b802a002a007c011001d002e004800500161b7c0038281268e023405580371dba0b1c01d8031002d00ee00981d100f629c201bc00500164d1c01b893706b900de055808d000e0a0416386df25c2038c00b403580c22532007c2c712b2219c0ec818b0b0602fa005c00500660a04003800f0016086c10b801500123b7401680210063004454c4021801201c445b80cb02da23042948ede8017003c019800500160054010402b84de270c1628ada804f00fc224820680430884100800704ee0a04009802d004e00444a68a9900d24f6c537400f80660014005800f0042085c0158015005f002410b828106b60d7475e8301052600bc334883b0b8204dc192901b1db900be084816d06c100ae00480111d7a131c26281a70cfe4f0c00a8108804300140058033000e09dc14084d9040200ac00a80070502004c4a68021005a01848c6402d80123af2015c00900223af400a802780120b640098021116e032c3048c3d0b0e15e48ba909d14e6296439386470bb60d9a007c00b0066001c002828101d6003c00a808d002e05843a0400f801e002c01984d9040200540038113129a1284010c013143e45d4515400f801600cc003800505020044007808d004200560048014804303ac00bc013022602d406390210ea2019453981a514dd003e004801109b2080475e80d50012003c00acd9f0012235a007c0130226032c04a9175143d0036016895f023a0b141598a0a80170024002825d04e90026004800b00e50026006800f001200541c2801b20e6055c0de4015802a005c2d9800b003600847fa808d001e1bf438187b1008a142c005801b1e32015c54a87652556492c9574021801e003428582eb0012006ca4e846303fe4aac95780ed035a035200bc00f0016006c0c34015800a0034004801b002a098c10d8090801b002c039800f0dfa1c24388800b00364aa47fa400b8042003c002800b04b600346e388050e02097c10b8017070a0e240ab802680430034004801b20ea005e00780050016003440287090e22097c004827f05024bc41a4833b08da25c42098016801b003c1c9800f000a00dc9ca87050f761c1c3e987090e221c04386800b04be096c004827f05024aa49788f870696003419d92a917322ba400bc3fd25ad002e002828104fe09dc0048043272a003c00b800b005e09746e38031004200aa018c017000a002402193950e121c44007827f05020e14978833b180237441a483ed08da104c6f4402f800a005410d826280571c143dd87090e220e4c329883725e2044c5058bfb12fa31fa00bc00f07fe003c0058005002a3a6c10d82630b6600d2005c00f00160ffc6c5400b801e001400a800b04c6002402193950e121c4436c801701aa0e5c24492a91f0e05cc07280630135005e2d980171802122200bce0b03fe380a007c0090081002e005800504ba3a6c00784031fed003e002825d1d36002402193950e021cb400d801514723d847e18237293a0024002825d1f8600547b08f0b1c6e4e5438486d90a0a09fc00d82150842001c79d80eb00b647fc324805e80170014007800b04ba002402084031be1003e002825d0012010c00d8091272a1c24388800925520102005c01b0012300403e4009800a006c01580090016371c007825f042e01d42d4829303de1c048228017002a37046f2929f1b69005e6e380030076005a013c0151bce36e41218dac802f00546fd8dbd048636c2007cdc70006001400a826328ee003c6fe8df70a0a005a007c003001e37e41fa8d92801f13fc001800f002f201438287bb0ca619ac1fa8d88801f363c28d8de280170054002802b0012006c01b800b1f0e003c12f821700ea16a42c582930e021c1482287bb004e3d541e08016804f0e3432989530cd63d0a007c02b002a0014004800b1f0e000c00d826328ee003c80183f51d59003e2888037272a1c143dd800f0a0a194c33583f51d29003e0018ea70a36402c7ef400b8016001490a87030f621c048228009000600ac00d8015004e097c10b8075001e0a4c01783f31ed23d5c94f8fe4805f00bc7b540278036002c01383f51d39009e00d802b0012000c00292150e121b3c0058027002a098c2888701208a3dac10b900b005f3d4c94f8fe0804f39f4781814f1f29002e0028009001601d4024827f005e009c00280090016097c03a8293042e485438187b10e0a1eec27f8003006213fc01b865312a619ac151838b1de100c632989530cd63d02013c0050012002c03a804904fe009c017c3850c1d009e0158009001601d414982171af200dc17d80f50ce1002e00583f5069e13fc73489a1012d002e002800b0012005401582630a22006c0018653201623fa005c009005639f41fa80031f09002601580050036)) (q (ReplayFast.packedGroup 5 0x1c0008009000a097c140804104fe42b42d186910e510006140835104be09fc13b800312b2088449b800f0001001e0048ee1000e002402083fd1dc5001e00480050502003414e85ad0022002c00183511d7a064c5f7865304a603ec1aa82f10442001c10080890042005c78781e711aa07f425b8ed88023001414082c7001b002c0028013001a004400a825f0045005600480050016000c9988ee1005a1d0400a4011843600360048005001a097c12e801300224cc406a8ebd1cb6001c0b9802a80230014006825f002600cc00592f70a2200448f580091cb60fa476d400d8012004c002803304ee03ac00584290b5a003401c9331131a009c40f826f00820bac01282ff0b0a1d643ae8d9f1d661c343dd81e30a3200a48da819f007e479400882c901890036004800d1dc10056004803f0c9e3b8a006c009001a3af417d8013006619a4329803f0442001c1008015019a19a40418018801b001412d800c803300246d0860900c62722009c0330016001419d80190026000c00f825f005e002439490ac805f000c020401f80123b84004800b0006010410b811e8027004c00f8009131a0eb4488811c804f0024770401f8012004c00c80330016001400f825f1dc2002423584051c020d4475e833b0852009427c80d51b3e3acc72d8ed502e649cc078819d058a01a4571401f800a007c129800c804b002476f401f800a004c019801f04c5004e10d800504ba096c128800b004e0854004835105f638042d6801280330024019800b000a0064001802304be011c9d58aaa8047000c004814d1cb50066004800b08a60044002803304ee10a400c825f003e0eb44c68024803f012c9d5801e80430d4418083a9242e4d9c152401f801209a4771401980120084005800508a60044019827708520064011898d06ae009400f80092185008e004804d0442114c008842904c6144c043898d06ae009401183a6803308840088351005e237c6438511003217240c485a106120ea4948892d02ca06c4059402f88a6098c1eb8e048043002c10d8005042a097412d8021004f0024098804080430024008800504b6380402e825d04a20bec1a880138012235475d80b11d66396c7708eb700aa3b52006c00902b23b8a005c00b00123b72005c0050016096c009802d001a0a04095825f04b6008403a8047004e00bc46688e30a3a406a017c07504a63174054402780ea2db2010c28104b608841008449088624e2006c0050016096c0098281001a00b497084470022009a006c011000a002c009812b0502096c129800d042e01d4016889f01c1003601692e10019005e0048eeb00fe06d4437893f22ea) (ReplayFast.packedGroup 1 0xd8009000a0a04006827f0002002c008811700064cc4417803e8007000c0c990c928ca2b3c26f80bb22ee0074891400180220014140800d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28878 : (runProg 6 (evenMask 217) (s28878,get4 s28878 0) p28878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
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
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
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
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h42 h46 h84 h86 h88 h92 h104 h106
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u28 := (R u92 Z1394 92)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28878 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3939,Z7842,(R u1 Z3 1)⟩,⟨Z1023,(R Z4864 u72 72),Z1023,Z1023⟩,⟨(R u46 (R u42 Z2155 42) 46),Z5652,(R u46 (R u42 Z2155 42) 46),(R u46 (R u42 Z2155 42) 46)⟩,⟨Z3088,(R Z6884 u82 82),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z226 65),Z4158,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5020,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2345 u110 110),Z5828,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3249 127),(R Z7125 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z508 u106 106),Z4484,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1750,Z5161,Z1750,Z1750⟩,⟨(R u49 Z2546 49),(R Z6194 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3488,(R Z7348 u83 83),Z3488,Z3488⟩⟩,⟨⟨Z705,Z4692,Z705,Z705⟩,⟨Z1922,(R (R Z5510 u26 26) u96 96),Z1922,Z1922⟩,⟨(R u127 Z2849 127),(R Z6729 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3703,(R (R Z7705 u40 40) u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4006 u72 72) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4911,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2237,Z5707,Z2237,Z2237⟩,⟨(R u63 Z3125 63),Z6960,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4326 u87 87) u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1494,Z5056,Z1494,Z1494⟩,⟨(R u46 Z2363 46),Z5895,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R u63 Z3269 63),Z7158,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4520 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1797,(R Z5190 u120 120),Z1797,Z1797⟩,⟨(R u113 Z2634 113),Z6418,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,(R Z7391 u83 83),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z734 15),Z4732,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1969,(R (R Z5536 u26 26) u96 96),Z1969,Z1969⟩,⟨(R u113 Z2943 113),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3763,Z7735,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4074,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1268,(R Z4964 u87 87),Z1268,Z1268⟩,⟨(R u42 Z2254 42),(R Z5743 u96 96),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3166 127),(R (R Z7009 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4378 u26 26) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u86 Z1534 86),(R Z5111 u26 26),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2479 u40 40),(R Z6026 u68 68),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3325,(R (R Z7245 u82 82) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z595,Z4556,Z595,Z595⟩,⟨Z1822,(R Z5439 u87 87),Z1822,Z1822⟩,⟨(R u113 Z2731 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3591,Z7463,Z3591,Z3591⟩⟩,⟨⟨Z758,(R (R Z4757 u72 72) u96 96),Z758,Z758⟩,⟨(R Z2027 u104 104),(R Z5555 u26 26),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2998,(R Z6816 u68 68),Z2998,Z2998⟩,⟨Z3817,(R Z7766 u116 116),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z154,Z4118,Z154,Z154⟩,⟨Z1333,(R Z4991 u96 96),Z1333,Z1333⟩,⟨Z2286,Z5782,Z2286,Z2286⟩,⟨(R Z3224 u110 110),(R Z7051 u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4426 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5143 u96 96),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2527 113),Z6098,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z647 79),(R Z4610 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1873,(R Z5471 u87 87),Z1873,Z1873⟩,⟨(R Z2777 u22 22),(R (R Z6645 u40 40) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3641,(R Z7594 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4821 u26 26) u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u42 Z2139 42),(R (R Z5584 u26 26) u120 120),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u63 Z3036 63),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3864,Z7810,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3971,(R Z7852 u116 116),(R u1 Z8 1)⟩,⟨(R Z1045 u22 22),(R Z4874 u72 72),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2197,(R Z5659 u96 96),Z2197,Z2197⟩,⟨(R Z3095 u28 28),Z6896,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u65 Z239 65),Z4172,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1452,(R Z5026 u120 120),Z1452,Z1452⟩,⟨(R u46 Z2351 46),Z5858,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u127 Z3253 127),Z7131,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z512,Z4498,Z512,Z512⟩,⟨(R Z1760 u106 106),Z5166,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2550 49),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,(R Z7357 u83 83),Z3495,Z3495⟩⟩,⟨⟨Z714,Z4704,Z714,Z714⟩,⟨Z1930,(R (R Z5521 u26 26) u96 96),Z1930,Z1930⟩,⟨(R Z2881 u24 24),(R Z6740 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3722,(R (R Z7716 u40 40) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4016 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1153 u24 24),Z4917,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2242,(R Z5715 u96 96),Z2242,Z2242⟩,⟨(R u63 Z3136 63),(R (R Z6985 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4334 u87 87),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1499,(R Z5093 u87 87),Z1499,Z1499⟩,⟨(R u46 (R u42 Z2367 42) 46),Z5931,(R u46 (R u42 Z2367 42) 46),(R u46 (R u42 Z2367 42) 46)⟩,⟨(R u63 Z3273 63),Z7165,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z562,(R Z4532 u96 96),Z562,Z562⟩,⟨Z1801,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1801,Z1801⟩,⟨Z2664,Z6503,Z2664,Z2664⟩,⟨Z3542,(R (R Z7416 u40 40) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z743 79),(R Z4739 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5540 u26 26) u96 96),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u113 Z2953 113),(R Z6783 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3769,(R (R Z7748 u40 40) u104 104),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4085,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1283,(R Z4969 u26 26),Z1283,Z1283⟩,⟨(R u42 Z2258 42),(R Z5749 u96 96),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3188,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3188,Z3188⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4384 u26 26),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u86 Z1544 86),(R Z5116 u96 96),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2503 u110 110),Z6062,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3351,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u92 Z607 92),(R Z4578 u120 120),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1832,(R Z5453 u87 87),Z1832,Z1832⟩,⟨(R u113 Z2743 113),(R Z6618 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R (R Z7468 u40 40) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z762 15),(R Z4767 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2099,(R Z5560 u26 26),Z2099,Z2099⟩,⟨(R Z3012 u106 106),(R Z6833 u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3829,(R (R Z7776 u40 40) u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4136 u26 26),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1356,(R Z5003 u96 96),Z1356,Z1356⟩,⟨(R Z2290 u106 106),(R Z5786 u120 120),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3228 u110 110),(R (R (R Z7061 u40 40) u83 83) u104 104),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z459,Z4438,Z459,Z459⟩,⟨Z1659,(R Z5147 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2531 113),Z6127,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,(R (R Z7290 u82 82) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z658 79),Z4620,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1894,(R Z5484 u87 87),Z1894,Z1894⟩,⟨(R u86 Z2789 86),(R (R Z6650 u40 40) u104 104),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3647,(R (R Z7617 u40 40) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4825 u26 26) u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z5589,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u127 Z3050 127),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3879,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3978 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1058 86),(R Z4900 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2214,Z5671,Z2214,Z2214⟩,⟨(R u92 Z3101 92),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z251,(R Z4180 u120 120),Z251,Z251⟩,⟨Z1464,(R Z5044 u120 120),Z1464,Z1464⟩,⟨(R u46 (R u42 Z2355 42) 46),(R Z5863 u120 120),(R u46 (R u42 Z2355 42) 46),(R u46 (R u42 Z2355 42) 46)⟩,⟨(R u127 Z3257 127),(R (R Z7138 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4506,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1765,Z5179,Z1765,Z1765⟩,⟨(R u113 Z2575 113),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3501,(R Z7368 u83 83),Z3501,Z3501⟩⟩,⟨⟨(R Z721 u110 110),(R Z4712 u120 120),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1934,(R Z5527 u26 26),Z1934,Z1934⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6745 u68 68) u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3746,Z7722,Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z35,(R Z4034 u72 72),Z35,Z35⟩,⟨Z1248,(R (R Z4952 u26 26) u87 87),Z1248,Z1248⟩,⟨(R u42 Z2246 42),(R Z5720 u96 96),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3151 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4354 u87 87),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1510,(R Z5101 u87 87),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5970 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3296 127),(R (R Z7177 u82 82) u83 83),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z576,(R Z4540 u96 96),Z576,Z576⟩,⟨Z1812,(R (R Z5427 u26 26) u87 87),Z1812,Z1812⟩,⟨Z2700,(R (R Z6542 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3557,(R Z7441 u116 116),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z747 79),(R Z4745 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2001 u40 40),(R Z5545 u26 26),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2961,(R Z6788 u68 68),Z2961,Z2961⟩,⟨Z3794,(R (R Z7753 u40 40) u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4092,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1315 92),(R Z4975 u26 26),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2262,Z5757,Z2262,Z2262⟩,⟨(R u46 Z3196 46),Z7029,(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4405 u26 26),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1553,Z5128,Z1553,Z1553⟩,⟨(R u49 Z2510 49),(R (R Z6073 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3359,(R Z7255 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z621 15),Z4587,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1846,(R (R Z5458 u87 87) u96 96),Z1846,Z1846⟩,⟨Z2753,(R (R Z6631 u40 40) u104 104),Z2753,Z2753⟩,⟨Z3617,(R (R Z7473 u40 40) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2125,(R Z5575 u26 26),Z2125,Z2125⟩,⟨(R Z3016 u106 106),(R Z6839 u68 68),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3842,(R (R Z7781 u40 40) u104 104),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4144,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1366 u28 28),(R Z5010 u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2295,Z5807,Z2295,Z2295⟩,⟨(R u63 Z3234 63),(R Z7067 u83 83),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4466,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5152,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3439,(R Z7299 u83 83),Z3439,Z3439⟩⟩,⟨⟨Z683,Z4646,Z683,Z683⟩,⟨Z1900,(R Z5501 u87 87),Z1900,Z1900⟩,⟨(R u86 Z2799 86),(R Z6713 u68 68),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3663,(R (R Z7690 u40 40) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z4840 u72 72),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z5611,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u127 Z3061 127),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3884,(R (R Z7825 u40 40) u104 104),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3996 u26 26) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4907 u26 26),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2223,Z5678,Z2223,Z2223⟩,⟨(R u92 Z3113 92),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4316 u26 26) u87 87),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1471,Z5052,Z1471,Z1471⟩,⟨(R u46 (R u42 Z2359 42) 46),(R Z5870 u120 120),(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨Z3264,(R (R Z7153 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z543 79),(R Z4515 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1787,Z5186,Z1787,Z1787⟩,⟨(R u49 Z2598 49),Z6315,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3519,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z727 15),(R Z4722 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u46 Z1944 46),(R Z5531 u26 26),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u49 Z2927 49),(R (R Z6753 u68 68) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3758,(R Z7730 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4052,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1260 u26 26),(R Z4958 u87 87),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2250,(R Z5724 u96 96),Z2250,Z2250⟩,⟨(R u127 Z3162 127),Z7000,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4370 u26 26),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5106 u26 26),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3319,(R Z7216 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R Z589 u28 28),(R Z4546 u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1817,(R Z5433 u87 87),Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z6562,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3577,(R (R Z7446 u40 40) u104 104),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z751 79),(R Z4750 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2019,(R Z5549 u26 26),Z2019,Z2019⟩,⟨(R u42 Z2977 42),(R Z6810 u68 68),(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3811,Z7758,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4108,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1324,(R Z4980 u96 96),Z1324,Z1324⟩,⟨Z2276,Z5775,Z2276,Z2276⟩,⟨Z3210,(R Z7043 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z437 65),(R Z4413 u26 26),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5136,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2522 49),Z6078,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3378,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z634 15),Z4600,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z5462 u87 87) u96 96),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2765,(R (R Z6635 u40 40) u104 104),Z2765,Z2765⟩,⟨Z3632,(R (R Z7581 u40 40) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2134 u106 106),(R Z5580 u26 26),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3024 63),(R (R Z6845 u68 68) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3860,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4153,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u92 Z1423 92),Z5016,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2338,Z5812,Z2338,Z2338⟩,⟨(R u63 Z3241 63),(R (R Z7100 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z497,Z4476,Z497,Z497⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5156,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6175 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3463,(R Z7344 u83 83),Z3463,Z3463⟩⟩,⟨⟨(R u46 Z691 46),Z4680,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1911,(R (R Z5506 u87 87) u120 120),Z1911,Z1911⟩,⟨(R u63 Z2815 63),(R Z6722 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3680,Z7696,Z3680,Z3680⟩⟩,⟨⟨Z935,(R (R (R Z4856 u72 72) u96 96) u120 120),Z935,Z935⟩,⟨(R u42 Z2151 42),Z5621,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3071,(R Z6876 u68 68),Z3071,Z3071⟩,⟨Z3899,(R (R Z7832 u40 40) u104 104),Z3899,Z3899⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3943,(R Z7846 u116 116),(R u1 Z4 1)⟩,⟨Z1037,(R Z4866 u72 72),Z1037,Z1037⟩,⟨(R u42 Z2156 42),(R Z5653 u96 96),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3092,(R Z6885 u83 83),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z227 65),Z4160,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5021,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2347,Z5833,Z2347,Z2347⟩,⟨(R u127 Z3250 127),Z7126,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z509 u106 106),Z4490,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1751,(R Z5162 u120 120),Z1751,Z1751⟩,⟨(R u49 Z2547 49),(R Z6202 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3489,(R Z7351 u83 83),Z3489,Z3489⟩⟩,⟨⟨Z708,Z4696,Z708,Z708⟩,⟨Z1923,(R Z5513 u26 26),Z1923,Z1923⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6731 u68 68) u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3716,(R (R Z7712 u40 40) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4008 u72 72) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1141,Z4912,Z1141,Z1141⟩,⟨Z2238,(R Z5708 u96 96),Z2238,Z2238⟩,⟨(R u63 Z3126 63),(R (R Z6964 u40 40) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z282,(R (R Z4328 u87 87) u96 96),Z282,Z282⟩,⟨Z1495,(R (R Z5088 u26 26) u87 87),Z1495,Z1495⟩,⟨(R u46 Z2364 46),Z5903,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u63 Z3270 63),(R Z7160 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4522 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1798,(R Z5191 u120 120),Z1798,Z1798⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z6422 u40 40) u104 104),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3538,(R (R Z7396 u83 83) u116 116),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z735 15),(R Z4733 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z5537 u26 26) u96 96),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u113 Z2946 113),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3764,Z7736,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4078 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1274,(R Z4965 u87 87),Z1274,Z1274⟩,⟨(R u42 Z2255 42),(R Z5746 u96 96),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3177,Z7014,Z3177,Z3177⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4379 u26 26) u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u86 Z1535 86),(R (R Z5112 u26 26) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2499,Z6030,Z2499,Z2499⟩,⟨Z3326,(R Z7246 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u92 Z601 92),Z4568,(R u92 Z601 92),(R u92 Z601 92)⟩,⟨Z1826,(R (R Z5440 u87 87) u120 120),Z1826,Z1826⟩,⟨(R u113 Z2732 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3598,(R Z7465 u116 116),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z759 15),(R Z4758 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2028 u104 104),(R (R Z5556 u26 26) u120 120),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3002,(R Z6829 u68 68),Z3002,Z3002⟩,⟨Z3823,(R Z7767 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z159,Z4120,Z159,Z159⟩,⟨(R Z1339 u82 82),Z4993,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2287,(R Z5783 u120 120),Z2287,Z2287⟩,⟨Z3225,(R Z7052 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u65 Z449 65),(R Z4428 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1629 u28 28),(R Z5144 u96 96),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2528 113),(R Z6102 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z648 79),(R Z4612 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1886,(R Z5472 u87 87),Z1886,Z1886⟩,⟨(R Z2778 u22 22),(R (R Z6646 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3642,(R (R Z7612 u40 40) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4822 u26 26) u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u42 Z2140 42),(R (R Z5585 u26 26) u120 120),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u63 Z3037 63),(R Z6858 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3866,(R Z7815 u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3973 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1046 u22 22),(R Z4875 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2198,(R (R Z5660 u96 96) u120 120),Z2198,Z2198⟩,⟨(R Z3096 u28 28),(R Z6898 u116 116),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z244,Z4174,Z244,Z244⟩,⟨Z1454,Z5027,Z1454,Z1454⟩,⟨(R u46 Z2352 46),(R Z5860 u120 120),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u127 Z3254 127),Z7132,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4500,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1761,Z5167,Z1761,Z1761⟩,⟨(R u49 Z2551 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,(R (R Z7359 u83 83) u116 116),Z3496,Z3496⟩⟩,⟨⟨Z718,Z4706,Z718,Z718⟩,⟨Z1931,(R Z5522 u26 26),Z1931,Z1931⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6741 u40 40) u68 68) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3724,(R (R Z7717 u40 40) u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4018 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1154 u24 24),(R Z4918 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2243 42),(R Z5716 u96 96),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3137 63),Z6987,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4336 u87 87),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1500,(R Z5094 u87 87),Z1500,Z1500⟩,⟨(R u46 Z2368 46),(R Z5954 u68 68),(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u63 Z3274 63),Z7166,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z565,(R Z4534 u96 96),Z565,Z565⟩,⟨Z1808,(R (R Z5421 u26 26) u87 87),Z1808,Z1808⟩,⟨(R Z2669 u20 20),(R (R Z6506 u40 40) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3543,Z7434,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4740 u72 72) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1975 u110 110),(R (R Z5541 u26 26) u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2955 113),(R Z6784 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3773,(R (R Z7749 u40 40) u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4086,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1285,(R Z4970 u26 26),Z1285,Z1285⟩,⟨Z2259,(R (R Z5751 u96 96) u120 120),Z2259,Z2259⟩,⟨Z3192,(R (R Z7020 u40 40) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4386 u26 26),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1545,Z5118,Z1545,Z1545⟩,⟨(R (R Z2504 u104 104) u110 110),Z6064,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3352,(R Z7251 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R Z613 u68 68),(R Z4580 u120 120),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1833,(R (R Z5454 u87 87) u96 96),Z1833,Z1833⟩,⟨(R u113 Z2744 113),Z6622,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,(R (R Z7469 u40 40) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4800 u72 72) u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2109,(R Z5565 u26 26),Z2109,Z2109⟩,⟨Z3013,(R Z6834 u68 68),Z3013,Z3013⟩,⟨Z3830,(R (R Z7777 u40 40) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z194,Z4138,Z194,Z194⟩,⟨Z1357,(R Z5006 u96 96),Z1357,Z1357⟩,⟨(R Z2291 u106 106),(R Z5787 u120 120),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3229 u110 110),(R Z7062 u83 83),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z460,Z4440,Z460,Z460⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5148,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),Z6130,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3432,(R (R Z7291 u82 82) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z659 79),Z4628,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1896,(R Z5486 u87 87),Z1896,Z1896⟩,⟨Z2796,(R (R Z6651 u40 40) u104 104),Z2796,Z2796⟩,⟨Z3649,Z7625,Z3649,Z3649⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4828 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2144 42),(R Z5598 u96 96),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3051 127),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3880,(R (R Z7821 u40 40) u104 104),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3980 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1075 u87 87),(R (R Z4902 u72 72) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2217,Z5675,Z2217,Z2217⟩,⟨(R u92 Z3107 92),(R (R Z6914 u82 82) u116 116),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z258,Z4186,Z258,Z258⟩,⟨Z1465,Z5045,Z1465,Z1465⟩,⟨(R u46 Z2356 46),Z5865,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u127 Z3259 127),(R (R Z7145 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4510,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1770,Z5181,Z1770,Z1770⟩,⟨(R (R Z2593 u82 82) u116 116),Z6298,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3505,(R (R (R Z7377 u40 40) u83 83) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z722 u110 110),Z4716,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u46 Z1941 46),(R Z5528 u26 26),(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u49 Z2917 49),(R Z6746 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3747,(R Z7724 u116 116),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4038 u72 72) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,(R Z4953 u87 87),Z1254,Z1254⟩,⟨Z2247,(R Z5721 u96 96),Z2247,Z2247⟩,⟨(R u127 Z3152 127),Z6995,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4358 u87 87) u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1516,(R Z5103 u26 26),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5986 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z580,(R (R Z4542 u96 96) u120 120),Z580,Z580⟩,⟨Z1813,(R (R Z5429 u26 26) u87 87),Z1813,Z1813⟩,⟨(R u49 Z2701 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3561,Z7442,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z748 79),(R Z4746 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2002 u40 40),(R Z5546 u26 26),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2965,(R (R Z6790 u68 68) u116 116),Z2965,Z2965⟩,⟨Z3799,Z7754,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4098,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u92 Z1317 92),(R (R Z4976 u26 26) u120 120),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2273,(R Z5758 u120 120),Z2273,Z2273⟩,⟨(R u46 Z3197 46),Z7030,(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4407 u26 26),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5129,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),(R (R Z6074 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3372,(R Z7256 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z622 15),Z4588,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5459 u87 87) u96 96),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2755,(R (R Z6632 u40 40) u104 104),Z2755,Z2755⟩,⟨Z3618,Z7481,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4811 u72 72) u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2130 u106 106),(R Z5576 u26 26),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3017 u106 106),(R (R (R Z6841 u40 40) u68 68) u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩,⟨Z3847,(R Z7788 u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4146 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 Z1371 92),(R Z5011 u96 96),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u46 Z2303 46),Z5809,(R u46 Z2303 46),(R u46 Z2303 46)⟩,⟨(R u63 Z3235 63),Z7071,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z486,(R Z4470 u96 96),Z486,Z486⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5153,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3446,(R (R (R Z7300 u40 40) u83 83) u104 104),Z3446,Z3446⟩⟩,⟨⟨Z688,Z4648,Z688,Z688⟩,⟨Z1901,(R (R Z5503 u87 87) u120 120),Z1901,Z1901⟩,⟨(R Z2800 u120 120),(R (R Z6714 u68 68) u82 82),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3665,Z7691,Z3665,Z3665⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z4848 u72 72),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u46 (R u42 Z2148 42) 46),(R Z5614 u120 120),(R u46 (R u42 Z2148 42) 46),(R u46 (R u42 Z2148 42) 46)⟩,⟨(R u127 Z3062 127),(R (R Z6871 u68 68) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3885,(R (R Z7826 u40 40) u104 104),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3998 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4908,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2224,Z5679,Z2224,Z2224⟩,⟨(R u92 Z3116 92),(R Z6930 u83 83),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4318 u87 87),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1479,Z5053,Z1479,Z1479⟩,⟨(R u46 (R u42 Z2360 42) 46),Z5871,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,⟨(R u63 Z3265 63),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4517 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1788,(R Z5187 u120 120),Z1788,Z1788⟩,⟨(R u49 Z2609 49),(R (R Z6322 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3521,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z728 15),(R Z4726 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1956,(R (R Z5532 u26 26) u96 96),Z1956,Z1956⟩,⟨(R u49 Z2930 49),(R (R Z6754 u68 68) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3760,(R Z7731 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4062 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1261,(R Z4960 u87 87),Z1261,Z1261⟩,⟨Z2251,(R Z5731 u96 96),Z2251,Z2251⟩,⟨(R u127 Z3163 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4374 u26 26),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5107 u26 26),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6018 u68 68) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z590 u28 28),(R Z4548 u96 96),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1818,(R Z5435 u87 87),Z1818,Z1818⟩,⟨(R u49 Z2718 49),Z6564,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3578,(R Z7450 u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4753 u72 72) u87 87),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2022,(R Z5550 u26 26),Z2022,Z2022⟩,⟨(R u42 Z2979 42),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u42 Z2979 42),(R u42 Z2979 42)⟩,⟨Z3813,(R Z7760 u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4110 u120 120),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u92 Z1326 92),Z4981,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2277,Z5777,Z2277,Z2277⟩,⟨Z3214,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z440 65),(R Z4415 u26 26),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5138 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6090 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z643,Z4604,Z643,Z643⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R Z5463 u87 87) u96 96),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2767,(R (R Z6636 u40 40) u104 104),Z2767,Z2767⟩,⟨Z3633,(R Z7585 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4816 u26 26) u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2135,(R (R Z5581 u26 26) u120 120),Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R Z6847 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3861,(R (R Z7801 u40 40) u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4154,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5017,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R Z2342 u110 110),Z5813,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3244 63),Z7118,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z502,Z4478,Z502,Z502⟩,⟨Z1712,Z5157,Z1712,Z1712⟩,⟨(R u49 Z2543 49),(R Z6183 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3464,(R Z7345 u83 83),Z3464,Z3464⟩⟩,⟨⟨Z692,(R Z4682 u120 120),Z692,Z692⟩,⟨Z1918,(R (R Z5507 u87 87) u120 120),Z1918,Z1918⟩,⟨(R u63 Z2821 63),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3684,(R (R Z7698 u40 40) u104 104),Z3684,Z3684⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z4857 u72 72) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u42 Z2152 42),Z5624,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3073,(R Z6877 u68 68),Z3073,Z3073⟩,⟨Z3903,Z7835,Z3903,Z3903⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3959,(R Z7847 u116 116),(R u1 Z6 1)⟩,⟨Z1038,(R Z4867 u72 72),Z1038,Z1038⟩,⟨Z2189,(R Z5654 u96 96),Z2189,Z2189⟩,⟨(R Z3093 u28 28),Z6891,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u65 Z233 65),Z4168,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u92 Z1443 92) u96 96),Z5023,(R (R u92 Z1443 92) u96 96),(R (R u92 Z1443 92) u96 96)⟩,⟨(R u46 (R u42 Z2349 42) 46),Z5853,(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨(R u127 Z3251 127),Z7127,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4494,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1754,Z5163,Z1754,Z1754⟩,⟨(R u49 Z2548 49),(R Z6203 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z709,(R Z4698 u120 120),Z709,Z709⟩,⟨Z1924,(R (R Z5518 u26 26) u120 120),Z1924,Z1924⟩,⟨Z2860,(R Z6737 u68 68),Z2860,Z2860⟩,⟨Z3719,(R (R Z7713 u40 40) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4010 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1142,Z4915,Z1142,Z1142⟩,⟨Z2240,(R Z5713 u96 96),Z2240,Z2240⟩,⟨(R u63 Z3127 63),Z6969,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4330 u87 87),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1496,(R Z5089 u87 87),Z1496,Z1496⟩,⟨(R u46 (R u42 Z2365 42) 46),Z5915,(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨(R u63 Z3271 63),Z7162,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4524 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1799,Z5192,Z1799,Z1799⟩,⟨Z2652,(R (R Z6423 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3539,(R Z7397 u83 83),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4736 u72 72) u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5538 u26 26) u96 96),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u113 Z2947 113),(R (R (R Z6776 u68 68) u83 83) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3765,Z7740,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4080 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1280,(R Z4967 u26 26),Z1280,Z1280⟩,⟨(R u42 Z2256 42),(R (R Z5747 u96 96) u120 120),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3182,(R (R Z7016 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4381 u26 26),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1536,(R Z5113 u26 26),Z1536,Z1536⟩,⟨(R (R Z2501 u104 104) u110 110),Z6042,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3327,(R Z7247 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u92 Z603 92),Z4572,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1827,(R Z5442 u87 87),Z1827,Z1827⟩,⟨(R u113 Z2738 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3601,Z7466,Z3601,Z3601⟩⟩,⟨⟨(R u15 Z760 15),(R Z4759 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2083,(R Z5557 u26 26),Z2083,Z2083⟩,⟨Z3004,(R Z6830 u68 68),Z3004,Z3004⟩,⟨Z3826,Z7768,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4130 u87 87),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1341,Z5001,Z1341,Z1341⟩,⟨Z2288,Z5784,Z2288,Z2288⟩,⟨(R Z3226 u110 110),(R Z7057 u83 83),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u65 Z450 65),Z4432,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1630 u24 24),(R (R Z5145 u96 96) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2529 113),Z6110,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R Z7281 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z656 79),Z4616,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1892,(R Z5477 u87 87),Z1892,Z1892⟩,⟨(R Z2779 u22 22),(R (R Z6647 u40 40) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3644,(R (R Z7613 u40 40) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z5586 u26 26),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u127 Z3045 127),(R Z6861 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3868,Z7817,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3974 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1048 u22 22),(R (R Z4898 u72 72) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2203,(R Z5661 u96 96),Z2203,Z2203⟩,⟨(R Z3097 u28 28),Z6899,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z247,Z4176,Z247,Z247⟩,⟨Z1455,Z5028,Z1455,Z1455⟩,⟨(R u46 (R u42 Z2353 42) 46),(R Z5861 u120 120),(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨(R u127 Z3255 127),(R Z7134 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4502 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1762 u106 106),Z5168,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2572 113),(R Z6226 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3498,(R Z7361 u83 83),Z3498,Z3498⟩⟩,⟨⟨(R Z719 u110 110),Z4708,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u46 Z1932 46),(R Z5523 u26 26),(R u46 Z1932 46),(R u46 Z1932 46)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6742 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3739,Z7718,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4026 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,Z4919,Z1235,Z1235⟩,⟨(R u42 Z2244 42),(R Z5717 u96 96),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u63 Z3139 63),Z6990,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4346 u87 87),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1503,(R Z5098 u87 87),Z1503,Z1503⟩,⟨(R u46 Z2372 46),(R Z5958 u68 68),(R u46 Z2372 46),(R u46 Z2372 46)⟩,⟨(R u127 Z3291 127),(R Z7170 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z567,(R Z4536 u96 96),Z567,Z567⟩,⟨Z1809,(R (R Z5422 u26 26) u87 87),Z1809,Z1809⟩,⟨(R Z2670 u20 20),(R (R Z6507 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3553,Z7436,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z745 79),(R Z4742 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5542 u26 26),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u113 Z2956 113),(R Z6785 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3774,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4087,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1286,(R Z4971 u26 26),Z1286,Z1286⟩,⟨Z2260,(R Z5752 u96 96),Z2260,Z2260⟩,⟨(R u46 Z3194 46),(R (R Z7021 u40 40) u104 104),(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨Z406,(R Z4390 u26 26),Z406,Z406⟩,⟨(R u86 Z1546 86),Z5125,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2505 u104 104),Z6066,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3353,(R Z7252 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z618,Z4584,Z618,Z618⟩,⟨Z1834,(R (R Z5455 u87 87) u96 96),Z1834,Z1834⟩,⟨(R u113 Z2745 113),(R (R Z6629 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2121,(R Z5573 u26 26),Z2121,Z2121⟩,⟨(R Z3014 u106 106),(R (R Z6836 u68 68) u116 116),(R Z3014 u106 106),(R Z3014 u106 106)⟩,⟨Z3831,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4140,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1361,(R Z5008 u96 96),Z1361,Z1361⟩,⟨(R Z2292 u106 106),Z5788,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 Z3232 63),(R Z7063 u83 83),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u42 Z463 42),Z4446,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5149,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),Z6138,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,(R Z7292 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z660 79),Z4634,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1897,(R Z5487 u87 87),Z1897,Z1897⟩,⟨(R u86 Z2797 86),(R Z6702 u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3651,(R Z7630 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4834 u72 72),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u42 Z2145 42),(R Z5599 u96 96),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3056 127),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3881,(R (R Z7822 u40 40) u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3990 u72 72) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4903 u72 72),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2218,Z5676,Z2218,Z2218⟩,⟨Z3109,(R Z6915 u82 82),Z3109,Z3109⟩⟩,⟨⟨Z262,Z4188,Z262,Z262⟩,⟨Z1467,Z5046,Z1467,Z1467⟩,⟨(R u46 Z2357 46),(R Z5866 u120 120),(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u127 Z3261 127),(R Z7149 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4512,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1782,Z5182,Z1782,Z1782⟩,⟨Z2594,Z6307,Z2594,Z2594⟩,⟨Z3506,(R (R (R Z7378 u40 40) u83 83) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R Z723 u110 110),Z4718,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u46 Z1942 46),(R (R Z5529 u26 26) u120 120),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u49 Z2920 49),(R Z6747 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3749,Z7725,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4042 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1256 u26 26),(R (R Z4955 u87 87) u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2248,(R (R Z5722 u96 96) u120 120),Z2248,Z2248⟩,⟨(R u127 Z3153 127),Z6996,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4362 u87 87),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5104 u26 26) u96 96),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5998 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R Z7191 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z587,(R (R Z4543 u96 96) u120 120),Z587,Z587⟩,⟨Z1814,(R (R Z5430 u26 26) u87 87),Z1814,Z1814⟩,⟨(R u49 Z2705 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3572,Z7444,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z749 79),(R Z4747 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2015,(R Z5547 u26 26),Z2015,Z2015⟩,⟨Z2966,(R Z6791 u68 68),Z2966,Z2966⟩,⟨Z3800,(R Z7756 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4100,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1318 92),(R Z4977 u26 26),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2274,Z5759,Z2274,Z2274⟩,⟨Z3199,(R Z7035 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z426 1),(R Z4408 u26 26),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5134,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),(R (R Z6075 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3373,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z630 15),Z4592,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5460 u87 87) u96 96),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2756,(R (R Z6633 u40 40) u104 104),Z2756,Z2756⟩,⟨Z3619,(R Z7486 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4812 u72 72) u87 87),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2131 u106 106),(R Z5577 u26 26),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,(R Z6842 u68 68),Z3018,Z3018⟩,⟨Z3854,(R (R Z7797 u40 40) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4148 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1393 u83 83),Z5012,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u46 Z2304 46),Z5810,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u63 Z3237 63),(R (R Z7075 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z491,(R Z4472 u96 96),Z491,Z491⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5154 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),Z6162,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,(R Z7321 u83 83),Z3456,Z3456⟩⟩,⟨⟨(R u46 Z689 46),Z4676,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1905,(R Z5504 u87 87),Z1905,Z1905⟩,⟨Z2806,(R Z6720 u68 68),Z2806,Z2806⟩,⟨Z3668,Z7692,Z3668,Z3668⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z4850 u72 72) u96 96),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z5616,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u127 Z3063 127),(R Z6873 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3886,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4002 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4909,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2230,Z5704,Z2230,Z2230⟩,⟨(R Z3118 u116 116),(R Z6931 u83 83),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4322 u87 87),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1490,(R Z5054 u120 120),Z1490,Z1490⟩,⟨(R u46 (R u42 Z2361 42) 46),(R Z5872 u120 120),(R u46 (R u42 Z2361 42) 46),(R u46 (R u42 Z2361 42) 46)⟩,⟨(R u63 Z3266 63),(R (R Z7156 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4518 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1789,Z5188,Z1789,Z1789⟩,⟨(R u49 Z2610 49),Z6410,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3524,(R Z7387 u83 83),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z731 15),(R Z4728 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1957,(R (R Z5533 u26 26) u96 96),Z1957,Z1957⟩,⟨(R u49 Z2932 49),(R (R Z6755 u68 68) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3761,Z7732,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4068 u26 26),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1262,(R Z4962 u87 87),Z1262,Z1262⟩,⟨Z2252,(R Z5739 u96 96),Z2252,Z2252⟩,⟨(R u127 Z3164 127),Z7004,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4375 u26 26),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u86 Z1531 86),(R Z5109 u26 26),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6019 u68 68) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3321,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R Z591 u28 28),(R Z4550 u96 96),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1820,(R Z5437 u87 87),Z1820,Z1820⟩,⟨(R u49 Z2719 49),Z6571,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3579,(R Z7458 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4754 u26 26) u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2024 u104 104),(R Z5553 u26 26),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2987 u26 26),(R Z6813 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3814,Z7761,Z3814,Z3814⟩⟩⟩,⟨⟨⟨Z146,Z4115,Z146,Z146⟩,⟨(R u92 Z1327 92),Z4982,(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨Z2278,Z5778,Z2278,Z2278⟩,⟨Z3216,(R Z7047 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u65 Z441 65),(R Z4418 u26 26),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5139 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),Z6094,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z645 79),Z4606,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5464 u87 87),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R Z2775 u22 22),(R (R (R Z6642 u40 40) u104 104) u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3635,Z7586,Z3635,Z3635⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z4817 u26 26) u72 72),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z5582 u26 26),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u63 Z3030 63),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3862,(R (R Z7802 u40 40) u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4155,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5018 u120 120),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2343 u110 110),(R Z5815 u120 120),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3247 63),(R (R Z7121 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z506,Z4480,Z506,Z506⟩,⟨(R u42 Z1723 42),Z5159,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2544 49),(R Z6190 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,(R (R (R Z7346 u40 40) u83 83) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z702,(R Z4684 u120 120),Z702,Z702⟩,⟨Z1919,(R Z5508 u87 87),Z1919,Z1919⟩,⟨(R u63 Z2826 63),(R Z6726 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3686,Z7700,Z3686,Z3686⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4858 u72 72) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u46 (R u42 Z2153 42) 46),(R Z5640 u120 120),(R u46 (R u42 Z2153 42) 46),(R u46 (R u42 Z2153 42) 46)⟩,⟨Z3082,(R (R Z6881 u68 68) u116 116),Z3082,Z3082⟩,⟨(R Z3915 u87 87),Z7836,(R Z3915 u87 87),(R Z3915 u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3963 u120 120),Z7848,(R u1 Z7 1)⟩,⟨(R Z1044 u22 22),(R Z4872 u72 72),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2191,(R Z5655 u96 96),Z2191,Z2191⟩,⟨(R Z3094 u28 28),(R (R Z6894 u40 40) u104 104),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u65 Z237 65),Z4170,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1447,Z5025,Z1447,Z1447⟩,⟨(R u46 Z2350 46),Z5856,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u127 Z3252 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z511 u106 106),Z4496,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R Z1759 u106 106),Z5164,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2549 49),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,(R Z7356 u83 83),Z3493,Z3493⟩⟩,⟨⟨Z711,(R Z4700 u120 120),Z711,Z711⟩,⟨(R u46 Z1929 46),(R Z5520 u26 26),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2870,(R Z6738 u68 68),Z2870,Z2870⟩,⟨Z3721,(R (R (R Z7715 u40 40) u104 104) u116 116),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4014 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1145,Z4916,Z1145,Z1145⟩,⟨Z2241,(R (R Z5714 u96 96) u120 120),Z2241,Z2241⟩,⟨(R u63 Z3128 63),Z6982,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z291,(R Z4332 u87 87),Z291,Z291⟩,⟨Z1497,(R (R Z5091 u87 87) u96 96),Z1497,Z1497⟩,⟨(R u46 (R u42 Z2366 42) 46),(R (R Z5927 u40 40) u104 104),(R u46 (R u42 Z2366 42) 46),(R u46 (R u42 Z2366 42) 46)⟩,⟨(R u63 Z3272 63),(R Z7164 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4530 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1800,(R (R Z5419 u26 26) u87 87),Z1800,Z1800⟩,⟨Z2658,Z6499,Z2658,Z2658⟩,⟨Z3540,Z7412,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4737 u26 26) u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1973 u104 104),(R (R (R Z5539 u26 26) u96 96) u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6782 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3767,(R (R Z7741 u40 40) u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4084,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1282,(R (R Z4968 u26 26) u96 96),Z1282,Z1282⟩,⟨(R u42 Z2257 42),(R Z5748 u96 96),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3186,(R (R Z7017 u40 40) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4383 u26 26),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u86 Z1543 86),(R Z5114 u26 26),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6050,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3328,(R Z7248 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z604,Z4576,Z604,Z604⟩,⟨Z1828,(R Z5445 u87 87),Z1828,Z1828⟩,⟨(R u113 Z2739 113),Z6606,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3602,Z7467,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z761 15),(R Z4766 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u42 Z2084 42),(R Z5558 u26 26),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3009,(R (R (R Z6832 u40 40) u68 68) u104 104),Z3009,Z3009⟩,⟨Z3828,(R (R Z7769 u40 40) u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4134 u26 26),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1355,(R Z5002 u96 96),Z1355,Z1355⟩,⟨(R Z2289 u106 106),Z5785,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3227 u110 110),(R Z7058 u83 83),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u65 Z452 65),Z4434,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5146 u96 96),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2530 113),Z6126,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,(R Z7282 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z657 79),Z4618,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1893,(R Z5479 u87 87),Z1893,Z1893⟩,⟨(R u86 Z2788 86),(R (R Z6648 u40 40) u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3645,(R (R Z7616 u40 40) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4824 u26 26) u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u46 (R u42 Z2142 42) 46),(R Z5587 u96 96),(R u46 (R u42 Z2142 42) 46),(R u46 (R u42 Z2142 42) 46)⟩,⟨(R u127 Z3049 127),(R Z6862 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3875,(R (R Z7818 u40 40) u104 104),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3975 u72 72),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1057 86),(R Z4899 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2212,Z5663,Z2212,Z2212⟩,⟨Z3100,(R Z6907 u82 82),Z3100,Z3100⟩⟩,⟨⟨Z249,(R Z4178 u120 120),Z249,Z249⟩,⟨Z1456,Z5043,Z1456,Z1456⟩,⟨(R u46 (R u42 Z2354 42) 46),Z5862,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨(R u127 Z3256 127),Z7136,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4504 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1763 u106 106),Z5171,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2573 113),(R Z6230 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3500,(R (R (R Z7363 u40 40) u83 83) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z720 u110 110),(R Z4710 u120 120),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u46 Z1933 46),(R Z5526 u26 26),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6743 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3742,(R Z7720 u116 116),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4030 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1247,Z4920,Z1247,Z1247⟩,⟨(R u42 Z2245 42),(R Z5719 u96 96),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3140 63),Z6992,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z300,(R Z4350 u87 87),Z300,Z300⟩,⟨Z1504,(R Z5100 u87 87),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5962 u68 68) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7171 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z574,(R Z4538 u96 96),Z574,Z574⟩,⟨Z1811,(R (R Z5425 u26 26) u87 87),Z1811,Z1811⟩,⟨(R Z2671 u20 20),(R Z6522 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3555,(R (R Z7437 u40 40) u104 104),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z746 79),(R Z4743 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,(R Z5543 u26 26),Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3793,(R (R Z7752 u40 40) u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4088,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1287,(R Z4973 u26 26),Z1287,Z1287⟩,⟨Z2261,Z5755,Z2261,Z2261⟩,⟨Z3195,(R Z7028 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z414 1),(R Z4402 u26 26),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1549 u96 96),Z5126,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2509 49),Z6070,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,(R (R Z7254 u82 82) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z619 15),Z4585,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1838,(R (R Z5456 u87 87) u96 96),Z1838,Z1838⟩,⟨Z2750,(R (R Z6630 u40 40) u104 104),Z2750,Z2750⟩,⟨Z3616,(R (R Z7472 u40 40) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4808 u72 72) u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2122,(R (R Z5574 u26 26) u120 120),Z2122,Z2122⟩,⟨(R Z3015 u106 106),(R Z6838 u68 68),(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨Z3832,(R (R Z7780 u40 40) u104 104),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4142,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1364 u28 28),(R (R Z5009 u96 96) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2294 u106 106),Z5805,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u63 Z3233 63),(R Z7066 u83 83),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4458 u120 120),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5151,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2535 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3437,(R Z7296 u83 83),Z3437,Z3437⟩⟩,⟨⟨Z671,(R Z4638 u120 120),Z671,Z671⟩,⟨Z1899,(R Z5498 u87 87),Z1899,Z1899⟩,⟨(R u86 Z2798 86),(R Z6706 u116 116),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3661,Z7688,Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4838 u72 72) u96 96),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u42 Z2146 42),Z5608,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3057 127),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3883,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3994 u26 26) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4906 u87 87),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2219,(R Z5677 u120 120),Z2219,Z2219⟩,⟨(R u92 Z3110 92),(R Z6921 u83 83),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z269,(R (R Z4314 u26 26) u87 87),Z269,Z269⟩,⟨Z1470,(R Z5051 u120 120),Z1470,Z1470⟩,⟨(R u46 Z2358 46),(R Z5869 u120 120),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u127 Z3263 127),(R (R Z7152 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4514 u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1786,Z5183,Z1786,Z1786⟩,⟨(R u49 Z2597 49),Z6310,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3517,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z726 15),Z4720,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1943,(R Z5530 u26 26),Z1943,Z1943⟩,⟨(R u49 Z2921 49),(R (R (R Z6748 u68 68) u82 82) u83 83),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3756,Z7726,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4046 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1259 u26 26),(R Z4957 u87 87),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2249,(R Z5723 u96 96),Z2249,Z2249⟩,⟨(R u127 Z3154 127),(R Z6998 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4366 u87 87),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5105 u26 26),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z588 u28 28),(R (R Z4544 u96 96) u120 120),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1815,(R (R Z5432 u87 87) u96 96),Z1815,Z1815⟩,⟨(R u49 Z2706 49),(R Z6558 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3575,Z7445,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4748 u72 72) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2016,(R (R Z5548 u26 26) u120 120),Z2016,Z2016⟩,⟨(R u42 Z2968 42),(R Z6807 u68 68),(R u42 Z2968 42),(R u42 Z2968 42)⟩,⟨Z3810,Z7757,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4106,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1321,(R Z4978 u26 26),Z1321,Z1321⟩,⟨Z2275,Z5760,Z2275,Z2275⟩,⟨Z3208,(R Z7042 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4410 u26 26) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5135 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),(R (R Z6076 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,(R (R Z7262 u82 82) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z632 15),Z4598,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z5461 u87 87) u96 96) u120 120),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2764,(R (R Z6634 u40 40) u104 104),Z2764,Z2764⟩,⟨Z3620,Z7488,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4814 u26 26) u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2133 u106 106),(R Z5579 u26 26),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3019 63),(R Z6843 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3858,(R (R Z7798 u40 40) u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4152,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5015,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2321,(R Z5811 u120 120),Z2321,Z2321⟩,⟨(R u63 Z3238 63),Z7096,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z496,Z4474,Z496,Z496⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5155,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,(R Z6174 u82 82),Z2541,Z2541⟩,⟨Z3460,(R Z7343 u83 83),Z3460,Z3460⟩⟩,⟨⟨(R u46 Z690 46),Z4678,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1906,(R Z5505 u87 87),Z1906,Z1906⟩,⟨(R u63 Z2814 63),(R Z6721 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,(R Z7694 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z934,(R (R Z4855 u72 72) u96 96),Z934,Z934⟩,⟨(R u42 Z2150 42),Z5619,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3068,(R (R Z6875 u68 68) u116 116),Z3068,Z3068⟩,⟨(R Z3895 u72 72),(R (R (R Z7831 u40 40) u104 104) u116 116),(R Z3895 u72 72),(R Z3895 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4004 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4910 u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2236,(R Z5706 u120 120),Z2236,Z2236⟩,⟨Z3124,(R (R Z6939 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R Z273 u22 22),(R Z4324 u87 87),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1491,(R Z5055 u120 120),Z1491,Z1491⟩,⟨(R u46 Z2362 46),Z5883,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u63 Z3268 63),(R (R Z7157 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4519 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1796,Z5189,Z1796,Z1796⟩,⟨(R u113 Z2632 113),Z6415,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,(R (R Z7389 u83 83) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z732 15),Z4730,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1960,(R (R Z5534 u26 26) u96 96),Z1960,Z1960⟩,⟨(R u113 Z2940 113),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3762,(R (R Z7734 u40 40) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4070,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1267,(R (R Z4963 u87 87) u120 120),Z1267,Z1267⟩,⟨(R u42 Z2253 42),(R Z5741 u96 96),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u127 Z3165 127),(R Z7006 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4377 u26 26) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1532,(R Z5110 u26 26),Z1532,Z1532⟩,⟨Z2454,(R Z6022 u68 68),Z2454,Z2454⟩,⟨Z3324,(R Z7243 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u92 Z594 92),(R Z4552 u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1821,(R Z5438 u87 87),Z1821,Z1821⟩,⟨(R u113 Z2727 113),(R (R Z6574 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3589,(R (R Z7461 u40 40) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z757 79),(R Z4756 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2025 u104 104),(R Z5554 u26 26),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2992,(R (R Z6815 u68 68) u116 116),Z2992,Z2992⟩,⟨Z3816,Z7762,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z152,Z4116,Z152,Z152⟩,⟨(R u92 Z1330 92),(R Z4988 u120 120),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2285,(R Z5780 u120 120),Z2285,Z2285⟩,⟨Z3221,(R (R Z7050 u82 82) u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u65 Z446 65),Z4422,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5140 u96 96),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2526 113),Z6096,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z646 79),Z4608,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1871,(R Z5469 u87 87),Z1871,Z1871⟩,⟨(R Z2776 u22 22),(R (R (R Z6643 u40 40) u104 104) u116 116),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3639,(R (R Z7590 u40 40) u104 104),Z3639,Z3639⟩⟩,⟨⟨Z811,(R (R Z4820 u26 26) u72 72),Z811,Z811⟩,⟨(R u42 Z2138 42),(R Z5583 u26 26),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u63 Z3031 63),(R Z6851 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3863,(R Z7809 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4156,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5019,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2344 u110 110),Z5816,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3248 127),Z7123,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4482,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1735,Z5160,Z1735,Z1735⟩,⟨(R u49 Z2545 49),(R Z6191 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3467,(R Z7347 u83 83),Z3467,Z3467⟩⟩,⟨⟨Z703,Z4688,Z703,Z703⟩,⟨Z1920,(R Z5509 u26 26),Z1920,Z1920⟩,⟨(R u127 Z2846 127),(R (R Z6728 u68 68) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3688,(R Z7702 u116 116),Z3688,Z3688⟩⟩,⟨⟨(R Z941 u20 20),(R Z4859 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5651 u120 120),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3085,(R (R Z6882 u68 68) u116 116),Z3085,Z3085⟩,⟨Z3938,(R Z7841 u116 116),Z3938,Z3938⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28878 ok28878)
