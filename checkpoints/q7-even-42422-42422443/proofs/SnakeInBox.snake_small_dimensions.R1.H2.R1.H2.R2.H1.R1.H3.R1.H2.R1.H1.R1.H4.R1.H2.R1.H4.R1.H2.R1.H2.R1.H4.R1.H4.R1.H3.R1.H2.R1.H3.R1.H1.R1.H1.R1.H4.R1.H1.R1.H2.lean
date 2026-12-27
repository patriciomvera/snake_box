import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s20488 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548935098396) (lf 57349) (lf 57349)) (node (lf 11142328850567594819598) (lf 882806688410271800) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1522279352254513235) (lf 7969822195638356869162) (lf 1522279352254513235) (lf 1522279352254513235)) (lf 16712130745)) (node (node (lf 13624500363) (lf 7600977391653600460852) (lf 13624500363) (lf 13624500363)) (node (lf 30239992635415) (lf 134148203995216) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057693) (lf 7969903274725300846660) (lf 68725987057693) (lf 68725987057693)) (lf 1958111)) (node (node (lf 10182836931262867980292) (lf 8855446074954330406990) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 140750106329248) (lf 1098955282677858316) (lf 140750106329248) (lf 140750106329248)) (lf 16443547845) (lf 3424567)) (node (node (lf 8117288054694580748428) (lf 972858889748545556) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 51132727140427) (lf 6567806592340562624548) (lf 51132727140427) (lf 51132727140427)) (lf 1657395039200723024) (lf 3375473))) (node (node (node (lf 2483134469) (lf 138550545711156) (lf 2483134469) (lf 2483134469)) (node (lf 102816619602099) (lf 891820484734795844) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106488855) (lf 7969876243231931924530) (lf 48934106488855) (lf 48934106488855)) (lf 16980599027)) (node (node (lf 918813498284261508) (lf 8265123229802647207990) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 466997) (lf 1099000919389798492) (lf 466997) (lf 466997)) (node (lf 1008927827197264028) (lf 990910671452045392) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 2105585)) (node (node (lf 14429642887) (lf 8855446079352376918102) (lf 14429642887) (lf 14429642887)) (node (lf 12027736550504451858438) (lf 6789167512429386874900) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16711999689) (lf 3260743)) (node (node (lf 1319063) (lf 1004411579561197604) (lf 1319063) (lf 1319063)) (node (lf 51132458639373) (lf 7305739405685070168100) (lf 51132458639373) (lf 51132458639373)) (lf 16846315731) (lf 3219847))) (node (node (node (lf 2617368583) (lf 117661435084876) (lf 2617368583) (lf 2617368583)) (node (lf 33538930286629) (lf 1099000917779185732) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120901719) (lf 7453367412465659838520) (lf 8120901719) (lf 8120901719)) (lf 114852675792889672658419804)) (node (node (lf 7600842263877932630150) (lf 136352864600136) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001394393267) (lf 7231871351402665394188) (lf 138001394393267) (lf 138001394393267)) (lf 106390194929471084095471648) (lf 3457297)) (node (node (lf 14698127515) (lf 882782499154460684) (lf 14698127515) (lf 14698127515)) (node (lf 48933703852103) (lf 7748461254658811691028) (lf 48933703852103) (lf 48933703852103)) (lf 7181262891) (lf 3195219)) (node (node (lf 10805813393) (lf 1004410480183771174) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717255) (lf 7969885242734605287460) (lf 131405532717255) (lf 131405532717255)) (lf 139104664461493) (lf 136349106503696))) (node (node (node (lf 13422952582) (lf 119861129461846) (lf 13422952582) (lf 13422952582)) (node (lf 134702322573461) (lf 122609103142986) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357961242) (lf 1098979471933440056) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1007727)) (node (node (lf 5570207763) (lf 8265105227498765598796) (lf 5570207763) (lf 5570207763)) (node (lf 12685107357) (lf 882782498147827724) (lf 12685107357) (lf 12685107357)) (lf 1925349) (lf 3178789)) (node (node (lf 103914386186389) (lf 747678908379611156) (lf 103914386186389) (lf 103914386186389)) (node (lf 12175328519691929477130) (lf 9002920916466635718676) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 7584211023) (lf 3375457)) (node (node (lf 6912663591) (lf 1099000916034355242) (lf 6912663591) (lf 6912663591)) (node (lf 53331750412305) (lf 7231952430489609371686) (lf 53331750412305) (lf 53331750412305)) (lf 16577781975) (lf 8265069165716397735952)))) (node (node (node (node (lf 155655) (lf 1425454) (lf 155655) (lf 155655)) (node (lf 16040452263) (lf 1004418177973239864) (lf 16040452263) (lf 16040452263)) (node (lf 12470512453668972421138) (lf 972870983906623530) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 16712114393)) (node (node (lf 9887797105876965343236) (lf 8265069185507607035956) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135802102669491) (lf 1004423677276291154) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492374438441746460) (lf 990899676335702084) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 8658067553)) (node (node (lf 98966516703378) (lf 123159664394326) (lf 98966516703378) (lf 98966516703378)) (node (lf 11953940561512800755716) (lf 6936714443421567451156) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 6912794663) (lf 3277117)) (node (node (lf 8117414157133615890572) (lf 1098959680724000788) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 59928551710789) (lf 9002776810074652622884) (lf 59928551710789) (lf 59928551710789)) (lf 1990771) (lf 3539313))) (node (node (node (lf 4630814725) (lf 136351656640566) (lf 4630814725) (lf 4630814725)) (node (lf 1089973376486105234) (lf 107757508788287) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 119311441649815) (lf 9002920932959310135346) (lf 119311441649815) (lf 119311441649815)) (lf 16846315739)) (node (node (lf 1140973579) (lf 7896125307828606435400) (lf 1140973579) (lf 1140973579)) (node (lf 136901614297269) (lf 6789068428839538032652) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826911) (lf 134148204101712) (lf 1826911) (lf 1826911)) (lf 3219847)) (node (node (lf 5973155861) (lf 9150666047623862812768) (lf 5973155861) (lf 5973155861)) (node (lf 113812943986823) (lf 6789203541226405904404) (lf 113812943986823) (lf 113812943986823)) (lf 16712081609) (lf 3195211)) (node (node (lf 1269903) (lf 945846088077295652) (lf 1269903) (lf 1269903)) (node (lf 112713566560397) (lf 828752498637864996) (lf 112713566560397) (lf 112713566560397)) (lf 2007157) (lf 3359103))) (node (node (node (lf 1368199) (lf 138552156323916) (lf 1368199) (lf 1368199)) (node (lf 64325255864357) (lf 122608834707526) (lf 64325255864357) (lf 64325255864357)) (node (lf 12691900407449987498056) (lf 882806689282687032) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 139105067049149)) (node (node (lf 1225023080250851340) (lf 113263388508236) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 138001260109995) (lf 801717704855011340) (lf 138001260109995) (lf 138001260109995)) (lf 1153045214564942040) (lf 3293461)) (node (node (lf 14698373275) (lf 76972189941772) (lf 14698373275) (lf 14698373275)) (node (lf 13490512069) (lf 9002839851673342902292) (lf 13490512069) (lf 13490512069)) (lf 16846250155) (lf 3342675)) (node (node (lf 15100813457) (lf 1004418176765280294) (lf 15100813457) (lf 15100813457)) (node (lf 999912930287337614) (lf 972867685371740196) (lf 999912930287337614) (lf 999912930287337614)) (lf 1117027414004498612) (lf 7600959357463881646096))) (node (node (node (lf 2885787659) (lf 131956428636256) (lf 2885787659) (lf 2885787659)) (node (lf 101716973625493) (lf 1004423676739420234) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733373595) (lf 882808886426894396) (lf 121510733373595) (lf 121510733373595)) (lf 909407)) (node (node (lf 10403094675) (lf 9150593979034708475980) (lf 10403094675) (lf 10403094675)) (node (lf 12685058205) (lf 882782500026875916) (lf 12685058205) (lf 12685058205)) (lf 1990891) (lf 3326245)) (node (node (lf 121508719730843) (lf 828743701672427540) (lf 121508719730843) (lf 121508719730843)) (node (lf 129207314784459) (lf 1098959680724140052) (lf 129207314784459) (lf 129207314784459)) (lf 16175194319) (lf 3490145)) (node (node (lf 126455515504774) (lf 1004410480989077554) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535388905489) (lf 882796791798988838) (lf 44535388905489) (lf 44535388905489)) (lf 2039929) (lf 123154966773776)))) (node (node (node (node (lf 1138821) (lf 100067638165556) (lf 1138821) (lf 1138821)) (node (lf 1433745) (lf 1099000916973879352) (lf 1433745) (lf 1433745)) (node (lf 133055538446547) (lf 828760193340211250) (lf 133055538446547) (lf 133055538446547)) (lf 17249018041)) (node (node (lf 86321394720907) (lf 131953475846196) (lf 86321394720907) (lf 86321394720907)) (node (lf 1107986675685277846) (lf 1099000918718709842) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 139103053766861) (lf 972885278900027460) (lf 139103053766861) (lf 139103053766861)) (lf 17249050873)) (node (node (lf 1237015) (lf 123159932829786) (lf 1237015) (lf 1237015)) (node (lf 125358017413317) (lf 7969732111551181389844) (lf 125358017413317) (lf 125358017413317)) (lf 1892519) (lf 3195205)) (node (node (lf 221207) (lf 765702102982148132) (lf 221207) (lf 221207)) (node (lf 59928551710733) (lf 7305712384087305895972) (lf 59928551710733) (lf 59928551710733)) (lf 7718199347) (lf 3309941))) (node (node (node (lf 1613957) (lf 113263120072776) (lf 1613957) (lf 1613957)) (node (lf 31339638579221) (lf 1004418178778546244) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571270) (lf 9002956961756329164850) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16846119099)) (node (node (lf 3154239495) (lf 7896134315027861192776) (lf 3154239495) (lf 3154239495)) (node (lf 1531963) (lf 7969660049559096819724) (lf 1531963) (lf 1531963)) (lf 778319) (lf 3293443)) (node (node (lf 1261056277933719574) (lf 122610311200831) (lf 1261056277933719574) (lf 1261056277933719574)) (node (lf 118211393151111) (lf 801722102901522452) (lf 118211393151111) (lf 118211393151111)) (lf 136354878750920) (lf 3359055)) (node (node (lf 1826959) (lf 990882084351082532) (lf 1826959) (lf 1826959)) (node (lf 990904631520952460) (lf 9002857874867945439268) (lf 990904631520952460) (lf 990904631520952460)) (lf 13724918087124272316468) (lf 3506559))) (node (node (node (lf 13355901063) (lf 136353267253326) (lf 13355901063) (lf 13355901063)) (node (lf 64325524299797) (lf 1004421477447696454) (lf 64325524299797) (lf 64325524299797)) (node (lf 136904298930377) (lf 7969885253729721565240) (lf 136904298930377) (lf 136904298930377)) (lf 1153060609606975708)) (node (node (lf 9731956877) (lf 8855365009061525962828) (lf 9731956877) (lf 9731956877)) (node (lf 1126002723126591642) (lf 7969822179145682452492) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 843877) (lf 3473689)) (node (node (lf 18143888187405) (lf 1004421473555382284) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564270277) (lf 846758099175309332) (lf 14564270277) (lf 14564270277)) (lf 110016824881924623630630988) (lf 3490139)) (node (node (lf 12080947332) (lf 1004400584847409194) (lf 12080947332) (lf 12080947332)) (node (lf 44535523156041) (lf 9002956954059747770404) (lf 44535523156041) (lf 44535523156041)) (lf 8121147479) (lf 8855337954478412857360))) (node (node (node (lf 9597722763) (lf 138555109113976) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460773) (lf 115455096930384) (lf 134702859460773) (lf 134702859460773)) (node (lf 138003407855771) (lf 990895278289190972) (lf 138003407855771) (lf 138003407855771)) (lf 2105591)) (node (node (lf 14161207443) (lf 123159127523406) (lf 14161207443) (lf 14161207443)) (node (lf 516155) (lf 909804097791148044) (lf 516155) (lf 516155)) (lf 7315693637) (lf 3244331)) (node (node (lf 103914654638221) (lf 882786897200971796) (lf 103914654638221) (lf 103914654638221)) (node (lf 120410416439435) (lf 1098959680724369428) (lf 120410416439435) (lf 120410416439435)) (lf 16040911055) (lf 3195235)) (node (node (lf 19864682534) (lf 122607492530226) (lf 19864682534) (lf 19864682534)) (node (lf 62128917192777) (lf 972868784883367974) (lf 62128917192777) (lf 62128917192777)) (lf 13872528070710259515448) (lf 8265123208911926280208)))) (node (node (node (node (lf 1204363) (lf 117659824472116) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 1004418178241675324) (lf 1466419) (lf 1466419)) (node (lf 1089990970954113170) (lf 846774591849726002) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 8389615731)) (node (node (lf 112710479126669) (lf 109963377180726) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655861) (lf 1098997064119607384) (lf 3825655861) (lf 3825655861)) (node (lf 123709890863261) (lf 972888576092667978) (lf 123709890863261) (lf 123709890863261)) (lf 17249018097)) (node (node (lf 5838659603) (lf 131956428636256) (lf 5838659603) (lf 5838659603)) (node (lf 1630279) (lf 747678907372978196) (lf 1630279) (lf 1630279)) (lf 16577781927) (lf 3342661)) (node (node (lf 778263) (lf 1004406082002976804) (lf 778263) (lf 778263)) (node (lf 59929625501773) (lf 801730900873592868) (lf 59929625501773) (lf 59929625501773)) (lf 16443662547) (lf 3449251))) (node (node (node (lf 11074183301) (lf 131954818023496) (lf 11074183301) (lf 11074183301)) (node (lf 64325524299827) (lf 1004423676336767044) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798001593970114710) (lf 846777890384609336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727329366109)) (node (node (lf 13892706443) (lf 117661166649416) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550665754) (lf 7748371178268217606156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1827023) (lf 3244301)) (node (node (lf 6107389979) (lf 1004392886252634124) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575462789254) (lf 7231952420594004721684) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7315742795) (lf 3260753)) (node (node (lf 6509830173) (lf 1098968476817285156) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 7969876235535350530084) (lf 1695823) (lf 1695823)) (lf 136905641320629) (lf 113259361976336))) (node (node (node (lf 9664774276) (lf 1835104) (lf 9664774276) (lf 9664774276)) (node (lf 103915996995749) (lf 122608834936902) (lf 103915996995749) (lf 103915996995749)) (node (lf 136354476007624) (lf 945857082321141816) (lf 136354476007624) (lf 136354476007624)) (lf 1153060609204125884)) (node (node (lf 10805715085) (lf 123158993305676) (lf 10805715085) (lf 10805715085)) (node (lf 68723570810909) (lf 7969840193544191967244) (lf 68723570810909) (lf 68723570810909)) (lf 942183) (lf 3522845)) (node (node (lf 51131384569869) (lf 1098955282677751820) (lf 51131384569869) (lf 51131384569869)) (node (lf 50033081294923) (lf 9002857866071852417044) (lf 50033081294923) (lf 50033081294923)) (lf 13429788191944845590604) (lf 3277149)) (node (node (lf 125356406513796) (lf 122606955659306) (lf 125356406513796) (lf 125356406513796)) (node (lf 53331750412361) (lf 6789203551122010554406) (lf 53331750412361) (lf 53331750412361)) (lf 16712130775) (lf 8265060158517142978576))) (node (node (node (lf 11476787339) (lf 7527091336166825705524) (lf 11476787339) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 120952655151184) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810525) (lf 9002983988851651575868) (lf 1810525) (lf 1810525)) (lf 2056431)) (node (node (lf 1220629) (lf 8043744299713359953998) (lf 1220629) (lf 1220629)) (node (lf 1548449) (lf 1098955282677628940) (lf 1548449) (lf 1548449)) (lf 6778560549) (lf 3227955)) (node (node (lf 121506572181645) (lf 1004413777510744084) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053962173263995018) (lf 747687703466000420) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 1974385) (lf 3260781)) (node (node (lf 128655344124075) (lf 1004423675128807474) (lf 128655344124075) (lf 128655344124075)) (node (lf 101553901350691461298487368) (lf 801734197529428010) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 13872528070710125068344) (lf 98966515908636))))) (node (node (node (node (node (lf 90117) (lf 98967723868206) (lf 90117) (lf 90117)) (node (lf 11745452199) (lf 1004411580903374904) (lf 11745452199) (lf 11745452199)) (node (lf 1522266157846519826) (lf 882798990822244394) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 17249018101)) (node (node (lf 7453250302387237781643) (lf 8265060178308352278580) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407757334) (lf 134155384815696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492374438441861196) (lf 909834884116725828) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 1153058960071049438)) (node (node (lf 99516339626117) (lf 9150593980134220103758) (lf 99516339626117) (lf 99516339626117)) (node (lf 1613893) (lf 6272631656766815633428) (lf 1613893) (lf 1613893)) (lf 16443547813) (lf 3359035)) (node (node (lf 8117414157133615939732) (lf 1004423673115541524) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 59928820162635) (lf 765702101975515172) (lf 59928820162635) (lf 59928820162635)) (lf 1657395039200706640) (lf 3457393))) (node (node (node (lf 4630618117) (lf 112162400469046) (lf 4630618117) (lf 4630618117)) (node (lf 837769598330101906) (lf 1004411581708681284) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 119311441748167) (lf 882803390747803698) (lf 119311441748167) (lf 119311441748167)) (lf 16980599019)) (node (node (lf 918820095555379338) (lf 119859250413626) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8120639541) (lf 134148204101727) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520860) (lf 118754504278096) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2105569)) (node (node (lf 14429905047) (lf 8855446081551400173658) (lf 14429905047) (lf 14429905047)) (node (lf 12027736550504854511622) (lf 6936741465019331723284) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16712081637) (lf 3342663)) (node (node (lf 1319055) (lf 909817291058266148) (lf 1319055) (lf 1319055)) (node (lf 59928551661581) (lf 828752496758816804) (lf 59928551661581) (lf 59928551661581)) (lf 16846315699) (lf 3391869))) (node (node (node (lf 4765048839) (lf 123158993305676) (lf 4765048839) (lf 4765048839)) (node (lf 33538930286613) (lf 909835982755938374) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510288969) (lf 882806687403638840) (lf 6510288969) (lf 6510288969)) (lf 114852675792889672658288700)) (node (node (lf 1187857) (lf 8265105225299742343240) (lf 1187857) (lf 1187857)) (node (lf 138001394393259) (lf 747674509326467084) (lf 138001394393259) (lf 138001394393259)) (lf 106390194929471083827036192) (lf 3522833)) (node (node (lf 14698111123) (lf 1004410478438940684) (lf 14698111123) (lf 14698111123)) (node (lf 48933703852101) (lf 7969822183543728963604) (lf 48933703852101) (lf 48933703852101)) (lf 16040943819) (lf 3227987)) (node (node (lf 1319069) (lf 1004413778718703654) (lf 1319069) (lf 1319069)) (node (lf 113813078204559) (lf 9002902910864219226148) (lf 113813078204559) (lf 113813078204559)) (lf 1135043461982863588) (lf 138548129792016))) (node (node (node (lf 13422952580) (lf 123159664394326) (lf 13422952580) (lf 13422952580)) (node (lf 103916265447589) (lf 1004418179181199434) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825608357357895706) (lf 972878681830260792) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007711)) (node (node (lf 5570453523) (lf 9150548943038434689100) (lf 5570453523) (lf 5570453523)) (node (lf 16980091067) (lf 7748515293456293724172) (lf 16980091067) (lf 16980091067)) (lf 1990885) (lf 3227941)) (node (node (lf 121506572230805) (lf 1004393986301149204) (lf 121506572230805) (lf 121506572230805)) (node (lf 120410416455883) (lf 972858889278717972) (lf 120410416455883) (lf 120410416455883)) (lf 7584210991) (lf 3408225)) (node (node (lf 56628540137479) (lf 1004403883919212594) (lf 56628540137479) (lf 56628540137479)) (node (lf 62127843434513) (lf 7305739406784581795878) (lf 62127843434513) (lf 62127843434513)) (lf 16577781943) (lf 8855364976076177129488)))) (node (node (node (node (lf 155659) (lf 123156980039726) (lf 155659) (lf 155659)) (node (lf 16040452239) (lf 1004421476508172344) (lf 16040452239) (lf 16040452239)) (node (lf 133605361377491) (lf 1098971775352045610) (lf 133605361377491) (lf 133605361377491)) (lf 16712114361)) (node (node (lf 9887797112474236461066) (lf 8855364995867386429492) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 135802102669479) (lf 115455969452114) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977997) (lf 107759387934788) (lf 123709890977997) (lf 123709890977997)) (lf 8658034801)) (node (node (lf 98966046916740) (lf 131955757547606) (lf 98966046916740) (lf 98966046916740)) (node (lf 1459221259681832964) (lf 7231862348601457147924) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 1958119) (lf 3350935)) (node (node (lf 270359) (lf 1098959680724262932) (lf 270359) (lf 270359)) (node (lf 42336231399437) (lf 6789203550022498926628) (lf 42336231399437) (lf 42336231399437)) (lf 7852679251) (lf 3424627))) (node (node (node (lf 1155205) (lf 1523770) (lf 1155205) (lf 1155205)) (node (lf 1089973376620322962) (lf 107758515519556) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 135804116164807) (lf 972875381953134642) (lf 135804116164807) (lf 135804116164807)) (lf 16846315707)) (node (node (lf 1140973575) (lf 8265060189303468556360) (lf 1140973575) (lf 1140973575)) (node (lf 16711622839) (lf 6936642381429482881036) (lf 16711622839) (lf 16711622839)) (node (lf 794719) (lf 990910672525819992) (lf 794719) (lf 794719)) (lf 3227907)) (node (node (lf 1261056276323024916) (lf 9298240000213807661152) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 127008023060679) (lf 6936777493816350752788) (lf 127008023060679) (lf 127008023060679)) (lf 1117024664420122824) (lf 3244363)) (node (node (lf 1826971) (lf 1004418176631062564) (lf 1826971) (lf 1826971)) (node (lf 121509793849485) (lf 9002839860469435924516) (lf 121509793849485) (lf 121509793849485)) (lf 68727597867123) (lf 3383707))) (node (node (node (lf 1630343) (lf 1687630) (lf 1630343) (lf 1630343)) (node (lf 64325255864341) (lf 945864779774967878) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709622509769) (lf 9002893914660080746552) (lf 123709622509769) (lf 123709622509769)) (lf 141304224719069)) (node (node (lf 10035389081661512728588) (lf 7896134317226884448332) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1126003273486450858) (lf 9002812825677532119052) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1013431976714764448) (lf 3326229)) (node (node (lf 8043618171440365453450) (lf 122604942393356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14564270279) (lf 7231970434992514236436) (lf 14564270279) (lf 14564270279)) (lf 15772246187) (lf 3277145)) (node (node (lf 1843361) (lf 1004421475300212774) (lf 1843361) (lf 1843361)) (node (lf 1071978770998050958) (lf 90167201890340) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1135041812513980596) (lf 7896107262643771342864))) (node (node (node (lf 5033271307) (lf 136354475212896) (lf 5033271307) (lf 5033271307)) (node (lf 134702591025317) (lf 111057922941002) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003542139035) (lf 7969876248729490063420) (lf 138003542139035) (lf 138003542139035)) (lf 909375)) (node (node (lf 12013707411) (lf 9150666036628746534988) (lf 12013707411) (lf 12013707411)) (node (lf 16980091061) (lf 9002893890470824935436) (lf 16980091061) (lf 16980091061)) (lf 133056612319460) (lf 3457321)) (node (node (lf 88521223348365) (lf 1004403881905946644) (lf 88521223348365) (lf 88521223348365)) (node (lf 120410282221707) (lf 9002956945263654748180) (lf 120410282221707) (lf 120410282221707)) (lf 16175194287) (lf 3514795)) (node (node (lf 126456052375686) (lf 1004411580500721714) (lf 126456052375686) (lf 126456052375686)) (node (lf 62128917192781) (lf 7969876236634862157862) (lf 62128917192781) (lf 62128917192781)) (lf 66528440393785) (lf 131951059927056)))) (node (node (node (node (lf 1204357) (lf 109963242962996) (lf 1204357) (lf 1204357)) (node (lf 1974447) (lf 882808887433527356) (lf 1974447) (lf 1974447)) (node (lf 119861130453138) (lf 7969822200036403380274) (lf 119861130453138) (lf 119861130453138)) (lf 16711884985)) (node (node (lf 112710479093899) (lf 138550545711156) (lf 112710479093899) (lf 112710479093899)) (node (lf 1107986675685179542) (lf 1004423677678944344) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510733389981) (lf 9002983993249698086980) (lf 121510733389981) (lf 121510733389981)) (lf 17249050865)) (node (node (lf 188423) (lf 131956025983066) (lf 188423) (lf 188423)) (node (lf 1026932878649892996) (lf 9002749779680795328532) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16040911047) (lf 3227973)) (node (node (lf 221199) (lf 1004396186398179364) (lf 221199) (lf 221199)) (node (lf 51132727140421) (lf 801730898994544676) (lf 51132727140421) (lf 51132727140421)) (lf 111830139851395719213236274) (lf 3252619))) (node (node (node (lf 10000375941) (lf 1638472) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864371) (lf 972885278027612228) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191327264458147414166) (lf 9002983983354093436978) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9298289549712696230074)) (node (node (lf 9731956871) (lf 8043708267617806041160) (lf 9731956871) (lf 9731956871)) (node (lf 33539064487979) (lf 9002677717688710758412) (lf 33539064487979) (lf 33539064487979)) (lf 1843423) (lf 3318163)) (node (node (lf 1261056277933719572) (lf 666609717040283660) (lf 1261056277933719572) (lf 1261056277933719572)) (node (lf 1035945575865450695) (lf 7969795161945964691476) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 136355549855944) (lf 3178833)) (node (node (lf 999887088542466190) (lf 1004423674189283364) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 112713499443340) (lf 7305793448880598712356) (lf 112713499443340) (lf 112713499443340)) (lf 13724936101522781798452) (lf 8264843985735028801552))) (node (node (node (lf 13356032135) (lf 138552290541646) (lf 13356032135) (lf 13356032135)) (node (lf 64324987297813) (lf 990900776048754758) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159866687688) (lf 909828285167910968) (lf 123159866687688) (lf 123159866687688)) (lf 1153060609606975676)) (node (node (lf 1187983) (lf 9150512914241415659596) (lf 1187983) (lf 1187983)) (node (lf 1548349) (lf 828739304498331660) (lf 1548349) (lf 1548349)) (lf 876645) (lf 3490073)) (node (node (lf 33537050976269) (lf 1004423672578670604) (lf 33537050976269) (lf 33537050976269)) (node (lf 1646789) (lf 7748479269057321205780) (lf 1646789) (lf 1646789)) (lf 13429788193594314408036) (lf 3539291)) (node (node (lf 15302295717) (lf 882798991828877354) (lf 15302295717) (lf 15302295717)) (node (lf 53331750412365) (lf 972867686713983012) (lf 53331750412365) (lf 53331750412365)) (lf 8121147447) (lf 7600977371862391160848))) (node (node (node (lf 10403029131) (lf 7527082325669036064814) (lf 10403029131) (lf 10403029131)) (node (lf 134702859460757) (lf 122609640030288) (lf 134702859460757) (lf 134702859460757)) (node (lf 9224371956933029675162) (lf 103361341423676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105583)) (node (node (lf 12013756563) (lf 131955220676686) (lf 12013756563) (lf 12013756563)) (node (lf 516151) (lf 972854491232206860) (lf 516151) (lf 516151)) (lf 7315693605) (lf 3326251)) (node (node (lf 121506840682637) (lf 1004410478975811604) (lf 121506840682637) (lf 121506840682637)) (node (lf 1053962173398221003) (lf 6567788577942053109796) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16040911023) (lf 3342691)) (node (node (lf 1342130966160039946) (lf 1004418177570586674) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 53331750363153) (lf 91266713518118) (lf 53331750363153) (lf 53331750363153)) (lf 113643749955258445950812216) (lf 8855446040869469945872)))) (node (node (node (node (lf 80273610948740) (lf 123157382692916) (lf 80273610948740) (lf 80273610948740)) (node (lf 32439150206995) (lf 1004421476776607804) (lf 32439150206995) (lf 32439150206995)) (node (lf 1761367) (lf 7969840214434912895026) (lf 1761367) (lf 1761367)) (lf 8389615707)) (node (node (lf 112710479093893) (lf 119858981978166) (lf 112710479093893) (lf 112710479093893)) (node (lf 466999) (lf 1099000919121363032) (lf 466999) (lf 466999)) (node (lf 139103322218653) (lf 111057922818122) (lf 139103322218653) (lf 139103322218653)) (lf 17249018081)) (node (node (lf 12282159251) (lf 136354475212896) (lf 12282159251) (lf 12282159251)) (node (lf 12027736550504854519879) (lf 7969741118750436147220) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 15503777959) (lf 3162439)) (node (node (lf 778255) (lf 882795693293994020) (lf 778255) (lf 778255)) (node (lf 51132727140365) (lf 9002812838871671652388) (lf 51132727140365) (lf 51132727140365)) (lf 16443662515) (lf 3506553))) (node (node (node (lf 13221666949) (lf 136352864600136) (lf 13221666949) (lf 13221666949)) (node (lf 29140480991253) (lf 107759388057668) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 7969840217733447778360) (lf 1777753) (lf 1777753)) (lf 68727329366077)) (node (node (lf 11745222791) (lf 119860189937736) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550600218) (lf 7969732107153134878732) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1843297) (lf 3293453)) (node (node (lf 10537361555) (lf 1004393985764278284) (lf 10537361555) (lf 10537361555)) (node (lf 1646665) (lf 7305739396888977145876) (lf 1646665) (lf 1646665)) (lf 7315742763) (lf 3293521)) (node (node (lf 270353) (lf 1099000915631702052) (lf 270353) (lf 270353)) (node (lf 44535523139655) (lf 882795694166409252) (lf 44535523139655) (lf 44535523139655)) (lf 139104933028069) (lf 1179664))) (node (node (node (lf 109960827551876) (lf 1966192) (lf 109960827551876) (lf 109960827551876)) (node (lf 103915996995733) (lf 1098987168514957382) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 972878680488017976) (lf 1794139) (lf 1794139)) (lf 1056887)) (node (node (lf 1319057) (lf 131955086458956) (lf 1319057) (lf 1319057)) (node (lf 1423205656064114740) (lf 846753703007846412) (lf 1423205656064114740) (lf 1423205656064114740)) (lf 942187) (lf 3359007)) (node (node (lf 85837127663781805736280084) (lf 1099000914021089292) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175328519692063703115) (lf 882786896194338836) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 13429788193594314358860) (lf 3293533)) (node (node (lf 1368103) (lf 1004418177033715754) (lf 1368103) (lf 1368103)) (node (lf 62127843434569) (lf 801731998506172454) (lf 62127843434569) (lf 62127843434569)) (lf 16712130743) (lf 8855355968876922372112))) (node (node (node (lf 13624270987) (lf 100067638165556) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424645268) (lf 122610311200848) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 68725987057755) (lf 891820483728162884) (lf 68725987057755) (lf 68725987057755)) (lf 2056415)) (node (node (lf 1946329107) (lf 8265105228598277226574) (lf 1946329107) (lf 1946329107)) (node (lf 2105533) (lf 8117540246923703418892) (lf 2105533) (lf 2105533)) (lf 2007269) (lf 3277107)) (node (node (lf 121508719730837) (lf 81370236452884) (lf 121508719730837) (lf 121508719730837)) (node (lf 1053962173398212746) (lf 7748380198661611896868) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 62129856946257) (lf 3309933)) (node (node (lf 128654538793098) (lf 122607492759602) (lf 128654538793098) (lf 128654538793098)) (node (lf 101553310987325458780586000) (lf 9002812842170206535722) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16712130805) (lf 109961632350236))))) (node (node (node (node (node (lf 155653) (lf 109962840309806) (lf 155653) (lf 155653)) (node (lf 11745452175) (lf 1004413779926663224) (lf 11745452175) (lf 11745452175)) (node (lf 1522279351986053138) (lf 7748515309948968140842) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 141303956283609)) (node (node (lf 1155085) (lf 8855355988668131672116) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 972892974609006674) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839366271999406604316) (lf 945863679390908484) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 8658067577)) (node (node (lf 810733704834072708) (lf 9150666037728258162766) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1459221259950293061) (lf 6567779561946705330196) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 15369543845) (lf 3506491)) (node (node (lf 8117414157133615939724) (lf 81371108990996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 44535388921869) (lf 7748398213060121411620) (lf 44535388921869) (lf 44535388921869)) (lf 1974511) (lf 3482023))) (node (node (node (lf 2483200005) (lf 1490998) (lf 2483200005) (lf 2483200005)) (node (lf 1089973376620331187) (lf 909834883244310596) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 119311441748119) (lf 9002893911361545863218) (lf 119311441748119) (lf 119311441748119)) (lf 16980599003)) (node (node (lf 918820095354028164) (lf 7600977402648716738632) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 991289) (lf 134155384815724) (lf 991289) (lf 991289)) (node (lf 9298167940976811278492) (lf 120953527566416) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3162371)) (node (node (lf 963870385950048390) (lf 9150593986731289870426) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 118211393167559) (lf 765693305882492948) (lf 118211393167559) (lf 118211393167559)) (lf 16175112393) (lf 3424585)) (node (node (lf 1826977) (lf 1004413778584485924) (lf 1826977) (lf 1826977)) (node (lf 59929625468941) (lf 7748461263454904713252) (lf 59929625468941) (lf 59929625468941)) (lf 16309182643) (lf 3416479))) (node (node (node (lf 1171591) (lf 131955086458956) (lf 1171591) (lf 1171591)) (node (lf 64325524332597) (lf 1004413780866187334) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120967257) (lf 7748515317645549535288) (lf 8120967257) (lf 8120967257)) (lf 114852675792889672121417788)) (node (node (lf 44531361898509) (lf 8265123239698251857992) (lf 44531361898509) (lf 44531361898509)) (node (lf 138001394393243) (lf 747674511205515276) (lf 138001394393243) (lf 138001394393243)) (lf 141302345474265) (lf 3424531)) (node (node (lf 12550627467) (lf 891789698409218060) (lf 12550627467) (lf 12550627467)) (node (lf 1477229061658452036) (lf 8117396136133673811988) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 16040943787) (lf 3277139)) (node (node (lf 15100813469) (lf 91265841102886) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717199) (lf 7969903257133114802212) (lf 131405532717199) (lf 131405532717199)) (lf 9298276040563618513076) (lf 7527082309176361648144))) (node (node (node (lf 1138699) (lf 136354072559706) (lf 1138699) (lf 1138699)) (node (lf 103916265447573) (lf 972888576562495562) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510733439179) (lf 9002983986652628320312) (lf 121510733439179) (lf 121510733439179)) (lf 974959)) (node (node (lf 82814444134824463330082835) (lf 8265123241897275113548) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 139100906021045) (lf 7969876222341210996748) (lf 139100906021045) (lf 139100906021045)) (lf 1925351) (lf 3260709)) (node (node (lf 103914386186381) (lf 1004396185324437524) (lf 103914386186381) (lf 103914386186381)) (node (lf 129206509478091) (lf 990873288056635412) (lf 129206509478091) (lf 129206509478091)) (lf 7449927727) (lf 3440993)) (node (node (lf 100617059360903) (lf 1004406082942500914) (lf 100617059360903) (lf 100617059360903)) (node (lf 53331750395977) (lf 7748461264554416341030) (lf 53331750395977) (lf 53331750395977)) (lf 16577650871) (lf 117657408552976)))) (node (node (node (node (lf 1161938600137375748) (lf 136351119769646) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 131403384971407) (lf 1004423675531460664) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953375891) (lf 7231952437086679138354) (lf 120410953375891) (lf 120410953375891)) (lf 136905641107641)) (node (node (lf 9887797112474035109892) (lf 117659824472116) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 828762948696850582) (lf 122609640243282) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 139103322218715) (lf 1098986069003206724) (lf 139103322218715) (lf 139103322218715)) (lf 8658034785)) (node (node (lf 810733704834072708) (lf 136353804124246) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1459221259950268420) (lf 7305649324896429572116) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 2023655) (lf 3547567)) (node (node (lf 270351) (lf 1099000914557960212) (lf 270351) (lf 270351)) (node (lf 59929625469003) (lf 6936777502612443775012) (lf 59929625469003) (lf 59929625469003)) (lf 7852679219) (lf 3178869))) (node (node (node (lf 1220741) (lf 136351925076026) (lf 1220741) (lf 1220741)) (node (lf 1482805) (lf 122608700489796) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 97863783284786) (lf 118211661586583) (lf 118211661586583)) (lf 16846250203)) (node (node (lf 3154255887) (lf 8855355999663247949896) (lf 3154255887) (lf 3154255887)) (node (lf 16711622837) (lf 7231790286609372577804) (lf 16711622837) (lf 16711622837)) (node (lf 778331) (lf 9003002018643323879512) (lf 778331) (lf 778331)) (lf 3260675)) (node (node (lf 10330573028833030750228) (lf 9298276037806919712880) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 118210990497927) (lf 7231925398996240449556) (lf 118210990497927) (lf 118210990497927)) (lf 136355549855972) (lf 3260747)) (node (node (lf 1237135) (lf 972867685841567780) (lf 1237135) (lf 1237135)) (node (lf 121509793800333) (lf 846766895268331556) (lf 121509793800333) (lf 121509793800333)) (lf 13724936103172250681444) (lf 3408255))) (node (node (node (lf 11208351879) (lf 123159127523406) (lf 11208351879) (lf 11208351879)) (node (lf 33538661720085) (lf 1004418178912763974) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930391) (lf 891813886658396216) (lf 136904298930391) (lf 136904298930391)) (lf 141304224522429)) (node (node (lf 1225023081257508878) (lf 8043708269816829296716) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 1126003273486450842) (lf 7231952416195958210572) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1153045214564941984) (lf 3408153)) (node (node (lf 1286173) (lf 945832893937762316) (lf 1286173) (lf 1286173)) (node (lf 14564270279) (lf 7305757411287486660628) (lf 14564270279) (lf 14564270279)) (lf 1126030764498567338) (lf 3391835)) (node (node (lf 1351717) (lf 1004423674323501094) (lf 1351717) (lf 1351717)) (node (lf 1071978770998018190) (lf 1098968476817162276) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1135043461982748852) (lf 8043681215233716191248))) (node (node (node (lf 2885804043) (lf 138553498501216) (lf 2885804043) (lf 2885804043)) (node (lf 134702591025301) (lf 122609103372362) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003407855819) (lf 882808888305942588) (lf 138003407855819) (lf 138003407855819)) (lf 115457138689183988937637950)) (node (node (lf 14161191059) (lf 117661569302606) (lf 14161191059) (lf 14161191059)) (node (lf 16980091037) (lf 891789697402585100) (lf 16980091037) (lf 16980091037)) (lf 1876069) (lf 3522857)) (node (node (lf 103914654638229) (lf 846758100181942292) (lf 103914654638229) (lf 103914654638229)) (node (lf 129206375243915) (lf 8117540251321749930004) (lf 129206375243915) (lf 129206375243915)) (lf 16040943823) (lf 3539297)) (node (node (lf 1035927981531652230) (lf 1004413779524010034) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53331750395921) (lf 882796793678037030) (lf 53331750395921) (lf 53331750395921)) (lf 70926621122617) (lf 136349106503696)))) (node (node (node (node (lf 1138823) (lf 112162266251316) (lf 1138823) (lf 1138823)) (node (lf 1974417) (lf 1004410481660166204) (lf 1974417) (lf 1974417)) (node (lf 133055269986450) (lf 828760195219259442) (lf 133055269986450) (lf 133055269986450)) (lf 9445854497302812229816)) (node (node (lf 86321394720901) (lf 8265105214304626065460) (lf 86321394720901) (lf 86321394720901)) (node (lf 1107986125593821334) (lf 118754504335448) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103053766813) (lf 990899677409542212) (lf 139103053766813) (lf 139103053766813)) (lf 17249050849)) (node (node (lf 450583) (lf 136354072559706) (lf 450583) (lf 450583)) (node (lf 125357748953220) (lf 6789149498030877360148) (lf 125357748953220) (lf 125357748953220)) (lf 16040911015) (lf 3260741)) (node (node (lf 778267) (lf 1004400584444756004) (lf 778267) (lf 778267)) (node (lf 59928820162629) (lf 7748434241857140441124) (lf 59928820162629) (lf 59928820162629)) (lf 16577896691) (lf 3375481))) (node (node (node (lf 11074117765) (lf 119860189937736) (lf 11074117765) (lf 11074117765)) (node (lf 33538661834789) (lf 1004421477313478724) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798002144061571222) (lf 9003001997752602951730) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2072701)) (node (node (lf 13892722831) (lf 8265069196502723313736) (lf 13892722831) (lf 13892722831)) (node (lf 67624059232299) (lf 7231862344203410636812) (lf 67624059232299) (lf 67624059232299)) (lf 1827035) (lf 3326211)) (node (node (lf 3959660571) (lf 1004384090159480844) (lf 3959660571) (lf 3959660571)) (node (lf 963883583378350214) (lf 9002812830075578630164) (lf 963883583378350214) (lf 963883583378350214)) (lf 136355549839560) (lf 3211601)) (node (node (lf 270365) (lf 90167202013220) (lf 270365) (lf 270365)) (node (lf 120960038027404) (lf 882795692287361060) (lf 120960038027404) (lf 120960038027404)) (lf 13724936103172250566708) (lf 109960827043856))) (node (node (node (lf 13490069639) (lf 1753174) (lf 13490069639) (lf 13490069639)) (node (lf 101716973740181) (lf 1004423676470984774) (lf 101716973740181) (lf 101716973740181)) (node (lf 136354476007638) (lf 7969903268128231079992) (lf 136354476007638) (lf 136354476007638)) (lf 1153060609606779068)) (node (node (lf 10805715085) (lf 117661435084876) (lf 10805715085) (lf 10805715085)) (node (lf 33539064504349) (lf 7231970430594467725324) (lf 33539064504349) (lf 33539064504349)) (lf 942181) (lf 3391773)) (node (node (lf 51129237020685) (lf 76973062479884) (lf 51129237020685) (lf 51129237020685)) (node (lf 1777865) (lf 7969840197942238478356) (lf 1777865) (lf 1777865)) (lf 13429734148749317144652) (lf 3178845)) (node (node (lf 15302172804) (lf 1004410480452206634) (lf 15302172804) (lf 15302172804)) (node (lf 62127843434573) (lf 9002983975657512042532) (lf 62127843434573) (lf 62127843434573)) (lf 16712130803) (lf 112159850332176))) (node (node (node (lf 11476770955) (lf 109962840309806) (lf 11476770955) (lf 11476770955)) (node (lf 134702322458773) (lf 118753631862864) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956933029609626) (lf 1098981670956695612) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105567)) (node (node (lf 14161240211) (lf 136353267253326) (lf 14161240211) (lf 14161240211)) (node (lf 516143) (lf 990868890010124300) (lf 516143) (lf 516143)) (lf 7852564549) (lf 3359023)) (node (node (lf 121508719763613) (lf 891794096455729172) (lf 121508719763613) (lf 121508719763613)) (node (lf 981897982156300426) (lf 6789149506826970382372) (lf 981897982156300426) (lf 981897982156300426)) (lf 16040714415) (lf 3178861)) (node (node (lf 1342130966965346314) (lf 972875382422962226) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 62127843385361) (lf 1098969576328790054) (lf 62127843385361) (lf 62127843385361)) (lf 13872496543863466033208) (lf 98966515908636)))) (node (node (node (node (lf 1089541) (lf 131953475846196) (lf 1089541) (lf 1089541)) (node (lf 11289920813158069854226) (lf 103361341546556) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48934106587207) (lf 9002857882564526833714) (lf 48934106587207) (lf 48934106587207)) (lf 8389615675)) (node (node (lf 702640716170477700) (lf 123157516910646) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8120639543) (lf 120953527591004) (lf 8120639543) (lf 8120639543)) (node (lf 139103053652125) (lf 972892974139195472) (lf 139103053652125) (lf 139103053652125)) (lf 2105593)) (node (node (lf 14429642899) (lf 136355548954736) (lf 14429642899) (lf 14429642899)) (node (lf 12027664488512367419398) (lf 9002758786880050085908) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 16712081639) (lf 3211591)) (node (node (lf 86441664369572614215221262) (lf 1004410480049553444) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928820162573) (lf 6936804524210208047140) (lf 59928820162573) (lf 59928820162573)) (lf 16577880275) (lf 3539321))) (node (node (node (lf 13221798021) (lf 113263388508236) (lf 13221798021) (lf 13221798021)) (node (lf 64324987412517) (lf 122608700719172) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288983) (lf 9002857885863061717048) (lf 6510288983) (lf 6510288983)) (lf 68727329235005)) (node (node (lf 13892706439) (lf 123158724870216) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648939) (lf 738667311950757900) (lf 103916399648939) (lf 103916399648939)) (lf 70925010280529) (lf 3326221)) (node (node (lf 10537361547) (lf 1004400582834143244) (lf 10537361547) (lf 10537361547)) (node (lf 44535120453701) (lf 7453313349478921994260) (lf 44535120453701) (lf 44535120453701)) (lf 7449960523) (lf 3342673)) (node (node (lf 794657) (lf 1004396186532397094) (lf 794657) (lf 794657)) (node (lf 61028331806791) (lf 9002893903664964468772) (lf 61028331806791) (lf 61028331806791)) (lf 139104933028021) (lf 123154966773776))) (node (node (node (lf 109960827551876) (lf 2031736) (lf 109960827551876) (lf 109960827551876)) (node (lf 99517816152213) (lf 1099000917913403462) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133398278219) (lf 990893079265935416) (lf 51133398278219) (lf 51133398278219)) (lf 1056879)) (node (node (lf 1204243) (lf 136353133035596) (lf 1204243) (lf 1204243)) (node (lf 1423205656064065564) (lf 7305793435686459179020) (lf 1423205656064065564) (lf 1423205656064065564)) (lf 1594336947366314084) (lf 3490079)) (node (node (lf 85837127663781805736280076) (lf 738671709124853780) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175256455500821782538) (lf 9002893894868871446548) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 7584211051) (lf 3342685)) (node (node (lf 3691372583) (lf 1004421475568648234) (lf 3691372583) (lf 3691372583)) (node (lf 44535523123217) (lf 801732000385220646) (lf 44535523123217) (lf 44535523123217)) (lf 16577880279) (lf 7896134284241535614992))) (node (node (node (lf 11476885643) (lf 7527172400960118521908) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 7248535632) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 7969885260326791331908) (lf 68725718605853) (lf 68725718605853)) (lf 2023663)) (node (node (lf 1946329093) (lf 8265123242996786741326) (lf 1946329093) (lf 1946329093)) (node (lf 1515681) (lf 972854492574449676) (lf 1515681) (lf 1515681)) (lf 1876165) (lf 3309875)) (node (node (lf 121508719730829) (lf 122605479264276) (lf 121508719730829) (lf 121508719730829)) (node (lf 1679437) (lf 7969741127546529169444) (lf 1679437) (lf 1679437)) (lf 70926084186193) (lf 3342701)) (node (node (lf 128655344099466) (lf 1099000916571226162) (lf 128655344099466) (lf 128655344099466)) (node (lf 1728595) (lf 7231952432688632627242) (lf 1728595) (lf 1728595)) (lf 136905775554745) (lf 113260167282716))))) (node (node (node (node (node (lf 90119) (lf 112161863598126) (lf 90119) (lf 90119)) (node (lf 16040452267) (lf 101161445752888) (lf 16040452267) (lf 16040452267)) (node (lf 1522279352254488594) (lf 7969876238833885413418) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 141303956283577)) (node (node (lf 15944059559941) (lf 113261777895476) (lf 15944059559941) (lf 15944059559941)) (node (lf 101717107957911) (lf 1004421478253002834) (lf 101717107957911) (lf 101717107957911)) (node (lf 105181121531399715726917660) (lf 972885277557784644) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 8658067569)) (node (node (lf 85771907383428) (lf 119861129461846) (lf 85771907383428) (lf 85771907383428)) (node (lf 1459208065542299652) (lf 6789140490831622602772) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1892455) (lf 3522875)) (node (node (lf 8117414155484147122316) (lf 122605479493652) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 51132458688581) (lf 7969759141945038684196) (lf 51132458688581) (lf 51132458688581)) (lf 2105585) (lf 3506545))) (node (node (node (lf 4630683653) (lf 123157516910646) (lf 4630683653) (lf 4630683653)) (node (lf 1089971177462849682) (lf 1004413780731969604) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 135804250415303) (lf 9002902918560800620594) (lf 135804250415303) (lf 135804250415303)) (lf 16980598971)) (node (node (lf 918820095555379332) (lf 112163608428616) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416639157) (lf 6051198665889813790732) (lf 12416639157) (lf 12416639157)) (node (lf 1135030266232406172) (lf 1098999263142838352) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3187075)) (node (node (lf 5972877333) (lf 9298167939321234718810) (lf 5972877333) (lf 5972877333)) (node (lf 127007486189767) (lf 9002776801278559600660) (lf 127007486189767) (lf 127007486189767)) (lf 16711983305) (lf 3162443)) (node (node (lf 1269911) (lf 90166329475108) (lf 1269911) (lf 1269911)) (node (lf 121509793849541) (lf 7969822192339821985828) (lf 121509793849541) (lf 121509793849541)) (lf 9224480056519836713138) (lf 3441021))) (node (node (node (lf 1237127) (lf 136353133035596) (lf 1237127) (lf 1237127)) (node (lf 31339638464533) (lf 108858027147334) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901705) (lf 7969876246530466807864) (lf 8120901705) (lf 8120901705)) (lf 139105067245789)) (node (node (lf 44532435656717) (lf 8855446071655795523656) (lf 44532435656717) (lf 44532435656717)) (node (lf 102816351084699) (lf 7231925394598193938444) (lf 102816351084699) (lf 102816351084699)) (lf 123709890961569) (lf 3178773)) (node (node (lf 14698111115) (lf 1004411577950584844) (lf 14698111115) (lf 14698111115)) (node (lf 119310502125765) (lf 828743702544842772) (lf 119310502125765) (lf 119310502125765)) (lf 16846250187) (lf 3293523)) (node (node (lf 1319057) (lf 122606687223846) (lf 1319057) (lf 1319057)) (node (lf 1071978770998051014) (lf 945846087204864036) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1135043461982863540) (lf 7527172381168909221904))) (node (node (node (lf 1006739467) (lf 138553095848026) (lf 1006739467) (lf 1006739467)) (node (lf 134702859493557) (lf 1004421477716131914) (lf 134702859493557) (lf 134702859493557)) (node (lf 138003542139083) (lf 1098979471933669432) (lf 138003542139083) (lf 138003542139083)) (lf 974943)) (node (node (lf 10134659219) (lf 8855446073854818779212) (lf 10134659219) (lf 10134659219)) (node (lf 139100906021021) (lf 8117450174931155845132) (lf 139100906021021) (lf 139100906021021)) (lf 1990887) (lf 3309861)) (node (node (lf 121506572230797) (lf 1004400583371014164) (lf 121506572230797) (lf 121506572230797)) (node (lf 113813212455051) (lf 81371108868116) (lf 113813212455051) (lf 113813212455051)) (lf 16175194347) (lf 3473761)) (node (node (lf 126456052433063) (lf 882803389875388466) (lf 126456052433063) (lf 126456052433063)) (node (lf 62127843418185) (lf 7969822193439333613606) (lf 62127843418185) (lf 62127843418185)) (lf 9150697582724241866934) (lf 119856431841296)))) (node (node (node (node (lf 1106053) (lf 138550143057966) (lf 1106053) (lf 1106053)) (node (lf 1071952929991475342) (lf 122607895412792) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 133605092909203) (lf 7305739413381651562546) (lf 133605092909203) (lf 133605092909203)) (lf 17249018073)) (node (node (lf 9887797112474236461060) (lf 123157382692916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1107986675685277862) (lf 1098993765584724050) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123709890977949) (lf 7969939303522319876164) (lf 123709890977949) (lf 123709890977949)) (lf 8657969249)) (node (node (lf 98966516703364) (lf 138552827412566) (lf 98966516703364) (lf 98966516703364)) (node (lf 112713432342661) (lf 738671708118220820) (lf 112713432342661) (lf 112713432342661)) (lf 1892551) (lf 3178821)) (node (node (lf 778273) (lf 1004393987374891044) (lf 778273) (lf 778273)) (node (lf 51132458688525) (lf 7231925407792333471780) (lf 51132458688525) (lf 51132458688525)) (lf 8255332403) (lf 3277173))) (node (node (node (lf 1351813) (lf 112163608428616) (lf 1351813) (lf 1351813)) (node (lf 31339638579237) (lf 945863680263340100) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 1098976173398556722) (lf 135804116066455) (lf 135804116066455)) (lf 16846250171)) (node (node (lf 5301739535) (lf 113263120072776) (lf 5301739535) (lf 5301739535)) (node (lf 136351858475188) (lf 666609716033650700) (lf 136351858475188) (lf 136351858475188)) (lf 778327) (lf 3285391)) (node (node (lf 1261056277933637652) (lf 122608834625599) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 127008023109831) (lf 7305712375291212873748) (lf 127008023109831) (lf 127008023109831)) (lf 131956832239816) (lf 3342667)) (node (node (lf 1826967) (lf 1004421475165995044) (lf 1826967) (lf 1826967)) (node (lf 120960038027460) (lf 7969840206738331500580) (lf 120960038027460) (lf 120960038027460)) (lf 112434676557187077582389300) (lf 3441023))) (node (node (node (lf 11208417415) (lf 131955220676686) (lf 11208417415) (lf 11208417415)) (node (lf 64325524299813) (lf 972886377539240006) (lf 64325524299813) (lf 64325524299813)) (node (lf 136903762043081) (lf 7748524324844804292664) (lf 136903762043081) (lf 136903762043081)) (lf 139104664395965)) (node (node (lf 1225023081257508876) (lf 8265069198701746569292) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 1126003273486385306) (lf 828739302619283468) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1153045214564909216) (lf 3424537)) (node (node (lf 15944730714125) (lf 1004418175020449804) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646791) (lf 7453331363877431509012) (lf 1646791) (lf 1646791)) (lf 68727060930637) (lf 3440987)) (node (node (lf 1315106070263537668) (lf 1099000915765919782) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 8781650092016033906830) (lf 7969939285930133831716) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8121147495) (lf 8265042144118633463824))) (node (node (node (lf 5033517067) (lf 136355548954736) (lf 5033517067) (lf 5033517067)) (node (lf 103915996881045) (lf 1099000918181838922) (lf 103915996881045) (lf 103915996881045)) (node (lf 120410684874907) (lf 972880879511273532) (lf 120410684874907) (lf 120410684874907)) (lf 2105595)) (node (node (lf 12013723795) (lf 119860592590926) (lf 12013723795) (lf 12013723795)) (node (lf 1135011022429913244) (lf 909804095912099852) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 7852630117) (lf 3162411)) (node (node (lf 121506840682645) (lf 1004406080929234964) (lf 121506840682645) (lf 121506840682645)) (node (lf 129207314800843) (lf 9002983966861419020308) (lf 129207314800843) (lf 129207314800843)) (lf 16040943791) (lf 3162467)) (node (node (lf 3825524773) (lf 97862910869554) (lf 3825524773) (lf 3825524773)) (node (lf 62127843418129) (lf 9002893904764476096550) (lf 62127843418129) (lf 62127843418129)) (lf 66528305946681) (lf 8265105194513416765456)))) (node (node (node (node (lf 1204359) (lf 1474612) (lf 1204359) (lf 1204359)) (node (lf 16107552912) (lf 103360469008444) (lf 16107552912) (lf 16107552912)) (node (lf 133055538421906) (lf 9002839868166017318962) (lf 133055538421906) (lf 133055538421906)) (lf 2056315)) (node (node (lf 112709673787525) (lf 8855446060660679245876) (lf 112709673787525) (lf 112709673787525)) (node (lf 1515577) (lf 122610042896472) (lf 1515577) (lf 1515577)) (node (lf 139103322218701) (lf 1098986069003436100) (lf 139103322218701) (lf 139103322218701)) (lf 2105597)) (node (node (lf 712727) (lf 138553095848026) (lf 712727) (lf 712727)) (node (lf 125358017388676) (lf 6936723450620822208532) (lf 125358017388676) (lf 125358017388676)) (lf 16577781959) (lf 3293509)) (node (node (lf 188431) (lf 1004403882979688484) (lf 188431) (lf 188431)) (node (lf 44535388872717) (lf 7969795170742057713700) (lf 44535388872717) (lf 44535388872717)) (lf 16846332147) (lf 3424633))) (node (node (node (lf 13221601413) (lf 123158724870216) (lf 13221601413) (lf 13221601413)) (node (lf 33538661834773) (lf 990899676537126980) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061472918) (lf 1098976173398786098) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 70926889558125)) (node (node (lf 11745222795) (lf 8855365006862502707272) (lf 11745222795) (lf 11745222795)) (node (lf 67623924949035) (lf 738667310071709708) (lf 67623924949035) (lf 67623924949035)) (lf 1827031) (lf 3178765)) (node (node (lf 6107144219) (lf 738667311078342668) (lf 6107144219) (lf 6107144219)) (node (lf 1035941177416278150) (lf 6936804515414115024916) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1925227) (lf 3244369)) (node (node (lf 2214830097) (lf 122606553235492) (lf 2214830097) (lf 2214830097)) (node (lf 120960037978252) (lf 7748515306650433257508) (lf 120960037978252) (lf 120960037978252)) (lf 139104933028083) (lf 112159850332176))) (node (node (node (lf 13490069637) (lf 1785946) (lf 13490069637) (lf 13490069637)) (node (lf 134702591025331) (lf 108858899685446) (lf 134702591025331) (lf 134702591025331)) (node (lf 1117015867454570696) (lf 909828287046959160) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1139548161054572732)) (node (node (lf 1187981) (lf 119860458373196) (lf 1187981) (lf 1187981)) (node (lf 68723570860061) (lf 846753701128798220) (lf 68723570860061) (lf 68723570860061)) (lf 876647) (lf 3490077)) (node (node (lf 51131384569877) (lf 122604942622732) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663051) (lf 846758101054357524) (lf 1663051) (lf 1663051)) (lf 13429788193594314408012) (lf 3244381)) (node (node (lf 125356406513796) (lf 93464864358442) (lf 125356406513796) (lf 125356406513796)) (node (lf 44535523155985) (lf 1098968476817391652) (lf 44535523155985) (lf 44535523155985)) (lf 16712130791) (lf 7896125277042280857616))) (node (node (node (lf 13624254603) (lf 7379517383576880857140) (lf 13624254603) (lf 13624254603)) (node (lf 9002839869819446395028) (lf 122610042732624) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956382669815962) (lf 8117540273311982485564) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056439)) (node (node (lf 14161436819) (lf 138552290541646) (lf 14161436819) (lf 14161436819)) (node (lf 1548473) (lf 76973062357004) (lf 1548473) (lf 1548473)) (lf 7852564517) (lf 3162419)) (node (node (lf 103914386137229) (lf 1004411578487455764) (lf 103914386137229) (lf 103914386137229)) (node (lf 1053955576194228362) (lf 7305658340891777351716) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 8855513644349823500462) (lf 3244397)) (node (node (lf 102266259726474) (lf 1004421476105519154) (lf 102266259726474) (lf 102266259726474)) (node (lf 62128917192721) (lf 972868786225610790) (lf 62128917192721) (lf 62128917192721)) (lf 13872528070710259286072) (lf 1277980)))) (node (node (node (node (lf 1409392645) (lf 136351522422836) (lf 1409392645) (lf 1409392645)) (node (lf 11289920815357093109778) (lf 1099000917242314812) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 65426915254343) (lf 882803388868755506) (lf 65426915254343) (lf 65426915254343)) (lf 8255135803)) (node (node (lf 7526974222789667537028) (lf 136351656640566) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120639543) (lf 122610311331932) (lf 8120639543) (lf 8120639543)) (node (lf 1135030266232520908) (lf 115455969345616) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 17248952545)) (node (node (lf 12282159239) (lf 8265123247394833252438) (lf 12282159239) (lf 12282159239)) (node (lf 12027736546106405347334) (lf 6567806583544469602324) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 16175128777) (lf 3227975)) (node (node (lf 1319067) (lf 891802892548751396) (lf 1319067) (lf 1319067)) (node (lf 59929625468997) (lf 7231952429390097743908) (lf 59929625468997) (lf 59929625468997)) (lf 16577880243) (lf 3187075))) (node (node (node (lf 1105927) (lf 1671244) (lf 1105927) (lf 1105927)) (node (lf 64324987412501) (lf 1098986069003329604) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401673) (lf 7305793459875714990136) (lf 5973401673) (lf 5973401673)) (lf 68726792364093)) (node (node (lf 13892968591) (lf 131954818023496) (lf 13892968591) (lf 13892968591)) (node (lf 103916399648923) (lf 6567788564747913576460) (lf 103916399648923) (lf 103916399648923)) (lf 106390194929471084095537184) (lf 3375377)) (node (node (lf 12550643867) (lf 1004403881369075724) (lf 12550643867) (lf 12550643867)) (node (lf 48933166964805) (lf 828743700665794580) (lf 48933166964805) (lf 48933166964805)) (lf 8255266891) (lf 3162451)) (node (node (lf 6509830161) (lf 882796792805621798) (lf 6509830161) (lf 6509830161)) (node (lf 100949364644900102929432590) (lf 891802891542118436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136905641205941) (lf 131951059927056))) (node (node (node (lf 13422870660) (lf 2064508) (lf 13422870660) (lf 13422870660)) (node (lf 134702322573477) (lf 111057050402890) (lf 134702322573477) (lf 134702322573477)) (node (lf 104576584825608357357961290) (lf 101162318168120) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1056863)) (node (node (lf 3422724115) (lf 138552156323916) (lf 3422724115) (lf 3422724115)) (node (lf 12685107381) (lf 7453367388276404027404) (lf 12685107381) (lf 12685107381)) (lf 1892581) (lf 3522847)) (node (node (lf 86322065875085) (lf 1004392886789505044) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328513094859710474) (lf 9002902902068126203924) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 7584211047) (lf 3318163)) (node (node (lf 3691307015) (lf 1004423674591936554) (lf 3691307015) (lf 3691307015)) (node (lf 62128917192783) (lf 9002812839971183280166) (lf 62128917192783) (lf 62128917192783)) (lf 16577880247) (lf 8043708236831480463376))) (node (node (node (lf 13624369291) (lf 109963242962996) (lf 13624369291) (lf 13624369291)) (node (lf 31339772796967) (lf 14966161488) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057741) (lf 909834882237677636) (lf 68725987057741) (lf 68725987057741)) (lf 2023647)) (node (node (lf 3557007381) (lf 9150566958536455831630) (lf 3557007381) (lf 3557007381)) (node (lf 2105529) (lf 990868891083964428) (lf 2105529) (lf 2105529)) (lf 1876133) (lf 3359031)) (node (node (lf 6936696433977169445004) (lf 945837291984273428) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 44535388921925) (lf 9002758795676143108132) (lf 44535388921925) (lf 44535388921925)) (lf 1657386792662171728) (lf 3285391)) (node (node (lf 1433647) (lf 1004406083345154104) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 828755795293700138) (lf 50033618214931) (lf 50033618214931)) (lf 16712130777) (lf 119857237147676))))))
set_option maxRecDepth 524288 in
private def p20488 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e0a375c7850dd5164e3cc859281cb1e6407247258f321c923b9c7a50f451d363d2874c8d6b1eac35a47038f561c0a3b8c77f0f1d1d663bf87588e971dfc3a547098efe1c223abc7930ead1cde3c987368e571e4c39546b98f261ae239ac7a10e691b763cf86dc8d4b1e7c352473f8f3e1cfa336c7ad0cd91dbe3d8866c8dbf1ebc33645938f16164a26ec77109b91b763b784dc8db71dcc26e419d8dba0672362c6df03391ad636d819c81cb1b14072400d8d6a0032358c6b100191ab6356800c8d571aac00646a58d4a00326d8c4ef1a010bc601d831685730bc415c42bb85e20aea230c4ad08c10efe25883be996b0f9c65a44bf895612fa267c4b3099d35f633c8d7c9a9706fc6a54d5f8a82357a699c5a51a6536be2798d0683a300e40e843c989720f221e3c4b9078d0f3625c83cc887312dc21c4437896e10da21ac4b7086910c625b8430886712dc2194477896a11da239c4b508e511d625a8474899712cc26544c989661322266c4b3099935262818d4899c312dc6704dad8f1a16c26d5c17b021104b60968da98eca1b3e3cc86ce9b4f13ec29684e70b891c063cc87009b4b16c46d1c30b1b431c5c3c84d9f840a367603c81fa81771b243c840b7817602dc00d478187d61e0236cc1b90eda056c38686d8898712ac2614d9b80620c526ccc5110a61365e3b287978f321e5a6cac5110a59364e0248d91805a01626c7c5a501ee10526c6c54b09d5362e0198062875b00dc1d64d89805e012402c46f38e161bca6c3c03d062d361607684169b0700b40838d81802e01626bfc4b7096611526bec6730ca935ee02481ea9af312d425b84108a33146428a86829aef189c1664d198d2634626bac697060135ce016805e9ae3143c19b4d6f8a22079a167c627059d35b609f81849ad7152c04081fc9ad315cc2b784ea9acf01a40fa44cf8d3e133a6b2c5970b360b426b1c0231ab935862cb859b0595357e03781f49abb13c418646a7874613c429d806900461a9a38bc75f0e2d075e282803d03ad1b263af86c89ab7161c2c286829ab30a942d84d578c9e171a6aac7190d971c2c3654d5389ca139c3194cbb8a3632ea1e5c4b3016a0f2a6a8c6a30999353e2b18d4d8ece1e143c185809a9712ac34783f70981352613a8d3a9a8f0e5427883089a8b13bc31d85589a8713cc29d80691a0e07cc38e86e09a8334ac34886829a731a8c69c4d3f8c0218443414d3d80de07ca37bc79f0ded34ee01c81d69a7312cc0e584ce9a6f34dc27b84f3192d34de5dd84ef177934d669a8c8b09ea32a269ac4ef09e23232699c0f7083134c664383a315e534be03b83749a5b050409e8374881b1034477478187ee0f7c3e946f58f561bd236ac7a50da91cc63c087309a57188c31084ea814f150c2bb40a3814600440534c9b80ee0dda577caef1916349463f4aef95de0e2c1c48af695df326c1d18aee9a53151c1b9862909d5349e27d860b0a5934961c8838915c1348e2b185808cb312e405f86589a4301dc1bc4d1f9a3e322c1d08af69a3f0e7c1d28ae09a3b2bd465283a319111da63b58768806b13fc01a81d49a3718bc68cc5670d05345e25a86310d0506262d280f7044d061e0c3819f0311345611f80df020133c6284804306411ace27684ff09fa2e9c62380290d6633c40e74cf381ae0162359c4fd188e318c67986e70d661c5c27e8c4709fe2e9c01484ed061933c627e8c4709fe13ec6318cf115a22e9c632822d04a6093c11e8b431876304c689c0eb006605dc0824d1183fe030c10b4d0f8eee1b8a686c639074a1562685c71b0e1d342631c85b29a0f00840e74d058a721552681c02b01ae0282680c24f039d33fe29d855499fb18ec2694cfb805e016267cc09d02be05ac0d94cf78612156467ac7130eef1e4c3bb40e982e203a2676c63b0b651bbe67686ee99e70e5462d4cf1974e008463284ed09c60e8c6798cf119c6073c6098b43045a093c075822918760ac415e8c0100d214ec353c1f50dde1a9c387830c99e70e8c27686e70d661c5c1864cf189da13fc27d8ba718ca08f40e74cef8bca048c14847278e4e33b63cf870e99d70054008805c99d305e40834ce789ea009c18643ad875a0c5a672c0e10201338e27b8253039d33862f281230869337e2fd86030d05337601b83128ba3045c2e88cdb826217dc66cc6d30ed61e6a3cac35500c11bfe17981150ba60a0c2fb86ff0f561e52087c4ff03a5042608780130211018e03a809c80c3018c00780608ab712cc26745578bfe183c34144d38ab6134c2ab4cd781ce041266ac54b01020dda669c005199d334603a820303f503a606c809c81cf03a407381b28cb315d41e543cf897215d41e746578cae19bc32c48e984c223a2667c58d0439333625c83ca8f5319b42c087a90f031eac3c047458f3e1c9a38dc6a70e351c763cf86ee8df709a439446af8d5e1d12354c6af0df509a6354871c83a309a40e84ccb8ab21c9c3cf877499931a1c2c04cc78a020c5a662c4ff03a91be637c86f18f261bc2661c0ed0219330627f81d8997f033c65ec7670d831e143604121823a048400d411f823e046c00d4cbb80a607aa65cc2550b9b03ac11345c78b9a138c2e348e981d6166c11348e391d210f44714cb7827a05041bc4cb587e20f6c4674cb387ca0fa41e887e099630f9c1f583d5116932be01b83a9062d) (ReplayFast.packedGroup 6 0x12e4755c0810a960dea754c59b04513a9e32784a29d4b18d42514ea3802a0272750c4b509720dd41b9801109c20c5a74fc4b7096a34ca709c3a10619232e075810a817702ec2d948b1869a3a4a3eec1b91a9a13023e5c4b3097212dc70987cb11860f8445847d7896612dc25c88cb0fde1f5c1e987dc919712dc25c8e9f07c20fb44654e9f896612dc25c88fb07ae238274ec68f07ee35346a548958882225274dc4b7096a037407080df129e24f42d284189d3312dc25a8e989af316646bc4e9981da104a74bc6cb02013a564a78d3312793a4e02583349d2313d43c687910dee1c5c669830a9d1f14e472dc4f11cb5163e2c7861d043d35de1728d768e8f1d1c22084049cf7144473d4e4780d614e47234e8d89d207f2363c73f0d8d3a2e15285d09d131d1c37e4e87857a07f2742c45d11ad3a0e2f084ea9d031d243748782833b13940f4406780ce067273fc20303d1127e24f8141094d39f615e82289cef01ac29c8e769cf70a140f54e798c4e194a73bc39106bd39d619f8e7387460c222e0c5c10ca5380e2f28e029ce300a40e74ccb80d614e41c88ccb06bd39a60718235043e39a40e7453584c214d2737c5991cdb11946c24e6b85ae16ca734c6f70dc1399e27d85ca8017002c10f4e658c1a171a722c3ab1c8901b6232809f082d01061cf8d5c801b01b4020800c9cc703b40834e6189c213a42e14e5f89f6170a72ec71719cd027e0098019013d396e1868cf50aa933b62c58cec99d300cc674479f8a761e7a687cd0f0aa938b61598e2c8df71bec1af4e598b32105272bc6090a55395637783089ca7038c3524e518ee216c2727c465082137f6034808891c7238c6fe88e09c9b15041af48e38836110447148b5888a247a390c6af0e411afe35f8cb3116a0f5c3e74e4b802a027a724c04b00bd391e37086e70dc61d1435d877706be02241f185549c8b11946904e4380960ce2720c06f0a820d8271fc06b011938f628083ac9c771b943b885ae9c730d441884e378b32170a71ac0f70b4a08aa719c35300620c4a66ec4fd06a23372718c4fd006e0c5a717c7770aa51ae635c80889c5b000c00281f50df2087a715c58d01be0a6c10e86f70f1a3562714c59b0449389e034808c9c4b0acc711c53b1acd1ae635c86e29c43164407184049c3f00b470ec0ed0215386e0e785b10ee21b9270cc3531c29385e2c685b09c2b13f46cd47d1805e140c0ec47c98fa21f2445a83e30f9d1f261fb83df0f911f463e888b707c2231a709ce1307e60f643ee4e138fde0f7447d45a3881e10e22cfc5a30b3d191630e86449c232cfc63082531745383e0d384769c1b052431884728c871a24321478b826a187415c41cb83961e2a705c1c90ab538260df83f30985057609a82d702ba36fa141c29f022a174c1414e0788822422702c86b088e20da558c15702b22ac2701c123087136e60de8db89c0306f40984dff827605fa6fec44511c503d607a80f10365230622188c09bf71a340de84451b7137e609f81b29ba702f42b48dd2997b05041b484748f8315d405f83cc8daf21bc43583f70f811afe1e983ed07ca1f2235ac13f1aed14d62cd85c882bb1b5c0ae45338a66137c29a40cb997a032a093c1bf0956033435f86c10d6a1d9c09384c29bef00ac04e4df58dae056a146c11b05191dce09184368c8712fc3b986429be70d8c6f74df1828606ca6f7c66f0ce611d40d48ccc8daf1b5c3824ded80660272385c4630e161c126f5c1a908e937a60448de78d7a1c626f2c04b1ae5378e073810a9bc300b465f801a9bbf00b46eeccbf00b1376e3b984be9bb303ac6ebc02d0215375627084e90b91374e19483cc8c47188c0fe4dd189f617223b1c74d0ec5373e0dd80cc9b9b36dc185449b8d2a126a6dec13505ae36f20c2c1410309076e0ed82929b97130c6d481329b9319c433b86549b8f1774341459f8b3e1a0a6e2cd4b0ece1dfc2bf4d6d838635b26e1c0230119370634484c09b7f04d46dec61d057536ee34f84cc9b73130c6d481309a3f1a5424b8d1e9b6f1ba438c4db5997a130a6d9c11f052536b631884769b4b00cc04f4d7b8a22358e02481e88f0f36bc68785588cbb071424c84cc8b070c941e6867d086d15fe2c1865d0afd126e24d87869aa31b040664d3d89f614c2052c07701493496352870e9a3f072426647698ed2130a3c3c1c509991da63b487869a3b14446bd46c38a1e14c22c0c0cd0d86160268cc6af0e29345639f8dac8ee71dcc3b14d0d9a96060665e80cc813302640c04d0980723302680c3b707660d8c2514cbf808a011c0d9478987ee32fc6a5476f833a1dba361c6c30f1133e62b483cc99c700ac04e87b1802a01623d7c4f51b491eb619284368f5703dc2d282288f4b003c00b810c8f4700cc67c45d18882174237fc29f0dfd1e862778d088f3f13bc68647999a3e34723c9c3a31ac51e3e3118d188f1712cc6a847858a8234f23c1c02519c51dae27b8d008ebf0e0c69240e9805603a23a8c0271a29130625584c085070bcc141420185ea0802386c027060d118e256846288bf12b422f46c58e1a1b12383c70d0e0d1bb638686ec8d871c34361419d8ed6067236bc76b0dad1c2e3b587508da71dac369400d8e160032374c70b0dd11af638586bc8d631d7c358475b8ebe1d6a39dc75f0e751aee3af86ba8e8f1d7c3a3477f8f0a)) (q (ReplayFast.packedGroup 6 0xab4099475f8ebe0e741ca8ade92070f54481413385d604cc7a848ad9eea22b2726c06f1c993e2e0e382eb1ae93e2642d885907be212a6e6c75309f200a46e64db78ea636dc77d45158a2a07a27c3c58b0f5d3e162c685b29f07162c2d94f818e4e0d7a658ccb111553dfe2b68d2111a522de1e988b69efb009c3d745af8b1616ba3e9c5a50fa53dee2788d369ef31a3c6a64f77888a211a702c0f5082532c665888c6918323047024f7587be22927b9c5bd0c293dc61b183c89ecf3d9c1154105820a23aa7b7c7ab1c053db61268b689ed73d9c00d47d381ee105a3e3c6bf0fa61f1a7aec2211eba0b32794cf290ab53cce0218f329ed300ac02d4e4b801e392a6edc6790cfa376a322c4810c893d9e34080ef1e6d3d96617823517993d8e5d68c19047a31d2469c0b5079104161f583df11a502ce0598104994313ec7a74c9989be3d8a1c3cc99190e32741c38ca09ec713842bb407180e601c40d94f6181e60afc1114f5f8a8a07ea7aec1a705213d6e02381249eb319e433986529eaf142c2974f5587e63d127a9c4e709d215da79ccf3910b136a62288e0a8e9b36a425f466d8e9a19b27a8c50b0a5937d63c582d7026a37d27a7c50b0a553bbe2b88eee9e9b36a40954f4b8066041a7a4c25117a93d1e11f8b968cb7110c42c45f9824210da2fac5f90cb617d27a2c7b907b21ed2482c437120a10c26edc477034e10e2322cddb0c89030600c801701813d0e1108cee9e831fdc07f88168db31b642604f3f87ee0f7c3dc4f3585be08ac13b492980960f22047c115053e3cd40474905823a105a475c90512520f4c4754b2f8d1e130a586cb2f16193cf624684749e7700a418645d38ba60a7c2fb4f39888a217279bc0f303653cd666c81309e2f1a3c1f88f169e6714241914f31805200845744f2f82460a4a796c3f10f793cae00b805a9c13110c7044e2f9c5e1b8a794c1a1086d3c9e0d0855a9e3f111c37f45c181e63c7a0c5c6130a6504ce33c86730b8104be099818b025d00060008308972308fc5814b0d97862c3411f8b909e4b01cc0b24ab5956a2eec1cb8abc84c7098c0874f2382920b42790c05108520ce278fc2bf04513c76008801500bd3c6e34681bd088a130a751c00f1d453c665e68233172505960b2809c9e2f110c6dc4f15867e2efa789c8210a9e2052096c12d09853c460be80a29e1f006404e460d8c1a1162047c5d30bed022e0478003011535c61a7804b1ae13c361d58c9a956b0e541ce8ab49e1701d40504f0980560282783c04b066d3c162c680df043d3c0e06f8cce9cd316447344e478706391a715c24b1c55372e0de8dca99ef13c467b432d8bba0cb273ac0231ce933b61288cec9d1f0e247474f0181ae37da758c0231d61384e0118e12918311144604efb89f23bea2d1c5dd0b451e2e16b878a997b124c65e4eff805e331277ec0b519f13bee01483089d5f13e47574ef980d214ec0f94e7f88ca0de2086c03902f609bc086432d8242006c19684369c670d9c05c83c8869b012c1a68d728ee717943b94d9989f618241aa8d989167142c28686828fe7166c12b85c88fbf144473f47cd89fa38ca3e4c7df118a1f341f088b287b70f6c3e447e3828211ca265c1c509951f7e3ef83f307ba23f23efc7f107b21f7a3f0c6290fc10cd602883348fc30504205849308e50f6e3f183db07ba0fd448043db8fc61f841ed87f29967150c1bd47e387e60fc41ec87e28fb3124c20b47d399661f4c3ec83dd119d1f4e1f983d90fa51f6e77c83f307e20f943ed4ef99df21fcc1f387d89df30fd41f488e69def3bdc599823516213bde1268237172d02ce0e080b303652cbe597823d04762d7a597cb2f04a6309a77ac59f04513bce25c80b503653bc63ab87429ddf15b42754eed89160d8c6f984cd899a067c0d184751dd719e466643bf815e0f8c2b083be9dd3166c2e14ee780fe11a41bc4eaf80523aba772c07503f937c625a8df09dc7070c1804e9d8ac23a726c3c5051b0d27865378ead13c13b86129823f13293b7e20e8e209dbb0f7c41841d38a0609c40e94edb84060af46b184e503f123ce4798995049a2792479c23b046e26623f5c8f312320f843f54ed9857a0bba76bc0010615075628181d49d6712cc25b8eb29dab05dc6f641d5805e0752135c26b0fa13b4e12a88ca9da30954075803302153a163068d7e870f0e1c7424895888a2252767c0491d9b00ac6794ecb896a12e403b837a9d9300dc18a43a9896a12e41d48d2e9d8f1c6c6784789837e1e22762c0190022041a761ccf50f253b066a48aa49d7f162c2d84ebd829a041275dc22d02113ae6116810a9d6f0eec2c74e6b85aa39aa6f3c30d1bce023275ac02d1b02042a132c17b04ca0422752c14d1d4934ee13785051a75330601c826f19813ace19d84529ce3379c1844e07896612dc22948b1896e12e44584db587c202bc0df8db5019936fe07582288ea713e473847079c4e379c6ae447d88fa2432380c3ab1a5d163e0218509063d11f621e891a88c31cac73b4283888a381a006c58d0d9613d411f875101be16cc2d881b5026e163c10f821d08fa118416b81150e9e1d4c38087070d8a0a0c0068dbe916b12cc25b84b5088222d21b0c3890a721d0c357872b0e2a0d840018d5c88bb14e41c6845d06b53ac61c5830c9d5f0c346db8e70883313a420c4ead896a) (ReplayFast.packedGroup 6 0x1c360e483950e8a0d6c27f80d509c212c4255870d134626a44ae8ce70e2a1c443ac873507f20d844d884651c8a24dc2bc871d09c21e1c4c88ef9106b07fc10b4787895a12bc04081fb06f620d45c888608e1b07241ca80291df61c643748db11df61c6437487530f0609244b682f712d1072606a84ed039200a43ce870d1df61c3c38c86e90e361e1c6c8878313091e1e25884af007e012c18e8a568e1b0e4c1cb837f0f0d035606184ed01aa0e5c1c9839506fe1c343c3879d8616346439b478789c22a744aa8a6b1c8a2a2a39bc4ad095e162c200470d8052072627f89b481ab12c425583fb0e6e0c12038c0d5147601c41ce83990706250451b81c91449111e0bc817d12e233b450941c989c2391451780b30e921ba427f899b06761e0c22389708167162c25684af081203740708ce912e101c606a8a3b09fe266c19d84ed039228841a08a3300e21b8437386e30e361aec3bb80b312820c8e06b8794816712c42578021016637f404489d3000e0c8c28489bf082b01243ef40b3896212bc1fa855519fe135c4e98323007e010c3ef89be80e328ec27f899b09c612a403889410f0600846d789711b6208b411e802d1ae6284c4f388e70f2a011c2e080b280e328ec27f899b09c612a4015878312e2111c51b86ed145e03b4731841502d6057c21280711bc11bb625684af0b160d847788400888f00ac0bc88e7020d0d8625684ab06c1072606a84ff13360724517844712e23a047e044478676379219cc0770035072606a833b009607246b989708393035427f899b0f06035451d84ad09561b9c0e4875b06c228da0e4c4ff01aa266c0128253067628ec0e48a3309c213b437086e70dca1b8c3a286bb0ee21ddc1ad8a251c8a250419c863b14261bb42238e1a8ddb035451d84e109da136c2c6855513ce0fd46fe808913a6019474343398b66136c3c341c989c6137c19c40d589fe0cec2768343067a1bb43ce80d5149e26b46b8802909062a1418684df00a2012c25684a909561c3c38c87450dd20d6c53283c30f06260401680ed003601fc1b38371036623940e4805a8673108c19c80170829120e25684af0e19035627f84ad095e03544cf80290906292c386c58b0e1a3572241ceaf045a094c70f897486c318e424140d589fe137c6b88e43084603544d4802909be390c211804b1aba1c6437487831ae625fa06ac04b09da12b425484af0b16100435783610e2a0c346738793003a00a44ae8937134601dc1e1805b00360354073479d89fe13b426f84ad095e295c4da8a951c8600a42118a8b0b160c34386cd1908011bb627084df06fa0e5c1c9839506fe255454e8a57152a29ac78683c30056012c7908d2100ee006c6f880d500b50d361a686ed1f6e28fa376c34d06fa38c45518958869b0d347de435b896212b429c835a8be300c41a9805c869b26e41a6898b095e12ac70a8fc91f8e2a64386870f0e2a1c6c3a584490cce197c257834f0be2296c3ce8cf10dda07c27e4c34d131604a454c8fc786aa38564dc834d131612c4255870d0e221cd41fd80c300c12a3e035835c93730d344c5833b1c2a28fc0138343067a2a6452d850f0096390c2118a8f1f821abc38a830d09f226e47e2c02f00bd385619d8e149f8705542424fc1895a12bc07084029f7f0d743aac7450ea90d361a68fbd9c3228fa7ddc4ad095624427dcc69f09912a8e1ce8aa2869b0d347db802d1dfe26e425884ab1df61c3c388871b0e6a0fec0618059096212bc01f804b063a296a7dbc39515453ed62c88408869b0d0c19e8a99069a296a452c59104391f1e31d84ef0aa51afe3e386bf11560f844524e8b8bb61a0a596c1bb1d150cde22385d280a7014c19b4b0b8a461474275451b9616094c11e8b2c866f146c19b4fb38bc210da585cb0b047e2e3a7d8c4e509c214c27d7c59f0449386e27b8e1a9f5b16842ce86828e6f1cdc3894fab8b2e16543414e8984ce182c6ab4a0b8b1a038c6678e890809175e50581b28bab175c2ea84ea9f531a741568d229f4f15841f185809f4b17647d1c3250f5a06b41e64d2385d23b8a3b4c7691a453e862908fa097031a3c5c04fa18a4e34aa5c8c3250f812e060df83f7098510b65c88b8080a310b402883389f3f176421b4f9d89ea1d442c680ba8e0f0e8c3834f9b916614aa7ccc5050629132e24c84ca9f2f16642084f958932072a7c9c04b00b93e462a383729ef3147c2928d2a9e9b148c28e8d2a9e7b1a6c2ad4f2f8a1e0d3c29747dd8d1e1f7272bc50b1cad39d62788e7499db13bc6764f078c4a3cf26d4c69b1b5132f62f28f2e8b4704742d146b58c5a32f2173c2e70d691d1e0708746996b0fd42c04aef9ef22cba3afcbeb03de2ee21c2caef0ebe0e12569cad3196a0e541ce8acc996b2b3c1d18c4295a7317c624839715a512fe34684be99070e0c6204af1837a3d32473c013002e017a23ec28308f920be4218443105d196e32d883291a3216421e8854814b0eac05243d9907a210c1ef8844870b0f641c2839719050f66574837f15e10f464738cb507a20f6446849018a1615da473ccb511ce0f4665a83e507a22402289c51307823c1a28ac0490a293e3e1868f8d89061d5c3894ec79d8e1c3a6d1c02700522c3a2dac4f5004e368c2da41338b0a04ca7bac50b09fe14ba76ec8391dba20da099c1331f152b7e27f8f508267))) (q (q (ReplayFast.packedGroup 6 0xf1602d81ca86e7016c0e58fba86bb02d41e6415b895a12bc25581cb123d016e25684af00b6056c48384b1095e12ac245836311f506661528198869b12c425788ec82b70d540ad43138d5e1cda16bc4b1095e12ac47088fb11860f9c1f489211dfa1fba0adc05b096212bc476805b02b60d7425782d70ad222e41f3890a85af12bc1e680b5032b22e41f487e482b7016c03dc50f1c85016e03884ad095212ac41a85ad00b60d340ad8d2106e60de4008807b05ae0c4c4a083c5079a0654263889d11c90f1625684a9095619cc33c85691f36113446288e507ce248a16bc4ad0956112c488415b86aa16b403884b1095a12ac16b83c511fa248c46283f50fe202d40ad43c5889a14ca16bc05b074e16b441a8071078a0b5c2878f1d00c23bf41bd43c580e212c425684ab11fa15a41e2851d08b10f1627584ad095212ac298860f0c26167c5008cef053622821a6c05b0b5a20d4038834d095a12a425581a900fe0de41bd83a714760d540ad8569079a109c19782d709d6356c31089270c760f140b48a1285af1134298415b9e5e3d5c1e6405b8b5a20d4038815b00b606a403f837b084a112c22682d70b5a1094225844d106a056c02d807f06f601c41978530884b16b47dd41998cce063c0cc865f19b50f162518d4108b10cde33e83c10871056e2d684ad0956131c488405b8b5a20d4254815b084a016c1bd807b0365016e2d6815b084a12b425484ab03663bcc1e280bd122212a422584c51f5a105c009805a82b716b441a84ad095212ac0ad8d2106e6244446b844b072e22ec19e81951289056e37985ad02b50b5e1e685691e9d065621483c30365056e07c84790876199c2568195031e066432f84ab1222112c2268499092e22ec08489150ffe245c09586cd0da61b543cd815b066e17dc16b889b052e3d0c45146f3869a13d42d688350de60df41d587570e6e1abc38a8ce7061a008c49947578b5a01c425684ab1222112c22688bb067a1b0c5254721896212b447746f3895a34841bc807b0de625341cb88d68de713d439b86af0e2a1bcc1cb802306191bce27a84a91266009c0d9879d08520cf44a245ad906a119c46585ad08961314226807109523e6c2b486f28b5b12ac390875711b20e542328a8b09561c841a6875711b20e5c1ca87370e921b2c4aa85ad094e05340be8179143a2614013825119c916b639b873f0f1a162c27a86350b5a17a448d833b08b1246e25583551179232e41a87210eae326c465839510cf0e5c4aa4757896212ac3ab4721896212ac3ab846708ca219c390489d873a28ea390c4b1095212ac47888d90e42113c2ec88bd07ce183c341856912311c8625884ab11e210ec038834d0cbe246c22c833b064a380c44e86ff1c7212bc5178a210e6e1c84678486788ce01c4254844b098a11344598530906b219c1b7883512b312c425588f0919712c446448679f7620d6225844d1f611e1e25684af120d000e25884ad00051d563ac84848e7b12ac4ac473b80461c3439383088e73097446547338ad20f2a379c683088f17747414165805e3922038c4fd00e103561ad875506c102ce03b8d02814b005c083407189c20d3406a816500e228ec1ce8383128228947228a2f01661d2439f86e90f1a111c27f899b0f0625c401980a487f305ec12d810880e3059406a834d00e212c42558a3b0e721cec37087330eea0fec1fc80c30af213fc4cd873d0756289429c8d45142605f41ad872f0de61e0c4b88d8b13a620d43c2473d81861cec3c687750e7a289429c8f111a8a284a39ec0c309c23914517844701451cee27087450e7e0d6c5128e45016628ba39cc0d5147605941a689410e720ecc03884e1096212ac27f899b0e7a25c43c182530dce1cec1fd83f9018615e43c389d3106a350a39ec4ff133601c427184ad09561cf40618d8302f6124c24c849d142618ec4934787896212ac3c3875786c6122c426473d804212c425583fb0e7a1af43748dfd1b5e36c44e9822d047a1d5a39cc0d514760d3403884e3096212ac39c83fb0e7a1af437484ff133600846d787831bfa36c4116823d12e2274c3abca1313ce03ac73e473981aa28ec0b2834d0186018427f899b00421ce46d78db10492284c17b8a008e7313fc4cd834f14420084061807109c213b425884af0dc2391c38d873f144a0c7439b803f145e39fc394c01100b1059606a834d095a12ac51b84ff1476266c1cc863902ca2504394877b0efa1d6c37484871b5e1e0c0a6822d021225c2394ca3b00e20e6431c84ed096212ac2ac84d70e520fec39c875906c11ca61cc84b1095e030c030834f14420c6c1b087570e3d059606a834d00e228ec51b83990c7212c425684ab02ca28941d7835b0e5a1ca43ac8735090e0fec0a680c30145059603b80d5069a28dc51d839909fe266c06b802b146e28ec31c84ad095212ac68188671bee0594074814d02ee32fc243897100361d74012825301ba3a5a433c4b1095a12ac32b886d10a63bb4433495986ba229c22588d8926f01dc050435d895e2352001c71f0e361cac387835d00060c22430c02d1cc51c3625884ad151d07260bc8dec81ab0d3403881c9072a138c27684b1095e035401f804b060a1c3c38a871b0e8a1cfc3ac831d06b61cdc1b08a4b1486294c736870c81ab072406a88610e1e351c00e805890c31cfc39b80d51b22) (ReplayFast.packedGroup 6 0x15cc341405b8962016c03884ad032a040c25788f9087611340cc88fe80b7040c02d848b0395016e02d81cb0205016e0ca805b0c12040c247848d0206065402d84af096201c41978311098a12a446483270b863eac19b80a3028d0cde10882151ea50cbe22588ec864f138403884291e1a051a0cacd390205051e0ca88671475050e0a3814285af00ac19c4195873a0e544a0410392b201c62638337032a0cbc23b82d7064e040c33984ab00e20d2c1a384eb06de333405a87db0d990d1e0ca8103068e016a1a5c195064e040c339866f00b612a46f9864b19be170a1a3c6990d26170a19bc05b032a181408184c70d2e170a193c195064e17a4081805b0d2e397a193c2d7032a19cc337805b095a12a42558cdf1249040e0ca86a31f76016c2cc81950cde19c425784ab020611cc0d382d7064e10d44844327868e0654337867300b616641938363020611cc0d483cd066e10921a3c2d7032a19bc339805b0b320c9c1b1810308e6069c0d483cd0ce212bc25588e1086a0c943028458866f0d1c188410382060cbe16b83c4864f0f1c1e18ccc85af1a8c0ca4103832a016c2cc84e309ce19cc3378671065e0c941e18ccd06e20d8c193843502420b5c02d864b0ce619bc25484a719be053400e85990b36162425785c7118208b408189f5150a260406f84050d8e0402193c605098a0c9a197c4cd07990c9e1928458832b016c0ca834b065e138c2cb85990b2a0c9c31483251f7610bc1e18435199a15a472b4327832a12b4255891106c60dc402d832f0b320d2c0ca84ab11b20c9c2b48337123204841f783e70fd2015c45e432f86960fa41b984c71dde109c1b784eb0bc20cbc316437380b613ec1a583e909523bbc0388373093213ac1b78ccd08561a0a1f4c1951f750d2e1e2819587d2072c23c805b0b52199c33184ad0cbe12bc4838eed091a235448781951216153c1f383ef0c8222e43f287a71b52382c3cb890d08760a942f9419587d2016c25784fb032a1f947058efd0c120d2c361419580b615a425783e9095a241c77688d50396123425480c3032a3eac27d85290b850fa60e5805b095a12a420580c31a72112c22683e91dda125c36a851c87d3102c29583f507d234e4226805b039612b425488d711b6123436a452b9a721134225805b0396102c25684a911763bb4246873d07de1b5445f440b80b612b4254852b0ab6382c0d081a30fce13ec20545ad864a1b4a295c4ad087611342d6805b0896072c246844d095214ac34f47338b2e16643f146f3829218c4166432789523eaa18ac037064e0c5236ac5690d3d1b3645587cf07de231a215c67708560f0a197c1ad09521a0c366832f00b613ec24c46cd887211b41e3469f9f56397a188c501062118b62b8832f079914ae02d85691941131e27d805a8853016c28084c714d60dfc51d440b80e210a433e8eef081610d2214c4990d0633342ee8428898f0e0c1ca8a2488ef19cc3388fa285af1a7c34d852a80e3139c197837280b718b44ac82d7095e12ac23b807112b2016c25784ab098d01c64ac86cd00b601c425784ab0daa256416b84af095611da36ac90908160dca263c6d3121111de19289088287050c00d43c18d3a185216bc95909560b5c45e43739dde0f1c1e6836f035a3ecc27542d787821b3416b840b00b601c41b9847706220d8c1e5447788ee28cc19e8a4e88ef0d041a18a2088530dbc275437385ae0cbc1e0842b0d9a01c425484290a5e14c434c84c685af1b3425784ab11860b5c1b1807b095e12ac1b943c18d9a0f0423b836305af01ec16b44778d9a01c436a8477035210a466646d58d9a01c433c84990a1e0f1a217c1a7035a3bac23b43c18d9a016c369842f0cfa19e41e08e0f086910be02d86d3065e1b34038849900b61b4c36a842f065e12a434180710de61a6429746f380e21a8429546d580b61b4c19780710da90f0e0d483c308ed1b5621a85d90a611b4e2198431035a19f41e646cd9f7618b602d8d388a3b147445d4629878e0f2433e84cd835a10e2214c5691ead0f2e77783c686e70f1c46985690fde0fd4490434d878e0f2433c8dea82b7391c6d74097829236b202dc15b095a12ac488815b096212ac478807100b60d3421385690cf219f4038805b02b60d341b984ab117a246477783e707ea102c46c87e91bb611dc2d380b50662067c0a38f6b012e366c1d94373896212b425588f112220c942138ddb08163bba1a6c3c502b7016c25884af06e6056c228834d11da22e477688d507ce0654399890a869b0dcc3c3415b86e61e1c1b984af069a3bb446a815b06e60d3402d84af06960f1c46985690fca0fbc485415b86e6016c25884af02b613143c3848b11aa23b40ca84290795056e1b9815b00b618a46f784cc8c530dcc1a64427878e3334211832f0352126423b4373889a112c02d8071096212b425481cb098a0dcc45788bb08520f1c213832f098d0dce0e5844d087612b41b9848b0b5b066448a451d8fce0fd44894373887612c402d844d03320dca263c683093318a431684ea885301c425486790ad23e6a1b9c8f511ba0f9c1f4891d0e661fb202dc05b039610a41b984ab11b110a61b9842907260e641cd895519ba28ea214c37300e238e402d8428884b1094214ca37072a2a72212c393073228ea1e2c4af0956218a1b9c373078a12ac1b184b111e1)) (q (ReplayFast.packedGroup 6 0x194a04bce0d1e1a025a47ac4f50b623df43c883e71cb9225644a881e91cb092c3b88d588f4f16343d347ff8a9e008c69246458ffe0eca0dcc1b90c891cf6278873c8ccf0b4c33343c5837a0f12262c1bd09891cee1c5873a91bb113c7d2418d81e606323b5c0210ed5233e27a8e1280b7016c4bd48cd80b628aa465c05b14f1231e02d89c4918b016c50348c380b6269a45ec05b129122e602d8a7c914b016c52f48a380b629c2450c05b1501227602d8a469137016c53a400d895a003236cc1b90db11916344864490cf0f4465848639efe0d7241ac33b1ea91ffe1db849306f51fc602d89d68fdf016c4f747e980b6285a351c6a306ed1f9e2c88e2d1cd11f9633887e383420c020c2c1c303091f7605785610b031a3c0df858084632e4c5d18231161d1a8e245837a8adf15bc10742cd8cee19c416f86a305991f6e2c68e910b611f5e27a8e2a8f9f05e403b8da48f970fdc1f587b68f9318ac3178b0a8f4f08f470d479d95ae31c40aa8b508f370cf4586479785c23b8a096c1bd02591e2e2b187dc8f0f2c0c58f823d164d1e0615082a5103d1dee3508d228df3164437c47698bb618520dbc1b71be91d8e21986711e4d1d5e0d586828e9f176c14746f981c60acc10f86f91abd1cf619e83bb0a9e1c9c73b4409895e12b42044729849e09345b744c98992311a385cc13047a3192321c1bd0c851bf669c84a28dab14e41c485548d9b342c18546c78cee19bc30a44c18d223dca214c0ad019706fc06584c0884f10a421346c38d1602bc7d346bf822e10f46dc46a3833e0c0234fc1c305da35d234dc68b16591a562b483c6879f02fc1e74681849e2e5a30ec78b026a1874385466d802600440b4814a8ccf199c12784268ccf199c58982391609199e11b82511735198e22188128c831a0c23684628a3701fc1bd434b8a360d2a316c445022a0a7c700462996de2c4411e8b328c3f09241208c788c0b119425145f39eee210a2cac38918a516262cc84168af716dc2dd84ea8ae71a5c73c45038a0609d42e5454f872e008c184453f873a2b0229ec0231bd114ae03580888993316c1ca8c62881f0cac08e8435081e13aa24bc695092e1322005c2b3001607d228ec7ab19dd1336359852c898f0d3c3e0444d8d36113470544c58d1e0fc4221876886970d2c5de44c388ca1f4a228c3a3073a114460f44bd83fe3be2247c54708ce0de2246c0810a9607ea231cfad082d117e2338f9088a30df43e6442f8b3210ae2328416885308f412782531655109e213823b049a3072213cb59046a2cd2212cf6f19dd108671282350e3a1b846d741e38dee163406f86dd0d4a078c66742bf896e371a0cec59f0455063615f822a819f080c0ce8cd0819303240c680ce881713043b18462880f114469c43ff87ee37121f4c6790d0219cc4598d26878b110c26143c38d1e2e041fb8d4c82b713cc0ad437386e62c04575839515f10a8e42382a310290ec627384e30a590e6e1cd839915d10ea607188a486e70dcc1cb83a319510dce64b839d19190dc633e8515052506561ca81948697073428d8c2504762d721a3c39707462f2a19ccd31073a0e54572415b8042056a19bc8d508822372197c4e509c214b2193c11b1e6e176c148421b89fa143c1a485308333007c0a9808c832b0c0c3cc839707262bfa09bc6091a79039606f8ccf0dfa018438b833b0615031e29d8558806300c477f89b2818b01a4352403d807a3e6202ec3eb109900c602e8a39018a00c452a40c5896e12e41a48e928063017451c803114f60ea453483bb0972212a02ec03101ae0c9c53d84b91ae2295427c8029006224c425984b7095212d402e8a691d5a3b2c69789df0a6e0df454f8cf706121c3c389871b0eee33fc2bc857d0af60f6c1aa8a93018a031c1ef87ef0fe2107420f861b0cda117a063c4b91ae229542c78ecf139903160188085096612e43c4808b87c6213202ec32714f612e46b8832f14a900c649884b3095212d425c8953004235c452a8031147213e402e833b06aa0c2c53d8a930e320e5c35e808b0186031c06280e514d20ec403583bb0fae02340cc88cd119e107c210853d0a7e04dc25e876e81cb254c010805d14f600c451c839709f20cec18587190d7a022c38987771d5a03944ef4119802a1ca2072c0c31472254c53d8397096612e454f83b719fe1e041f188ce811702246fe806b13be3ab4534405d92a600c451c802100ba030c07281190a5e13ec54f8aa107461e4c7578719045a094c11e86bd130627e4045802d01d63af208cc953004200c451c805d01ca14cc28889cd03de2834305832715423734129823d045a260c6ec89f881cb030c4a98579153e0e8c3c98e8f0e3229a435e8ead1bfa277a02eca39096612e453d8327076e1afa018c7cd076a254c01087cd06fa0d4c01884b9096612d41ab8ead13be2a7c53d806909e614ec19b8daf067215e467f87750ef61c7435d81f50112023406181350f9601743e4803f0c3e1a942318195043604641ff80e50e9d0ce627e8353097212d429784e51e3a0dea19bc069096612e437386e30d761ddc0448cff018615e41ed432f86fe0eec77d870f0e361d142c789cd0a2201240f48e4d0406277a193c4b914f60cf46b88a54862309cc084419986fe3e0477d419581c2037c4fc8e9f1511051e070858b080d040e2ec843080e3) (q (ReplayFast.packedGroup 6 0x162c67284051efa23940a885d08f6306940ad84f5053e009c18587150ee21c4c3bb808d071a0d543d788b10e321ba43c187b09163154426d85b28f6318ec30987b11d3e3bfc4ca47b193b627cc76d89c88f5f056c27a829f004e0c2c38c86e90f060a0c0d285790a6617a447a84579dfe24ca1c6c15b09ea0a7c013830b0e2a1dc438c86cb0e1e1bdc25c8d71050606941c683230e7a115c68e827d1e0624c475683998732276a046c15b09ea0a7c013830b0e321af41c08031096612d429d8069011a33da3c6c15b05060e5c1ca867b12ad1ade54d8d79150d175e141815b072a26da22bc9c31d5a26f2191c92f02b613d438a87710e321b2c38786f7053e009c0d28a51071a293474f89eb0b1a003445a8f7c853f056c14181a5096e12d425c833b067a0d0c1918e9314a2115c22a8a0314ba13d4673829f0e2a27ac3b88d33149a162c2d885e91afd0c8e25c84b706763a4c141815b067a0e5452c428385060c8c53b43db8e321c54365877107190c8e1aa8322871b056c01381a5070200c425984b519ca3a947c143238506381c53b42a980461eba141c2a90506107453982a90506056c19f81a51af23a6474f8a8313e225f42c684411ef90aa625c8d7114910a0e0ad82a9050629841918ead0cf635ec4ec8a7f129607fc77c86ef1ce90d6625b890c8647056c19f82a9050629844e3867b19e229fc4a5871b0e1e39d2154c4b7097223b2141c4b3096e11f4141815b067e10ec33a867f0bae0d6430a82a91a3a0c8a1acc4b3070200c425a85bd1f52128a191c15b1506271c27a8cf11a160c12141c359096e12d4483415b9c32056a082c105120509be01580d701431ec4050415b850628d41918a2d04de289c51e81a51286056c77f899c84df0a0c51a8355145a19ec4a18a3d073a23cc52084ef1d5a275425984b904de030c1ed857919fe0e343ba426f8cf6250c48d8ead13aa28f429d878d11e629040d286b9133a0e3435b87751bfa351400f8a1504de25ca1c6cead13aa28f429d88f3148213bc33d8943050628d44588a23071a1c7436e8ef90a0e14240ff8d6313811ae66d780210d711e361418a35034a1e341aa88128f1b0a0c7598a348e03139c271852e850728b425c8d71144623cc520838d034a12cc25b88f10776289c75689d5147a14ec277870108fa0a0c2eb82a90b6234743c689c10a121b72380c8f308761c02478c4b3096e12e4476843d11e123ce70c88f2923701ac034894088c33adc1dd84610e3d0236752808c91e723cc22a8a3491e712cc25b88d08e0319d425984b70cfe246a33dc381006212d425c87008c27286474f89e48baf069425984b70b93223c21e888c839300540e4425984b2043a29ac4e70b910e6674f89d0834b0e6417b81a4873314d427d81a508ae182c1cc84b3096e1fcc23e89f68a6b25b41cc822d0a6a26ec4fe8a1f049a37644c645358a6a0e644f2896d1332094c4b780eb045a375a2e5c0491cf514d64b6824f04a2257c016896d049e09444af8399132a03ac75c41b19d3e27f20d2c2a1045a069450881b113fe093c12889971a1225aa0d8c2a1034a28444b6899704a625c44b541ab803207f20d2c2a10732278c0d284fb0b3608b41c080310b96193c0878968834b13ec150839913c606c40d784b3096e06940d585350c1223442eb4399854208b41cc8239046e08d447986130cf625aa479c9751319184e3058d7f021e182c25984b712410e6610c822d0c260e6408788f28733184c11d82a1073225b44cb43998c26098c07c821907020e64018461384320a841c080310c2625c44b5826307333a241cc4975942207444dd4971870200c40bd8eba8c270a844ff896f12e2184c0e8899892e30a844ff8e85143612cc25b860b08f925b6116810e84b7096c689429f99ce1c3c37b858d1e0613d46738715053e39424b4c96912da25ac120896e92db091c12689fe92d3265c4af82431331259e13f83a892bb13d413f87da92b334cc52646138c26287c11a89fc8fcf0acc3f3441988320dea4aac027020235541834953883a33c24a6c98f136e26844ce8939135626bc3c9841d1d8d25260108e1a8c2708f412789e488af0d5425984b70c26115a4a2c4f7047a3e124a0ca271d5a2752499c58b0b1a249649289aa926312dc25a89ed1a66298a493c4b7096a27ec6998a8c924b3a7c4ca4923847e3e72490c47d135d19ee6a48996870311e41c08e190cf60edc1d780771e0124764f689f1077627aa48dc61508f924666bf89508fc7004400c810a8cf712d442b87e310be0bb433d47e3896611ec42c467b896a19ec3f188d590be11ec42b47e38966216233dc4790cf619d432a4455896612dc304845487030e0441f466f887a2352096c11702590e661cc898d12be08f44b343999dc227f411d89ba871b162c2c68a311d3e27a21c0c66f07020e641c68a60870329b41c08a7e8cdf12d425c8d2f1d4219bc51e83a5128519be1cf83a112ad15c633e86730ae215b42df8614859b0a9c1668f5d052219bc3f1491580563772082c4bb020916fe2df85b909d5244e0b88062921708cc68a8e20880b038420248fb91f60474219490984a62ca23cdc5d90c29124e3cd834a8133124c0a080988383149c29084ea8133070404c48ff976208fc5c640bd817a006a47ec3f7037e343247dc4310ee6177411348f98c4a) (ReplayFast.packedGroup 6 0x75e11681d68333011c02a8045033101761ea805c864f08fc781432382be0032044c02d01110bce222868d0ba63364316429f80fa0032148c1c3027e0b840bf428584a63732003c0071bb90a0e00389148503001c7d74275800e1902138c00708c509ae0038de284bf001c2ab419d800e0672038c00700e10976003832684b3001c702421f800e3bd20f0c0071f59077e0038faa83a7001c74541c9800e22ca0dcc0070b3d06ce0038df881eb001c07a41b1800e37820d7c0071bbd06960038cbe8333001c3d1415d800e1e3a0adc0070a31039e0038d3e819f001c6a040c5800e337a046c0071a3502260038cd680cf001c0734031800e1a0a006c1b3000f12e40ad83030506001c0068085004635c403380891dfe257c4d08e9900620cf439e8d47134a25343878ead1af61c7425e89928113019c25c8d710cea19fc0448e9900622a5c5468a59136e107408781d104ea283c30a8aa50bde0d62044c007130d019e0ad84f9050600341cb8023034a00c403383090e321ba43a94067897235c4141815b067a0d0c5284031896612dc1aa8452801b003433d8067011200ac1c0803101ae0724679408982b613e40038283097225e46b8837f12ee3cec19e83bb0e1e1c6c3a28eb71c9a258c20a896480cf001c0ad806709e213d44c38ec1136d019e141815b097235c4033833d0119019e25c8d710cf60a0c0ad8067009200d42eb89a1134a0c141dd870f0e8a3934067899280cf12e46b8808900ce023601a89a0811300d44c740678cf600d4141815b0bae26941828d0b1d6d0036003828302b606940d7867f097224d474c894f001a24e40e8810f1ae224fc6a4825d128e256c148893d067a13d468e893b04fe282c3ed841d0bd22462006c95702b60a0c0d283951d5d001e0ad81a5000e1e347578089001a11540ad8067004e0a7c003878d060e1c3c38e867b1d5a0ff425c8d710606264c4a689b712723be40ff8d7a8113003422a815b00ce009c14f80070f1a0c1c387873f01c206944aa867b097235c4087825f0112054c49e89511dbe251a044c10f001a09c41358455143604a44ff400d834a056c013806701c20a7c003878d060e1c6437486bd0e1e19ec1ab800d13c22a944ad8daf018a01a404489bb007e030c67d400782b6003425c8d71053e0a0c0468a6f14ba0dfc1dd800715360d54457408d82b60a0c046839506fe29b2046c45502b6019c25c8d71053e009c183870f0e361cfc0468a67148a04a44a98edf140a270c2e589ec811b06940ad8027053e0c1c38c86e9097235c40468129000e280c13587531341001e0ad8067004e0a7c183870f0e7e1d1438d8283083a0eec0038404811b056c013829f060e1c3c3a2871b08aa12e46b8828314a20eec75b8e4d139610544ee4067801a12e46b8829f02b6009c14180670372351c387871b0e8a06640468d79149a298c1dd8eb7000e27240ae8d1d1b3227cc14286b702522822046c19902b6009c14f82830372351c387800d00ce29bc548808d036106660ad8027053e0a0c0dc8d470e261ddc38c86bd0e1e1c74278800d00ce0d5c33d819913c2256c0348cff1df215e46888088833319ec756815b004e0a7c14181b91a8e1c6437486bd001a019c0d28d7913b6253c0348daf033226ac0e98a18837300340dc8aa4811b037c141800d097235c452e83bb053e069438d86f70e8a3adc00389cf011a08720dccd791519001e26d84d9000d057606f84b91ae2293414f8283034a1c6c37b8eb7043a2724046c27d1a39019e141815b072a0dfc3c68aa51af2298a006c28302b60234033839506fe1e340068930811b056c27a829f004e0f6c185406780ce249c006c15b09ea0a7c013830b0e2a1dc438c86cb0e1e1bdc0d284b3096e12d42c680df0fae333c3a8821f1efa16cc1798e6b036a1a1400685d1116a06e448f406782b613d414f802706161c3c3a284b91ae212dc25a8067011a057429d81df03c219ec74a41e1850612dc25a89311c9a24741dd895883bf056c27a829f004e0c2c38a87710e1e1bdc38c81a50b1a037c6678f7d0b661b74179868503c2003445a86fe82bb019c0ad84f5053e009c18587150ee21c64365870f0dee06941c081df0b1a037c3a8821f0b6606d40ae41df811a056c27a829f004e0c2c38987770e2a1dc438787450e3612e46b88283034a0e6475689310a72077c2a885b50b6615e42f484d90a660d5419183bb000f0d7c003831e83bf0234033815b09ea0a7c013830b034a0e04018863b0c26077c0a6817d1d3625520efc6130c6a1c64374815b034a0e0401884b3096a12943a9815b0606077c75683b3006a2492046c15b09ea0a7c013830b0e2a1dc438c86cb0e1e1cfc0d2858b19ca3e0c47284051efa06d431b85d080cf056c27a829f004e0c2c38c86e90f0602341c68067050218dc47682588503056c27a829f004e0c2c38a8771034a115c2d94259897235c4141815b0c76184c0ef8ead12621cf477f89a083bf264c12c89d080cf056c27a829f004e0c2c38a87710e321b2c38786f705060694254858d01be333c3a88281043e16cc0da82f303be053c6de87ff00ce1c121c6c08d02b613d414f802706161c4c3bb87150ee21c3c37b81a5071a10ec1aa87af116218dc47687b10b1a037c66786ff1ef923b60ad84f5053e009c18587190d961c3c39f8715034a))))) (q (q (q (ReplayFast.packedGroup 6 0x8aa068c1770066168c08380d101b2019a4bac2031add1b0e0dd86c292e701dc1d74971842a1eea2e6cc671752094c11e8b470b9a30524b7c2071ebd25ae630823d1745237646e88d0819f180c2fd80ce8b2f165c3238e6690ef0a8443b40cf819e077c733481185420a6c4084877853621da30fc61f175e09145ea45d38ba62e724b4c6a11dc5259e5d38c3b049e31924b2c9430451258e34e8ee28fb7071c34e8300887f10fc3ed4787872e31b221fc33b087d10b63c3842d0476094c5fd46599ad619624afc3b70766119c2594497892e397a3ccc2150f2912e660c823b16a10e761278f6c873712e45d641958f3206541cd8c95073a2b9a4adcd8312b300b40b78163000d22262278f9e87ab0fac1ea88888f631ec45c949578d223e843294667991a08f460f43fd8cce0ff24aacc21191e320437c8c06868f2ad41a349519256073a4a7c47d067124360d3890c912f05d40b4800c87cb0f9444b40a180560282146c943051919b633e866c929b08a47a9821e909f0f4c427442d885a2e224a5c23b04a62f7a4a3c117054236e2238ce7f09d210aa138c47104e1250e07980ef00190de633a83788a8f150c2a380e7065d0d1e5da8347156d2506470859b08c524fe2bd84a2926318a449846258d2e189249ecf5303bd19d62a186748827119420948ab87a222aa49dc881110a0f7c4414891974623847578c42911f08e41278b928e9b04bc0de874c8a7b14f42a7488b912e0f4c4454887910e223c1ef889083d7074c0f54939854220522fec5490a8a17f249ac69d0f351e9e49587a7126924ae014892a926b2afc2288bdc926731c457a815316c9227e57d815316d91956152829b113d14be27284e10a5d10fe32a843e92630d3c1ae48b3804622ca497cbbb192e308c79887a6925700840128aac8f9721143e5884292532d8c579815318dd249e21b8431023a10ba456cd0b0b1d22ae45688aa8cff0ecc33f83b6924b31ac6db8bae9243321c6db8bc8923f3bbc1e6491d9aa6056a48dc0131b01246642c87bb07c2212a48ac24f1b6d24360d0817e833300540cc412d887a04b2172c34f05c9242e27980c68e0f008c38346a38a961a8a3a8c68b0ea11f3e1d587ce80f70d3c03d490388ca0e9c27083790032138c20b40e5847e039247fc24d049e2d2219cc33919222bf41cb8ca28b2b23fc1ca859491ff315c1bf8c5e8a83301c6408beb18fa150464347ff970e1ffc5e446a381021a8a470c52b1c2120d641a83b2831b09dc0c6827a8f671ecc5e4473d988e31445688c6318b61cf462a43418682310c19f8c4c8f933bdc5aa8baf0476306a21fc43f11c11e3627485490f1e00c239ccf4d0f1909c607a82708cab110c3e442e59af632f403d42bf857e00c20a4c69305ca189c3c6865504ae05246bb403980721ce247dc07f06e923d629284ea91e70774408480b904e077440548f183be3742476c6270f191896312803091cb31cc56b83a318d1153633b854c916b01a435c4601872a0e7456a44a99c5e073a1a0c343068230fa22ac6990b0a18042544295823e006c00680f30529050e0a184548baf06942eb48b3804e2a9a168c2d105dd22c62ea84a8915f15ec32948a989be139c2e1483586f611a41db483180fe050c1bd4149829212823ffcb7d178215045e246fb8242047c3c745418a8201bc1dd86fb1d6d1f6e45587c9887a22a2235c46b06820d0c5d947b39e2a2ed23d8c58d17991ebe2a480308f47128447c84a68f1f14342f3478d8d26194a309c1df037209e2295c6130a5609245b4462f83761eca2d1cec51da9103e15e822509d23b92196c32d081e168a315c62f0c5607023a9c1c91a4d17de34585f68ea31a34342892a8e0b13d427c8f7b17ad171627d81df0b8918a633e86730c290236018808d0c5115362a684468cdb19dc382446b97720cf45e042c5858a11ac3364359967e31646308c4319ce34641ac41f98a9207e2382c54d0bbd18c63188f228c7b00ac79282828587005431e41f9858607e21b3c3671999147628e8ce0858319dc16082948cf7192433d46ff8bbe00c2337c66f11b11b2e5d58b8b047e2c1a35bc69d0061181e5d48607168d1a0e34881d283d7056c0f54189831223ea314c62b09d50afe15f8e82894b18a42528f4717a919fe2328eaa8cf7193401846058f823aaa2f1c4a70c0a0eca2efc5e30bbe13aa33ac5470061194657883c48c0f08ec60a45fd8bfa181c01846418b1a242a31ec019024904060dc8cb8817702ec08046378d263de4329462d8d2219520b9c17302ce0032309c52b161d025e03a854b1ad6025c1bd45d7824a00322e9cc3d04a62cda25cc4b918e9092e1258bb08b6b0364068800c8b3f011449445199a5619421eec3dd0a3110e6090843888e7050c239455781de0492295c24704962f3226cc63f0c7a32a21eec3dd09b220c21eec83507ba213228ccf450f7913661f08836897b008429544b984a62d4225bc25318f112d60dc82268967151c1bd447188e21d5a23ac49908e912a63e48030894b18a4129823b1865118e2318247045e2cc2231cb3f0476304222bcac303de2b3a22ac07f06f11016621812916b50ff621388ff16110f6e22385f8859b088416f82cc87330af43d5438d89f23cea1c0c0b7041d013e1198966809b013c026800c86bf06a46968cb70ada0f321acc58b0809) (ReplayFast.packedGroup 6 0xcec1aa805700aa052c14a84fb1ea216fc0ec8067003507667b581d9003619f46d9837d018603d42fc8811060d0d5e49588b2860f0d5c1f48371060e007c0138acc86e32dd45f18be506e22f621f4cb29160e2d0459d8b391dbe34641c64307860e2e7c61f8c45181a0dc620e823b11190c1e183870f0e221c6c39f87350b1e31346078c4f07f610f4710435795a2311c5a18be718a2007c4568306852b034c1e6867d00ae036c02a8f6b0ce60d54705850b042a24c456f85f90036019c13b847d0f0213320a5c0d301b6015402b8f6b0cf219f410a82f707d2331414a801b00ce03d413c85a703820aba00ec0d3079a1f0406d82150a661c047ba8f5709f6052c016801d055a0bdc0c58d39055604ce4b583fd1026200c40e84c5103500760a5802d01ae386406983cd042a1c0429988d30ce61f046bd8f7101b600743a7813312ca1e5c15888d30f82123440b82a11e822c845a38aa90d4e2ce2110c2a11c0104ce3a7821906ae04cc11083b708f23ea43fb882b10be187442b401d829600b406983cd042a3d5c27d8f750e02036c00e827b04ee0b7c7b3401d81a60f3410a8f5709f614cc0a5802d003a035c70c84ed1eea1c043e08d7b01b625ac1e686730cfa185421d83b708f21f041dc837d042a030c40b88e10696124c43b83090c0e1c4445f889910ea1cd42be81dd07f61d344a58b748297035c70c80d3079a0edc10a8f5709f63dd438088e70a6619cc33e87c11c663dc446980db00be011c0d2842b014a10e43f383710c2a0634229896b0cba052c4b782b1102e0a84303834b1e8210b43538aa88fcf0854380853301b6034c15682f7055625ac3e5c3fd102d124e24988e08f6713dc27c8c4a8873176421c479d9286129413b88168c831074320478d81ea10ba3c5c23f1e091e1e24e8186851720e43da83f7106d079e14581e687e31a341f845498a9207ea3b1c7631562227a3b1cb5515b2055463b43f18d1e21ba1f2c3f107ce0f921f8c88307e2221203ec28700fa00323abc1890aad0a4e0dc829300611ca61d88dd08e0b369c73386031279092e23e839b049611e41634105820a23aa2fbcd970bed196648f83d0841f196410746998c96191c3ab46519e6a09ea300c7051a6d14d664c8f5689bf137c29a42c7910e1fd440e88030f16206a03ec07d058e3a344b240f38b3603ca231c4ef0ab233d4673423188c608c2237c46911f5106603f846f08310f5649d83d5111512fe29d84be8913039c299424b8cae20841258cab195a18ec63b43d982aa12221c1c3831c9901761ec805d109e21a211bc237172624945d645e19a2e0a24379455f8b0e19d223dc60108f5156e012898288f71e1c56d41898ee6062205cc47b11dd005e007801701710afe223855b057d020e0418f9e80e315ec2ea80708a4716e40e044bb8a46157a1e8c3d110cd027e725809e8657178419542e185c235b205ec4bb017915ce1718572841b151410641e3847e078a196c4e30659153633e854c8ba715143c6455f8d3222c22aec4430ca112fe11a87e688d711ac3d944818d2222ba1b3c55d0abe1b72194c57506ce02e619480b887df120442c43eb8fd6022e79f808b0f790b3e0de84be8107069c0d68082849720843fa84811035055e0ab8932844f2e8c6db8c42835706ac01842258f96092c1f683eb0f7d03ce113822501e60b3a106c20d1b39092e3de83ef10d1090e0118f868483174c120824304962c22121c24504862c4a2e9c5d311fe2eac1288b068483091c120824916b1199e4a18222896f12dc3948f4916210cae1958430896f2d5425b8bae828706a40a183c882db1d8c218415782ae1e720b0c16d02c206922d0c0131e55156e2d08430817302e41e644b98cce2ed21b3c01b01720d9a16bc1a30ab5027e04f82d682af055c0ac8aae846f12e412682351661048611b8b5118ea08fc60c40a582420292433c86711560fac45b4237846e2cc41288c2e846f08dc11c8b68925b06a40d1817e924b08dc5874751849e373205ec7510d121a3c49640b9817202f237cc2711b7e05ba1cec9250df236dc4aa416f873a3d8a090c16f02c60032041c0830241247627b8e3b039d07a648e81e8911f08947a982808df32f3c5c38bc50df22e5a3dbc023156d1a065ea8db719250e764478f6487370e6c1ce82390d010e76619823517a90e6e63c8c1b047a2eba107c7c11976083a138c39b073a2f341288b0e8247048c2f282711c050b263db85548357152416481ab03391f8635a87e109d526566958652826f143c09b429f80f20a7a4c9c0131e1d087e075821e93232b4c41f429385920a4a4c7c53b13051ebe3d78ee4931b14ec72d47b799ea0c22377c6ef0a9d0f86421883d07c21eda4c3ccbd0ca926161db883e930713cc68781ce9303077c72f497f981a2e7c11e8c4a8b2b16546248c83188509ce1398d56853b211c14e88228c671edc42388450d8620f2149c5490c65014e029829292d7250c113496792d6304230fc61f12cd033e2d185bf019d07e60fc82fb0aef00c40e4857692fb2e9c6db8c468a2f0a94423427184e2003219ac1c909d50cce0bb80a2852732f419983350a2e0a4a107c575017e083a4bac2030fbe25d400a82cd03ed1f9621887e50865029600780a48bbf177c147497b8f82085a4bcc4fb0a5925de0e085a38a8a152406240d99286)) (q (ReplayFast.packedGroup 6 0x36c04c8f3d017a0a5c00e8e1901ae085407a812f0fb624f4327866f0206178c7d48e6683e317ec2d181f8825f17ec30180f5025e0314323861708f216a405e829701b6026479e801d0fb6212442182d30c8504be04c8d7b017a386410a86790a6a2404097833b0a8a150477f87ff03170a846db40f58132007405e829701a60f342b88938817b026400e8e1901b6034c06b8195070a0ce405e82111af603d479e85fb124e23420b1c28f0b3613aa097c6750aed03d627d8297042a14cc1d8832f0a5a3d4448f8ee706ee1e34286832b08be003416180310bbe192c77440bd8422386404c80d7032a0a5c00e80bd01ea34e43c08f8b1dfe129c092c2e904f503d604c8d39042a02f41d880d71c320e140ca8e6d01320ce407a81058da611f207ac0bd1c32026406b833906e617bc00e8215020a085405e80d71c320e141d881951cda35ec04c80f5042a14cc19d833906e617bc286852d09fe0d1c124812f052e07bc22b83a317d103d606b8e19070a085405e83b1032a39b404c8339086211f205ec0d71c32065414b8099003a036c79e862906ba02f40928e191a6a35ec77f83470a5625443738717052e03d2092c0d301b6026414b801d01ae38641c281950c520d7423780670d3a0492097cc9f15ee090c64541258c521b1c3cd81d30bad02f614b821505420f547d48f8b094d026610a83550a5e3c7400e80d71c3202f404c838506ee14cc2ff860f032a123c01887c10a2a239c06d8ee703623bfc1a3860906e60924300818b12a21b9c38b80f510b60f9c41940f583de115c5f9879317d102f61aa8215003a062c053ce1901ae264204cc01d107d01fe4708814803b01fc10a83550a663c7400e8e1901ae257c12f82110a6901fe70c80d70766029c0978099003a036c154807f017a3cf429080f512ae128a07ac93f0bf6180c33a40bd803a029c154807f02c6085402a832f06f6006406d80d30a360034092812f013202f407a84fb0c8e192c7a886fe81eb347c06d82151aea0a9c1438211021e092a05ec0a7025e026437e407f803a029c097809903e201fc17b86fd08f2347c23e864d0c92072410a84cd054208447c582c680ff07c477f801d014e0aa4097809901b6034c10a8f3d0a4e148405e801906da01fc0e085d5127e00342eb85270946096433d8fa10b4e0a1c0a540bd81b63cf400e80a70552015402b833b1d5604bc04c80bd06fa386406980d719660dec259801b01ce031429b84e904ba03d44a18d1d094618d413b80c304fe0d2c15085cd06ae33da0f8c01d014e0aa4097809901b607c479e85271f3e040c078842f0bb20854251867b05ee052a154c2150551058e0f88f9f020603c406d8f3d025e029c04c80570a4e14840b184eb0946188424041f1803a029c10a83b1065e0dec00c841703e10a3629d81f483e3029c10a832f0a6604bc04c816d08620cac3388677088e13ec2518653042a0bdc7c587811e721332053c12f014e07c41b58465020610cc1ac843083e3386406b83b2814f386406b83b3014e3bfc146812f0922026405e801d01b6034c10a836b06d211a40d2800d04220bec17b848d120200c40f8835903a6155c13b82d086b308541ac853283e303144c040a783e20a3409784910916026400e8e1901ae029c3ed847d0bc61f92053c21105fe072410a83b3014e039c79c41f1851a04bc245801d1c32036c06980d7042a0ecc1b5836908d200341088eff1af624040f882ff01ce122401883598762015c37d41f1842a3e240f8428d825e386406b8467076507c662d81d997e207bc5e4412f9c32035c1db40999c32035c1db80d31dfe02f406b82910422007470c80db042a02640068897027604f40ec87db0d3a3ea4305894d0f95026624e8211017a035c69c801d06fa386410a890d05f60ba417b87050132106c08e879b07621e043ec8f8906b1026610a801d0422127406b80bd121a0ba43828e1901a60a4409782f705f6069c77f8d3901b602642eb88d10f3907661978644813302f470c80d301b6026412c82111af63bfc06b82911a7200741be821501860a344a6874f0a6611f419d84a504fd052e3148f50825f35ac1d940bd829600b406d80d300ce02f41748106817b00b4662814b003a386406b830703b209b410a802d01a633140a580d71c320074108830703b20ab42998055065e0ec415382ff052e34e406d806701f20edc1d984791cda20c42eb84310cee194c79c8215025e1b4437581f1101602f43a641d99a7208b41be82150fb614cc1d8833b076e0ecc73687e503b211f44908371854a214443583df10dd0c1e10a83550a66062c3ed42a99e3a14bc1bd427f8c020aa41838dcd060a1c3c38c87150e361bdc39f86bd0ee20dc413f8b7b16fa2ddc76f8b7284ff09fc1f48ba7009e2e5a13fcb95170a2ae45d2827f19a637f21f4c58b12a616c42f78ba086e31a045bf8bc312a62f42183c371060e2fbc0f78bbc86e32e7c56688b517f90c1e3af85ef060e0dc45718add0c822b1a1b8c6b9129201a42c58c04860f17bc5c78bb70c822eca154c2a9192e312464885ef125d0aa66e68bd717522f4c55e8b990b1a17bc1544295804639c46e141d988fa25f20b1c2150a5e0db402a801a8297386406d80d301ae1f8c03380890362058c1db401d9c32036c06980d7042a0ee43e083cd1c6635ec285856d003a) (q (ReplayFast.packedGroup 6 0xdfc1dd83090e1e1c6c3a28eb71c9a2c7420a8b26813b38645ae8b69052a2da470c8b5d1ae22d7c19e84f900520074184870f0e321c4c38d86bd0eee0a8c3ca8b6f038e2c742c7895316d602745b88b5d09f22da455982a9164e33fc1f18210855319fc66a409d96d238645ae8d7116be0cf46db801d05461e545b7802909f20c24387871b16e2071c58e8cf1083e163c1de89530a121c4c3bb802b00ee0aa45938f0b013a132c48c42a99316262429d890b19fe1b7434386190dbe0bdc2c98219084d071e70c8b5d039a172c0e342a396e238645ae8b691ae22d7c19e802909f20c24387871d05462c746bd80490fbe07fc5938ef91d9e2aca151c1ef16910a561ca8b70851f00ac49b422f845e00320abc1570fed07f6136860d0212126c73241e98d42084c0f440d3805a00740308059033200b400e81191236364c14780d305c20a540fe40d39dc625a433980d2852b13a4270869f12c6170a147c01d12b10a260118de6838b16847b484591e96011c02281c5064509fe1f0827f0f7a0f4c3dc427f87ae0fb4426407980f208342a480e684d70f1c10683c884bf081c4804259846a36da108c0211bf907e61168ed90481030e40f881b018620620f3c47b11c9056e33b867102b6079a0d8c671051212d20c6c69d05561da2006c18d042200b400e8c2f03f22f7c77f8b9b04b206c477d870f0e3607bc0d9825d182e30cc6138d911d6e163c6788953123601140238c290772106c61882fd0832003212ec01d069e3e4a0d8c02d185e0cec19e81b084b330bc1c9837f072e30d461487cf15950846108824b803a090e1a780608423309c77f8243182e30bc70c8c25067a084477f8dcd1735090e77f8b9b03f207bc5ef421185ee0ff20fccd7b04062fec0ff8eff173630dc2798049003a17c43ca8ecf185e30946198acb068607ae3778ef8838f0bdc1fe8db6836700743ca403d86a200f20d8cf93184d063670c8c2483130074030413389f6182406d8e5e825f13c414a4115910a220c4408e9d0f8903d632586470b7a072429640db8c96191c0ef833481a70e0410b40c3818606f434685d0818717a43c04083830e1d8c3fb406780ce020a05ec0d7050502ee10a8060814f1d9c0cb8d508133163406f80ba81131a5c7a681d28107112c192847705ae0f32033c3250ce619f42258f2880bf1a34344887080af00b40e3826a80ab1524018401d842a034c06d801d1ae20d3c03d83311e5e14cc380844d1f8a017c27d802d00aa0bdc15682ab042204ca02ac01d069e01ec10a85330bb23c7470c80d700ae01540ca8385091e144c35b405580ce015c00e8055069e35c403d833100be00b410a8f2f09f63f1429985d9089a1c0428780db0d3a18547908ef3114e063403f82a107c9019e0538057803a0d3c03d82150a663cbc27d8935042a00741a785330a1e3c8470c80d70766144c1db8d7100f60cc402f80db04be3bcc162830680ab007410882e4803b036c0698215003a026405e812f1e7a015c033877305560154380843f18b61acc32c405580ce04bc155812f00ce176c04c83c101ae015400e805700ce036c09780c3017a149c29080990ee63cf470c86030cde03d439e8d7b041207ac3e08d2880cf007402b80db013204bc79e80670cde02240338eff022a08b400e805701b602640978f3d01a608547cf811d0312069c0d984fb03f2247c0418f1d07a206c41184083825e180c2ec81c10b46020a0d9c12f013224d4044ceff022a08b4097809905ee182c0448f9f023a06246eb83fc811304bc033801d00ae036c04c8f3d0cdd019e77f8115045a347402b812f017a026400e8e1901b6034c06b80c301ea0bdc30584b70736019c04481890cce3d6c0d940f598c62f9c62d8ad1188e314439e84f100460cf42a7870f0e321c6c35e858f1bfa0ee407a4115803a015c06d8099025e3cf405e8e1901a6085412182f70496220c4428879022a3c5c43e852704b225f449881f9123d092e12182f7003a015c06d8099025e3cf405e8e1901a6092c12cc21500ba316c1a08226848704bc12182ad0fb5092e2b883cc8487015c00e881480af036c04c812f1e7a02f400e8e1901a6035c10a8ad3032a0e1417b860b055a0aac08785471dce069400687570486015c40d4243868e0dcc0b7824f08f5015e04c80bd1c32035c569812f055a0aac06d8195003a0e1410a85471dce0694069800d0eae043c10883471a3a182c1b983391e7a17a42e486630486040c02b8e1d0f4d090e4798802825f026470c80d7025e0ce40f8cd391e71077640681dd1051050e5f4853f17d904be05e8099003a085469c8847108a210c34582f3037a208c2e88773108103d666a8c00817b007405e851701ea007405e809901b63cf4097866f052e24d2097c297013203d4314835d01b63cf410881f081eb084427d801d017a0a5c10a80f5054614b47c588a881eb35ec27d801d052e026406d80d3042a17ec30180f5025e0f34469891f0cf2142c2b68f570b32058c02b80550206050c23985d700320de2097c12f01b6026479e81f1817a026400e8e19042a3bfc422880700ba210c15084c5124104be06d80991e7a13ec00e80bd052e034c10a87db03f2247c0f8812e83f31664081866e825f007404c80bd01b63cf430185fb042a24f4337882f0107026406b8057038219d404140f58c06) (ReplayFast.packedGroup 6 0xe8c03388cb06b60102033c00b09f6019c45188bd007a22e41d184f10b3212c4256829f114a10bc727846501e2103446b83651dde111c27581330a1e10da033c8bd007a3f0435787150f2622e2028c8a511860e442588e770e8a1dd439786bd0cd2063c0cd865f09e612f465a8d04807b3864466403b895a12ac0ac863f090d00de2c880e30811007e25684ab004e13c41cf8f8e801700dc466801f0016090c45e4037803e228445c84ef001622f42568037118600a403388a300760c34387874503d222941d583928077019c4518389114a119472284e91b0a016c142833b007600f41c488a51c8a13a41be806c80770e244528e4509ca0df42328d2f10c602d402881730075019e01484ad0e6e0b5c179805b047a093c3f7825b0fd100f60a6817902fa016c3f4863b12461fbc2d280f705c21f6426188df0712229201dc37d0712229406b809e806f002c01a88bc803f228445c800b117a232c00f88cd073e0d843ac8715071a00d4461401f801622f446588b9114213f401b8317195e0df406a88a48017228445c800b119618e416088cd003e016c01d88c30a0a0bc425884ad1a761fa432b815911ee245c1518800803f00ec4618639058223340eb836b114a18e41d284ab07b21d643bc879f0fe202042a5875b0f22055400f84ef0f42026426d87ef1a8a3a1c3f4403b8626228c1b6875d0eb21d6c37487790f2236bc3b5879f026208b43f487f107321fba005c8a111720c4c451800b118600ec46683a3007a229426187ef047a3aba01ec4ef053d00ee18988a305ea00ec452400b914222e40e8889b0016019c01e88cc80cf0c4c45181d1113613bc04284ad095e12ac18183a319ce0c54387871508ca130c38d86f70ee2241c39089110fde108c033823f064e385c44e838f1175002e45088b90626228c0e8889b09de12c402d80ed021a1fa431d8ccb114a0bd42618413119a1fbc21183a30472002c06387f083a313bc25784ab0716233401183a3061a1c543a5828711860e8413184490fd217bc12888c503a2016a143c38b119a008c27783a3061a1c64374808505a2229418988a31b5e08f41434263895e12ac1d084490bde098c46243a1867e059444e438b8626228c17a88a500763bfc461410d81da043201dc4b11cee1cbc37486bd07220c4c45180210f0636bc71f803b00b50c4e1c588cd062622941d088cb0e6e1d2437483a71b0e230c3c18daf0ed6016c1168dab0fd10e861d286ec862712c473b83130e590e2e011838a8727119446b438f8cbe0dfc78f403b845a053401d438b8746120a1bfc4b1095e3cca1b5c06b096212b41c78fbf06d50db61d2836085a30b4445e436b895a12ac1c78fc286b71c540aa8754862b22f445282d1919a13d414f42c1895a12ac46783a11f190a7e1c5870d0e4e3ac2149c8bd11960e84466428789861fba141c4f705a109d6011820d89e239ca0f4c38906b506c60d98d38835704640fb414381ce050a098c6391289013602681e8823b06ec3b287670d9e1b0409881971b9d040e2ec85750f5a0c941e7811d04ea040a006c6cb0356027411d800c835708f448441a7826a0ae2080c0ff02b5039e073839707462fca073cac5072a2b0a03ec1a908de3b9c274891e80b30a0c0d481a7005601640b98ea280f3082428a405781d609540d880790c22015c02a81ab01ce087c03e82870581015e03c820700ad01f6308825501ce087c313825501d606c4080821f0bc20a4a03cc25501d606c417e807905fe0c5203cc28700fa0a7c6cf8205041a161c197405784aa01e415582fd00ae199c22a8216862b32e408085850761094612883a30c760c5211ac2351a0d09e677f827884d71f04246826a86c713f4657415b82b638645a5435d89e20e2472a878482b72d440ad834303662d520adcb5716a2056c6bd81ff00921f7c59181eb1d9e2aaa0f5c4f103d5056e77f8b1704962d342848043060e2c240ad870f0e360c8420d8b511d6e2d3c0d98b5512a62d4c5ab8b51072a363c6db835d045a16647cb8e671ba2393c236862c82b700a45ab8d4716a101563ef8203002a056c02a435d839a0ff46e6435985163cb43df420d841a015217ac3a705e90d5e10a852900c10d4634c849e846708cc70b434d80920d2e00e8d9086830bf40034335838605fa198c03f00b10c5618a84db08c50cb606b81188657007402c43238676018218ac4ef0b6636843c9430786760622063cd6b091a1bcc302400b8c7613bc29d80c70eea1c7437b858d0015047e08f85b481df08541118f61111e03bc77941b78d4e1c1c0db8dfc85eb240c18b8011002611c2179c4f30e921ba40e7427f89e612fa02ec05d042a09fa172c27d03d90b8624a87d285af3a040a342d18dca1dc437382530b161d1c75f42c989d20cb212fc54504bd0b1e27886d4836319f40d84165869e0592072c4f501c90b1611686f8840313c416440cf89f6033a0edc1cd128104463b086f50eda0bd436282010222076a01dc03b19850b0e3fb83ef10bd0a8e0a08363075e11d41da831506990a562af8546848713f41d6421181ae01820e3c21303f5027604e8eff1625027670c8b5d16d2007404e837d072e0dfc559828f16c1027600e8243013a0ee470c8b5d09f200a45b48b5f0f820cf46bd8309115a2c7204ece1916ba13e40148b691ae22d7c19e809d16c2)))) (q (q (ReplayFast.packedGroup 6 0xb9a076c271102901d60c381568033006403a838081d3035c05140718b7601c2071c51f11e9000e2c2800280f301e44b3402981c600a40108ae081c71edc5da40cf819e1852060c56b0ad2030206ec015001e03a406b8f250349035622d8e40813f110c1f9811d1c1102761b283ca812f027c1954091803a3622046cf410212003203dc3970a7900160028e19188d001600e8c5b0d66001479782170f8234e41f540059dfe2e9c01483030992318c62d8579000a2b4403d898d180101ee2c285870af22e9c01484f1060601ec2a7820112fa1c4c29b8539045a1ddc62a84d31ad618d425d85c50c3e0af438540058b0a161c2bc8eff174e00a463184f10606132400e8c5b00560974628833d1a8e1c4c3bb8cff18023c2c036826b0996351c38987770af21acc10082c7000a14dc62a851f1dca363404b859d011901ee359833b067a3144287807b0a62033c3cd408b845a0aba03cc249045d01be46a885880d731cc031c63918e100f64c98063070100d601a81ef17262ed45e687d7161d00d65ed8be916321f5c5fa402395a62b3c5ff8c5f188601a4097400d967e003470c8b38801b2d1c01183950af200741838eff042e2c1c77d870f0e361d140068aa90056097459d87c1006a2cf475b83bb162a0e0c1018b20806b0a3c1d581cb01150036183839500463bfc5838efb0e321ba4387871b0af2007410b81ff060607ac6d7800d164201ac58a84fb1e5e2cec1358eb707d62cf435181ca801b2c1c6db80290606012403c85111af61f7c0ff8b2106ba003459e89790c06034a011cb4700462aa40488b21006a2c1c014839500ea00ac06b8df704ba2cec135833d040201bc6db85370a721c4c116803d167a1ddc7868eab09a60624399863512ee171a048c091160e00a41818b47072a14ec4c78201013a0032048c023006a2aa2011ceff168e0e5c1818b07004601ac7574023968e13c41cb8023010a0c0c0488b15013a153c100870f09ae14e429d871b167a2c840c48355069e2d0c59d8043063e254c1dc82a91681027619d833d06862cec09b8b4281232d1c0248d7b0fbe36640ff8b2116860d0c0f5406f89e20c2a006c09d160e2ce4014800d04320e3438c87130d7a1ddc4858639168a06dc554809100de2cf2048c3ab107d01be04e8b07167200f4590853b00520034120822d00de26341c685790e1e1c4c38e8777051a07cc48582b103fe18d431c821705de2d140e182fb012203ba01ec241001a08b401e406b9672027458384f7048200341d180d516420af46b58b3d0f2601ac29c871305121ddc0a685590c6a07e206acb3907462c1c04e84f7048214ec06a8ec30ab1035611686350e0e1a9c0a682b105dd00f615e8ee500ea103c274803d045217044b28013023616d448940d38bf619d400140c7994a18ec6534095852e161c69183570f0102460b380950122047a05ac325017e15d409140b384261232052cb91042d027e022804701490266018849906f1020627482be80db01d46fb40678c4e0b8c16582070061016e2dd85b71ad21a0a028c3f7037e1a3422282a515de37ec6e5866b032e06440934041803a085a01ec20503ed00ee27d80370fe61a7a01bc60b0d3d00060008110806700043b7401f80021ea2005c35905160fcc1fa886880133ce44ab865a800b0f7410a8edc800713ec0ef84ea800300040258ecd0075000644e800106fa0014004803b096212bc466889b117213c419f802b003a0c14387871b06620c72000c8b9000a0024466889b067e000445280b30075000625884af09e20e240f480030e8a0c743878000800b002c27d803d0e3e1cac0028009119a00ec00e88b903d200ca002c03d0e3e1cac005800511460024466803b0c12014471b805b0c6a22e400f81e911960eac4524033851e2292004c35300161404764803a800b001446680090e861cac005803b1c7a232c28084b1195e22e422e88a4801312b42578fc1006e100c06e803b0016016c019810b04c21fba002c4b1095a12bc020833f00ce100c20080050011019e25884af0e821abc134871506360c742688ed680a300ec005860906aa00740e2404180821c3c38d873f1f820142020c4ad095e01047e084030802001406e84d506160cec44d805b007600ac00581fd020e05dc069405191360dfc01d800b0c120d546cc801d038a2582020c89b0e8209a401ec37f00163664463400980121354366831c807722f4005804100b600ec45c8067010200f43f788e90b3600e413085db00a2180c33a806c807b020445e88b90082016c005803d1a92014201ec8b90016010402d803b007a22f473788a3006e1abc38a8792810300f445c84f10076010402d88bd0046002c106873b0e1e229439f80990fde00dc0404099917a00f445c84f10e762294033800b0082016c01d88e90b36176c301867504c201b63018e670b2e07242bd40678016010402d80670fde166c1308dd080cf22f445c803b0016010402d803d09e212c403380dd01c6228c2cc842f114a1cec66580510c6a140a033c8bd117200ec005804100b609cc3f4803d074613c403388c3046a096437080510e7e01b4040ce6f114501b625684af1f69019e00580411a92016a01dc8b9007a0c0c46582930082016c45e800b095a12ac3c987150eb2121401d814d06221fa2020c8bd007a008c25684ab1172) (ReplayFast.packedGroup 6 0xc3c259839c812713cc254407d854e0302038c60b036607c2017c02f00a7182c39484df1baa000a017c18904ce09b403881870c16024c038851f0006159c274826704da24b4486818700a60cec12b8eff045a182c0d98d3903860a9c19a82911bfe050409e8589042607dc03e809f052a10d41c2802e813f182c0d984fb0bce15342c1837480fb182c27d834900fa008c1a8409389f60ec407a85c280e3014c13740679856302464e8ca318de09fc5e4405384da099c30580711c32019c305806f0126099c24e8dc91afa0ebc14a805280e31e1c037c8a91cc2000c4bc406784ce09b400e834f0f82085c1a78dd319f23b34496405b9ea20cbc10b87c100a718941bd40379b920572018c2a701b1002610a83228003040400082ad0f7600dc05f869d10b600c4004880907ee1a3c06b8053170236d43b2876710961b3c39286c10efe03340648197015202ac09587f7010e2e4407d88330d4a15fc38787930689014e2ec843b0cb6130408182c31d3a212a018c7bb017e216c018880907ee1a3c6a788d1170100c63dd885b07ee1a3c000822d017e00dc06b869d03fe1fdc42a88d1022e2e0435f8db50eca1d843b3829b10961b3c38186c1104a15d409580cd01920b340e980fd01f6064c05480ab02a620ac30b86ad0d560ae415d86a90de2087426d81f2800302fc01b80d70f76000442c81091e82216c1fb868f00620a5c096885480630034018843d05422232018c3f717021d943b386cf0d82373c0cb812a800302fc42c87bb006e1a7442d868f07ee00043fc82a1013e1fec22780091012040c3ee87fc801302b42b183f70b01000610b803100021eec42d83f70d1e176401b8109017e014c14b82ab1e82056c6e5881705aa20ac004862700ce03cc2fe807080a71eec01b8109000200c47a0885b0d1e003405382a1053621fc43d8fa100b6255a018c001006e042440b80dd10bd00063dd885b07ee1a3c05f803701ae0b4c00082e30fee0b0c7a08d4b0db21d9c0c986c11b9d000608487f705a6216c2ec869d00de0aac28e842519de10ec227805304322e043b08703105604d40d386170cc200c42ba8809015a0002037c817104a03fc14c80ec806f1eec03080a500de00dc42f406f90b6018408080bf014a3ea4057863508f2047403740a5817e0184080885b07ee1a3c7d482ed015e041423f883f014a205c468894710a902961fb80a50a4e14843ee87e10171041642d83f70d1e1a7444982a10d7e243c22787dd11ee040c10b40af87ee1a3c6a588fd0eca353c0cb80af0d9e202440b884b044215d446e410190b202fe2038060814f06fc1f983c5014e157204dc09b017e15d41948ccd02760eac0c14037806e255a076c2f7001903a612a821e8007161c00140dd85b2040206bc1b5037a18ba060c2131add02660b98df680ff00ac06e832a80eb035c036402f88fa0e72011c54d0cda1e3a003c1b104de092c003801d0f9a0e14011852f19d600ba011c7cd000e0e1400e802309d20464017c97b06ed008e3e68eff000e0d1c1c280231a3a050c01781c10a8e07bc569402f800e1f341aa8339032a0e1400e832f023239fc082837680470d543b987cd000e0e1400e80230a4e14840e085db0232150c34e80988047001c3e68355129d004e56484511859001e00e822500260cac023801d00c2001c0d9825d005e182c7cf866f004500be009832b008a007408c891b000e13ec0d9825d0f9a0ec419789790be63d44394891f0b860f6c286837701ea189472c8386804704cc002400780260cac0238007069a00bc0d9825d00463e7c3378074804700bc0098023045a06cc197807f003a018419d811904ba1f34471877307b60a7427f822680ff00bc003834d036601d60608004805f008c0d987cd1dfe0ab40c4833b045a046a003c0230026007400382a7055a0ec448d834105ee09e4115813f0ae603a42538156800f007400981b3000e00bc1dc80231dfe09ec13b82fb05f2250c03a818d0c6501d613d82df04ee19440ce84e30295001e0d481a3000d00be009825d003a25ec41e40238026097400e810f004601d446487c105ee0bf403f8271110622143e288730ac600ba03fcd910f4a06bc1af859e80eb007446c88db0fba1f52017c0ad0b01008e087801d1d6a01fa009c075003a018419d802f005600b400987cd004603b4202812903162c3a076c01d00c206cc0994075805e00ac01680130366062417b80ed0fee24a403a860b0be501d6016818900560bdc03a8013005e03b417f87a281db0bdc03a847905fa0d3c00e829102fe24b41af83c9026e04542738d2701d904de1aa833b0f9a08b47d4811b8be6248208ac22902360452011c00d18862e8c757822d046203fc0ed824d0452008c15e8c38826704cc19d8e19065600bc150892082670124060ceff03b100560608280801f003c00a81e51b65030611180c10ccd04c6016832b02c21e92097c98708f9049e79c800482470df41374121805a0cac0cc8210823f259c03c8f18823b070c0a08185023a060a035c06b18e904760af816b0179046e09087d1046d04460b880f080e31a4403840678d2e019a086c4f319fd042e06b8ce2820f1774164401980220062072c58504bd030610a80c0804f009c07240db89f6036a078c0d70c79036606c827881df1a5c2b986230ca500ee0a488ed0076)) (q (ReplayFast.packedGroup 6 0x740d98c87003e310c08c8d3900660084299834f05ee03bc1358c690c76216c43687c30fba214a010c025004100ce0078c8d0036300c77f8bb504a612e402b8b5a804306cc6438d3903120d3c01087731129009600e800f191a06cc643801f18860a9c03080218042161400d8c030b0e003c64681b3190e007c621805517d215e400e811919163bfc5da84f706760d3c0e38c7b0a6e174c021850908360c84391871f04d21ba43bb84dd1b5e16ac57081230aa100862c2801b1806161c0078c8d0366321c00f8c4300aa2fa400e811919163bfc5da84f7103e0a9c0c4833b069e31ec0218509038e14dc2e9841b06421c8c13486e909ba36bc2c6858b15c2307c642806d04de1ad43e9401f8036300c77f8bb5049217bc0f7881f12ea2fa200dcc8b003e048400d401f804231a400f8eff176a2b840148e230e3a1b846d880328043006c00f8eff176a00845708e230e3a1b846d7822d02610086068801b9dfe2ed45ad8025003e13cc00d82f718d209340e786e50e12003c646863b05b5006e77f8bb516b6009400f853b09e6310c12381cf0dc21c7471181f515c20194007802b1dfe2ed45ad80251886091c0e786e10dee323401a878b190a307c07b801b009207bc5f4401f9dfe2ed40108ae1003e310c0f78ecf17d100d677f8bb5191a2d6c01b8782803f007c0108ae11da22d6c0078c8d003e0ac401a8c850f560a9c71a40359dfe2ed43c186e50ee233b401e401f801e3bfc5da8c1f006a2d6c01284f30476073c372877100422b841598c69056e0ac429d8a29191a16343d08c8902fa007c17b8c42803f0a5c13b801f05dd00d60108ae105660344634401f89e6073c3708635012624741b3801e80430084019c00f191900861588eff176a00cc5ad8035183e03ac01082550452139c271803b007b0bdc634403b8b520b4c127863b10420bfc4ca4021806a307c0198b5b1dfe2ed401080850a7613cc5148c430492073c6a186e10dca1b8c3a287710eee1e7c64483f918d20ad431d87c70ac6007c2d7803d1909007e2f585ed003d00d60198b5b00d23bfc5da80210a7613cc11e84210b1a073c6a18c690dc21b8c37481ff0dee1ddc3cf8c8904ca310c01a8c850db6394c02783a90a0e00fc1728be8806b3bfc5da823d084231a40198b5b004213cc0e786e30eee1e7c644817b10c100ce77f8bb509e614ec010806904a6350c01a814f02a200cc0ff87830dc61ddc3cf8c890dc21d14042803b183e00f626187d318fe0e1406a403b9dfe2ed43c186e90dce1b8477f8bb504a61bdc06f8ccf04fa163435886db03c600fc28381ed17d100ce77f8bb50f061b943b886e10e7e1ba43738253145232142c580e1028e3afc36d86b11f06186c34285cf0aca044c0588032806f0a0c0d98c86806b3bfc5da853b04a600dc63487830dc61ddc3cf8c890dce1aec3648021010a0ac46728e27190a0df41c284651dfe2ed43c186e30eee094c07c85a909e61fdc0b481750076216c2a986351dfe0bdc174804d18861eac01a403b85d20bb478940378f061b9438482530c76054c16e402f9f3e2342000c01d031214a40004023855a205a008c59500ee2b4a007c00f00de0044003801d0232003c27d852d0a1e143470c832f1ea2036c02d83ae803308b43c04011801e000c0d98579042a161c2c281df01760cec07185371c32046448d834f00220df424b80190a960da477f82131af6008c04a8df7076e23c4217822d005e11f43fb89210ebe36dc5e98b87157608042788069010e01ea017cea70fc9008e0d9800f00061614008858703be125c0934019842a04641d783b31d9a011c02280988023004470c802f070a085427d80bb0366000c1a7891b001e008c01d8037003100ee14e85f3000900de267816d033e38dc7838588804706cc05d834f0ee600660d980111c32000c0078023042634e46bd8018805f06cc10a85870b0a077c05d80e30cea00440018e19069e246c007802f0f1e19540028ad30be63ee4217816c805f179401185171a72253a011c00515a60cda00cc12f0672145a008c2150141003e1ab80410312000c00885fb001e3b340038e190a420ecc2fd8603000613ec06986750412058a008c4fb0312004431580c51ad2081c2ba859b1aca3584318819f028a32cc70c80f10766001a008c01109f63cbc3e080071c3206cc00e891b023217ec30182f901e2257c1db83b3018a19d4493820b106a175a008c1890a4213ec79787c1003234740038e190366000c00e891b03aa180c4b184070602338c0d081a307d60edc1d98889002210bc71488d100cd00662fd8603000606cc07280ce802316e429189770add000e0d98d391dfe0074038818905ee182c14b81b309f616a4029822d04da00642bc851f000614dc008837d005e0a9c109807d08f2008c5be8bf70ab62c6a011c80b00460772017c4e9006d004601780a3002100de01b85c2802306cc17b807100a609b430582970b52020c23c80110672210c42380238bea365c1674011836600bc17b807100a609b400c81890a3e000c04184e90c1613ec25384a1198e057401d801104261fdc0fb892900460dbc02e40198c1613ec29688a905fe1d4c029860b09f614b4287850d1ea20ec46ca826d04ae08b4017807103120bdc0d980f50c4a189c4828411000e085c1be833b0f82020c3d7803d0032) (q (ReplayFast.packedGroup 6 0x219400d83ff1d3a04e42058ccb0f11002679c80078042007c31d8006800706c40d980031dfe00940008009069a04bc005400d816a0032015c20f0019001e0038bd48043001c5e9401f800e2eba005cbc9000f386400f800b000d007e00481b10005002e0058189000a0bdc19683550056003409082fd005a00fc05b801f055a003c01881070069007e0058189000a042c1aa812104de3b340258047007e0bf417b800d013600b469c81cd102e010c00f8ea9005e1f2200fc121039a0082005c18900020d54090800b1a72007c004403b854e205a005c34f001500ce43581bf006500d600e885d10aa1a6c01b4027804e00d201cc561077e1cc4664402d805a04fc0398f00805b042c0e180bc8053023c4134027803a21c4028886c804b0624002c355000a00341a780091a721f040214005824200141818007800e00ec1db402180422382005c7c10019000e001800a803f000c1b840078006001a00ec00310b5006e00183f08027000c1d84011800600e2006c0410007062400980030362010a002ceff1c32006c00281b100150016624800517fa14ec5cf800f0f66312c2bc80110b0a161c2aa87750efa1c743748783001a04845668d671b5e0ac4116821f12fd002e020800b098e3e22002c01b001e0014090802b007a01d4006825d003e00b41358f95024a221a002c01b082a2f846248acd036206cc002801d06760d3c61f826b08c23e240598c40803b06c400583571181005e1e18b2f0cca17da004c00f00123bfc12580211c32006c00481b31a6a004c003837d1dfe368c186870f0e363abc5e68b0f08d62efc00e8017083633c45bc401d9c32006c00481b31a6a004c003837d1dfe368c18687150ee21c3c38d8bcd161e2f242358bbf002e2de44a98cf1178e363c5e687b1088216c200bceff1c32006c2e58d1d172609f401340098366386400d80090026001c1be8eaf002e3bfc58781291791005e0098eff000e0df470c8890801308b408788e0800700240018355009e14a401286a11a720bdc00b821b19f21a540d68363125a012401784a70105005e00486a105fa15a417b83551a720094001804f002e01140244017802e0074253849f1d9a05fa00ec83f1d9a0652004c569002e00240148e191d9a00744c240099c3215a400b852906aa14941a78695001e161c766801f036200fc029847d0672002402640538da60204215404f8ad2005c1a5404d9a0220fa024c2f70ad23bfc0268529036634e4024404d8a4a14a4071809d06ca086c1d940498372078430983fd0b5a030a022c569002e3b3200ec19506fa2b4c0d88095094d002e00e800a8087007448c403f803a246a01ec01d1e15009e00e80268073007436b4037803a1eea01ac01d0f8500ce00e87ec805b2e7c1298c4a8053003c004402580060026004802505ee18dc41940258d3e00a41ab802480530854175863700c100963c0808c803f025405d87990a5206c40934015888a2142008c37d042a00447848ad28027004c0428971004a11e400a801f037e37043b386c1019100560128479002a007c0098085042a1f0c1098001101e017c2144025805a003c10a80250cae1f0c10981cb000200a2012c2f7002600b400782150426072c012865700021f0c014c80f10da00a44384025805a0094181800f1dfe085401988e1006a028c176877b104100d60128303042a0ebc03b81111bed00ce10a8ed512e60cca016c00f005a01fc009402d806601aa014c1bb015a060478d40158d26003c0048213006a0054016851f0a4a386431b851900360bac3c08028805b085400f880510761ed434680ad019602140094015801e00d42b980090b0a1a4c77f85290e72022417c82eb002a047c409401f805a00dc0d88025001e002400f883718ba00a431b4037800600d617e82f7006e195a016c02d05fa00d401b8ca4806b0bf417b800f006a00de10a8059002500d601a8dbb10d900b600781b110da009400f8c5f18c218ec61c8c5d00533bfc0098303001e0854788837d01a2224200fc1b1017614a4152886a802708541918e19001e007c01b802900260dcc12782f703cd00a600f8e191b9a006a009ce190036003c69a8eff00520c243898777006e15e40098ca919fe00e460540139c32006c0078d351dfe00a418487130eee00dc00f857904a608f401c8013007a00b4769403d8af22d9c67f8b2480730bdc138805702dd00de00f8eff1c3200a400d800f0af200dc62f8c6115a624541008227112230e429d822d00f216142c38bff057a087a01bc01f1c32006c1098d7b006e09246db81ef01cd00de00f82131af6003c0f78bf4803f386400d800f1a6a0d5c77f8213042a15e401b8bcb179a0d1c13a87150e261dc43bb8cff19fa2e0c5d682f700722f241aa8ceb003d00e65d182150bde08cc5c982bd035500de77f803700720a94567403b805a025a01ccab7004a0c0c17b818915ae0cec00e800315f22454142819512b62aba01bc03703662bca01bc03700762b3c0948aaf00722adc1a68456807300ec5678129155e02445618acf004a05946608aed15ae0cfc122895d00722b2201dc02505ee062456b833b1dfe1d4455b4037801e2be2017c02f1e7100d6019806318e900ce26c80c6804b386400d402185ee09c2009c013185a04345fc401f9f6207ea00dc001001e323400d8c031916) (ReplayFast.packedGroup 3 0xd88037003a0024000800305ee25b40078013000e0fdc002857305890016002885e800f06cc001800f001225b417e82f705fe00040c4800510da3d642b9800710d60074045847d0d8600344264007896e03a41cd4005801600240008189036600144b6800f000e0bf417f801d011611f4006877300860c6401c80151099001600280088017000417b800a800b0064002400b8012006401240098006003c01182f700763bfc17f8297036634e470c8601006e0024013865711f2194c2b984790c2e002c00b8f390376004200bc02b0085004600e868b006e005c014400b803a21ac0198011105a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20488 : (runProg 6 (evenMask 217) (s20488,get4 s20488 0) p20488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h42 h68 h76 h84 h86 h88 h96 h104 h106 h116 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4285 u22 22) u42 42) u86 86) u106 106)
  have u81 := (R (R (R (R Z4286 u22 22) u42 42) u86 86) u106 106)
  have u33 := (R (R (R (R Z4287 u22 22) u42 42) u86 86) u106 106)
  have u97 := (R (R (R (R Z4288 u22 22) u42 42) u86 86) u106 106)
  have u12 := (R (R (R (R (R Z4945 u22 22) u42 42) u76 76) u86 86) u106 106)
  have u20 := (R (R (R (R (R Z5201 u22 22) u42 42) u84 84) u86 86) u106 106)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s20488 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5177 u42 42) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1154 u24 24),Z6455,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2104 u33 33) u42 42),Z7429,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u65 Z239 65),Z5551,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1355,(R Z6651 u104 104),Z1355,Z1355⟩,⟨Z2364,Z7743,Z2364,Z2364⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z484 u42 42),Z5832,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z7036 u118 118),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,(R u113 Z2575 113),Z3575⟩,⟨⟨Z719,Z6151,Z719,Z719⟩,⟨Z1926,Z7189,Z1926,Z1926⟩,(R (R Z2884 u24 24) u52 52),Z3826⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5339 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1262,Z6535,Z1262,Z1262⟩,⟨Z2198,Z7592,Z2198,Z2198⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z296 u86 86),Z5643,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u20 (R u12 Z1408 12) 20),Z6700,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R Z2396 u106 106),(R Z7823 u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u79 Z556 79),Z5857,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1789 u33 33),Z7070,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u116 Z2681 116),Z3647⟩,⟨⟨(R u79 Z743 79),Z6200,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1942,Z7229,Z1942,Z1942⟩,(R u113 Z2955 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5384 u22 22) u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1299,Z6568,Z1299,Z1299⟩,⟨(R u12 Z2252 12),Z7644,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3198⟩,⟨⟨Z349,(R (R Z5772 u42 42) u106 106),Z349,Z349⟩,⟨Z1480,Z6922,Z1480,Z1480⟩,Z2478,Z3395⟩,⟨⟨(R u79 Z648 79),Z6063,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1823,Z7112,Z1823,Z1823⟩,(R u49 Z2719 49),Z3699⟩,⟨⟨(R u79 Z786 79),Z6256,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2015,Z7260,Z2015,Z2015⟩,Z3009,(R (R Z4797 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u84 84),(R (R Z5403 u22 22) u86 86),(R (R (R u68 Z192 68) u76 76) u84 84),(R (R (R u68 Z192 68) u76 76) u84 84)⟩,⟨Z1324,(R Z6604 u104 104),Z1324,Z1324⟩,⟨Z2318,(R Z7672 u104 104),Z2318,Z2318⟩,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z415 1),Z5803,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1529 96),(R Z6994 u104 104),(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u113 Z2526 113),Z3488⟩,⟨⟨Z703,Z6107,Z703,Z703⟩,⟨(R Z1896 u33 33),Z7151,(R Z1896 u33 33),(R Z1896 u33 33)⟩,(R u63 Z2814 63),Z3758⟩,⟨⟨(R u20 Z926 20),Z6348,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2039,Z7333,Z2039,Z2039⟩,(R u127 Z3061 127),Z4879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z5320 u22 22) u42 42) u86 86) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1162 88),Z6472,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2109 u33 33),(R Z7469 u104 104),(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u116 Z3111 116)⟩,⟨⟨(R Z270 u22 22),Z5562,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1371,Z6660,Z1371,Z1371⟩,⟨(R Z2374 u42 42),(R Z7750 u104 104),(R Z2374 u42 42),(R Z2374 u42 42)⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5839 u42 42) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1735 u33 33),Z7042,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 Z2610 49),Z3602⟩,⟨⟨Z723,Z6165,Z723,Z723⟩,⟨Z1930,Z7201,Z1930,Z1930⟩,Z2912,Z3832⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5350 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1286 u81 81),(R Z6541 u104 104),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2224,Z7611,Z2224,Z2224⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z302 15),Z5755,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1424,Z6889,Z1424,Z1424⟩,⟨Z2401,(R (R Z7832 u104 104) u118 118),Z2401,Z2401⟩,Z3320⟩,⟨⟨(R u12 Z581 12),Z5869,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1798,Z7095,Z1798,Z1798⟩,(R u116 Z2690 116),Z3663⟩,⟨⟨(R u79 Z748 79),Z6211,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1957,(R Z7236 u118 118),Z1957,Z1957⟩,Z2965,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5389 u22 22) u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1303,(R Z6576 u104 104),Z1303,Z1303⟩,⟨(R Z2263 u42 42),(R Z7650 u118 118),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3213⟩,⟨⟨(R (R Z376 u4 4) u24 24),(R (R Z5789 u42 42) u106 106),(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨Z1491,(R Z6964 u104 104),Z1491,Z1491⟩,(R Z2501 u104 104),Z3418⟩,⟨⟨(R u79 Z660 79),(R Z6075 u104 104),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u116 Z1847 116),Z7117,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u113 Z2744 113),Z3706⟩,⟨⟨(R u79 Z793 79),Z6272,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2025 u104 104),(R Z7273 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R Z3015 u106 106),Z4860⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5412 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1328,Z6616,Z1328,Z1328⟩,⟨Z2330,(R Z7690 u104 104),Z2330,Z2330⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z437 65),Z5812,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1538 96),(R Z6999 u118 118),(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R u113 Z2534 113),Z3496⟩,⟨⟨Z707,Z6123,Z707,Z707⟩,⟨Z1905,(R Z7157 u104 104),Z1905,Z1905⟩,(R u127 Z2840 127),Z3762⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z6412,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2043,(R Z7355 u104 104),Z2043,Z2043⟩,Z3071,(R (R Z4885 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5327 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z6492,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z7571 u104 104),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u116 Z3115 116)⟩,⟨⟨Z275,(R (R Z5569 u42 42) u106 106),Z275,Z275⟩,⟨(R Z1390 u95 95),Z6672,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2382,(R Z7761 u118 118),Z2382,Z2382⟩,(R u127 Z3291 127)⟩,⟨⟨Z512,(R (R Z5843 u42 42) u106 106),Z512,Z512⟩,⟨(R (R Z1759 u97 97) u106 106),Z7048,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,(R u116 (R u113 Z2624 113) 116),Z3633⟩,⟨⟨(R u15 Z731 15),Z6175,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1934,Z7218,Z1934,Z1934⟩,(R u49 Z2932 49),Z3848⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5374 u22 22) u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1291,Z6548,Z1291,Z1291⟩,⟨Z2236,Z7622,Z2236,Z2236⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z317 15),Z5762,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1447,Z6896,Z1447,Z1447⟩,(R u63 (R u15 Z2421 15) 63),Z3325⟩,⟨⟨(R u12 (R Z590 u4 4) 12),Z5938,(R u12 (R Z590 u4 4) 12),(R u12 (R Z590 u4 4) 12)⟩,⟨Z1809,(R Z7100 u104 104),Z1809,Z1809⟩,(R u116 (R Z2697 u84 84) 116),Z3680⟩,⟨⟨(R u79 Z755 79),Z6219,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1972 u104 104),Z7247,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z2989 u42 42),Z3885⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5395 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,Z6584,Z1307,Z1307⟩,⟨Z2285,Z7655,Z2285,Z2285⟩,(R Z3224 u118 118)⟩,⟨⟨(R u88 Z382 88),Z5793,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1499 u95 95),Z6977,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u49 Z2509 49),Z3436⟩,⟨⟨Z682,Z6084,Z682,Z682⟩,⟨(R u116 Z1858 116),(R Z7121 u104 104),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2774,Z3739⟩,⟨⟨(R (R (R Z911 u81 81) u84 84) u86 86),Z6300,(R (R (R Z911 u81 81) u84 84) u86 86),(R (R (R Z911 u81 81) u84 84) u86 86)⟩,⟨Z2031,Z7282,Z2031,Z2031⟩,(R u63 Z3024 63),Z4865⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5417 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1332,(R Z6631 u104 104),Z1332,Z1332⟩,⟨Z2340,(R Z7714 u104 104),Z2340,Z2340⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5819 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7014 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2547 49),Z3521⟩,⟨⟨Z711,Z6131,Z711,Z711⟩,⟨Z1912,(R Z7172 u118 118),Z1912,Z1912⟩,(R u127 Z2849 127),Z3767⟩,⟨⟨(R (R (R u20 (R Z995 u4 4) 20) u24 24) u52 52),(R Z6424 u104 104),(R (R (R u20 (R Z995 u4 4) 20) u24 24) u52 52),(R (R (R u20 (R Z995 u4 4) 20) u24 24) u52 52)⟩,⟨Z2047,(R Z7378 u104 104),Z2047,Z2047⟩,(R Z3093 u52 52),Z4894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5334 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,Z6512,Z1235,Z1235⟩,⟨(R Z2135 u97 97),(R Z7581 u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u63 Z3125 63)⟩,⟨⟨Z288,(R (R Z5610 u42 42) u106 106),Z288,Z288⟩,⟨(R u12 Z1397 12),Z6687,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2389,(R Z7798 u104 104),Z2389,Z2389⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z525 15),(R (R Z5847 u42 42) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1765,(R Z7061 u104 104),Z1765,Z1765⟩,(R u113 Z2635 113),Z3641⟩,⟨⟨(R u15 Z737 15),Z6192,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1938,(R Z7225 u118 118),Z1938,Z1938⟩,(R u113 Z2946 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5379 u22 22) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1295,Z6556,Z1295,Z1295⟩,⟨Z2241,(R Z7636 u104 104),Z2241,Z2241⟩,Z3194⟩,⟨⟨(R u79 Z341 79),(R (R Z5768 u42 42) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1470,Z6911,Z1470,Z1470⟩,(R u127 (R u79 Z2447 79) 127),Z3375⟩,⟨⟨(R u15 Z634 15),Z6036,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1815 u97 97),Z7108,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2706 49),Z3692⟩,⟨⟨(R u15 Z762 15),Z6231,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,Z7252,Z1977,Z1977⟩,Z2995,(R (R Z4791 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u76 76) u84 84),(R (R (R (R Z5399 u22 22) u42 42) u86 86) u106 106),(R (R (R u68 Z188 68) u76 76) u84 84),(R (R (R u68 Z188 68) u76 76) u84 84)⟩,⟨Z1319,(R Z6596 u118 118),Z1319,Z1319⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z7667 u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R Z3229 u118 118)⟩,⟨⟨(R u88 Z393 88),(R (R Z5798 u42 42) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1519,Z6987,Z1519,Z1519⟩,(R u49 Z2515 49),Z3458⟩,⟨⟨Z691,Z6099,Z691,Z691⟩,⟨Z1873,Z7127,Z1873,Z1873⟩,(R Z2778 u22 22),Z3746⟩,⟨⟨(R (R Z915 u81 81) u86 86),(R Z6324 u104 104),(R (R Z915 u81 81) u86 86),(R (R Z915 u81 81) u86 86)⟩,⟨Z2035,Z7320,Z2035,Z2035⟩,(R u127 Z3050 127),Z4872⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5512,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1339,(R Z6639 u104 104),Z1339,Z1339⟩,⟨Z2348,Z7726,Z2348,Z2348⟩,(R u127 Z3254 127)⟩,⟨⟨Z459,Z5823,Z459,Z459⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z7021 u104 104),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,(R u49 Z2551 49),Z3557⟩,⟨⟨Z715,Z6140,Z715,Z715⟩,⟨(R Z1922 u97 97),(R Z7181 u104 104),(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z2859,Z3814⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z6436,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2051,(R Z7416 u104 104),Z2051,Z2051⟩,(R Z3097 u52 52),(R (R Z5108 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5313 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1156 88),Z6460,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2105 u33 33) u42 42),(R Z7446 u104 104),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,(R u116 Z3108 116)⟩,⟨⟨Z244,Z5555,Z244,Z244⟩,⟨Z1366,(R Z6652 u104 104),Z1366,Z1366⟩,⟨(R Z2369 u42 42),(R Z7746 u118 118),(R Z2369 u42 42),(R Z2369 u42 42)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z502,Z5833,Z502,Z502⟩,⟨Z1712,Z7038,Z1712,Z1712⟩,(R u113 Z2576 113),Z3589⟩,⟨⟨Z720,Z6156,Z720,Z720⟩,⟨Z1927,(R Z7195 u104 104),Z1927,Z1927⟩,(R (R Z2885 u24 24) u52 52),Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5343 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1282 u81 81),Z6536,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2217,(R Z7595 u118 118),Z2217,Z2217⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z297 u86 86),(R (R Z5688 u42 42) u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u12 Z1410 12),(R Z6711 u118 118),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R Z2397 u106 106),(R (R Z7825 u104 104) u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u79 Z557 79),Z5863,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1791 u33 33),Z7071,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u116 Z2684 116),Z3651⟩,⟨⟨(R u79 Z744 79),Z6203,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1943,(R Z7231 u104 104),Z1943,Z1943⟩,(R u113 Z2956 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5386 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1300,Z6571,Z1300,Z1300⟩,⟨(R u12 Z2260 12),(R Z7645 u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3200⟩,⟨⟨Z353,Z5775,Z353,Z353⟩,⟨Z1482,(R Z6925 u104 104),Z1482,Z1482⟩,Z2479,Z3399⟩,⟨⟨(R u79 Z657 79),Z6064,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1829,Z7113,Z1829,Z1829⟩,(R u113 Z2738 113),Z3701⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z6264,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2016,Z7264,Z2016,Z2016⟩,(R Z3012 u106 106),(R (R Z4798 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R (R Z5404 u22 22) u86 86),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1325,Z6608,Z1325,Z1325⟩,⟨Z2319,(R Z7680 u118 118),Z2319,Z2319⟩,(R u63 Z3239 63)⟩,⟨⟨(R u1 Z426 1),Z5805,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1530 96),Z6995,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u113 Z2527 113),Z3491⟩,⟨⟨Z704,Z6108,Z704,Z704⟩,⟨Z1899,(R Z7153 u104 104),Z1899,Z1899⟩,(R u63 Z2815 63),Z3759⟩,⟨⟨Z937,Z6404,Z937,Z937⟩,⟨Z2040,Z7334,Z2040,Z2040⟩,(R u127 Z3062 127),Z4880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5323 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1165 88),Z6476,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2121,(R Z7473 u104 104),Z2121,Z2121⟩,(R u116 Z3112 116)⟩,⟨⟨(R Z271 u22 22),Z5563,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1376,(R Z6667 u118 118),Z1376,Z1376⟩,⟨Z2376,(R (R Z7752 u104 104) u118 118),Z2376,Z2376⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5840 u42 42) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1736 u33 33) u42 42),Z7043,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,(R u116 (R u113 Z2621 113) 116),Z3613⟩,⟨⟨(R u15 Z727 15),Z6167,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1931,Z7215,Z1931,Z1931⟩,(R u49 Z2920 49),Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R (R Z5356 u22 22) u42 42) u86 86) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1287 u81 81),(R Z6543 u104 104),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2229,(R Z7613 u104 104),Z2229,Z2229⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z305 15),Z5757,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u96 Z1427 96),Z6890,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7844 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3321⟩,⟨⟨(R u12 (R Z587 u4 4) 12),Z5870,(R u12 (R Z587 u4 4) 12),(R u12 (R Z587 u4 4) 12)⟩,⟨Z1799,Z7096,Z1799,Z1799⟩,(R u116 Z2694 116),Z3665⟩,⟨⟨(R u79 Z750 79),Z6212,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1959,Z7237,Z1959,Z1959⟩,Z2966,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R (R Z5390 u22 22) u42 42) u86 86) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1304,Z6579,Z1304,Z1304⟩,⟨Z2273,Z7651,Z2273,Z2273⟩,Z3215⟩,⟨⟨(R Z377 u24 24),Z5790,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1495 u95 95),Z6970,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R Z2502 u104 104),Z3420⟩,⟨⟨Z669,(R Z6076 u104 104),Z669,Z669⟩,⟨(R u116 Z1852 116),Z7118,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u113 Z2745 113),Z3729⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z6276,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z2027 u104 104),(R (R Z7276 u104 104) u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R Z3016 u106 106),Z4862⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5413 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1329,(R Z6623 u118 118),Z1329,Z1329⟩,⟨Z2331,Z7692,Z2331,Z2331⟩,(R u63 Z3245 63)⟩,⟨⟨(R u65 Z440 65),Z5814,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1539 96),Z7000,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3512⟩,⟨⟨Z708,Z6124,Z708,Z708⟩,⟨Z1906,Z7162,Z1906,Z1906⟩,(R u127 Z2841 127),Z3763⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z6416,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2044,Z7357,Z2044,Z2044⟩,Z3075,(R (R Z4886 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5330 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z6495,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R (R Z2131 u97 97) u106 106),Z7573,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u116 Z3117 116)⟩,⟨⟨Z282,(R (R Z5571 u42 42) u106 106),Z282,Z282⟩,⟨(R Z1392 u95 95),Z6676,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2383,Z7762,Z2383,Z2383⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5844 u42 42) u106 106),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R Z1761 u97 97),Z7052,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2632 113),Z3635⟩,⟨⟨(R u15 Z732 15),Z6176,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1935,(R Z7220 u104 104),Z1935,Z1935⟩,Z2935,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5375 u22 22) u42 42) u86 86) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1292,Z6551,Z1292,Z1292⟩,⟨Z2237,Z7626,Z2237,Z2237⟩,Z3175⟩,⟨⟨(R u79 Z331 79),Z5763,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1452,Z6900,Z1452,Z1452⟩,(R u127 (R u79 Z2437 79) 127),Z3326⟩,⟨⟨(R u12 (R Z591 u4 4) 12),Z6031,(R u12 (R Z591 u4 4) 12),(R u12 (R Z591 u4 4) 12)⟩,⟨(R Z1812 u97 97),Z7102,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u116 (R Z2698 u84 84) 116),Z3689⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z6220,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R Z1973 u104 104) u118 118),Z7248,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R Z2990 u42 42),Z4764⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5396 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1308,Z6587,Z1308,Z1308⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z7660 u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R Z3225 u118 118)⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z5794,(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1500,(R Z6980 u118 118),Z1500,Z1500⟩,(R u49 Z2510 49),Z3437⟩,⟨⟨Z688,Z6088,Z688,Z688⟩,⟨(R u116 (R u68 Z1860 68) 116),Z7122,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R Z2775 u22 22),Z3741⟩,⟨⟨(R (R (R Z912 u81 81) u84 84) u86 86),Z6311,(R (R (R Z912 u81 81) u84 84) u86 86),(R (R (R Z912 u81 81) u84 84) u86 86)⟩,⟨Z2032,(R Z7285 u118 118),Z2032,Z2032⟩,(R u63 Z3025 63),Z4868⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5422,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1333,(R Z6632 u104 104),Z1333,Z1333⟩,⟨Z2344,(R (R Z7716 u104 104) u118 118),Z2344,Z2344⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5820 u42 42) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7017 u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2548 49),Z3525⟩,⟨⟨Z712,Z6132,Z712,Z712⟩,⟨(R Z1918 u97 97),Z7175,(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u127 Z2850 127),Z3774⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z6428,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2048,(R (R Z7381 u104 104) u118 118),Z2048,Z2048⟩,Z3094,Z4898⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5336 u22 22) u86 86),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1241,Z6516,Z1241,Z1241⟩,⟨Z2189,Z7583,Z2189,Z2189⟩,(R u63 Z3127 63)⟩,⟨⟨Z291,(R (R Z5633 u42 42) u106 106),Z291,Z291⟩,⟨(R u20 (R u12 Z1402 12) 20),Z6688,(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2390,(R (R Z7801 u104 104) u118 118),Z2390,Z2390⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5848 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1786 u33 33),Z7063,(R Z1786 u33 33),(R Z1786 u33 33)⟩,(R u113 Z2636 113),Z3642⟩,⟨⟨(R u15 Z739 15),Z6195,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1939,Z7226,Z1939,Z1939⟩,(R u113 Z2947 113),Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5380 u22 22) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1296,(R Z6563 u118 118),Z1296,Z1296⟩,⟨Z2242,Z7638,Z2242,Z2242⟩,Z3195⟩,⟨⟨(R u79 Z343 79),(R (R Z5769 u42 42) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1471,Z6912,Z1471,Z1471⟩,Z2454,Z3378⟩,⟨⟨(R u79 Z645 79),Z6040,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1818,Z7109,Z1818,Z1818⟩,(R u49 Z2707 49),Z3694⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z6232,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1978,(R Z7255 u118 118),Z1978,Z1978⟩,Z3002,(R (R (R (R Z4792 u22 22) u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),(R (R (R (R Z5400 u22 22) u42 42) u86 86) u106 106),(R (R u68 Z189 68) u76 76),(R (R u68 Z189 68) u76 76)⟩,⟨Z1320,Z6599,Z1320,Z1320⟩,⟨Z2295,(R Z7668 u104 104),Z2295,Z2295⟩,(R u63 Z3233 63)⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R (R Z5799 u42 42) u106 106),(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨(R (R Z1522 u22 22) u32 32),(R Z6990 u118 118),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,(R u49 Z2518 49),Z3460⟩,⟨⟨Z694,Z6100,Z694,Z694⟩,⟨(R Z1892 u33 33),(R Z7130 u104 104),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R Z2779 u22 22),Z3747⟩,⟨⟨Z917,Z6328,Z917,Z917⟩,⟨Z2036,(R Z7325 u104 104),Z2036,Z2036⟩,(R u127 Z3051 127),Z4873⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5514 u42 42) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1340,(R Z6640 u104 104),Z1340,Z1340⟩,⟨Z2351,(R Z7734 u104 104),Z2351,Z2351⟩,(R u127 Z3255 127)⟩,⟨⟨(R u12 Z460 12),Z5824,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z7027,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,(R u116 (R u113 Z2569 113) 116),Z3559⟩,⟨⟨Z716,(R Z6143 u104 104),Z716,Z716⟩,⟨(R Z1923 u97 97),Z7182,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2862,Z3816⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z6444 u118 118),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2052,Z7422,Z2052,Z2052⟩,(R u116 Z3099 116),(R (R Z5150 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5317 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1158 88),Z6464,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2107 u33 33) u42 42),Z7447,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,Z3109⟩,⟨⟨Z247,Z5556,Z247,Z247⟩,⟨Z1369,Z6655,Z1369,Z1369⟩,⟨(R Z2370 u42 42),(R Z7748 u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z506 u76 76),Z5835,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1733 u33 33) u42 42),Z7040,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,(R u113 Z2577 113),Z3595⟩,⟨⟨Z721,(R Z6163 u118 118),Z721,Z721⟩,⟨Z1928,Z7196,Z1928,Z1928⟩,(R u116 (R u88 Z2892 88) 116),Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5345 u22 22) u42 42) u86 86) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1283 u81 81),Z6539,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2219,Z7596,Z2219,Z2219⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z298 u86 86),Z5753,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R Z6712 u118 118),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2398,(R (R Z7828 u104 104) u118 118),Z2398,Z2398⟩,Z3317⟩,⟨⟨(R Z562 u76 76),Z5864,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1796,(R Z7075 u104 104),Z1796,Z1796⟩,(R u116 Z2685 116),Z3654⟩,⟨⟨(R u79 Z746 79),Z6204,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1944,Z7232,Z1944,Z1944⟩,(R u113 Z2958 113),Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5387 u22 22) u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1301,Z6572,Z1301,Z1301⟩,⟨(R u12 Z2261 12),Z7646,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3201⟩,⟨⟨Z357,Z5779,Z357,Z357⟩,⟨Z1483,(R Z6930 u118 118),Z1483,Z1483⟩,Z2492,Z3405⟩,⟨⟨(R u79 Z658 79),Z6067,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1844 u4 4) u52 52),Z7114,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,(R u113 Z2739 113),Z3703⟩,⟨⟨(R u79 Z788 79),(R Z6267 u104 104),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2019,Z7267,Z2019,Z2019⟩,Z3013,Z4817⟩⟩,⟨⟨⟨Z194,(R (R Z5410 u22 22) u86 86),Z194,Z194⟩,⟨Z1326,Z6611,Z1326,Z1326⟩,⟨Z2326,Z7681,Z2326,Z2326⟩,(R u63 Z3241 63)⟩,⟨⟨Z429,Z5807,Z429,Z429⟩,⟨Z1533,Z6996,Z1533,Z1533⟩,(R u113 Z2530 113),Z3493⟩,⟨⟨Z705,Z6112,Z705,Z705⟩,⟨Z1900,(R Z7154 u104 104),Z1900,Z1900⟩,(R u63 Z2824 63),Z3760⟩,⟨⟨Z960,Z6408,Z960,Z960⟩,⟨Z2041,Z7337,Z2041,Z2041⟩,(R u127 Z3063 127),(R (R Z4883 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5325 u22 22) u86 86),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1171,Z6480,Z1171,Z1171⟩,⟨Z2122,Z7568,Z2122,Z2122⟩,Z3113⟩,⟨⟨(R Z272 u22 22),(R (R Z5566 u42 42) u106 106),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1388 u95 95),(R Z6668 u118 118),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2377,(R Z7753 u104 104),Z2377,Z2377⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z510 u106 106),(R (R Z5841 u42 42) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1737 u33 33) u42 42),Z7044,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R u116 (R u113 Z2622 113) 116),Z3620⟩,⟨⟨(R u15 Z728 15),Z6168,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1932,Z7216,Z1932,Z1932⟩,(R u49 Z2921 49),Z3842⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5361 u22 22) u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1288,(R Z6544 u104 104),Z1288,Z1288⟩,⟨Z2230,(R (R Z7616 u104 104) u118 118),Z2230,Z2230⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z308 15),Z5758,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u96 Z1433 96),Z6891,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7845,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3323⟩,⟨⟨(R u12 Z588 12),Z5872,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1800,Z7097,Z1800,Z1800⟩,(R u116 (R Z2695 u84 84) 116),Z3666⟩,⟨⟨(R u79 Z751 79),Z6215,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1968,(R Z7241 u104 104),Z1968,Z1968⟩,(R Z2986 u42 42),Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5393 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1305,Z6580,Z1305,Z1305⟩,⟨Z2274,(R Z7653 u104 104),Z2274,Z2274⟩,Z3219⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z5791,(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨(R Z1496 u95 95),Z6972,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R Z2504 u104 104),Z3433⟩,⟨⟨Z671,Z6079,Z671,Z671⟩,⟨(R u68 Z1853 68),Z7119,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2750 u118 118),Z3735⟩,⟨⟨Z864,Z6280,Z864,Z864⟩,⟨(R Z2028 u104 104),(R Z7277 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R Z3017 u106 106),Z4863⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5414 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1330,(R Z6624 u118 118),Z1330,Z1330⟩,⟨Z2338,(R Z7695 u118 118),Z2338,Z2338⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z5817 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1542 96),(R Z7002 u104 104),(R u96 Z1542 96),(R u96 Z1542 96)⟩,Z2541,Z3515⟩,⟨⟨Z709,Z6127,Z709,Z709⟩,⟨Z1907,Z7163,Z1907,Z1907⟩,(R u127 Z2846 127),Z3764⟩,⟨⟨(R Z969 u81 81),Z6420,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2045,(R Z7360 u118 118),Z2045,Z2045⟩,Z3084,(R (R Z4887 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5331 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z6496,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7576 u118 118),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3120⟩,⟨⟨Z284,Z5573,Z284,Z284⟩,⟨(R Z1393 u95 95),(R Z6683 u118 118),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2384,(R Z7764 u118 118),Z2384,Z2384⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5845 u42 42) u106 106),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z1762 u97 97) u106 106),Z7056,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R u113 Z2633 113),Z3637⟩,⟨⟨(R u15 Z734 15),Z6184,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1936,Z7221,Z1936,Z1936⟩,(R u113 Z2940 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5377 u22 22) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1293,Z6552,Z1293,Z1293⟩,⟨Z2238,Z7629,Z2238,Z2238⟩,Z3177⟩,⟨⟨(R u79 Z335 79),Z5764,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1456,Z6907,Z1456,Z1456⟩,(R u127 (R u79 Z2443 79) 127),Z3327⟩,⟨⟨(R u15 Z621 15),Z6032,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1813 u97 97),Z7106,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u116 (R Z2699 u84 84) 116),Z3690⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z6227 u118 118),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z7250 u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R Z2991 u42 42),(R (R Z4789 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R (R Z5397 u22 22) u42 42) u86 86) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1317,Z6588,Z1317,Z1317⟩,⟨(R (R Z2291 u76 76) u106 106),Z7662,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R Z3227 u118 118)⟩,⟨⟨(R u68 Z390 68),(R (R Z5796 u42 42) u106 106),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1506,Z6982,Z1506,Z1506⟩,(R u49 Z2511 49),Z3452⟩,⟨⟨Z689,(R Z6095 u118 118),Z689,Z689⟩,⟨(R u116 (R u68 Z1864 68) 116),Z7123,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,(R Z2776 u22 22),Z3742⟩,⟨⟨(R (R (R Z913 u81 81) u84 84) u86 86),Z6312,(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨Z2033,Z7286,Z2033,Z2033⟩,(R u127 Z3045 127),(R (R Z4869 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5466 u42 42) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1334,(R Z6635 u104 104),Z1334,Z1334⟩,⟨Z2345,(R Z7717 u104 104),Z2345,Z2345⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5821 u42 42) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7018 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2549 49),Z3536⟩,⟨⟨Z713,Z6135,Z713,Z713⟩,⟨(R Z1919 u97 97),Z7176,(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u127 Z2852 127),Z3810⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z6431,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2049,(R Z7382 u104 104),Z2049,Z2049⟩,(R Z3095 u52 52),(R (R Z5074 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5337 u22 22) u86 86),Z35,Z35⟩,⟨(R Z1259 u17 17),(R Z6527 u118 118),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2191,Z7587,Z2191,Z2191⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z294 u86 86),(R (R Z5634 u42 42) u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u20 Z1403 20),(R Z6695 u118 118),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2394,(R Z7818 u104 104),Z2394,Z2394⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z5850 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1787 u33 33),Z7067,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u116 Z2678 116),Z3644⟩,⟨⟨(R u15 Z741 15),Z6196,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1940,Z7227,Z1940,Z1940⟩,(R u113 Z2952 113),Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5382 u22 22) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1297,(R Z6564 u118 118),Z1297,Z1297⟩,⟨(R u12 Z2249 12),Z7642,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3196⟩,⟨⟨(R u79 Z344 79),(R (R Z5770 u42 42) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1478,(R Z6915 u118 118),Z1478,Z1478⟩,Z2471,Z3380⟩,⟨⟨(R u79 Z646 79),Z6052,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1819,Z7110,Z1819,Z1819⟩,(R u49 Z2712 49),Z3696⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z6236,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1983,Z7256,Z1983,Z1983⟩,Z3004,(R (R Z4795 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),(R (R (R (R Z5401 u22 22) u42 42) u86 86) u106 106),(R (R u68 Z190 68) u84 84),(R (R u68 Z190 68) u84 84)⟩,⟨Z1322,Z6600,Z1322,Z1322⟩,⟨Z2300,(R Z7669 u104 104),Z2300,Z2300⟩,(R u63 Z3234 63)⟩,⟨⟨Z406,(R (R Z5800 u42 42) u106 106),Z406,Z406⟩,⟨(R (R Z1526 u22 22) u32 32),Z6992,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3465⟩,⟨⟨Z695,Z6103,Z695,Z695⟩,⟨(R Z1893 u33 33),Z7136,(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R u63 Z2808 63),Z3749⟩,⟨⟨(R u20 Z922 20),Z6332,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2037,(R Z7330 u118 118),Z2037,Z2037⟩,(R u127 Z3056 127),Z4877⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5542,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,(R (R Z6647 u104 104) u118 118),Z1341,Z1341⟩,⟨Z2358,Z7736,Z2358,Z2358⟩,(R u127 Z3257 127)⟩,⟨⟨(R u12 Z470 12),Z5828,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z7029 u118 118),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,(R u116 (R u113 Z2570 113) 116),Z3560⟩,⟨⟨Z717,(R Z6144 u104 104),Z717,Z717⟩,⟨Z1924,Z7183,Z1924,Z1924⟩,Z2873,Z3817⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z6448,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2083,Z7424,Z2083,Z2083⟩,Z3101,(R (R Z5165 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5318 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1159 88),(R Z6467 u104 104),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2108 u33 33) u42 42),Z7448,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,Z3110⟩,⟨⟨Z258,(R (R Z5559 u42 42) u106 106),Z258,Z258⟩,⟨Z1370,Z6656,Z1370,Z1370⟩,⟨Z2372,(R Z7749 u104 104),Z2372,Z2372⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5838 u42 42) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1734 u33 33) u42 42),Z7041,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,Z2594,Z3596⟩,⟨⟨Z722,(R Z6164 u118 118),Z722,Z722⟩,⟨Z1929,Z7197,Z1929,Z1929⟩,(R u116 (R u88 Z2903 88) 116),Z3831⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5348 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1285 u81 81),Z6540,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2223,Z7604,Z2223,Z2223⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z299 u86 86),(R (R Z5754 u42 42) u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u96 Z1421 96),Z6884,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2400 u106 106),(R Z7829 u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3318⟩,⟨⟨(R u12 Z569 12),Z5865,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1797,Z7081,Z1797,Z1797⟩,(R u116 Z2687 116),Z3661⟩,⟨⟨(R u79 Z747 79),(R Z6207 u104 104),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1955,Z7233,Z1955,Z1955⟩,Z2961,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5388 u22 22) u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1302,(R Z6575 u104 104),Z1302,Z1302⟩,⟨(R u12 Z2262 12),Z7647,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3209⟩,⟨⟨Z368,Z5783,Z368,Z368⟩,⟨Z1490,Z6961,Z1490,Z1490⟩,Z2493,Z3412⟩,⟨⟨(R u79 Z659 79),Z6068,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1846,(R Z7116 u118 118),Z1846,Z1846⟩,(R u113 Z2743 113),Z3704⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z6268 u104 104),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z2024 u104 104),(R Z7272 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R Z3014 u106 106),Z4859⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5411 u22 22) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,Z6612,Z1327,Z1327⟩,⟨Z2329,(R Z7687 u118 118),Z2329,Z2329⟩,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z434 65),Z5811,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1536,Z6997,Z1536,Z1536⟩,(R u113 Z2531 113),Z3495⟩,⟨⟨Z706,Z6120,Z706,Z706⟩,⟨Z1901,(R (R Z7156 u104 104) u118 118),Z1901,Z1901⟩,(R u127 Z2834 127),Z3761⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z6411,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2042,Z7338,Z2042,Z2042⟩,Z3068,(R (R Z4884 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5326 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1181 u95 95),(R Z6488 u118 118),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2125,Z7569,Z2125,Z2125⟩,(R u116 Z3114 116)⟩,⟨⟨(R Z273 u22 22),(R (R Z5568 u42 42) u106 106),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1389 u95 95),Z6671,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2378,Z7754,Z2378,Z2378⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5842 u42 42) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1751,(R Z7046 u104 104),Z1751,Z1751⟩,(R u116 (R u113 Z2623 113) 116),Z3632⟩,⟨⟨(R u15 Z730 15),Z6172,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1933,Z7217,Z1933,Z1933⟩,(R u49 Z2930 49),Z3847⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5373 u22 22) u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1290,Z6547,Z1290,Z1290⟩,⟨Z2235,(R Z7617 u104 104),Z2235,Z2235⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5761 u42 42) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z6894 u104 104),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R u63 (R u15 Z2420 15) 63),Z3324⟩,⟨⟨(R u12 (R Z589 u4 4) 12),Z5918,(R u12 (R Z589 u4 4) 12),(R u12 (R Z589 u4 4) 12)⟩,⟨Z1808,Z7098,Z1808,Z1808⟩,(R u116 (R Z2696 u84 84) 116),Z3670⟩,⟨⟨(R u79 Z753 79),Z6216,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1971 u104 104) u118 118),Z7243,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z2987,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5394 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1306,Z6583,Z1306,Z1306⟩,⟨Z2276,Z7654,Z2276,Z2276⟩,Z3222⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z5792,(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨(R Z1497 u95 95),(R Z6975 u104 104),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R Z2505 u104 104),Z3434⟩,⟨⟨Z676,Z6080,Z676,Z676⟩,⟨(R u116 (R u68 Z1854 68) 116),Z7120,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,Z2767,Z3737⟩,⟨⟨(R (R Z889 u17 17) u22 22),Z6292,(R (R Z889 u17 17) u22 22),(R (R Z889 u17 17) u22 22)⟩,⟨Z2029,Z7278,Z2029,Z2029⟩,(R u63 Z3023 63),Z4864⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5415 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1331,Z6628,Z1331,Z1331⟩,⟨Z2339,(R Z7713 u104 104),Z2339,Z2339⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5818 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1551 u86 86),(R Z7009 u104 104),(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R u49 Z2546 49),Z3517⟩,⟨⟨Z710,Z6128,Z710,Z710⟩,⟨Z1911,Z7166,Z1911,Z1911⟩,(R u127 Z2847 127),Z3765⟩,⟨⟨(R u20 Z972 20),(R Z6423 u104 104),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2046,Z7361,Z2046,Z2046⟩,Z3087,Z4890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5333 u22 22) u42 42) u86 86) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z6507 u104 104),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R Z2134 u97 97) u106 106),Z7577,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3124⟩,⟨⟨Z286,Z5581,Z286,Z286⟩,⟨Z1394,(R Z6684 u118 118),Z1394,Z1394⟩,⟨Z2388,(R Z7768 u118 118),Z2388,Z2388⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5846 u42 42) u106 106),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1763 u97 97) u106 106),Z7057,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,(R u113 Z2634 113),Z3639⟩,⟨⟨(R u15 Z735 15),Z6188,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1937,Z7222,Z1937,Z1937⟩,(R u113 Z2943 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5378 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1294,Z6555,Z1294,Z1294⟩,⟨Z2240,(R Z7632 u118 118),Z2240,Z2240⟩,Z3188⟩,⟨⟨(R u79 Z340 79),Z5765,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1465,(R Z6910 u104 104),Z1465,Z1465⟩,(R u127 (R u79 Z2446 79) 127),Z3372⟩,⟨⟨(R u15 Z622 15),Z6035,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1814 u97 97),Z7107,(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2700,Z3691⟩,⟨⟨(R u15 Z760 15),(R Z6228 u118 118),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1976 u104 104) u118 118),Z7251,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z2992,(R (R Z4790 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 Z180 68),(R (R (R (R Z5398 u22 22) u42 42) u86 86) u106 106),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1318,(R Z6595 u118 118),Z1318,Z1318⟩,⟨(R Z2293 u76 76),(R Z7665 u118 118),(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R Z3228 u118 118)⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R (R Z5797 u42 42) u106 106),(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1510,(R Z6985 u104 104),Z1510,Z1510⟩,(R u49 Z2514 49),Z3456⟩,⟨⟨Z690,(R Z6096 u118 118),Z690,Z690⟩,⟨Z1871,(R Z7126 u118 118),Z1871,Z1871⟩,(R Z2777 u22 22),Z3745⟩,⟨⟨(R (R Z914 u81 81) u84 84),(R Z6323 u104 104),(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨Z2034,(R Z7292 u118 118),Z2034,Z2034⟩,(R u127 Z3049 127),Z4870⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5511,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1338,(R Z6636 u104 104),Z1338,Z1338⟩,⟨Z2347,Z7723,Z2347,Z2347⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5822 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z7020 u104 104) u118 118),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,(R u49 Z2550 49),Z3553⟩,⟨⟨Z714,Z6136,Z714,Z714⟩,⟨(R Z1920 u97 97),Z7179,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2855,Z3813⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z6432,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2050,(R Z7390 u118 118),Z2050,Z2050⟩,(R Z3096 u52 52),(R (R (R (R Z5081 u22 22) u42 42) u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5338 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1260 u17 17),Z6532,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2197,(R Z7590 u104 104),Z2197,Z2197⟩,(R u63 Z3140 63)⟩,⟨⟨Z295,(R (R Z5636 u42 42) u106 106),Z295,Z295⟩,⟨(R u12 Z1404 12),(R Z6696 u118 118),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2395 u106 106),(R (R Z7821 u104 104) u118 118),(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z555 79),Z5853,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1788 u33 33),Z7069,(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R u116 Z2679 116),Z3645⟩,⟨⟨(R u79 Z742 79),Z6199,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1941,Z7228,Z1941,Z1941⟩,(R u113 Z2953 113),Z3866⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5383 u22 22) u42 42) u86 86) u106 106),Z88,Z88⟩,⟨Z1298,Z6567,Z1298,Z1298⟩,⟨(R u12 Z2251 12),Z7643,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3197⟩,⟨⟨(R u79 Z346 79),(R (R Z5771 u42 42) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1479,Z6919,Z1479,Z1479⟩,Z2477,Z3392⟩,⟨⟨(R u79 Z647 79),Z6056,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1820,(R Z7111 u104 104),Z1820,Z1820⟩,(R u49 Z2717 49),Z3697⟩,⟨⟨(R u15 Z767 15),Z6255,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2002,(R Z7258 u104 104),Z2002,Z2002⟩,Z3006,(R (R Z4796 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u84 84),(R (R (R (R Z5402 u22 22) u42 42) u86 86) u106 106),(R (R (R u68 Z191 68) u76 76) u84 84),(R (R (R u68 Z191 68) u76 76) u84 84)⟩,⟨Z1323,(R Z6603 u104 104),Z1323,Z1323⟩,⟨Z2316,(R (R Z7671 u104 104) u118 118),Z2316,Z2316⟩,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z5801 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1527 96),Z6993,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u113 Z2525 113),Z3467⟩,⟨⟨Z702,Z6104,Z702,Z702⟩,⟨(R Z1894 u33 33),Z7144,(R Z1894 u33 33),(R Z1894 u33 33)⟩,(R u63 Z2811 63),Z3756⟩,⟨⟨(R u20 Z925 20),Z6336,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z2038,Z7331,Z2038,Z2038⟩,(R u127 Z3057 127),Z4878⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5544 u42 42) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1343,(R (R Z6648 u104 104) u118 118),Z1343,Z1343⟩,⟨Z2362,(R Z7741 u104 104),Z2362,Z2362⟩,(R u127 Z3258 127)⟩,⟨⟨(R u12 Z471 12),Z5830,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z7032 u118 118),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,(R u116 (R u113 Z2571 113) 116),Z3572⟩,⟨⟨Z718,Z6147,Z718,Z718⟩,⟨Z1925,Z7187,Z1925,Z1925⟩,(R (R Z2882 u24 24) u52 52),Z3823⟩,⟨⟨Z1129,Z6452,Z1129,Z1129⟩,⟨Z2096,(R Z7427 u104 104),Z2096,Z2096⟩,(R u116 Z3105 116),(R (R Z5173 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20488 ok20488)
