import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s15499 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 801731999512805414) (lf 90117) (lf 90117)) (node (lf 63225878470707) (lf 134156257230956) (lf 63225878470707) (lf 63225878470707)) (lf 7047274567) (lf 109964249628744)) (node (node (lf 9597722763) (lf 90169349013516) (lf 9597722763) (lf 9597722763)) (lf 93696104730989123407855638) (lf 66527500640313) (lf 79172354015248)) (node (node (lf 1482901) (lf 8560036937906308562980) (lf 1482901) (lf 1482901)) (lf 47833655336967) (lf 3359035) (lf 98963563118632)) (node (node (lf 30239724216359) (lf 111062083518506) (lf 30239724216359) (lf 30239724216359)) (lf 12470404365078690807826) (lf 3506557) (lf 102259682181178))) (node (node (node (lf 1597579) (lf 6051162634893771505672) (lf 1597579) (lf 1597579)) (lf 64325255864371) (lf 108807751488355205487591464) (lf 117660831383638)) (node (node (lf 9731940491) (lf 111060070252556) (lf 9731940491) (lf 9731940491)) (lf 66524279136297) (lf 3260675) (lf 7516520476)) (node (node (lf 101165137297544) (lf 7453313358275015016484) (lf 101165137297544) (lf 101165137297544)) (lf 5973286983) (lf 3244363) (lf 109956263641128)) (node (node (lf 57727112241161) (lf 11946098738) (lf 57727112241161) (lf 57727112241161)) (lf 118211594469526) (lf 95668450738204) (lf 117653516156992))) (node (node (node (lf 738671712145571973) (lf 6272640657369000624136) (lf 738671712145571973) (lf 738671712145571973)) (lf 64324987297813) (lf 68727060930637) (lf 837748699420753936)) (node (node (lf 1140957193) (lf 6272640663966070390804) (lf 1140957193) (lf 1140957193)) (lf 103366643826842) (lf 3522845) (lf 927843783054671900)) (node (node (lf 10478020867438799962124) (lf 8707908128071660404772) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 99740291233317385855918146) (lf 3514795) (lf 837768491032854580)) (node (node (lf 12550758539) (lf 134152767569976) (lf 12550758539) (lf 12550758539)) (lf 942187) (lf 10939482152) (lf 927851480441536584))) (node (node (node (lf 1122313) (lf 108860778528776) (lf 1122313) (lf 1122313)) (lf 101716973625493) (lf 2007157) (lf 819734305072136208)) (node (node (lf 14161207443) (lf 103364025614356) (lf 14161207443) (lf 14161207443)) (lf 532543) (lf 3309867) (lf 117653516156956)) (node (node (lf 319523) (lf 9002857875967457067046) (lf 319523) (lf 319523)) (lf 5302231113) (lf 3178869) (lf 98964368621620)) (node (node (lf 15906349221) (lf 127556637229126) (lf 15906349221) (lf 15906349221)) (lf 1597603) (lf 837769597188259894) (lf 8053981260)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11946156082) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 133602945179827) (lf 15638257831) (lf 109964249923656)) (node (node (lf 11476787339) (lf 6567788564747913576460) (lf 11476787339) (lf 11476787339)) (lf 100617327796375) (lf 8389615707) (lf 927820696129224720)) (node (node (lf 1237127) (lf 6789167521225479897124) (lf 1237127) (lf 1237127)) (lf 118211393167559) (lf 3408193) (lf 900819985864507432)) (node (node (lf 88859811120685952419553314) (lf 134151828045866) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 16309215443) (lf 3441023) (lf 900822185156345914))) (node (node (node (lf 872488965) (lf 6567707497755597504520) (lf 872488965) (lf 872488965)) (lf 29140480991253) (lf 128108541542600) (lf 10939760760)) (node (node (lf 3154255887) (lf 129751768203276) (lf 3154255887) (lf 3154255887)) (lf 66524816023593) (lf 3293449) (lf 837768490630152220)) (node (node (lf 12349243528) (lf 103365099356196) (lf 12349243528) (lf 12349243528)) (lf 57729259986953) (lf 3162451) (lf 109959484866600)) (node (node (lf 57728185999369) (lf 103366441533496) (lf 57728185999369) (lf 57728185999369)) (lf 66526426882121) (lf 109964249595932) (lf 8322121792))) (node (node (node (lf 2617319431) (lf 747672310840082440) (lf 2617319431) (lf 2617319431)) (lf 101716973740197) (lf 15906717924) (lf 963849490866176016)) (node (node (lf 9731940489) (lf 9002758786880050085908) (lf 9731940489) (lf 9731940489)) (lf 35738222026805) (lf 3178789) (lf 109955995140124)) (node (node (lf 221207) (lf 8560054953404329705510) (lf 221207) (lf 221207)) (lf 128656485138570) (lf 3178857) (lf 98963563216948)) (node (node (lf 1400997) (lf 108864268189756) (lf 1400997) (lf 1400997)) (lf 1990885) (lf 837765199141748782) (lf 109958679707720))) (node (node (node (lf 9740205152082650513412) (lf 129751499767816) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 134702859460773) (lf 13724936103172250681444) (lf 79169937997840)) (node (node (lf 7748434236364146507923) (lf 111060607123476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11806208975238779568160) (lf 3457327) (lf 8322121756)) (node (node (lf 1368227) (lf 129753513033766) (lf 1368227) (lf 1368227)) (lf 5302198289) (lf 3342709) (lf 98964100481076)) (node (node (lf 25841409253391) (lf 13556711498) (lf 25841409253391) (lf 25841409253391)) (lf 7852597349) (lf 100066497790006) (lf 113258019897422)))) (node (node (node (node (lf 1335429) (lf 13556768842) (lf 1335429) (lf 1335429)) (lf 6863008549520194945170) (lf 66527500754985) (lf 117660831105100)) (node (node (lf 13624500363) (lf 93467883945996) (lf 13624500363) (lf 13624500363)) (lf 101167352037526) (lf 1711436586065756220) (lf 79172891181072)) (node (node (lf 14429642899) (lf 6789203550022498926628) (lf 14429642899) (lf 14429642899)) (lf 118210990497927) (lf 3522881) (lf 102258876825640)) (node (node (lf 819750800901554310) (lf 101167015591986) (lf 819750800901554310) (lf 819750800901554310)) (lf 1728661) (lf 95668450910254) (lf 102262903799866))) (node (node (node (lf 2483134469) (lf 6567779555349635563528) (lf 2483134469) (lf 2483134469)) (lf 33538930286613) (lf 7315742795) (lf 819734300642738192)) (node (node (lf 13892722831) (lf 6272631656766815633428) (lf 13892722831) (lf 13892722831)) (lf 33539064487979) (lf 3293453) (lf 98963563118620)) (node (node (lf 6107144219) (lf 108862657576996) (lf 6107144219) (lf 6107144219)) (lf 57730333745161) (lf 3178841) (lf 113257214492712)) (node (node (lf 10920940896786378424328) (lf 8560136028093227171896) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 12765696389844702937114) (lf 10939760668) (lf 117653784674368))) (node (node (node (lf 11208302727) (lf 8560054936911655288840) (lf 11208302727) (lf 11208302727)) (lf 103915996995733) (lf 7584211053) (lf 79173159026704)) (node (node (lf 5570207763) (lf 6936777493816350752788) (lf 5570207763) (lf 5570207763)) (lf 68723570860085) (lf 3309861) (lf 8053587996)) (node (node (lf 1269903) (lf 8560090982201348735014) (lf 1269903) (lf 1269903)) (lf 7315496973) (lf 3342697) (lf 7600959377255090946100)) (node (node (lf 15906201765) (lf 127555966140476) (lf 15906201765) (lf 15906201765)) (lf 1990887) (lf 95668451278894) (lf 109959485194312))) (node (node (node (lf 9731907717) (lf 6051198665889813790732) (lf 9731907717) (lf 9731907717)) (lf 9002857885867424759972) (lf 16443662517) (lf 900799095412162576)) (node (node (lf 1243022085866012676) (lf 129752305074196) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 1597507) (lf 3277107) (lf 117653784674332)) (node (node (lf 10773132748219717271556) (lf 9003074048749571244070) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 7583932433) (lf 3424633) (lf 100060658925622)) (node (node (lf 11745452175) (lf 14093582418) (lf 11745452175) (lf 11745452175)) (lf 7852564517) (lf 102265521111098) (lf 117655797973078)))) (node (node (node (node (lf 1335431) (lf 15838576735) (lf 1335431) (lf 1335431)) (lf 1482805) (lf 66527500509225) (lf 13087211596)) (node (node (lf 9887797105876965343236) (lf 8560117989505461846028) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 31339772813353) (lf 14093861976347205419070) (lf 102258474024988)) (node (node (lf 10134659209) (lf 9002812838871671652388) (lf 10134659209) (lf 10134659209)) (lf 8486430125394151096454) (lf 3227975) (lf 5100797992)) (node (node (lf 22542605918217) (lf 8560136024794692288562) (lf 22542605918217) (lf 22542605918217)) (lf 65426915254355) (lf 107212048007184) (lf 109958679560256))) (node (node (node (lf 11074084997) (lf 738665111585325064) (lf 11074084997) (lf 11074084997)) (lf 64325255864341) (lf 15906726091) (lf 927820693310242832)) (node (node (lf 13892706439) (lf 90169885884436) (lf 13892706439) (lf 13892706439)) (lf 103916399648923) (lf 3277077) (lf 100063611633692)) (node (node (lf 18143888187405) (lf 129753378816036) (lf 18143888187405) (lf 18143888187405)) (lf 127556839325832) (lf 3342681) (lf 8322416680)) (node (node (lf 10994736874783047434250) (lf 111063023042616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 843877) (lf 109962102112296) (lf 109957203198024))) (node (node (node (lf 11208417415) (lf 101164197019656) (lf 11208417415) (lf 11208417415)) (lf 134702322573461) (lf 7852679219) (lf 7600869285471334072336)) (node (node (lf 10403094675) (lf 6936804515414115024916) (lf 10403094675) (lf 10403094675)) (lf 68723839311901) (lf 3457321) (lf 109958679560220)) (node (node (lf 4362346525) (lf 101166210285606) (lf 4362346525) (lf 4362346525)) (lf 113813011087502) (lf 3342701) (lf 963869282075770932)) (node (node (lf 1941669) (lf 1098981670956761148) (lf 1941669) (lf 1941669)) (lf 1925315) (lf 900827139937992756) (lf 113258019799116))) (node (node (node (lf 1138699) (lf 81373255860236) (lf 1138699) (lf 1138699)) (lf 9002857885867424645268) (lf 8121147447) (lf 900799098633388048)) (node (node (lf 1220755) (lf 6789149506826970382372) (lf 1220755) (lf 1220755)) (lf 1630403) (lf 3359031) (lf 819754091852234792)) (node (node (lf 10773348927598900822020) (lf 7453313361573549899818) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1728595) (lf 3219847) (lf 100063611813942)) (node (node (lf 1425552) (lf 15838576728) (lf 1425552) (lf 1425552)) (lf 16443613413) (lf 113262784528448) (lf 9127583752))))) (node (node (node (node (node (lf 155653) (lf 11140849702) (lf 155653) (lf 155653)) (node (lf 92487031301390908245950482) (lf 9003074085033454960744) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7047274535) (lf 927851487487967304)) (node (node (lf 10403029131) (lf 738667310608580620) (lf 10403029131) (lf 10403029131)) (lf 93696104730989123407757334) (lf 13872496543863466164312) (lf 79173159321616)) (node (node (lf 5838921751) (lf 8707610890496253411364) (lf 5838921751) (lf 5838921751)) (lf 98531217821735768226848834) (lf 3391803) (lf 98964368425000)) (node (node (lf 25841275035655) (lf 11409227818) (lf 25841275035655) (lf 25841275035655)) (lf 12470512451469747699730) (lf 3539325) (lf 102262098100282))) (node (node (node (lf 1597587) (lf 76974940848136) (lf 1597587) (lf 1597587)) (lf 33538661834789) (lf 108807751488355205353373736) (lf 117660831416406)) (node (node (lf 9731940485) (lf 115458116829196) (lf 9731940485) (lf 9731940485)) (lf 35737953542185) (lf 3285391) (lf 8053391388)) (node (node (lf 10067542152) (lf 8560118002699601379364) (lf 10067542152) (lf 10067542152)) (lf 7047028807) (lf 3293515) (lf 927851479636181032)) (node (node (lf 31338833158153) (lf 127555295051826) (lf 31338833158153) (lf 31338833158153)) (lf 14430126230) (lf 100066497314844) (lf 6040420416))) (node (node (node (lf 1105927) (lf 6789149491433807593480) (lf 1105927) (lf 1105927)) (lf 93089501971846011145191444) (lf 13429788193594314408036) (lf 900799095143464976)) (node (node (lf 10035172900632860393480) (lf 6567788569145960087572) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 103366643761306) (lf 3359007) (lf 102262098051100)) (node (node (lf 270363) (lf 9003074047650059616292) (lf 270363) (lf 270363)) (lf 99740291179273090748661770) (lf 3162467) (lf 837768495059386420)) (node (node (lf 15772115115) (lf 8560235107285029503032) (lf 15772115115) (lf 15772115115)) (lf 106994141370981130044981282) (lf 10939760680) (lf 927851481917931592))) (node (node (node (lf 40134926016521) (lf 111059801817096) (lf 40134926016521) (lf 40134926016521)) (lf 134702591025317) (lf 68727597867123) (lf 837748699823554576)) (node (node (lf 12013756563) (lf 8560136008302017871892) (lf 12013756563) (lf 12013756563)) (lf 516155) (lf 3326251) (lf 6040420380)) (node (node (lf 352291) (lf 111061815083046) (lf 352291) (lf 352291)) (lf 7583948877) (lf 3195253) (lf 927840486801653812)) (node (node (lf 15906152589) (lf 129755660517446) (lf 15906152589) (lf 15906152589)) (lf 8929278100447367282850) (lf 100066497396790) (lf 8322416716)))) (node (node (node (node (lf 1106053) (lf 12348809272) (lf 1106053) (lf 1106053)) (lf 102816485367955) (lf 15503777959) (lf 109964250021960)) (node (node (lf 13624270987) (lf 91268860657676) (lf 13624270987) (lf 13624270987)) (lf 828762948696850582) (lf 8389615675) (lf 927820696397660176)) (node (node (lf 1499287) (lf 765702102512386084) (lf 1499287) (lf 1499287)) (lf 127007486189767) (lf 3440961) (lf 100060658843688)) (node (node (lf 88859811120682653817520134) (lf 8707908131370195288106) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 14430134419) (lf 3473791) (lf 900822188377571386))) (node (node (node (lf 1409359877) (lf 81372987424776) (lf 1409359877) (lf 1409359877)) (lf 64324987412517) (lf 128108541542600) (lf 13087244408)) (node (node (lf 5301739535) (lf 134149814779916) (lf 5301739535) (lf 5301739535)) (lf 12416639157) (lf 3178765) (lf 98960341893148)) (node (node (lf 1269787) (lf 8560136017098110894116) (lf 1269787) (lf 1269787)) (lf 7047159881) (lf 3227987) (lf 113254932774952)) (node (node (lf 10920724715757726105608) (lf 7305757431078695960632) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1549304248486510664) (lf 13086851100) (lf 113255738097728))) (node (node (node (lf 4765048839) (lf 8560036922513145774088) (lf 4765048839) (lf 4765048839)) (lf 101716973740181) (lf 7584211047) (lf 79170877325328)) (node (node (lf 79724123619464) (lf 93468420816916) (lf 79724123619464) (lf 79724123619464)) (lf 35738222026781) (lf 3195173) (lf 5100797980)) (node (node (lf 221199) (lf 8707628905994274553894) (lf 221199) (lf 221199)) (lf 7315497035) (lf 3211625) (lf 98964100087860)) (node (node (lf 1548459) (lf 111063291478076) (lf 1548459) (lf 1548459)) (lf 1876163) (lf 95668450885678) (lf 109959216578632))) (node (node (node (lf 9740205152083120300036) (lf 134149546344456) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 134702859460757) (lf 112434676557187077582389300) (lf 927820693310537744)) (node (node (lf 1220629) (lf 115458653700116) (lf 1220629) (lf 1220629)) (lf 1441187619047702584) (lf 3506479) (lf 113255738097692)) (node (node (lf 1400995) (lf 134151559610406) (lf 1400995) (lf 1400995)) (lf 7583948817) (lf 3252619) (lf 98964368916532)) (node (node (lf 61026049810447) (lf 127556905664586) (lf 61026049810447) (lf 61026049810447)) (lf 7047258149) (lf 100066497855542) (lf 113257751642190)))) (node (node (node (node (lf 1597573) (lf 14093639762) (lf 1597573) (lf 1597573)) (lf 8929043885775664726162) (lf 66528037642313) (lf 13086965836)) (node (node (lf 7453250302387237781643) (lf 97865930522636) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 100617260679318) (lf 1711436586065690684) (lf 79173159616528)) (node (node (lf 12282159239) (lf 6936777502612443775012) (lf 12282159239) (lf 12282159239)) (lf 127008023109831) (lf 3547567) (lf 900822184887795752)) (node (node (lf 1035923583015338118) (lf 8560118010396182773810) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 2007189) (lf 100066497421366) (lf 102262903865402))) (node (node (node (lf 2483200005) (lf 6789140484234552836104) (lf 2483200005) (lf 2483200005)) (lf 64325524332597) (lf 7315742763) (lf 837748699420655632)) (node (node (lf 11745222795) (lf 6567779561946705330196) (lf 11745222795) (lf 11745222795)) (lf 94905178124558541550665754) (lf 3326221) (lf 98964099989532)) (node (node (lf 12550627475) (lf 111061680865316) (lf 12550627475) (lf 12550627475)) (lf 128106595147913) (lf 3211609) (lf 113258019799080)) (node (node (lf 1400875) (lf 8707709980683172020280) (lf 1400875) (lf 1400875)) (lf 778331) (lf 95668450738216) (lf 8322416704))) (node (node (node (lf 13355786375) (lf 97865662087176) (lf 13355786375) (lf 13355786375)) (lf 134702859460787) (lf 7584194665) (lf 810727102059282448)) (node (node (lf 3422740499) (lf 97866467393556) (lf 3422740499) (lf 3422740499)) (lf 68723570860061) (lf 3326245) (lf 8322023452)) (node (node (lf 1237135) (lf 8707664934791293583398) (lf 1237135) (lf 1237135)) (lf 5302214727) (lf 3178861) (lf 900818889037381684)) (node (node (lf 15906201741) (lf 129754989428796) (lf 15906201741) (lf 15906201741)) (lf 1892547) (lf 95668451344430) (lf 109959485259848))) (node (node (node (lf 13490004101) (lf 6124985642184786214924) (lf 13490004101) (lf 13490004101)) (lf 9002857885867424759956) (lf 16443547829) (lf 7600959357463881646096)) (node (node (lf 10182836931262867980292) (lf 134150351650836) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 581699) (lf 3309875) (lf 8053981212)) (node (node (lf 10773348927599102173218) (lf 97867943788586) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 7583899665) (lf 3449251) (lf 100063611715638)) (node (node (lf 11745419407) (lf 129756465823826) (lf 11745419407) (lf 11745419407)) (lf 15906709733) (lf 102265521143866) (lf 117656066408534)))) (node (node (node (node (lf 1597575) (lf 16375513183) (lf 1597575) (lf 1597575)) (lf 33538930286643) (lf 108807751488355205487820872) (lf 13087244364)) (node (node (lf 9887797112474236461066) (lf 8707691942095406694412) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 66524279136309) (lf 3162371) (lf 4295295004)) (node (node (lf 12416376981) (lf 6936804524210208047140) (lf 12416376981) (lf 12416376981)) (lf 8486466154191170060422) (lf 3260743) (lf 7516717096)) (node (node (lf 57727112241189) (lf 9002857882564526833714) (lf 57727112241189) (lf 57727112241189)) (lf 48934106587159) (lf 927831143100301328) (lf 109959216431168))) (node (node (node (lf 10000375941) (lf 8560027915313891016712) (lf 10000375941) (lf 10000375941)) (lf 33538661720085) (lf 15772246187) (lf 79170877227024)) (node (node (lf 13892968591) (lf 8560027921910960783380) (lf 13892968591) (lf 13892968591)) (lf 102816351084699) (lf 3293461) (lf 102258876825628)) (node (node (lf 33537050976269) (lf 134151425392676) (lf 33537050976269) (lf 33537050976269)) (lf 15570903176) (lf 3391835) (lf 8322482216)) (node (node (lf 10994736881380117200906) (lf 12348751928) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 942181) (lf 109964249595944) (lf 109958679593032))) (node (node (node (lf 13355901063) (lf 8560117987306438590472) (lf 13355901063) (lf 13355901063)) (lf 103916265447589) (lf 7718199347) (lf 810727103804112912)) (node (node (lf 12013707411) (lf 101165002326036) (lf 12013707411) (lf 12013707411)) (lf 68723570810909) (lf 3162411) (lf 109959216431132)) (node (node (lf 4362346513) (lf 8560118003799113007142) (lf 4362346513) (lf 4362346513)) (lf 13893189774) (lf 3285391) (lf 98962086920244)) (node (node (lf 1548429) (lf 9003056046445689634876) (lf 1548429) (lf 1548429)) (lf 1925283) (lf 107214463926324) (lf 117653784674380))) (node (node (node (lf 2885787659) (lf 8559955859918876213260) (lf 2885787659) (lf 2885787659)) (lf 1499191) (lf 66528306077785) (lf 927820693310636048)) (node (node (lf 12147925139) (lf 6936723459416915230756) (lf 12147925139) (lf 12147925139)) (lf 1663171) (lf 3424567) (lf 98960341893160)) (node (node (lf 15369412773) (lf 8560118005998136262698) (lf 15369412773) (lf 15369412773)) (lf 50033618214931) (lf 3375485) (lf 100063612108854)) (node (node (lf 1466419) (lf 16375513176) (lf 1466419) (lf 1466419)) (lf 15906676901) (lf 13087146048) (lf 9396019212))))) (node (node (node (node (node (lf 155659) (lf 1044926379995160614) (lf 155659) (lf 155659)) (lf 92487031319405306755432466) (lf 6912794663) (lf 109962102259784)) (node (node (lf 11476770955) (lf 8560027917512914272268) (lf 11476770955) (lf 11476770955)) (lf 101717107957927) (lf 13872496543863466164280) (lf 927820694115958800)) (node (node (lf 10256777044238822162438) (lf 9002758795676143108132) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 98531217785703672605851654) (lf 3350935) (lf 837769590141796392)) (node (node (lf 30239321546759) (lf 127554758180906) (lf 30239321546759) (lf 30239321546759)) (lf 12470512453668770955282) (lf 3359103) (lf 102262634971194))) (node (node (node (lf 7158066364012550996100) (lf 630578720528236552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 33538661834773) (lf 128108541542600) (lf 13087211610)) (node (node (lf 79174300680324) (lf 9395961868) (lf 79174300680324) (lf 79174300680324)) (lf 66524816023605) (lf 3318163) (lf 8321826844)) (node (node (lf 12349259924) (lf 8707691955289546227748) (lf 12349259924) (lf 12349259924)) (lf 4899528713) (lf 3260753) (lf 109958679560232)) (node (node (lf 57728185999397) (lf 129754318340146) (lf 57728185999397) (lf 57728185999397)) (lf 14430027926) (lf 102265520603164) (lf 7516815424))) (node (node (node (lf 1006706695) (lf 6936723444023752441864) (lf 1006706695) (lf 1006706695)) (lf 93091568025198314593337380) (lf 13429734148749317144652) (lf 79169937801232)) (node (node (lf 9731956877) (lf 91269397528596) (lf 9731956877) (lf 9731956877)) (lf 102816283967642) (lf 3408159) (lf 102262634922012)) (node (node (lf 270359) (lf 6567806593440074252326) (lf 270359) (lf 270359)) (lf 99740291233316286277107722) (lf 3309923) (lf 900818886352961588)) (node (node (lf 102816082649227) (lf 8707908139066776682552) (lf 102816082649227) (lf 102816082649227)) (lf 1892581) (lf 810743601377476654) (lf 927851482454802504))) (node (node (node (lf 9740061023700435124228) (lf 9127526408) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 134702591025301) (lf 68727597867109) (lf 837748703850086416)) (node (node (lf 14161240211) (lf 9002857866071852417044) (lf 14161240211) (lf 14161240211)) (lf 516151) (lf 3408175) (lf 7516815388)) (node (node (lf 417827) (lf 11140792358) (lf 417827) (lf 417827)) (lf 5302231057) (lf 3277173) (lf 98963563429940)) (node (node (lf 1062952877562298508) (lf 134153707094086) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 1876069) (lf 900819991971561526) (lf 963883575995449422)))) (node (node (node (node (lf 1138821) (lf 12617244732) (lf 1138821) (lf 1138821)) (lf 133603213615283) (lf 1908841) (lf 113260637044812)) (node (node (lf 11476885643) (lf 8560036924712169029644) (lf 11476885643) (lf 11476885643)) (lf 101167352135846) (lf 68727732084845) (lf 963849492611383312)) (node (node (lf 1761431) (lf 8560054952304818077732) (lf 1761431) (lf 1761431)) (lf 113812943986823) (lf 3473729) (lf 100063611633704)) (node (node (lf 100617059360903) (lf 9003074050948594499626) (lf 100617059360903) (lf 100617059360903)) (lf 1089988771729391762) (lf 3506559) (lf 102262903504954))) (node (node (node (lf 2483101701) (lf 6125057697579801018376) (lf 2483101701) (lf 2483101701)) (lf 64324987412501) (lf 15638249672) (lf 79167521783824)) (node (node (lf 9731956875) (lf 9003056020057410568204) (lf 9731956875) (lf 9731956875)) (lf 12416630964) (lf 3244301) (lf 900818886352863260)) (node (node (lf 1946378251) (lf 8707709969688055742500) (lf 1946378251) (lf 1946378251)) (lf 5973286921) (lf 3277139) (lf 7516815400)) (node (node (lf 10920940896786378440740) (lf 7453331383668640809016) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 189121973370952) (lf 117660831105052) (lf 113257214492736))) (node (node (node (lf 9597689991) (lf 93467615510536) (lf 9597689991) (lf 9597689991)) (lf 134702591025331) (lf 7584211023) (lf 79172353720336)) (node (node (lf 1204243) (lf 8560054943508725055508) (lf 1204243) (lf 1204243)) (lf 68723839311931) (lf 3227941) (lf 113254932676636)) (node (node (lf 86441664369572614215221262) (lf 6936777503711955402790) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 5167996941) (lf 3228009) (lf 98964368523316)) (node (node (lf 1400973) (lf 115461338054716) (lf 1400973) (lf 1400973)) (lf 1876131) (lf 107214061273134) (lf 109959485014088))) (node (node (node (lf 9731907719) (lf 1044909887320686600) (lf 9731907719) (lf 9731907719)) (lf 134702322458773) (lf 13724918087124272316468) (lf 79172353916944)) (node (node (lf 10182836931262867980292) (lf 9932832788) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1441187619047702560) (lf 3162419) (lf 113257214492700)) (node (node (lf 1466531) (lf 1044926379995103270) (lf 1466531) (lf 1466531)) (lf 7583932489) (lf 3375481) (lf 98964368982068)) (node (node (lf 11142328850567594819598) (lf 129755928952906) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 7852630117) (lf 100066497888310) (lf 113258020077646)))) (node (node (node (node (lf 1138823) (lf 778328) (lf 1138823) (lf 1138823)) (lf 8929061900174174208146) (lf 66528037642281) (lf 10939662412)) (node (node (lf 1155085) (lf 8560090967907697573900) (lf 1155085) (lf 1155085)) (lf 1515577) (lf 1007711) (lf 98959536488476)) (node (node (lf 14429642887) (lf 97867541135396) (lf 14429642887) (lf 14429642887)) (lf 8486466157489772093634) (lf 3162439) (lf 102262903357480)) (node (node (lf 1035927981061849222) (lf 9002839868166017318962) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 16376283284) (lf 107212047908880) (lf 109956263641152))) (node (node (node (lf 9463472261) (lf 6936714436824497684488) (lf 9463472261) (lf 9463472261)) (lf 31339638464533) (lf 7449960491) (lf 79169132396560)) (node (node (lf 13892706443) (lf 6789140490831622602772) (lf 13892706443) (lf 13892706443)) (lf 94905178124558541550600218) (lf 3490065) (lf 98964368424988)) (node (node (lf 12550627467) (lf 11006574628) (lf 12550627467) (lf 12550627467)) (lf 15570903238) (lf 3277145) (lf 7516930088)) (node (node (lf 32438747488267) (lf 9002857885863061717048) (lf 32438747488267) (lf 32438747488267)) (lf 778327) (lf 102265520603176) (lf 8322482240))) (node (node (node (lf 11208351879) (lf 9002812823478508863496) (lf 11208351879) (lf 11208351879)) (lf 99517816152213) (lf 1657386792662171752) (lf 7379508356586416799760)) (node (node (lf 5570453523) (lf 8560090972305744085012) (lf 5570453523) (lf 5570453523)) (lf 35738221977629) (lf 3162407) (lf 109956263641116)) (node (node (lf 10335993998) (lf 9002812839971183280166) (lf 10335993998) (lf 10335993998)) (lf 113813078204559) (lf 3244397) (lf 900818889842688052)) (node (node (lf 1548453) (lf 134153036005436) (lf 1548453) (lf 1548453)) (lf 1892515) (lf 95668451377198) (lf 113255738097740))) (node (node (node (lf 13490069641) (lf 6272559594774731063308) (lf 13490069641) (lf 13490069641)) (lf 9002839869819446395028) (lf 134706416615604) (lf 900799096351686672)) (node (node (lf 1243022086335799300) (lf 6272640672762163413028) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 614467) (lf 3326259) (lf 8322416668)) (node (node (lf 10773348921001831055364) (lf 8560090984400371990570) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1513271052682756168) (lf 3539321) (lf 900819986133090358)) (node (node (lf 96218677297294) (lf 134154512400466) (lf 96218677297294) (lf 96218677297294)) (lf 16443580645) (lf 109964249595968) (lf 8053981274)))) (node (node (node (node (lf 1204363) (lf 1062977062656868447) (lf 1204363) (lf 1204363)) (lf 31339638579237) (lf 108807456308923179341512744) (lf 113260637323342)) (node (node (lf 9887797112474035109892) (lf 103363488743436) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 35737953558569) (lf 3187075) (lf 109955994943516)) (node (node (lf 12416376969) (lf 101166076067876) (lf 12416376969) (lf 12416376969)) (lf 8486466157489704943750) (lf 3162443) (lf 8053588008)) (node (node (lf 31338833174537) (lf 108863597101106) (lf 31338833174537) (lf 31338833174537)) (lf 65426915254295) (lf 89619862257680) (lf 109959484866624))) (node (node (node (lf 11074117765) (lf 8707601867903835865096) (lf 11074117765) (lf 11074117765)) (lf 64325524299813) (lf 1941613) (lf 79172353622032)) (node (node (lf 1187857) (lf 8707601874500905631764) (lf 1187857) (lf 1187857)) (lf 846779546229620890) (lf 3277079) (lf 900822184887795740)) (node (node (lf 85835946946058649289785356) (lf 1044925280483475492) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 50033081294923) (lf 3490139) (lf 95662612414510)) (node (node (lf 12550791339) (lf 127555697705016) (lf 12550791339) (lf 12550791339)) (lf 876647) (lf 10939367464) (lf 109959216463944))) (node (node (node (lf 13356032135) (lf 103363220307976) (lf 13356032135) (lf 13356032135)) (lf 103916265447573) (lf 16443662515) (lf 810727105280507920)) (node (node (lf 14161191059) (lf 8560117993903508357140) (lf 14161191059) (lf 14161191059)) (lf 12685107381) (lf 3244331) (lf 109959484866588)) (node (node (lf 1335331) (lf 103365233573926) (lf 1335331) (lf 1335331)) (lf 13893157006) (lf 3457393) (lf 98963563315252)) (node (node (lf 1941693) (lf 111063962566726) (lf 1941693) (lf 1941693)) (lf 1990851) (lf 963877534721294388) (lf 7516930124))) (node (node (node (lf 5033271307) (lf 6125057699778824273932) (lf 5033271307) (lf 5033271307)) (lf 65424633258007) (lf 66528306077753) (lf 963849490866470928)) (node (node (lf 12147925125) (lf 91270471270436) (lf 12147925125) (lf 12147925125)) (lf 1728707) (lf 3473719) (lf 900818886352863272)) (node (node (lf 1026919682161262724) (lf 103365502009386) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 63228026183699) (lf 3391869) (lf 100063880609846)) (node (node (lf 32439284441139) (lf 129757942218856) (lf 32439284441139) (lf 32439284441139)) (lf 16443547813) (lf 10939727936) (lf 9932890132))))) (node (node (node (node (node (lf 548875) (lf 11409285162) (lf 548875) (lf 548875)) (lf 102816619602099) (lf 15638257863) (lf 109964249743432)) (node (node (lf 13624254603) (lf 9002749775282748817420) (lf 13624254603) (lf 13624254603)) (lf 101717107957911) (lf 13872496543862660726840) (lf 927820695592353808)) (node (node (lf 1237139) (lf 6567806592340562624548) (lf 1237139) (lf 1237139)) (lf 98531217821732469624815622) (lf 3375425) (lf 100059853537320)) (node (node (lf 56628540153895) (lf 129753781469226) (lf 56628540153895) (lf 56628540153895)) (lf 102158438020456222074355730) (lf 3383707) (lf 102262903406650))) (node (node (node (lf 1089541) (lf 6051198663690790535176) (lf 1089541) (lf 1089541)) (lf 64325524299827) (lf 15638249700) (lf 13087211632)) (node (node (lf 1171471) (lf 127552744914956) (lf 1171471) (lf 1171471)) (lf 66524279119913) (lf 3211529) (lf 95662612267036)) (node (node (lf 12349259912) (lf 9002839860469435924516) (lf 12349259912) (lf 12349259912)) (lf 57730333745223) (lf 3342673) (lf 109959216431144)) (node (node (lf 57727112224777) (lf 134152364916786) (lf 57727112224777) (lf 57727112224777)) (lf 118211594469526) (lf 10939269148) (lf 8053686336))) (node (node (node (lf 1543577607) (lf 91268592222216) (lf 1543577607) (lf 1543577607)) (lf 103916265447603) (lf 13429788191944845590604) (lf 927820693310341136)) (node (node (lf 9731956873) (lf 8707610881700160389140) (lf 9731956873) (lf 9731956873)) (lf 1548349) (lf 3490079) (lf 102262903357468)) (node (node (lf 778273) (lf 93469628776486) (lf 778273) (lf 778273)) (lf 1053955576127045770) (lf 3342691) (lf 98961147297844)) (node (node (lf 8633913991695749628042) (lf 9003056044246666379320) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1925349) (lf 819750800632234030) (lf 963880277460566088))) (node (node (node (lf 9740205138888510980100) (lf 127552476479496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 103915996881045) (lf 68727597867061) (lf 900799095143661584)) (node (node (lf 14161436819) (lf 108861583835156) (lf 14161436819) (lf 14161436819)) (lf 516143) (lf 3440943) (lf 8053686300)) (node (node (lf 1351843) (lf 127554489745446) (lf 1351843) (lf 1351843)) (lf 7583948873) (lf 3309941) (lf 98964100300852)) (node (node (lf 1433647) (lf 115462277578826) (lf 1433647) (lf 1433647)) (lf 7315726437) (lf 100066497495094) (lf 113257214591054)))) (node (node (node (node (lf 1204357) (lf 13288333382) (lf 1204357) (lf 1204357)) (lf 102816619585683) (lf 66528037642343) (lf 113262784528460)) (node (node (lf 13624369291) (lf 9002758782482003574796) (lf 13624369291) (lf 13624369291)) (lf 101167352135830) (lf 68727329366077) (lf 79172354129936)) (node (node (lf 12282159251) (lf 9002776810074652622884) (lf 12282159251) (lf 12282159251)) (lf 127008023060679) (lf 3506497) (lf 100063880069160)) (node (node (lf 127005875364007) (lf 6936804531906789441586) (lf 127005875364007) (lf 127005875364007)) (lf 2007251) (lf 10939293724) (lf 927843786141843514))) (node (node (node (lf 1409392645) (lf 6272631650169745866760) (lf 1409392645) (lf 1409392645)) (lf 33538930286629) (lf 15638233288) (lf 810727101253779472)) (node (node (lf 9731956871) (lf 9003074034455920082956) (lf 9731956871) (lf 9731956871)) (lf 1531963) (lf 3260685) (lf 98961147199516)) (node (node (lf 3959660571) (lf 9002857874867945439268) (lf 3959660571) (lf 3959660571)) (lf 7047028745) (lf 3342675) (lf 8053686312)) (node (node (lf 10920940896786378440712) (lf 846777890921480248) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 12765696389844703002650) (lf 10939727900) (lf 113258019799104))) (node (node (node (lf 10134560903) (lf 765686709349597192) (lf 10134560903) (lf 10134560903)) (lf 103915996995749) (lf 7584210991) (lf 79172890591248)) (node (node (lf 3422724115) (lf 6789203541226405904404) (lf 3422724115) (lf 3422724115)) (lf 33539064504349) (lf 3260709) (lf 7516717084)) (node (node (lf 1269911) (lf 97867675353126) (lf 1269911) (lf 1269911)) (lf 59928551710733) (lf 3260777) (lf 900818886621462580)) (node (node (lf 1941675) (lf 12617187388) (lf 1941675) (lf 1941675)) (lf 1925351) (lf 95668451098670) (lf 109959216758856))) (node (node (node (lf 13490004103) (lf 1062924286098604040) (lf 13490004103) (lf 13490004103)) (lf 6936804533563976614036) (lf 13724936101522781798452) (lf 79173159223312)) (node (node (lf 1243022086335799314) (lf 127553281785876) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 1441187619047669792) (lf 3227955) (lf 113258019799068)) (node (node (lf 1351717) (lf 8707908129171172032550) (lf 1351717) (lf 1351717)) (lf 5167980561) (lf 3408249) (lf 900819985864589366)) (node (node (lf 11745452199) (lf 134153975529546) (lf 11745452199) (lf 11745452199)) (lf 7315693605) (lf 102265520652346) (lf 117655261102166)))) (node (node (node (node (lf 1204359) (lf 15570108511) (lf 1204359) (lf 1204359)) (lf 8929061901273685835922) (lf 62129453998121) (lf 13087146060)) (node (node (lf 42333143965709) (lf 101164465455116) (lf 42333143965709) (lf 42333143965709)) (lf 35737953558581) (lf 974943) (lf 100059182333980)) (node (node (lf 14429905047) (lf 8560090981101837107236) (lf 14429905047) (lf 14429905047)) (lf 7896134315035445444742) (lf 3211591) (lf 109955995140136)) (node (node (lf 31338833174565) (lf 103366038880306) (lf 31338833174565) (lf 31338833174565)) (lf 48934106587207) (lf 89619861962768) (lf 109957203165248))) (node (node (node (lf 10000343173) (lf 90169080578056) (lf 10000343173) (lf 10000343173)) (lf 64325255864357) (lf 7181262891) (lf 79169937702928)) (node (node (lf 11745222791) (lf 6936714443421567451156) (lf 11745222791) (lf 11745222791)) (lf 103916399648939) (lf 3178773) (lf 100059853537308)) (node (node (lf 102264984453258) (lf 127554355527716) (lf 102264984453258) (lf 102264984453258)) (lf 13490503816) (lf 3293529) (lf 8053981224)) (node (node (lf 10994736881380318601250) (lf 108863999754296) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 778319) (lf 10939269160) (lf 927851479636213832))) (node (node (node (lf 13355835527) (lf 6936804508817045258248) (lf 13355835527) (lf 13355835527)) (lf 134702322573477) (lf 7852679251) (lf 810727102864588816)) (node (node (lf 10134659219) (lf 9002812830075578630164) (lf 10134659219) (lf 10134659219)) (lf 68723839311925) (lf 3424553) (lf 927851479636181020)) (node (node (lf 2214830097) (lf 6936804525309719674918) (lf 2214830097) (lf 2214830097)) (lf 13893189830) (lf 3309933) (lf 927840484519936052)) (node (node (lf 1351821) (lf 1044938474623008828) (lf 1351821) (lf 1351821)) (lf 1990891) (lf 819754099167117364) (lf 113257214492748))) (node (node (node (lf 900799099506311300) (lf 6567707499954620760076) (lf 900799099506311300) (lf 900799099506311300)) (lf 9002857884217955877012) (lf 8121147479) (lf 900799098364952592)) (node (node (lf 12147925139) (lf 6567788577942053109796) (lf 12147925139) (lf 12147925139)) (lf 680003) (lf 3424565) (lf 8322482204)) (node (node (lf 88255274414891845003001860) (lf 101166478721066) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1513252360850833424) (lf 3187075) (lf 900819989085880374)) (node (node (lf 1433745) (lf 15570108504) (lf 1433745) (lf 1433745)) (lf 15638241445) (lf 13086851136) (lf 8322482288)))) (node (node (node (node (lf 1335435) (lf 5460866824533992112136) (lf 1335435) (lf 1335435)) (lf 31339638579221) (lf 108807751456828358694338600) (lf 117660831137878)) (node (node (lf 9887797112474236461060) (lf 108861046964236) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 66524816023607) (lf 3219847) (lf 5100601372)) (node (node (lf 12416360585) (lf 7305739405685070168100) (lf 12416360585) (lf 12416360585)) (lf 1646665) (lf 3195211) (lf 8322023464)) (node (node (lf 57728185999399) (lf 111062620389426) (lf 57728185999399) (lf 57728185999399)) (lf 14430126278) (lf 10939072540) (lf 113254932774976))) (node (node (node (lf 11074183301) (lf 9002749773083725561864) (lf 11074183301) (lf 11074183301)) (lf 64325524299797) (lf 68727060930667) (lf 79173158928400)) (node (node (lf 1140973581) (lf 9002749779680795328532) (lf 1140973581) (lf 1140973581)) (lf 103366643826858) (lf 3490077) (lf 102259682131996)) (node (node (lf 10478020867438799962132) (lf 1062939679261392932) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 58829979607051) (lf 3318163) (lf 819754092523339828)) (node (node (lf 11745452171) (lf 129754720993336) (lf 11745452171) (lf 11745452171)) (lf 942183) (lf 113262784528424) (lf 109959484899400))) (node (node (node (lf 7305658333200028598407) (lf 8560136001704948105224) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 134702859493557) (lf 16309182643) (lf 810727106085814288)) (node (node (lf 12013723795) (lf 9002839851673342902292) (lf 12013723795) (lf 12013723795)) (lf 12685099188) (lf 3260715) (lf 113254932774940)) (node (node (lf 303139) (lf 8560136018197622521894) (lf 303139) (lf 303139)) (lf 113813011087502) (lf 3482023) (lf 98964100186164)) (node (node (lf 1941645) (lf 13288276038) (lf 1941645) (lf 1941645)) (lf 1990819) (lf 107214464041012) (lf 8053801036))) (node (node (node (lf 5033517067) (lf 6567779557548658819084) (lf 5033517067) (lf 5033517067)) (lf 93696104730989123407855654) (lf 66528305946681) (lf 79170877620240)) (node (node (lf 1220741) (lf 747687704002871332) (lf 1220741) (lf 1220741)) (lf 56630687899719) (lf 3506487) (lf 98961147199528)) (node (node (lf 1368103) (lf 108863060230186) (lf 1368103) (lf 1368103)) (lf 12470512453668972421186) (lf 3416479) (lf 900822184887844922)) (node (node (lf 32439284424723) (lf 134155988795496) (lf 32439284424723) (lf 32439284424723)) (lf 1099008067021611172) (lf 10939760704) (lf 11006631972))))))
set_option maxRecDepth 524288 in
private def p15499 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd9c33b4a8d81760d72217c219151a086a216c42d078a10ba54bc1bd05852a5607c80ff00492a4e1fc8474952301240c54a8f8912124a546c0db04211db608b83a48ed304341d24767898205023afc10d0af9138625d84e08e97070c16146b38ed21d7c359874b02b21db416c844114f612243b3439b8a0a04c4244814d07360eba545c10b02492a261768a8782822a1625f850e950700fc0be42b5825e0b4c15a455989661562540c49f099529fe24d84c902f129f616c82ec856b122c15a4a7b85da124c2ad850894f3054c0904a7782160a3a2c0c03b01490cf6220813109120cf4249858107611306260858294eb054c0914a6d80a2064a523c409032528fe205831a947712241d845818a0a160251cc3ef1453297c50d8446896b12d42874a1f807205f2505c039009d013602680768b1b102452e458b89120eba2c4c153024d161e27184c28b0b00fc027c3f702f90136026804f02a915fe1f984268afb0c241d2453d891214f22bcc0e708be08520e2c16d038915de0b48a748ae7059451f456b85f628ea234c3e908d115960b48a6c8abf00ac07841ed85ce07b22a0c15f148d14fe21b8a388a7b0ecc51445138066282a181c15f143d05c60af817085df0b8417741b782c606da0ddc163037506e60b181b885cb0bcc181428385ca0a0a0c5c161031506260b0818886870bd41a1427f85ca09fa0bbc15f02ed05e60af8178840b059410242eb85c20baa174c2e105d10e0e17b8382860b0bcc182437f85ee0dfa1c3c2f7070d0e0617b838087630ecc1d845118a2614420a6c541029912fe2a084be8a0b150429e44b58a8212d2269c50509a512ce28284b289eb141427a45378a7e14da258c53f096115762af855c89d3157c27444d98abe136227bc57309ed156e2bf857c8a7715fc29d45038afe140a263c587098d12862c384a08a03161c28044f98b0e13e2082c55b0209151e2ad85648a6b156c29a45218ad61482256c56b095914ce2bc8532878715dc1e1449b8aee126a294c5770a5112662c584988a8b163424c45438b121262263c58509310f0e2a183c28987151c1e144bd8a8a0f0a0a6c4c702991286261814c820b12f408240098942002224dc49b0011284e0af83ed14250ace17182b2856b0b8c15a43af87660eba1a2c2f506890d0617a8340870b0bdc1c24a5d82d22972517c40b145d292e21b8a4a9463117c5184a2385f6288a52fc3ef14290c1e179830682fb059c0be470782da1c1a0cac169032908460b68210842705b4109438d85fa0e320c8c16903210c6e17c831a842f05b410b421582da085218ec2f906390c6617c8318862b0be418a431785f20c5a1a3c2fb068d0d2617d834887c30f8452f426d87fa09b2510c16d144129d6386819508120ce2539c3f5084e29c61e8847489af15cc26b4a6f821a298227dc57309f5159e25d856694db015405b819294d7014402e8338816f02dc059802494d30f4c00d8192861f04341874a6787e610aa260c51309810a2e085828a8ae315cc2b84a658812109a531c2fd07290c3e18783a494c31c341d24a5f87a6006c0ca44e38a0a138a0e2c217004a071409a82c294bb01440ca4a5b837a0afa101c165040512a629f84a88523042c1484a5993ca0d4c4f741ed815207b252bc46709212956219843713d9294e0b1807b037512ae26d84aa94a304341d14a4f829e048a526c45d057d292e0b1807f037529260a78126948f034401982411416291650280f0897714fc25d470d88161c3251ac0b106b509b60b3826d146913760eb84dc805301ec0144a1787da285a521c3ef0866058c03d8a150372290626d84c8947f116406780f1040628f627684b6947707d404580bb068d28e603f81b889db15dc2764a3782ce098451ac03f02f928ce51983f107de2802519c93907da24ea518c0e707190a061728280945f0a143864a2d821a049a0c9c16903251c360b4870c94570fd42134a2982620ec2513c44f030207b2512c0bb06b5288e04383489443117c0738212943f0fac0bb4307880a012c18341c7811a0f541e983cf038e04cc0124a1d8996129e2bc84a6943715542664a19834e05d2014c02906a2030404c4a17891e111a0b9c15f02e528560af803102f1284e11e8178942310cc22245558ad61552507c117051d283608c815494170fc412081789413045c1d14a0781e6281626784b98ab612e2262c14d0a7615fc262454b81320dac22245238236055228fc1d70a450ef61de841c81af036406b81548a3b05b412c8a048a2b15dc28e449d893a145226dc57709b5145e28b851e8a9304340aa452d886610c44c044698a92158423444a3894614b224fc49f0a9511a620f83bf08d113c625184f08a2f127c28b4773888e14742bb85528a47076445444dd83aa2272252c4a50a4513562bb84d4822b13bc089c56b09b9044608881150049043e089810f00491c76084810700491c3602e819485db0b8417647078496036c109429985320a9414b82a30e190a66383877305321c72383c29b054e1c1a502c0db08ba084a488c32b13a105d60af81748437086c5028a07125e08744cd421b922208cc10d822f1231281e1108237122528165028911940e089c11e8910940f249c1118994940b246c4c7822b1369207e502881f005200b4438481f940a209c018881e940b00ac01780331041) (q (ReplayFast.packedGroup 6 0x21b644588810336229a36bc6d70db20d8c36a485b837a2d12384c7170e4e0a7c384484f886210cc4bc484b820204a2385c72f0e320a7c385484990da21240cd88389087033c18e44ab9486213a014c02909562c4a419c07f157d137e2a384de80cf00b40338a1d02f120b61f58a02833b0674421883b105a067c4194843908606940cb884a9087210c42d419d92b606a40ce81a31201256e4ad88f90342248a4adc1a70332256a5abc3eb07de27f2421c19b1085214649b88fd034220da420c85103362102422cb5710be20d40cd884496af2d5c49581a111f52d5e0cc81a712bd0196024806496ab1c8439283630e4526de16589b696a70d9c3954b518832105c3f04b4f969e06840d388f4969f24340cc8948969b1c740934b4b806620aa5a4cb4906da0d9c36f4b498dca0d8437649b7825e2a223c9c323136d1bde0a980ca8da70be419b46c581ce0e52337c48902620eba331c663059a0b6436246638dee0b2c3c946358c6619ba049c14f02a6024c38e41498502052415945038a0617fa319c6330c6a0b4c33142cf859e0b443694b47806a0292162c2db058918ce16682d90c652d1616e82c2931f23644c782291235120e263848d09050046008801f01492ae60058ab8951f0b645474b3380622cca5a1c1c101252d06579857907292cfe01988ec8d7f0b3435f478f85961e3a35ec2cd0d792cf622e821286b302c41ac4995844a26523c1c7b30d9e0b4c3c14b35936a2364116898e96632cdc59846c785920b5416b86c6950b117459a44c182b20b542608a8502792a1e0ac82d5150e13022fac2d505ae1bd22ecc5f50b520b542ec4b3b810602040aa4b1996162c6259acb3507290b16244813105892ce618a83348983056416a82e884130aac10442c5827e130452b42c18526053c162420d841a0b0259bc2fd05f20e7a59ac16d05fa117c1f14209841229da599c3ef02e92cc608883a4820b0e245284009820a00221fec3fd14012cbe1038a0e965b045c1494b2b823e0cea2b7c55b0add0a0e27d828280d700b40354b1d81c62c72594c159164f0b64174453b8a761422547c1310ece2a3a592c03302e92c8e02c8194964315e41494b15962a24e202ec05d03252c7e1748ad7090d2c7615c8214963708b447b4b19823a0e92015c02b106d2c5e06d8212813f040413c409b813e000404d4ae98666014c5744b1586a2220256acad501e52c2e02983189533116406782048407033c1014065805a019218ec03106390eee11283ba8b0f0bd42c344f3847213ca236c3e908d90c0e01983028f8b0aac3e24a9180662c2a513c2e7144d29f60d08a908bff0b4c54c45f382b229f229fc1630a7d144e0af85128bdf17bc2ff85f3059616c22ffc2cd05b216922f7c5ef0bfe0b4c2d34931864624c2589c07b086606e2140c47905010c96432832513bd2c4602b8154894f129c588832310cd2c4643084a7865e0c944f040658332129c0324b0f811e0d22101c45904052c3622e8474961708d40bb4b0987fa098c0be4a19805a2862583c28505592c1625b80f09607098c5524b01806a2bfe064807695fb0a14109801715bd2bee1fe8257143d2af60248abc9583058c1f38ac095f3036c12a8215079205f250ac23d14290c161a9830494330fac50c437d89360df41e14af781b6085250ac3eb14292bd62b88542860b012c2028304868714841a14af388ba08522b3c56708dd01ae253806a94630bf45184af187f6287a577c053062d2bb62448a7a947f017451f4a3d947a081255ac3e915692bae2048ade8a970d3c03e84310a952ba62038318897303cc257c4b9095d2b9e23d83aa95cb281c0bc443b88760d22571ca8102e92b8603e834f01310ade15b8214868701f4218834295bf0a140ca4a9188062a421a1c34f068529161428212863b291452f4315862a0c74029833a8ee701f4218834f0ee60d0a278c1c1026a0af21ddc0330562033c0dd84df09b613c42648205077605e256ec03314892a260ac8a8895b7035422d838495b300141024ad78a2215d227ac20509ea130a56ac49b096d2b4e1e883c908552b46007801d01492b3e219844705a6292a236c47d08d9286e50d8444959b01fc21b8acb86a60d0a28bc51706852b2606880f08b0f10dc2c38a4a958f0f3c2244ac587ae11d2561c07b013112a60168abc80d313442548068958310cc1e14abf886e0d0a55dc0cf045a146c2afc5670abd146e1f4822d1575128e251851a957b01a4253c4a7099605d2181c0cf04520c0a55dc45915692ae600a80a48a97132426884cd0a2a12c42aa854b06851006542813e85cb10041724ab780a60c6a55ac47b08d92ace073845f042d2ac621c844889e7116406784f3053e03c42b3846c8e870b2c3a14aaf80f60272502c2b10d6b10cc52944ad895a1332355c6ab0d520b3435a430381e228141814aad880e0c6a555c45b01aa0e0a2b9c0330ae513ce10184f3097603c2554c0f10972133c0bc4aa787e211642b4c46d0ad2134c0bc4aa580720ff40be4aa380a20642171c2e30916131a550c48b092505c60198170953f04340914a9d815a02bc0124a9b80e201b401244b5896a0bba54cc12f09160aca3f5c47905051f3e209873a874f045c1d340e181ca03840aa47c594ee042c12881248d131a243f587cf06d61f123f5c36906e61faa344c6910d12) (ReplayFast.packedGroup 6 0x239411188d6892f054c03980ff0245125635586c7059e1aea212c3c90891064e0f98192883b00dc5b242d182622a220a4c2d102910d061f7834087e70fcc455441b882a06ba1fdc34d12650fce1a88a0087b30d444fe43bf93a20c8c4e443b782de2d7c4d3822911e50ece1f589bc875b0fcc1c8844887570d44452434180620d021c8c3cf078e109a1c4c3d30796109a1c3c3d5079a109a1c0c3db079a11221bfc3d90796112218bc16b062d0dd60cd8302813b00bc09d809c86270fbc50d8b32861f0b4c3c042b78806107214dc433088d09ae0b1807b093507f625780f082930a6c0fe848b08ce05242bd8490829313e42808148816309ac12f8124813302c404c83b707660ed43f2838f14a1051e01a8a2881bb1d9c24840b181620adc14a837e81630adc1d980b101ba1d7c3e440dd863e0c3c06e852b06261092058c37501320ecc3af83810f2e02c41fc88190132118424b814708a60c22058c3b30ebe0e043e687b9016211041ad8ab110310e061ba809908c2125c1d9814706da104c24285750a220bbc3d1437f821a04941bbc39114a10dd61ba83b3076a1fc21bac3b30fea1d7c3e5836d0fbd0c3e04c83f50a550c2e1fc844886130bbc56b84848133026415bc3b507660adc3f940998132294200fc01f07c502661d983b501321fcc1da809907660ade3d883b507661bc416c87ef092a051c3ed844114f5026615b809906160c3c1db830907661bac3d58495028e1f9c3f4837708820e02187c42706690c2e18783d1079e0edc1d983b50fca0e34185801d06920d5a15bc0b105fa0adc04c83b707660ed41ba837f0f8e1f0430287c90f9a1ee41c48a3506ba1104189842507c610e440e437f81320edc1d9837f084a101c1ae87d506da1f9a1bfc2b7102d0dd61ba87c9070e1ee21bac3750d1e0db433f437586de0dcc3ee40b1876e0ecc1ba837f0f821ee4058838786e219d21bfc3b707660db41b987d5016219fa1bac3b707661f9c3e487dd01620dbc34743418a96297a172c1ef00b90ade40d82b7076a2054409832b08f60dfc1d542b790360dd422983b7102a0cac15b837508a62054195881b08f60fa404c83510ff61fe41c885350a661ff42a7856305ca106c28d87ff077e202401e834102fa0924405437f96d20dfa1c0c2d914f50dde1db83b306121f521bac5211032077c3fd881b102a07640ee87ff101a285426885370ff10b961f4803304821fe429885390a661274269856305ca2a440bb851b101e202c0cd8386868308e423642b786ea149429a87f88133206c15b809910320d443fd83c706960e0215bc81b056e026629781dd101a0fec3ff83f3102e026450a84d10a6e200a15bc81b10320adc1a0855306ee204421881db142e20321bbc3c714450d061e3851506820e0215bc7fb1032206c04c83c9076e0eb41bb85270966134c57383f70ffe00c452f85131586284c10c822b0ffa201c406880901b60ada573c81b01320edc1d683770a4a14d440b8803902a1fe61da8ae6875b206440d8099076e0ed41d6881708a60dd4292853515ce20521d6c3f70ffe03043fc83ad14be144c11b8b6b0ff90eb640a8099076a134429b83ac8a5f077c3fd4099813214ae40b85218656205204cc3c707e6206404c835106961fec1c0ca2310210dfe22b83b3076a0dfa04cc09901bb203c190881481330fdc3ff8099102603743fe83810a5e134c28940dd8132204c06e87f9065a20521c3c809145e200a06ec45707e620641fb87ff079a0f2c1d983b515d2014c01b80dd0ff62c7401280cd01b20e1c2958521068220441aa8a0c963b2ba405a8b1c9453021c01240dd88ae0ecc1da8b6d099214a41bf409987e620641fb87ff079a0f2c1f28815065a1fe4574805314521ff401b80dd004a01e405a8b1d0ff600c45b6854b09a2133440884b10aaa024404c880706e628425b6ca5f046e2dae08f880a963b020c5064a2987ee1ffc28983f70ffe00cc120831f07e6206440a83c5065a1fe455b8ae907920f1c1f284c909a2133c26685150962151c2aa834110220d5451187fb1452123c4068b6b0ad211fc18e880b019e20241238b1d0a912dae1f9881907ca0f0422283731586072c4034a2988de0f045144b698a5214c25b3c081010e0d6a1a0c3b7076610c41a042e5876e0ed41724a91834a2a421c0c3b3076a03441c04b6581ba00925b1c06d024d2d8601c805100ed10ee048843a96bf2d7c120822b11a52d7e45c822d12292d761e783c7085515a61f88568964310240ca456f8ade295a4bcc3091519007e00f83488e03104c380431782d207d202bc057062d1e4e0ad82ec8eef12b4557411780a601da07ac1170eda282402e8b2081df042c149400381ea000c0774699859a1a62389c7130d3a0b2c38b47118d361c7c16987108deb0b3437a476f8f2626f227ac1c112f10ff61fd83fc80bb102c02e437d85ee0df21cdc3b3073505960b284f48e171c2c3bb876f0f4d1dde14e82a90ef11dbe15087708e131c243bb82a105521dba3bbc777053a1e6a4f6c965032e24d2450c9ed06a20d2c4504b5b937e0d4444b49b9869626e25acc1af09ae142a4f6c8a9069a27b25a4c395146209da55fc11d02a9287604781368daf2d2436b4a0390da04ec4804979826a2d124adc95d1252066c4e84901917223140cd88ee915b223c443819b1159))) (q (q (ReplayFast.packedGroup 6 0x2ec18b40018baa168400085c50b9e172c0ac82970a12156c16c848914ae174a000c5d50b96168416c815905d205b40b38275164e143c25f800104ee03ac06a85ce800317542e585a102b209d4593850d0aba141c280850f097e142c2b8821905b20ba42e8859102ba05a416e85c9025e17fc15a82f1055616cc1c385c70ba610540ff820108f2121423282f90002112c0c3880505c5000625e84c30976138c0dc800100f603c409e42f9886a10fc22a427585d205b40b3829504e90ba62e585d505d20b642d042e98b42175423085cb0b9e008c2c185110be50a5e2e582d702da05a41748295052e0a2c2e342f182da059c13ac10104e90b460d081a711fd021e043858084d3100c1f5819b083d099e12085130066281a102c2050649095e0528581006a2a7a127c2d70dd10816196832110c1074e169874c81bb28044f7834f115502a620a8b1e80370b74103826e8027006c59b80dd00260dfc05483a90c4e18ac22082688153004c39f80a9040a0254304860b0b5211040e98594840b1cfc59b80dd0c4a0ea430341d382b22a3a009c619166e037405483a90025008616c82d08027008400980a503a6180206ec59501ba177431080a9012a16b41528a870262187a06ec0a9012a040453186230c3e11842d681310912056416c80dc83c3053c09240ab86562782054c24f06fe0784133824f040a0dfc0f0861b03a6166430b84c50c26122405483b50b56055c098839b073102a605580a90739078617c82fd04d207841a782571145081612782050c020ea430c41e185f20bec17e81e084d30be417e89f3072e278a133c2e105ce12bc2e6420585f6081212bc397113d093e59b82fb0c2208161bf88a083c3279c1cb89dc83a701d4369415f88021e4a08ac2e10736143c2f940d582b204c409f40238912124200dc2fd13e20bec4f4801b0796004c0be8219004609a412b89cf1342116c06a81c91305008e00d89fb022a076417d89e905f2277c01189f902be074c1a98772822b27ec00d83cb002605f401181e104b6099c127815f137623b44d08595005e13ca06ac0d50562081408a8a4a83a727e424789ce82bf0fb44fc40238036075c452401b926a006c01189fb02be08a42fc415f804627ec00d8935067a0bfc1f789f907260bf44f880d502be2cfc4768b0505fa27c406a845b05f627a417c89df05e214a41c18301093601fc03e81d285ff0bf44f8801b01aa116c49a815f05f627a417c89df067a0bc41a28b3f02f213242948adb07060bfc180833f07850d16011839313f5008e17e89f1003624d417d89e905f2277c19e831f07960bc41e983f104560d64476802313760d140b981a507090d1617e89f108b60f2c1e984cf0a8e11b41c24023823e0f8200dc93505fa27c417d89e905f2277c19e82f113420d144fd8359003608dc1be401b85e20cf417c89df05f627a417e89f1126a26841a289fb06b223b422b83f102be0c7c1ee80230036084c10a83a7055e17742ef82ff06020dec2c38983039a2294018807d14fd006e17e89f108ae0f8400d8013049626ec1c4856900622bfc452438987960f4c23e8385885627da1acc45707e2057c019851301a21324269852907060e1417f830109860cfe19f849a868b24d419e831f07262cfc476834504320d6417e89f101a22aa21acc3d307de0fac4fc8a6713ed0d161e58b0c83a722940e98982867b0e241a2833d05f627a41a688a4867b0f84010801305f20bec052807506b216a42ec860b0c0e180c19e86088a7f1bc43634389926a0d141c483dd079611d21c4c5db07c20bf41c48405823e0e521c4c9bb046e27ea1bec3e11376047c4764345926a08641f08021002616ec1a284c906fa05e401888a5019202921bec93507d60e244fb4345926a0f4c1a283eb07e227dc51589fa868b0bec4f485f7126a057c17e89f105f2277c178834514d225944f6840513760f0c22b845b13f609344d043458a2a136c2fb815f03ce14fc4c181ef039e07344b289f9114a012c202834f006201f41be83448b770bec4f482f913be16ec37a83530b7d17de21884370bee27e22ddc5bb03f201d41f0c2f9064a0f822fbc1cf13051516103828c87c3151436988650b760f844dd81a90bed0f862dd83cb07a60aac1f0842b12ca06844fb45458da6151443289350b76069c2fbc5f713ed17e61c988ec8bef0f2c1e984288a8b0f2c009817c898b113c226839d8b9a1bd430743998a8a0e641ce84c5075d16562fb82f905f61d0c2fc85fb06e20d642ca47438bee0d8c2fd44af83ee1d0a24ec4af09390e8608683a08e871bd42fc85fb06d6165239fc2f907120cd237ac2f905f60d7e05d835e8de30b6424a46c7892a1b1c3a146eb8dd608f424e46eb8dd622fc11388b28dd7089411f89188d8704d45a146bb859a2a82292cb5f0a491aae1b883630c8d19d63c1861d8c3a1b0c16c87908c3b0b2c37a460592720d2c49943f387b211ec1f9459d878e2b122bdcb2d01ce28222b1cb5712720f9c49b454f85b61e1a2a5c351111514e62ce83650c390f661ec88a687830f041024537869627aa29ac47b12d514ce45d8225122d14c61588ad9037514be0de81f48a570a8439f452782162c8a292c3b7127514861fb8a36896707240fa4015802a003403b431d84820c72257c22b047a0904468449d893a08a411d899a893b) (ReplayFast.packedGroup 6 0x215a07ec0fd123623ec0cf892a81fb0c8c0d2819712bd03ee07e80fa88af04cc0b543fb815a02bc0a6432392ae066c4d8410f821e00240aa80e305250c861fd8880840f081c22b40ab8156277c19189f681570c840554345868a256221bc19f034a23f21cbc9470336261214cc299072d0a7e3518697053e1a6a1a9c859065e26f2188c0d701c20e520c3c46f030d0c16188800880ff10dc03f83530a2e0c12246c0d30012035c092448b913a0d3c4e54397872e1acc154852a88ff1c3c38f829f0e7511f60a9812488df00ec09440fb81f60022236c931126d116e0a6812288af0aac53b439f94420e7a22ac9a5045223c2224c8ef10560ca4473443f887e11244ed847f13ad112623e848113b111162b380f2887f26d44d8847b135d10f641b832f126d10d64da824111b110ae08e8b3a885308e4497442381b60022062c0c502a910860a8815301d105c656e8170883f023c0aa441d811e022c506409b81a204ec01784b901350aee15c82bb03c91046080827288032d6417741fd805e07f457043e3818e05521f0c13507bb04cc00443c382320f0a1e9c10b02a90f2e07b80fd016d07fe24e81ff116d0f0e59d85808773043409243b5816e07d202cc05900aa05521d3c0e708be2912101c22d04050e760468154873704d40aa439987de05ca1cbc2990df21acc14f86fa8633016c18c438987a20e165368292870701445234343860a0d4c1a1851886ff101c19b437d866e101c213437b83de07921acc3c9084d0cfe1548662867b115c5604005800a0272193ca3107290c96016819915790b9e19382e6860f29ac0ca42e7872e0b9c2518aaa85d307d40fc42e7872e0c1a15ac413082e1a8a159c6dd0d7a1b2213fc08d157d09f622c83ed091e10cc237856109b613b429840b9816a02e40a6427588ee0ea458f4069943200b40344267800216f2100c0d30245016e02d8b1083ff24bc116891283d702e400441e985562a2a0e2c1310b1614ec59441b587aa1024203805f001106b621183b90841004e009841c828f004c0a3401f8026007a0c3c0131699024e009809282d7004c54d415d80262a720a6c013152904e600985648223004c0e2410f8026043a069c0130e39009600981108013004c012400380260f8a000c01101a6057413d800104be0ab2000c15d04f6034c00882ad04ba076c0ee800902d206d4462801101a6057413d82ad04ba0b7410c829503b600240b38169000600042fe86290be2061c285850709ae14042ff845903d2033c10040018006057413d80d300220ab410c829503b60774004800105ce05b40b3816902d611e40d6888912a623dc4008351128a09fc09c84331472053427d848d03d506b606782e915ba144a001c15d04f6034c00882ad04ba0b7410c829503b6077400482c702ce05a40b585a70b5e163c2d285b104fa000c175846303fe12dc285826709ae23d448181ad08222b020dac169036a23220f4c27503d200c4439427d82da059c0b4816b1112254c47b8351128a230c01787770a25080647f81ad0356157c55a41e9806609d20dac1b502da059c0b4890512aa223c4218970836b05b40b38169036a24141148954836b05b40b3816904822c6a0aec15d06f617aa0c3c011058e0baa0aec01101a60a540ed81dd00120b1c0b3816906f6178c15682eb0432097412f850b030e06d426b815d035a06ac482847b05a106d60b6816702d221f444488730ae6223a0c3c16d02ce05a44818953118e15cc4b8418384522302069c167001205a406988f90306061c0da82a902da05a414585e2836b1acc10085ea830f059c004816901a623e40c182a7030e17aa069c0d305f5060e150829d0bf9034e00881db03ba00240b6816902d602f41c380d3034a22344a8894912de00c41a8821d07de05e42568ac282bb00c400885d714be0b7426885ed0b46178c2f084b10be6141c28082b505f602f456184410bd1053621982e700620fbc52f8a390992134426684db0962155435a8aaf088a122c097844f144e139413e850281a705a44ac400981a60d6419e8001030606040f3801105ba07e419f825d070e080403a85e30bda168c2f085e9064a05642f9812f089e07a40da850f0012141a069c38106f900262458011058e140415982010b260004173816702ba207c04c85eb05c6053423b80d300110df61ac833d000206041e683d5085208042f285e9082e0f642f3435986b20dee0b4816d01dd0d66156833f867e0bea1a2c91d033626f219fc0010302061c2f4838702ce05a40ce80750bca0db42f3433d83b600420b2c0cf08b20592192c16902d6059c5a78841105d0bfe1e482fe80470b640114317858e1baa180c10916c502de00981e7000202da17fc3d115090bf60b18586859f0b2416742f186a2224a13ec4eb09d2053413e849883d707ac2a1427584562a9a008c2f1002216dc2e185b505fa09d42cf401185e217bc00842fd8b860b342da401182ce0f340b483d502d600441c081e50192109c42242758be614242ad812f02ce05ac35d827515110bee00082f983ce07e2178c16d02d60afa174c16702d223f214bc15914f509d621e809503c900460b383cd07b605ac224801103c90806155818782da05a4145413d82b60bba000c001030e07dc09e853906c60dc42cd4187800207dc2cb8615000204f41b5860c827b)) (q (ReplayFast.packedGroup 6 0x171c07a82fb020209e40bd81e303a2024e55880928b8f2bc417d85c7024a054c08580d30b9617aa2e3c2fb029a03e42f58215026a171a2f5c21b09e217a60e985e7887e1aca2e3ca0d016e07e2049c125025201cc04942cb8c6a18cc33282cb0c7d16962d287a486af289402e8356817302e41ad45b9800216e229fca4507a22b7a1b0c36d06c20dbc343452b83d60d7224ac8e104822752224c8ef0452268a0a3c2fb15a2051a1c4c24108910dfe435822b10a5017e02f8008865f0af41594303949a2a4a07ac0f506fe16bc18180f5039e077419d84990566125412682be85670acc1c4832f0a55125618180f5067612640ec81dd02022a7c5a4432f855e0b4c1594303875a07740ec80f5065e15a4126826506062742197c0f503ba07644e8833b092a24a2181c929065e265c18188e0892b0cbc4ea89cf08f61c9a197c1a710b90b3e435832f13fd074e0e984950a7e0b3a0e9c53f03a612522d7c5af0b8d07ae05a81ea8bcb25740cc885c87f71bdc06583fb024503be07782ac8b5f0cb419588668abf157c390459d8ea619541b8874e8b0708ec11e88f28ad7214c4a781991229159e423819b10cd157e32183710e4914d60cc884c89d714d44b344e59252265c11589d4894719e41b887d086ff15fc1bf842c887317140fc439b8f9e1ce21c4c4a30f390c8650482ac8417082c1da42e7927621ac0cc896a81cb039450e4111907e089c41840f583ba073c0ec81df01ea0fe41c78ab10a9e28ac2b482ab049a297415f8a51071201d42af80ab02220c8438982e6871307e42b58b39161602ac08883210b9904462d7859c81eb073c0ec81dd023e04741ca854f07ae03d415584eb04ee0e2c08880c70735044652e81f90b8a2c64039806f022103d60e781d903ba0e2421c80f5055910e608f854f072a00540fc84e50ace07fc51284388acf2c1c51885c516310e2608f8395023a07640ee807300de01d40fc82ad071207fc0fc829303e60c442c189790873159c1c2438983ba00440e781df0aba2c1c2bc80b7001210e436143858cae1d741b5875682d711ec44240f58556077400881f7018e047c08e80f507f22c342c9838481eb0f4c188839502d60e2409a80f50a310e6e00882770aba0bfc10b839b02d50b9e4e7895d139227444cb82e71399178e11188d28bc30e5451081fe8bbf2a3438685c48ad71714386835e887310e42b543298b1a1c3419a42a187a22bdc53b429f90d6279419489fe84730d2c4e54221853e0a84154829d0d71087e10f82390442234210fc8e5043e266a1cec05b02aa0c6405a800880bf034c02f408981120e722d5c23d138112662d584988bbb089c11f88ce80ff247c48488f900fe24822edc9bd10b2069c48e45d9967602922ebc3ef143605e22eac915044224ea0e1c1c31689174e4c8891d0456270201ec03d009d0a9e15387170dfa0a9439345d183b6075c13c45cf937226fa271c66309c51736321872306d61c922e5c0e30425151651f8544854f0b443cd82a70e89172608082d0835b114c0d645c790ca0cbc4fb45c5817607d22dfc15103e916f602e8336886b10d448d45bb81c608522daca0312b5169e25786750b4e1054271c4e30f0a0b4c3da45ab8b561e7416d86c88b6708a44cb43cf88760f3a2d8c42d075614a44fb45af8f7e1e5416c86d48b5b1e343d482cb0dd116ae16b82d50db916a648889ce8b4f12bc33a84150cc5169633485a386d61e7a2d0c6c300110f3e1e78a5d03e916764e489cb12ba01fc4be42b985b21e3a127c24f0e8e1abc16c8760850f0a1c15c81548a37066c4b444df8a36137c589459b85fe085a18bc3170b3308f411189a6862f24ec113891483ff0c5c0ff424f849e1ea416d86ca849f0b5412745978a0624aa271c6630da10d36018817886430c84271886d03360d344f54595887628922c9c3c514e1164646e89230452264a2c7c87911e20d3c47440e381c6037c0aa45878d66161c37e84150ea5161e20c87008a5314a45a8872d08261cba2c1c3d70a3115ce5a9872c8ad3167418545678ace0dc41b186588acf19741b287628acb1cac396836b0c8909a613483eb15c5157e51a8aee8abb036c362454f878a2b1a2a3c36d06c21cc229cc05d066900c6018803310f1145e28b86e486b30f441ac452b85b21dfa15ac2b50de6106435045298e421ef420a87ba884b1b9420a86e687af0f5c2124519871a0e5228bc7e30f4a07143ee45038a0608ec11188d48a07266411488e28a03245445c8225125113ce4ba8229119913ae1ca827701ce0e3213ec22704f90e2622f838885ff0f5c17f44e9807e2be20afc15702bd0a5e16c829689cb10e41a444e392c60d3444541818e7a1c640c08770899f08ec11e88de87570eac4fc44c595660e5213fc08904fd0236044808d1419130e1558290897b12f426182a505a21cba261c719054e1e9a25ec6ff05a21d1a25cc69d0e520b6438b42a18da20a8435b40f781ee0492257c4b9095d05263a787bd0f121efc0a4877489731c4416c82cb0e2912be35286990d3512b610582bc8747119c24241d383a61d02167c2cf0a9d009601283a289470b2c3c544998d5a1d1416c875489230864156446f8696218a191c15905dd0b4615182a90d6506a642482d112da066449e419f833e06a449581a310bd06a60d281a91069067e4d8891b034e) (ReplayFast.packedGroup 6 0xc044c688af056200bc09d80f3096e136c27683c114a50c064c488ab019e00bc09d8a0509c203ca179c00101c9045e000831f022e0efa130c1d904c223c4130830103ae098c47982f3049221dc13e81c910e90c06131826111e60bcc124821906a2072446988cb0537123c1f684330536154c17ac4db09da116429842f384c2096c47042e98a8e15ca141c28309cd08261e882090329095e0868b3b04ad0b0626d82af0375006600c82c0832701540c94133826612b216dc2f505e5095e00082568583002c21a42bf86e20d943e142bb95ea1212150c14f0e3e1c0c16a86a480db01b449b429f848227fa03bc05100ed09be1f5845306a20ef41894269843a269a02bca3f0b8a015c2e0426785520a743be422d8002024a10bc00103f107de21b8344838f14d44a341c189aa11a20b5c16b110502b605688f0836b2264229889a8347114c4de418b833609a20b4c16901c6062c2d085ba831705a40718289083e00220c3c0010c6d05b62d6816d0d7e1b2a0b6c2d9061d01a6024806882cf077410d415d80020ccc08b415380a22c0203bc00100ed053e0a782db05b21bea0a7c69505ae1a6a0a5c5dd132a237a00ecb31003a0c120a4c1cd05d103162c180c4826f2abc2ac829a817f052c05f8140826b258447d822b129904ae1e483c515f9048617b833c822316dc1d0410788b2033c22241058a9625a207cc433037503de1168a9881cb1eec338836b0f6d032e007801700ed031e20b87f6818b125449440bd8db61e6c3e580210fa502be1c4829e815b04ec45440a38806062a050c10701ed026e10c82de80cf06940d1886680cb0ad434e86db082a1b6200fc45313a5000600080c90136007c08580011676028c27280f9070e05740da842707ca10b4093829507a604ac2bf814d0086040401e831f01d60e4404a80bd03b607dc19b8383061a0d1c032824f014211bc0338604814302842f585f505ae0d8c37740a189820b6c3d783630f650196494806510b9026e19d809b0002007c0858b3b03b600440a68301003e042c00080c50256076c0e681d7013603e40808b3b012a16bc24c8137057e0a14422871715121a7204dc4e5003f0004064801e812302444ff83ed13f902461f383e91401023e478823f1401007e00080a1003e0044051818704020404156408d8222088c11e885480cb01944ae40758b5e2ab410240718b6624a200fc1db0003000400f801100e2054c05680af029a031c0904071803e004400080cb00e2042c1e98125026a04040fb82a1052101c6000801f019601c4008808d0202049408380d3011e11c423980750122085c0ec826e81232ac43614075819601d421680910e121c2c0a783aa8123032c038801f002200040468101024a041c069808f00ea10b410c80bd16b614a41c789b111ba226404d89c2811f09cc27a859a811b032c000801f06020234086812501f200440a6810502da00440a684f10532074c4d4408d803e000404880cb011a2bc41c9829900ea0044180814d01ca108c047821a8123007c0658001024a041c046807505322bc40e780e50bc22cf40b3408d803e00440008301019601d40468aa50532287c1e48a0b078a2adc3b78091029a03e40b684f116b60522048c125072a041c1c6408d81960004180801f00220794046801f03ca032c03a807100220004092810701a607040488211114210b414c85290b2203920b3c1e30606263a072c42d0b0e26f200fc1dd0196031c00f83d30002032c03a842d0b62039419583d90e1626f20a7c32b07b10396216870916b614a44de40cb8002167a00fc001029e2924092810105be04d41ea83db079a0f7c00f826707022282036c19712cd0006065811d07c6032c08f800116060e541bc816700ea0a5409a80e501ea115a000c0cb00ea01c4036811d01ea000400881e5018e07dc2168155087604d40e38a3511422c2c29480ab05662742000c0f50196000412f82df023a031c0e58155026a0aec156816905810006065811f072a0de407a8075023a0a54063800102aa04d40728457946a228428b86d708ae0d9c3df8795038a1ee222bc7d50f3e07143ec43fb8a0614cc2cb40cb81960e1c1fd40cb88ae03fc07c8b2b019605742d785b88b8328fc0fa448b8916274a2dec0d3029a04920b6c215011f1b0c036807102da023c50645b794a22bba2cfc6f7024d115e53a80ca800300042cf85b70b8207142e14135826a115a272c10b02450e0e1c185bc896b27544cb822d11c111be23788688717261c03d88a8804b27444ff89a3130a09f44fe401d803a0e2c012439f8eda0e7a18bc31709c905ae0b5888687bb002c00b843485e70bcc4ee43cb938208ac4c8409383ba024a150ca6d05422a8a061c15b096a030a0efc2bd09e20f72046c08d0299024e07a809282f7054c1e58124812705ec0ec81df039e040413c83f905f6024a2f5c6cf06c61b32210c1f508420ed20bdc56902f516ae386833686070c0c0e94595843a26a2217c22f0b55108e21781e2828f2ae40a3416d82da108a034c1a100d105961168164822b056408a44cf846e26a221ac30d0a5510a62ca85c483c710d40f184cf085222da267c233046222fa21ac435099e249c11f88b48b8f01cc037800886fb06f457b421f86fa0cea0f1c235045e08dc47241d1843e2cd20bdc3ad07ae03d419d806f00e6)))) (q (q (ReplayFast.packedGroup 6 0x142c28784d7097e06c40bc84c909a213b4041812d0936012c0c2899d0406239a096c12d07162a2418e813e81f71a8439a80010c9a1cb404b871b00421ce2044c22d00de046407d8b3b0111068e1f7882c832f10240fc81ef0519051e0a381d0829b049c092806f029905c6524858907a505a62f9853b0a79058e0df8b3b034105764448895033621fa063c0c70fa5055e113829a82830fbc50840c9819205020a5c36f057d051e118814a80330fdc5324017802e006207cc1690b9502a615480a8817f07dc1e5409382ae02fa03ac31f00e9004600881de810b0b8c2514083894a27bc52c88331311020600087370c9e0dc4397407982c612f2019c4e50559003e0ed80c915722d1c03c80810106283400a8093001e2b440a3814101f226fc042898714aa0574478803313a60eec4d2845f071e05bc51985d102f2085416084c882bb23c401989f31592034425b817109b6065c0d281b912d227f40f38a4681f3032404981db01f208d447840f991b608ec4d9400f81922d1c0408083141a050400788db01f208ec0b940f98192051c0a08b47002a024c0078085109e02040418a0d11b600cc07c85cf0346175a07cc0c902822d1c0408083141a003c46d803307de0054049808500f2051c01a815d0b9e04f411c823b01f205e211cc0c90282003c0b9c1db1351003e0648b470102020c506808500f205040a3800f027a08e40b9803502ba0fbc07c839902f2065c01988c50812149c09240f98a5a132426684db0a2a1554223830f01f20b4c0ed830c861f25fc5658980861b25f44e58acd139108e6007813d07de03245a38081010628340428147047214b4186803302f2175c26484cd09b61554229898513d6076c56789d0861b23bc47681a509021cba11cc0c9168e02040418a0d02e708d411781db11c1003e0648b470102020c506808500f205040a3800f01922d1c00a8081010628340a38537061a076c2408173035b08d411788e082e706941f7831f02e6132c24f81ac801f00d40ae81db0a5a0fbc11c834b045e26044748033077605e44cf84d109762b244f3800f071e1742186c34b13d10a360f281a114cd098e13187a4831f063c1464305965e15120e9c2c703a60c0e0de81e4817307ac004841f06b500c600082fb07ba053405c402f8062220401788b881cb216c0de85be815b039405687d706d21a0202ec05d06b905f6080817c811302240f2430180022d8201fc03f000204a40f0804c807f00e401f81288027043400983a485f300041e1414d883a053217ac06f00e60f82178c9bb065626f2119c42903de177a118c233046223ca174c977137e290c44b402b806600aa171c36f06da1a4a137c2870b7509a65998a8104dd07f61288b1683ef08dc1344187914204f60fe86e10dce1b9409e83a90daa1ba436581f709121b8a09ec6e70d3e109417181fd0dc211dc24385750a221b2c171813d030d0b8e36582e30dcd07f60fe82e883ef000431b815b03fa1b8423b82e105c60bbc2838509032a156c227844d0d4e1b7c05d835b05e2295c357810103d207da178c24f02da06f410385de85d31b54372800106e618da171c2a90d3d07f6000863703fa1d7c36f42bb83961712009c00105f604345168a51024a014c00a8012814b00ec052402d805a2d2a04cc09905750ac604c84828507026417142778132150a139c0990941065604c84c680b301640ca40a5814a046c59d426386e619a20f6c28303d9098618d83550a9108960198ae482ab000417d80b7037e05520fbc43b0bbd0556069815480db0d140fb806c83fb0dac37241c190e621c40cd887a8343024c0f2416580a62c020b1c4c30e15053e112822711e505062158b468257092c000835906fa07e2089c15702b203ce0008668815b0dcc1b3867a811f09dc0788272809f03c450f403d891204c40ac850f0a1212fc282855b01aa050451d83af0926295c06881fc804f0ba45aa400f873e28c2005c02711e207244c381d513a603c4027808f0016269415886a90276147a005c04f011e002c4fe80f1001e00f4500400f81e2003a047c02711e207544e980f1044a023c4d2800f9612003c579404f83920754078804f14020ff45268474809f075401388f113a6002c4fe80f1047e00f2013c00b01e22a0c1fe802713fa00f64fc847b0d65009e0788a8307fa07544e98227134a03c454183c90e0e09ec095896907fa07544e9800b13fa047c43489f9034229f4198847b029e0702005c1d501ee0724078852113a6023c500803d1152044c056804f004e003c0058a0b130e0e2c079898702c6274c04788690a7e25a402481650af2293c161416593e60bdc0688ad48227148447840f781e229ca056c0f1007a148405681d513a5001e24783ed08b20ac421980f705ea13bc2a985610226110c23580f9081e001c0b24107805e04ec083407d91260bc4218807d142e156404e425b87361ca2124c6ef059a1b0209bc4b303f103c60eb81c9026e13740ec813704b6274c124825b026e265c4be8261019e0004130802f043203c425b84db05f22c4a09bc26304c2092410c830107da123c181827d112600bc09d8351026d0c0e448848f07da00bc09d810712e50c060ec898704c6076413082490432147c079c9a5027600bc0678459056228f4079426384b609240ec826104c608644d380cf13aa) (q (ReplayFast.packedGroup 6 0x1361f683e7025900c60ea81c9135225dc219807b1422154c2ab84db096206ec502809d055e264427488da805b069c4b3401580a6005401682050b5e101c5ae8b0f00b500561c98015014a013407a842d07560fcc01880bc80a70054052804d01ea2282026c10100a6005414a80eb009a04f400b8113049e0bbc28784bf012e01d43ee82c50fc5025e06a87de80eb044c1b9828d058a08c2029c0eb00a50056080802d145a03ac0938171002a042403a87090932014c0b98b5a80a704f43df87bd0e9e044c16287b8809b0c041b9875c80631b6c04b8304805b00dc02680d9023200dc02c838b00a602e200bc193031e1e843d384770f4a03cc1c780170ee21c2c11981030e7a060422781ec802f0e3c3d487a309121c643d287a7082a063c3d0847702160034018812503d20a540be824f0ade0e8a006c0170706048c00680b50059063e0c7819384c61e520c7c0f30ebe168c3d2418582fe01e20bec749068e0dc43a3400385ba000a005c0f50015059e10c8014807b0b6401e4107847e041a07cc03702f9037e123826e80b7016c18c4007847e001a013c1dd03b2009a056c1dd04e20052055c1cf00ff171410b4059815a0d8403f4015875a085c2b4805901ea08b4055819102ce073c359822d015600540b48745054e0d140ad806105de142c26b836b0ea217140bf841b0df9005607a82f101ea08b40558059002a0a640c7828b0216064c0288125006e0dd2055c22d03b215a407a8059039e077410d81b90b0e12642538057141e0a644de405981f202ac06f821307a203d402c40f98156037c108821703ba073c2df8a9680b32974524805881bf036c06f80f5024902ae11680f502e2061414480f5085a014409282f901b600dc2a783d701f205440f58381015601fe03f8168830b03d41484027804e061202ac70d00a9000e10681c30005035e1b18326805b035c05c402b805a00aa03fc07f015a0d8c18d400180020852101c0010405089e11385c6819b0004066401d844e0072044c2270111098e000826286c300041b0407f800201fa0b1c00102c50536113814c873300042af40b9844e02e217ac22705e9029600080a4834300040d0438580020e1209bc001026d02b600080ac8723089c1f040cb8002032a1c7c0010b490e2e113852a871300045a341eb844e07aa1c3c0010b39021600080848707089c22d4381844e0e721bec0010ac90b2e00082ca802b000400a410f844e043a1bac22709190806113820086bb00042c0435b80021aaa026c00100990d5e0008ab886ab0004568434f80021a221a5c0010cbd0d1e0008652868b000432a4009844e00221a1c0010c910d060008644867b0004316433780021902001c22700050cce000864686630004345432b80021a12193c0010cd50c8e0008666863b0004321431b800219ca189c0010d190c3e000866c861b000433e4309800218ea182c0010ced0c06000865685f7000431742e980021942171c0010c790b6e000863085a7000433042c180021a4215fc0010d250a9600086388537000431f428d80021a0a130c0010d1d08e6000865a846b00043254231800219fa113c00105f5007e00f89d083f3249c0d389c683230c04000819103f108560e48438810f0004043420383de07e20fbc2a3054a02020b4c7d10f321b643e487bb00430564010816905b20d3c5764027800207e40fb822d004d07de546822d01ea1c3418281f707f212bc0d141f795620d5a0c2c00101ea067411681cf01f607e42e2818483bf114c4e841d183e206f42dd41b984e2179a0d1c43f0101065e4b489fd134a0dd447841878e12042c14a81868323032c01c80b7026d061e0808124830b17341b383730c8d05861f881a280ab2a3402a414f9576250a0a5c413082e02020a4c0e70af2288405b8286827f23842c7816c825b270406989bc81ef12d40a789a7047e234a074c83910de12ac41240e588f20c22069c0d3020229ca069c05f009604a202fc3f5000203dc532842d14e609341328427071e101c0fc80d3084207c40df804b149e017a069c00100e6125c0a4804080bf000417d805f01a603a2066c15b02b218f2015c02b11710326415822910a502c60ea883e8107097c16f407f829602b203cc1bd0b8901760f983d300b1016e02d826080ab064402a805c8097012c03c800105f2032423e814880f300d400084090a4e1762025c42d00020bec0fc804b037e02cc0fa858d0032065c1e987c505ea0b7a025c04b0032012c000842d02de0ccc0fc8a8d075a01842068083114201e42b281b109b214342d283230279012e025842d000207e417d807f00a207cc039848c80ff01fc041c42d066600040fc8a8d07220d1a03fc04b085a00040fc8333063e0eb44508083016201e403f81cb113a26ac4d689b30686255a03fc1e703ca026c45082e900fd02c6216804b00020bec058803700de16f2058c001085a0eb40fc81bd03ca0b744508333151a0c7c25e8a7300fe0e1446d82411381020e163830302d9012e2168333000207e454683ad05f601842068295023e0474039806f0ed20e440048347019a22840c381130aca1694200817f010603940b6804a810729cc19380ee809708644508113052a1694177850b09ae06c402581cb1396274c1a0889c80970864017829503ca091c0588a3311420b6c20082ef02c2) (ReplayFast.packedGroup 6 0x33608f83b6818f07bc054c9fd018e229a04cc98b0336252a04bc945033625d2048c01702de10cc52181c1115a057428980cf0992089426d89b7036d00f600b82cb0cea0dac01e4071812208ec03840918bc6238201fc03f0a05018e114894c80ab146c4fe404f8026061a026c859018206d201fc19b118500f615c8248804729940774013863e004c21685ae802700f40868023063e00fc10b804d0396004c1558a610b8a0d3a026c31f007a00fc10b80610046004c00b82c701020b44175850b09ae0b7c18f8321055a0de4026828500f20d3a026c081063e2cb40bf81af0296025c15a81c50fe900fe18f803d04ae00040118217002e00fc33181bd03ca03d4009403f863e10b42d4403d8046020400b803d009a00fc2e48076807f013418f821700460204216803f039207bc0ce404d807a085c011831f085a047c02681cb039206f42718054807b008c01e8217002e198c0de804d863e00fa01ec03d01ea008c040831f085a01344e8814b056a0b04031885d0002045c04e80350b69013618f8023042e072c01fc057012100f600b82170046020418f842d024a04a40f0803f0212042c580804d009e072c02b876f053a1dec01e8778809f0c7c07e8a3f077d0136163866300fa06f43a5830b03c900f61b882d280470c7c21682170152008c01e804d06e60cf2026c03d063e10b410b80a90046005c02782a9009a2744175850b09ae035c1b3817f05760dcc152404d802e0aa410b802305c2013c06682cd05ae00841b982cb037a081c16d830908f2122402681450286036424280990ada113427c82a5030a1faa06cc48908f20b1c230846508c6040404781fb050213fc27e84fb0a0a136413b858b076206c4225854105fa2332026c479002e0aa4170840105de03940bf8507091e01e40ca844d009903361b9829a807b0c7c21682170152008c00b804f02b200f416c80cd055210040bf836706e60b2c03c8330819b005c16a802105b20ba4257836b037a081c2ef8732807b005c0ac831f085a085c0548023009e2744176850b09ae03340bf80d706e6005c174803d0469035e154841a819b005c0ac82ed06ce0aec1b980d70661008e00b804f01f6033415482ef0802142c287850902fe135c282855b036205bc06c836901ba1bb401187ec81bb005c03c82bb0c3a2742011c2d913a20aec3f38131004619bc2a0815e81b30aa4066831f057e0b8c16c89d10576036413a831302220de40e2826081b306a406c83a9062502a600b804f00c202a407d80cd00c60aa415f82e305b2036413a831281b30b8c15f8a9f01d6040413082c5004102a61b980a881af00f419540a9802e018418f8015153e0cb41b6828d068204f418682d902b211dc05440bf802e07dc05ec84b0041021e080802080ab274402a808680cf019c2ed409d8002054c05c4017817a027405f801681ab14bc10b40c79486261205fc36d06e20c8a05ec09d02d20c3c1b787a4813b005c04e80bd042e02ec1198a2502160f4c21d800d029a0bd400082ab05be068205ecb6706aa1d7c1ae83890676087c1ac83f50a31027604e837101ad02e61bd82168127174c05f85d481232a341a7408b81f60d6c1be407d83c609e4010c17d00fa1dac358875d00421d9203ec07d06960c040be82fb004208e203ec17d06d60dcc1b88761070e1d5c09e824f0ebe17cc3ac850f097e01f404981150eb501f61b9838706e21acc3b0813d049e0dac3ab875f0eb217cc285857108ee141c0ad82e100fa2bb43ad407d88a61144158400180020642027c419010d00e615d821680172cec1c44007865207d2000c00115f600045818a7706520004581826d08fa04da000c1d703aa0724000803902a20b0c000811f009e0f1c0eb81d5039200e4045839501e2012c11685790172001c24589d113a6114c3ae4007809602f403e813f01220094003800a817b03740b64007800e123c083889080fb269c46989a500fa267a045c08b069102e600080f1023e0e542bc81d501ed00e602783c9078e047c1ca80f1023a2afc07082f5161e14642dd822d0afa228407b83848003012c0ea806f039200e405c8411002200040a385e8800304640ea80b90822287c1e2804b051e0c1c19a837700020c5205cc1d70072157411380b9083a095407c84e9078a0f243618b1702720a4205cc55d072a0bfc1dc838c816b0a7c47740ab87b22c540c58104813b1eb41b2830e812f021412d8419018d021604287be811b079c10b4087829603ea03ac075067501ee080808e80ef018401b407580c200c202dc08d10b9016642e81a713a1015642e89d1034e24a2029c39503fe078c0b382190af2039c518839f00a60594181821680a7089c13f842b03c90136152832b09120a5a002c13b097612c400280ec806f00c4025885880632164018804d00a6013402c804d00ee00dc545805480a726f403680fb08a626fc0a580ab16a90136116891d00b6003c5ad89bf112e014c0e5804d12ed014e116891d00b6003c02981e480b726f411689bf08a60c7c48e83b312b201b415b82690aa2153444b84d30aaa07344bb8141164a173c04388da80a70b9419a404d923a26f422981410aa6136c58981e70a7100c642c81c912ee07644df843303ae075444b8b5b135201ec026803108a626f450580d31382055c50b89910aae0954258809d11b5))) (q (q (ReplayFast.packedGroup 6 0x34008802d00be010c002816f00ce15ac03482e704fa071a008c045005600841ab801105562c82008c02b004200dc022800d00b2004413283570026073402180050556293c2bb832e80230d5c0e680210086023c01d80110b4e0092022c03700560034010816f03ca080c02d802c806f00ac010825d02de0114006825f000a076c40f8a3302f2132426d821703ce072c21680370332011c0108005055616aa022c21703ce00ac010825d000a05bc0ed881f0396097c006816102f2132426d807e80570034021800502de00ac02680a500920134052805902de08640e98216805700ac022811b0432085c02182ad00460f1416f8293031a026402e4045808a00ac0068219042e0ab401681f3031a148c04c8082808b018c006402b8056017c04a402b809e0036015811b002a0014006808a80570a54021800502de01ac02f802b1466025401081770556023c2648013002e085c16381db05ba136c17581e70396142c283803709f60112035c0050b5e0cec1cc404d80861274026805f034e140a02dc05f008601ea02ac1f700e2225c5998a4100a9011e00281c712d22c4c4454045864a0b8404084a900d60114023815b0fd609cc382812f0d2d012602f804900b6066405c8134813303fc1c8404f808611240d3804e80c7010c002837f034e018a04bc0910041024e0698092812b010c1db40918122088c2ca40918086265c117899080e3010c4df821d1349018e02189a3045627fa02ac977162626fa027c043000a0322026c043000a217411d8223105101262cc8043809e01240698043085a00840b7804d00c604ac05281a0809f01240698217000a015412582ab149e216c262404980e20124583804e80b3001402c404f805a01c402482ad008601c40b7804901ea158c14280130542013a03fc005006e069c0544071809203d40b7824d07fe092c0028003855629d4527855d072a0bfc559800301aa0e3420587688093010c02a80490726008400b800502de07dc42c8071033e08f40fc40718542068a016c071033200b2038c0050acd013e002804f10b901a60028869033225a2033c0050bc9015600e8259008605bc04f404d809a0082027c32512b9013621784cf13a9012601081ad11b608ec4d440438086094402482ad0086012410b82850396036c07f83b48093010c12881db0042005c027851d03fa0f441e48049084e0c7c0b3816f14660c1c0fb8054809300840b3800515a601240fb8169010a2704233804d060901560028859064a2562027c00502e101260108005059e08dc1a94043803a010c12980050065010e0ed801d048e0084027816f01ea28cc0338049063e01a4254832500862bac02a4069863e00840278005067202d4517806900a9019e1238021009e06640334049803a091c010804f085a02d4024806900cf01541d3839480ab25ac12088c4809300741238021016a05bc002802b01ea28cc0ba84c909aa013c0338a2f00aa0904455896b0092028c13d8a2113ea072c17b80d104d6262202ac2470042019c51780b502de001401580f5146605d4264804f11e223cc02a88c480cf0014057405589aa091c0248403014609ec51088eb03960484465404f800a20ac120886a806f208c4348b13109900760028128801f00140b78066800b013c0108037000a047c00e816f001e015403f816f00e101fe22e80fb0102085c0378073023a0a540108061002e0ab4583816303a21714113810f0342083c2bd80a7012a030c19b834306660b2423b844d05d6141c14182e880ab007401b811f009e018c010401d806e085c0e5800f00e6013c02a80d3019e01fc15680ef08ba164c06f80b3003a2ce202ac03703b605bc002811f005e003c1168a3302ea132426a804b00a900de0308037009e0084036c1f7002d018e0b780c480ab001404080fb009e00840b780b50a4a103c10b82ad160e079c13d818909d62592029c1f5042d013e080804e80a302ec1af8abf079e2c3a027c04f042e0aac00282330115013e007807303c211f405081e9042e0554003400f800a03ec009872106e20c72002c00500ee003c00b82a3007f013c010400f842e001400b800f00c200dc11681a50546012c0f3816f018e01b2002c11f01ea003c0b7803f055600140f2825f00a601441048a6f0652032c28c4053807e086408f816f01ea003c00281e504be091c10b81e7009605bc519819701220e5a002c03f0432085c007816f023e00bc07a81ef0396014c04780d30ac60d34480895b10da015426883510009014e10b81bd007e0aac08f824d098900fe10b803f00a601cc03782ad160e018c0f8827f021d018e01f816f001e014c156811f0342018c07182871681018e10b8b070b8a0ab403980b701ce15ec20280d30b262ce2029c063007e008408f80f502de2c1c21680cd00a6072c01c809701310336216803f160e018c065821715e606f41cb4063807e085c0d98063160e171404bc01302d2021422082f280c703d401f8b07085a015201fc11d055a0a4c08f8013007e05a401080f5052a005c030817f013a0b1c175850b09ae06bc2298454807f008406680d3042e047c07a800f02de035c01f80cf06f500fe0b7809703960fec0cd803f0476018a01fc8e1044600fa04bc4f3012e066c0c140d7855a085c08e800f02de06cc0d08293019f07cc55f82f505bd) (ReplayFast.packedGroup 5 0x17410b402780ae085a012c219054d007e10c8584800b0014236401d83d2008200dc25d0041005600289228023001448d400f800a2492006c0050485002e0c68216800f001c000800c800f0034005806d0042001c0018089003a01b40108017001e006c11082d904ce11fa007c017067e12ba006c003017e002e0018074800f001c010833b000601b403b40078202000c19d8217039605ec0f480068013001400b81f71239000e00980050012000c10c8499001605a4000800d000a002c0018219055a002400b829509320bac28584d7010a0474030800f052605fc0d58398801f001400b829505d6142c27b821903f62c1c122803908ce0d3a006c1df1259002e004801500060864019400986760474004800b000a0cec08e82170002058c113811f000607940f880e30a01002619d8003043200240068005052a005c16382eb0a1613dc230824503f60864077400d80e6085c08f800104320e540a485248013033c10b40038042000c0068013042e03ec078800f0012027418e836b0e4601e4389801c80130084001800d001e047410b80f100e601bc0b18009003e07340998010803f0084001800d042e03c400781e5037a0046257801c801f003c01c808a801f085c155870d00a2022a006c0210202000c07d8013001a076c00784b9003d003e006802114ea0aac0e6821706721c340fa400d800a008410b81e70006020400980f1001a091c12f81cb067605ac00780c1063900360f281bf00820802001c02101e2000c006811f0022085c0128027037a169c00e4027800a24da012c02101e2079401a85c5004203c4012824d003a296c01e4025800a1714010808f041600f4494401185561c3419a809c801b00140108003002601840788295058e097c0ed801705d6142c26b81ab036205fc0088939000a03c400689348023001449d400d88f60974078802f0156114c3f04003810e001401080f10006080c428400380420034001824d00210076002892880230014078843d149e0af419d800502d20acc042892d13a2110429440038042003407883ff0006023a006c02101e2091c12e825f03b6072c10b81e7001a003e0028821016203a441e883b1062209c26f882e801b03c40068011001e00a4002890b121e22c455d8906802300144a080291219003e002893f122a053c45e400d800a21c4443887f110a2aec4414005801a03d4021816f001e001406980ac801f059c00640058042003407a8005001e009a006c011001a010c0b780930022003400e81db0121007600680110432025c00e81cb0022003410b81e700aa005a00ec00d001d00460108101003a003602281cd006e)) (q (ReplayFast.packedGroup 3 0x1c01f40058012004c0038169000600140b3802500150016043800480170054229800e800b000c0038017000a01f406980130042021400a801105b20192002c007085a072c00183b9000e009c094801d00c200143848030800703d40018009885a001e003804b000e002c0048019001a007c0e48a7900a50026006800b0011003605e800b800e012c01680a5045a001c016800b001a148402f81e502560c5a006c0870059002e163802d01d60a5400d8007002e0bac28584f7001a07ec248802302360f14149802b0016026404d402d800e0d6402f8a75153e0c4428c4007845a001a011c219004500860c380208057) (ReplayFast.packedGroup 1 0x7000600140ea81d903ae07240048001085a005c04689a905aa01944e28899001625ea000c0050002000c05e400b800200a442c400980da)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15499 : (runProg 6 (evenMask 217) (s15499,get4 s15499 0) p15499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h40 h76 h84 h86 h88 h96 h98 h104 h106 h108 h112
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u110 := (R u112 (R (R (R (R Z2502 u80 80) u104 104) u108 108) u111 111) 112)
  have u128 := (R u112 (R (R (R (R Z2505 u80 80) u104 104) u108 108) u111 111) 112)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u106 Z2375 106) 110) 112)
  have u102 := (R u112 (R u110 (R u106 Z2385 106) 110) 112)
  have u78 := (R u112 (R u110 (R u106 Z2387 106) 110) 112)
  have good : Claims4 f s15499 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6243,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1248,(R (R Z7768 u34 34) u98 98),Z1248,Z1248⟩,(R u49 Z2597 49),(R Z4556 u102 102)⟩,⟨⟨(R u65 Z221 65),(R (R Z6907 u34 34) u98 98),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1364,Z3091,(R (R Z4873 u102 102) u120 120)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z7185,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,Z1774,Z3589,(R (R Z5232 u84 84) u120 120)⟩,⟨⟨Z922,(R (R Z7445 u34 34) u98 98),Z922,Z922⟩,(R Z2105 u42 42),Z3878,(R (R Z5654 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6714,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1292,Z2672,(R Z4688 u124 124)⟩,⟨⟨(R u86 Z276 86),(R (R Z6993 u34 34) u98 98),(R u86 Z276 86),(R u86 Z276 86)⟩,Z1403,Z3323,(R (R (R Z5070 u78 78) u84 84) u120 120)⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z7230,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,(R u40 Z1823 40),Z3665,(R (R Z5268 u84 84) u102 102)⟩,⟨⟨Z980,(R (R (R Z7592 u34 34) u98 98) u108 108),Z980,Z980⟩,(R (R Z2237 u108 108) u111 111),(R Z4130 u78 78),(R (R Z5719 u96 96) u102 102)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z6764,(R Z87 u98 98),(R Z87 u98 98)⟩,Z1308,Z2767,(R Z4772 u84 84)⟩,⟨⟨(R u40 Z366 40),Z7053,(R u40 Z366 40),(R u40 Z366 40)⟩,(R (R Z1496 u95 95) u125 125),Z3458,(R Z5130 u78 78)⟩,⟨⟨(R Z695 u46 46),Z7290,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1892,Z3763,(R Z5521 u96 96)⟩,⟨⟨(R u86 Z1057 86),(R (R Z7651 u34 34) u98 98),(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R u49 Z2518 49),(R (R Z4234 u84 84) u109 109),(R Z5763 u109 109)⟩⟩,⟨⟨⟨Z141,(R (R Z6839 u34 34) u98 98),Z141,Z141⟩,Z1328,Z2965,(R Z4836 u124 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z7118 u34 34) u98 98),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u63 (R u15 Z1563 15) 63),Z3524,(R (R Z5159 u78 78) u102 102)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7352,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u40 Z2031 40),Z3842,(R (R Z5558 u102 102) u126 126)⟩,⟨⟨(R u86 Z1120 86),(R (R Z7738 u34 34) u98 98),(R u86 Z1120 86),(R u86 Z1120 86)⟩,(R u113 Z2539 113),Z4422,(R (R (R Z5814 u102 102) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6411 u34 34) u98 98),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1265,(R u113 Z2624 113),(R Z4580 u120 120)⟩,⟨⟨(R u65 Z232 65),Z6919,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1381,(R u63 Z3127 63),(R Z4881 u124 124)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z7190,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1796,Z3615,(R Z5237 u84 84)⟩,⟨⟨Z939,(R (R Z7452 u34 34) u98 98),Z939,Z939⟩,(R u106 Z2112 106),Z3883,(R Z5663 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6735,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1296,(R (R Z2696 u84 84) u120 120),(R (R Z4730 u124 124) u126 126)⟩,⟨⟨(R u15 Z308 15),(R (R Z6999 u34 34) u98 98),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1412,Z3357,(R Z5103 u78 78)⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R (R Z7238 u34 34) u98 98),(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,Z1828,Z3697,(R (R Z5276 u84 84) u126 126)⟩,⟨⟨Z990,(R (R Z7633 u34 34) u98 98),Z990,Z990⟩,Z2250,(R Z4152 u78 78),(R (R (R Z5724 u96 96) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6774 u108 108),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1316,(R (R (R Z2800 u102 102) u120 120) u126 126),(R Z4778 u84 84)⟩,⟨⟨(R u88 Z391 88),Z7067,(R u88 Z391 88),(R u88 Z391 88)⟩,Z1501,Z3488,(R (R Z5138 u78 78) u96 96)⟩,⟨⟨(R u15 Z731 15),Z7304,(R u15 Z731 15),(R u15 Z731 15)⟩,(R (R Z1922 u102 102) u109 109),Z3793,(R (R Z5539 u96 96) u120 120)⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),(R (R Z7688 u34 34) u98 98),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,(R u113 Z2527 113),Z4322,(R (R Z5780 u109 109) u120 120)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z6846 u34 34) u98 98),(R Z165 u12 12),(R Z165 u12 12)⟩,Z1332,(R Z2986 u42 42),(R (R Z4850 u96 96) u102 102)⟩,⟨⟨Z455,(R (R Z7129 u34 34) u98 98),Z455,Z455⟩,(R Z1627 u24 24),Z3540,(R (R (R Z5164 u78 78) u102 102) u126 126)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z7360 u34 34) u98 98),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u40 Z2037 40),Z3849,(R (R Z5584 u120 120) u124 124)⟩,⟨⟨Z1141,(R (R (R Z7743 u34 34) u98 98) u108 108),Z1141,Z1141⟩,(R u49 Z2543 49),(R Z4458 u120 120),(R (R Z5831 u109 109) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6539 u34 34) u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1282,Z2656,(R Z4600 u102 102)⟩,⟨⟨(R u65 Z239 65),(R (R Z6936 u34 34) u98 98),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1392 u95 95) u123 123),(R (R Z3200 u46 46) u64 64),(R (R Z4901 u120 120) u124 124)⟩,⟨⟨(R u79 Z551 79),Z7215,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1800,Z3619,(R (R Z5247 u84 84) u96 96)⟩,⟨⟨(R Z964 u84 84),(R (R Z7568 u34 34) u98 98),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u110 (R u106 Z2169 106) 110),Z3915,(R (R Z5706 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6751,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1300,(R u49 Z2706 49),(R Z4755 u78 78)⟩,⟨⟨(R u79 Z335 79),Z7038,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1452,Z3378,(R (R Z5112 u78 78) u120 120)⟩,⟨⟨(R u15 Z622 15),(R (R Z7248 u34 34) u98 98),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1838,Z3725,(R (R Z5289 u84 84) u120 120)⟩,⟨⟨(R Z996 u24 24),Z7640,(R Z996 u24 24),(R Z996 u24 24)⟩,(R Z2319 u46 46),(R (R Z4186 u78 78) u126 126),(R (R Z5738 u96 96) u109 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6790,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1320,(R u40 Z2862 40),(R (R Z4783 u84 84) u126 126)⟩,⟨⟨(R u1 Z415 1),Z7096,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1507,Z3495,(R (R (R Z5146 u78 78) u96 96) u124 124)⟩,⟨⟨(R u79 Z748 79),Z7329,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u40 Z1940 40),Z3800,Z5543⟩,⟨⟨(R u86 Z1109 86),(R (R Z7694 u34 34) u98 98),(R u86 Z1109 86),(R u86 Z1109 86)⟩,(R u113 Z2531 113),(R Z4358 u120 120),(R (R Z5787 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z6884,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1336,(R u106 Z3001 106),(R Z4859 u102 102)⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R Z7135 u34 34) u98 98),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,Z1659,Z3559,(R (R Z5178 u78 78) u109 109)⟩,⟨⟨(R Z885 u22 22),Z7397,(R Z885 u22 22),(R Z885 u22 22)⟩,(R u40 Z2046 40),Z3860,(R (R Z5599 u96 96) u102 102)⟩,⟨⟨(R u88 Z1158 88),(R (R (R Z7754 u34 34) u98 98) u108 108),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u49 Z2550 49),(R Z4506 u124 124),(R (R Z5855 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6563 u34 34) u98 98),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1288,Z2667,(R (R Z4616 u102 102) u124 124)⟩,⟨⟨(R Z270 u22 22),Z6979,(R Z270 u22 22),(R Z270 u22 22)⟩,Z1396,(R (R u63 Z3247 63) u64 64),(R (R Z5061 u78 78) u84 84)⟩,⟨⟨(R u76 Z593 76),Z7226,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1814,Z3645,(R (R (R Z5259 u84 84) u96 96) u102 102)⟩,⟨⟨Z973,Z7585,Z973,Z973⟩,Z2192,(R Z4016 u102 102),(R (R Z5714 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6759 u108 108),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1304,(R u113 Z2732 113),(R Z4760 u78 78)⟩,⟨⟨(R u79 Z344 79),(R (R Z7043 u34 34) u98 98),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1479,Z3417,(R (R Z5125 u78 78) u124 124)⟩,⟨⟨Z682,(R (R Z7255 u34 34) u98 98),Z682,Z682⟩,(R (R Z1868 u98 98) u108 108),Z3732,(R (R (R Z5311 u84 84) u120 120) u126 126)⟩,⟨⟨(R Z1046 u22 22),(R (R Z7644 u34 34) u98 98),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u49 Z2509 49),(R Z4214 u84 84),(R (R Z5756 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6819 u34 34) u98 98),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1324,(R u49 Z2921 49),Z4818⟩,⟨⟨(R u65 Z437 65),Z7107,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1516,Z3512,(R (R Z5154 u78 78) u120 120)⟩,⟨⟨(R u15 Z761 15),(R (R Z7333 u34 34) u98 98),(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R Z2025 u104 104) u111 111),Z3817,(R Z5553 u102 102)⟩,⟨⟨(R u88 (R u86 Z1115 86) 88),(R Z7726 u108 108),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,(R u113 Z2535 113),Z4384,(R (R Z5795 u102 102) u126 126)⟩⟩,⟨⟨⟨Z194,(R (R Z6891 u34 34) u98 98),Z194,Z194⟩,Z1340,(R u63 Z3025 63),(R Z4867 u126 126)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z7176,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R u113 (R u65 Z1701 65) 113),Z3572,(R Z5222 u84 84)⟩,⟨⟨(R Z889 u22 22),Z7426,(R Z889 u22 22),(R Z889 u22 22)⟩,Z2083,Z3868,(R (R Z5623 u102 102) u124 124)⟩,⟨⟨(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120),(R (R (R Z7761 u34 34) u98 98) u108 108),(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120)⟩,(R u113 Z2572 113),(R Z4524 u96 96),(R (R Z5991 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6255 u34 34) u98 98),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1259,Z7852,Z1259,Z1259⟩,(R u49 Z2598 49),Z4560⟩,⟨⟨(R u65 Z225 65),(R Z6912 u108 108),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1366,(R Z3092 u64 64),(R (R Z4875 u102 102) u126 126)⟩,⟨⟨(R u15 Z531 15),Z7186,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1786,Z3591,(R (R Z5234 u84 84) u126 126)⟩,⟨⟨Z923,(R (R (R Z7448 u34 34) u98 98) u108 108),Z923,Z923⟩,(R Z2107 u42 42),Z3879,(R (R Z5660 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6721 u34 34) u98 98),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1293,Z2673,(R Z4692 u126 126)⟩,⟨⟨(R u86 Z285 86),(R (R Z6995 u34 34) u98 98),(R u86 Z285 86),(R u86 Z285 86)⟩,Z1405,Z3324,(R (R (R Z5071 u78 78) u84 84) u124 124)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z7235,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,(R u40 Z1824 40),Z3668,(R Z5269 u84 84)⟩,⟨⟨Z984,(R (R Z7594 u34 34) u98 98),Z984,Z984⟩,(R (R (R Z2238 u108 108) u111 111) u123 123),(R Z4138 u78 78),(R (R (R Z5720 u96 96) u102 102) u109 109)⟩⟩,⟨⟨⟨Z88,Z6767,Z88,Z88⟩,Z1309,(R Z2775 u22 22),(R Z4774 u84 84)⟩,⟨⟨(R Z374 u24 24),Z7055,(R Z374 u24 24),(R Z374 u24 24)⟩,(R (R Z1497 u95 95) u125 125),Z3460,(R (R Z5135 u78 78) u120 120)⟩,⟨⟨(R u15 Z726 15),Z7292,(R u15 Z726 15),(R u15 Z726 15)⟩,Z1894,Z3765,(R Z5531 u126 126)⟩,⟨⟨(R u86 Z1058 86),Z7675,(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u49 Z2524 49),(R (R Z4250 u84 84) u126 126),(R Z5765 u120 120)⟩⟩,⟨⟨⟨Z160,(R (R Z6840 u34 34) u98 98),Z160,Z160⟩,Z1329,Z2966,(R Z4838 u96 96)⟩,⟨⟨(R u65 Z449 65),Z7125,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u63 (R u15 Z1569 15) 63),Z3525,(R (R (R Z5160 u78 78) u102 102) u109 109)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7354 u34 34) u98 98),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u40 Z2033 40),Z3843,(R Z5563 u120 120)⟩,⟨⟨(R u86 Z1121 86),(R (R Z7739 u34 34) u98 98),(R u86 Z1121 86),(R u86 Z1121 86)⟩,(R u113 Z2540 113),(R Z4426 u96 96),(R (R (R Z5815 u102 102) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6455 u34 34) u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1267,(R u113 Z2636 113),(R Z4588 u126 126)⟩,⟨⟨(R u65 Z233 65),(R (R Z6922 u34 34) u98 98),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1388 u95 95),(R u63 Z3128 63),(R Z4882 u126 126)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z7197 u108 108),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1797,Z3616,(R (R Z5238 u84 84) u102 102)⟩,⟨⟨Z941,Z7486,Z941,Z941⟩,(R u106 Z2113 106),Z3884,(R Z5671 u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6738 u34 34) u98 98),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1297,(R (R Z2697 u84 84) u124 124),(R (R Z4732 u124 124) u126 126)⟩,⟨⟨(R u15 Z309 15),(R (R Z7000 u34 34) u98 98),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u76 Z1423 76),Z3372,(R (R Z5104 u78 78) u96 96)⟩,⟨⟨Z618,Z7245,Z618,Z618⟩,(R u40 Z1835 40),Z3701,(R (R Z5277 u84 84) u102 102)⟩,⟨⟨(R Z991 u24 24),Z7634,(R Z991 u24 24),(R Z991 u24 24)⟩,(R (R Z2263 u42 42) u48 48),(R (R Z4156 u78 78) u102 102),(R (R Z5727 u96 96) u109 109)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6776,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1317,(R u63 Z2811 63),(R (R Z4779 u84 84) u109 109)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z7072 u34 34) u98 98),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,Z1503,Z3489,(R (R (R Z5139 u78 78) u96 96) u102 102)⟩,⟨⟨(R u15 Z732 15),Z7305,(R u15 Z732 15),(R u15 Z732 15)⟩,(R u40 Z1927 40),Z3794,(R (R Z5540 u96 96) u124 124)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R (R Z7689 u34 34) u98 98),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,(R u113 Z2528 113),(R Z4326 u96 96),(R (R Z5781 u109 109) u124 124)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z6847 u34 34) u98 98),(R Z167 u12 12),(R Z167 u12 12)⟩,Z1333,Z2987,(R Z4851 u96 96)⟩,⟨⟨Z459,(R (R Z7131 u34 34) u98 98),Z459,Z459⟩,(R (R Z1628 u24 24) u64 64),Z3542,(R (R Z5167 u78 78) u109 109)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z7361 u34 34) u98 98),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u40 Z2040 40),Z3854,(R (R Z5585 u120 120) u126 126)⟩,⟨⟨Z1145,(R (R Z7745 u34 34) u98 98),Z1145,Z1145⟩,(R u49 Z2545 49),(R Z4462 u124 124),(R (R Z5835 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6547 u34 34) u98 98),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1285,Z2664,(R (R Z4604 u102 102) u109 109)⟩,⟨⟨Z244,(R (R Z6961 u34 34) u98 98),Z244,Z244⟩,(R (R Z1393 u95 95) u123 123),(R (R Z3201 u46 46) u64 64),(R (R Z4902 u120 120) u126 126)⟩,⟨⟨(R u79 Z555 79),Z7216,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1808,Z3620,(R Z5248 u84 84)⟩,⟨⟨(R Z966 u84 84),Z7575,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u110 (R u106 Z2181 106) 110),Z3923,(R (R Z5707 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6752,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1301,(R u49 Z2707 49),(R Z4756 u78 78)⟩,⟨⟨(R u79 Z340 79),Z7040,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1470,Z3380,(R (R Z5113 u78 78) u124 124)⟩,⟨⟨(R u79 Z656 79),(R (R Z7249 u34 34) u98 98),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1854,Z3726,(R (R Z5291 u84 84) u126 126)⟩,⟨⟨Z1023,Z7641,Z1023,Z1023⟩,(R u63 (R u15 Z2417 15) 63),(R Z4194 u84 84),(R (R (R Z5751 u96 96) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6808 u34 34) u98 98),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1321,(R u40 Z2871 40),(R Z4815 u96 96)⟩,⟨⟨(R u1 Z420 1),(R (R Z7097 u34 34) u98 98),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1510,Z3496,(R (R (R Z5147 u78 78) u96 96) u126 126)⟩,⟨⟨(R u79 Z751 79),Z7330,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u40 Z1978 40),Z3810,(R Z5548 u120 120)⟩,⟨⟨(R u86 Z1112 86),(R (R Z7695 u34 34) u98 98),(R u86 Z1112 86),(R u86 Z1112 86)⟩,(R u113 Z2532 113),(R Z4362 u124 124),(R (R Z5788 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z6885,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1337,(R u106 Z3011 106),Z4860⟩,⟨⟨(R Z484 u42 42),(R (R Z7136 u34 34) u98 98),(R Z484 u42 42),(R Z484 u42 42)⟩,(R u49 (R u1 Z1675 1) 49),Z3560,(R (R (R Z5190 u78 78) u120 120) u124 124)⟩,⟨⟨(R Z886 u22 22),(R (R Z7413 u34 34) u98 98),(R Z886 u22 22),(R Z886 u22 22)⟩,(R u40 Z2049 40),Z3861,(R (R Z5606 u96 96) u124 124)⟩,⟨⟨(R u88 Z1161 88),(R (R Z7757 u34 34) u98 98),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u113 Z2568 113),(R Z4510 u126 126),(R (R Z5856 u109 109) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6567 u34 34) u98 98),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1289,Z2668,(R (R Z4620 u102 102) u126 126)⟩,⟨⟨(R Z271 u22 22),Z6980,(R Z271 u22 22),(R Z271 u22 22)⟩,Z1398,Z3317,(R (R (R Z5062 u78 78) u84 84) u96 96)⟩,⟨⟨(R u76 Z594 76),Z7227,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1815,Z3647,(R (R (R Z5265 u84 84) u96 96) u120 120)⟩,⟨⟨Z974,Z7587,Z974,Z974⟩,Z2193,Z4018,(R (R Z5715 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6761,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1305,(R u113 Z2745 113),(R (R Z4763 u78 78) u109 109)⟩,⟨⟨(R u79 Z346 79),Z7050,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1490,Z3418,(R (R Z5127 u78 78) u96 96)⟩,⟨⟨Z688,(R (R Z7256 u34 34) u98 98),Z688,Z688⟩,(R (R (R Z1870 u98 98) u104 104) u108 108),Z3735,(R (R (R Z5312 u84 84) u124 124) u126 126)⟩,⟨⟨(R Z1048 u22 22),(R (R (R Z7647 u34 34) u98 98) u108 108),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u49 Z2511 49),(R Z4216 u84 84),(R (R Z5758 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6826,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1325,(R u49 Z2932 49),(R Z4821 u109 109)⟩,⟨⟨(R u65 Z440 65),(R (R Z7108 u34 34) u98 98),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1519,Z3517,(R (R Z5155 u78 78) u124 124)⟩,⟨⟨(R u15 Z766 15),Z7340,(R u15 Z766 15),(R u15 Z766 15)⟩,(R (R (R Z2027 u104 104) u111 111) u119 119),Z3823,(R (R Z5554 u102 102) u109 109)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),Z7731,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,(R u113 Z2536 113),(R Z4388 u102 102),(R (R Z5802 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6898,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1341,Z3085,(R Z4868 u102 102)⟩,⟨⟨(R u106 Z495 106),Z7177,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u113 (R u65 Z1704 65) 113),Z3575,(R (R Z5224 u84 84) u96 96)⟩,⟨⟨(R u86 Z908 86),Z7431,(R u86 Z908 86),(R u86 Z908 86)⟩,Z2096,Z3873,(R (R Z5650 u120 120) u124 124)⟩,⟨⟨Z1235,(R (R (R Z7762 u34 34) u98 98) u108 108),Z1235,Z1235⟩,(R u113 Z2574 113),(R (R Z4544 u96 96) u120 120),(R (R Z6063 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6283,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1260,(R u49 Z2610 49),(R Z4570 u109 109)⟩,⟨⟨(R u65 Z226 65),Z6914,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1369,(R Z3093 u64 64),(R Z4878 u109 109)⟩,⟨⟨(R Z536 u12 12),Z7187,(R Z536 u12 12),(R Z536 u12 12)⟩,Z1788,Z3613,(R Z5235 u84 84)⟩,⟨⟨Z925,(R (R Z7450 u34 34) u98 98),Z925,Z925⟩,(R Z2108 u42 42),Z3880,(R (R Z5661 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6726 u108 108),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1294,(R (R Z2694 u120 120) u124 124),(R (R Z4704 u109 109) u124 124)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (R Z6996 u34 34) u98 98) u108 108),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,Z1407,Z3326,(R (R (R Z5072 u78 78) u84 84) u126 126)⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z7236,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,(R u40 Z1825 40),Z3692,(R (R Z5274 u84 84) u120 120)⟩,⟨⟨Z985,(R (R Z7595 u34 34) u98 98),Z985,Z985⟩,(R (R (R Z2240 u108 108) u111 111) u123 123),(R Z4142 u78 78),(R (R (R Z5722 u96 96) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6768,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1310,(R Z2776 u22 22),(R (R Z4775 u84 84) u102 102)⟩,⟨⟨(R u88 Z382 88),(R (R Z7058 u34 34) u98 98),(R u88 Z382 88),(R u88 Z382 88)⟩,(R (R Z1499 u95 95) u125 125),Z3462,(R (R Z5136 u78 78) u124 124)⟩,⟨⟨(R u15 Z727 15),Z7294,(R u15 Z727 15),(R u15 Z727 15)⟩,Z1896,Z3773,(R Z5532 u96 96)⟩,⟨⟨Z1063,Z7685,Z1063,Z1063⟩,(R u113 Z2525 113),Z4314,(R Z5766 u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z6843 u34 34) u98 98) u108 108),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1330,Z2976,(R Z4848 u126 126)⟩,⟨⟨(R u65 Z450 65),Z7127,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u63 (R u15 Z1572 15) 63),Z3538,(R (R (R Z5162 u78 78) u102 102) u120 120)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z7357 u34 34) u98 98) u108 108),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u40 Z2034 40),Z3847,(R (R Z5578 u109 109) u120 120)⟩,⟨⟨(R u86 Z1127 86),(R (R Z7740 u34 34) u98 98),(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z2541,Z4430,(R Z5823 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6495 u34 34) u98 98),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1268,Z2647,(R Z4590 u102 102)⟩,⟨⟨(R u65 Z237 65),Z6929,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1389 u95 95) u123 123),Z3182,(R Z4891 u120 120)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z7199,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1798,Z3617,(R (R Z5245 u84 84) u124 124)⟩,⟨⟨Z960,Z7488,Z960,Z960⟩,(R Z2135 u109 109),Z3885,(R (R Z5679 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6748,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1298,(R (R (R Z2698 u84 84) u120 120) u124 124),(R (R Z4751 u78 78) u84 84)⟩,⟨⟨(R u79 Z328 79),Z7035,(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R (R Z1442 u84 84) u96 96) u124 124),Z3375,(R Z5105 u78 78)⟩,⟨⟨(R u15 Z620 15),Z7246,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u40 Z1836 40),Z3703,(R (R (R Z5282 u84 84) u102 102) u120 120)⟩,⟨⟨(R Z992 u24 24),Z7635,(R Z992 u24 24),(R Z992 u24 24)⟩,(R (R (R Z2264 u12 12) u42 42) u48 48),(R Z4168 u78 78),(R (R Z5729 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6783 u34 34) u98 98),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1318,(R u63 Z2814 63),(R (R Z4781 u84 84) u120 120)⟩,⟨⟨Z406,Z7079,Z406,Z406⟩,Z1504,Z3491,(R (R Z5140 u78 78) u96 96)⟩,⟨⟨(R u15 Z741 15),Z7321,(R u15 Z741 15),(R u15 Z741 15)⟩,(R u40 Z1928 40),Z3795,(R (R Z5541 u96 96) u126 126)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R (R Z7691 u34 34) u98 98),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,(R u113 Z2529 113),(R Z4336 u102 102),(R (R Z5782 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z6875 u108 108),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1334,(R Z2989 u42 42),(R (R Z4856 u96 96) u120 120)⟩,⟨⟨(R Z480 u12 12),(R (R (R Z7132 u34 34) u98 98) u108 108),(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R Z1630 u24 24) u64 64),Z3553,(R (R Z5169 u78 78) u120 120)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7389 u108 108),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u40 Z2042 40),Z3858,(R (R Z5586 u124 124) u126 126)⟩,⟨⟨(R Z1154 u24 24),(R (R Z7746 u34 34) u98 98),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u49 Z2546 49),(R Z4466 u126 126),(R (R Z5836 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z6551 u34 34) u98 98) u108 108),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1286,Z2665,(R (R Z4610 u102 102) u120 120)⟩,⟨⟨Z247,Z6968,Z247,Z247⟩,Z1394,(R u63 Z3239 63),(R (R Z5059 u78 78) u84 84)⟩,⟨⟨(R u79 Z556 79),(R (R Z7217 u34 34) u98 98),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1812,Z3642,(R (R Z5257 u84 84) u126 126)⟩,⟨⟨(R Z967 u84 84),Z7577,(R Z967 u84 84),(R Z967 u84 84)⟩,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z4008 u96 96),(R (R Z5708 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6753,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1302,(R u49 Z2713 49),(R (R Z4757 u78 78) u96 96)⟩,⟨⟨(R u79 Z341 79),Z7041,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1471,Z3397,(R (R Z5114 u78 78) u126 126)⟩,⟨⟨(R u79 Z658 79),(R (R (R Z7252 u34 34) u98 98) u108 108),(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R (R Z1865 u98 98) u104 104) u108 108),Z3729,(R (R (R Z5304 u84 84) u109 109) u120 120)⟩,⟨⟨Z1037,Z7642,Z1037,Z1037⟩,(R u63 (R u15 Z2420 15) 63),(R Z4206 u84 84),(R (R (R Z5752 u96 96) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6817,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1322,(R (R Z2881 u24 24) u64 64),Z4816⟩,⟨⟨(R u1 Z426 1),Z7104,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1512,Z3498,(R (R Z5148 u78 78) u102 102)⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),Z7331,(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,Z2016,Z3813,(R Z5550 u126 126)⟩,⟨⟨(R u88 (R u86 Z1113 86) 88),(R (R Z7696 u34 34) u98 98),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,(R u113 Z2533 113),(R Z4366 u126 126),(R (R Z5791 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6886,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1338,(R (R Z3013 u124 124) u126 126),(R Z4863 u109 109)⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z7173,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,(R u49 (R u1 Z1678 1) 49),Z3561,(R (R (R Z5191 u78 78) u120 120) u126 126)⟩,⟨⟨(R Z887 u22 22),Z7420,(R Z887 u22 22),(R Z887 u22 22)⟩,(R (R u40 Z2051 40) u48 48),Z3864,(R Z5608 u102 102)⟩,⟨⟨(R (R Z1181 u95 95) u119 119),(R (R Z7758 u34 34) u98 98),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,(R u113 Z2569 113),(R Z4516 u96 96),(R (R (R Z5866 u109 109) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6703,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1290,Z2670,(R Z4638 u120 120)⟩,⟨⟨(R Z272 u22 22),(R (R Z6982 u34 34) u98 98),(R Z272 u22 22),(R Z272 u22 22)⟩,Z1399,Z3318,(R (R Z5063 u78 78) u84 84)⟩,⟨⟨(R u76 Z599 76),(R (R Z7228 u34 34) u98 98),(R u76 Z599 76),(R u76 Z599 76)⟩,Z1817,Z3661,(R (R (R Z5266 u84 84) u96 96) u124 124)⟩,⟨⟨Z978,(R (R Z7588 u34 34) u98 98),Z978,Z978⟩,Z2199,(R Z4038 u120 120),(R (R Z5716 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6762,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1306,Z2753,(R (R Z4765 u78 78) u120 120)⟩,⟨⟨Z353,Z7051,Z353,Z353⟩,(R Z1494 u95 95),Z3427,(R Z5128 u78 78)⟩,⟨⟨Z692,(R Z7284 u108 108),Z692,Z692⟩,Z1873,Z3739,(R (R Z5455 u96 96) u102 102)⟩,⟨⟨(R u86 Z1051 86),(R (R Z7649 u34 34) u98 98),(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R u49 Z2514 49),(R (R Z4218 u84 84) u102 102),(R (R Z5759 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6829 u34 34) u98 98),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1326,(R u113 Z2947 113),(R Z4823 u120 120)⟩,⟨⟨(R u65 Z441 65),Z7115,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u86 Z1531 86),Z3521,(R (R Z5156 u78 78) u126 126)⟩,⟨⟨Z811,(R (R Z7343 u34 34) u98 98),Z811,Z811⟩,(R (R (R Z2028 u104 104) u111 111) u119 119),Z3829,(R (R Z5556 u102 102) u120 120)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R (R Z7733 u34 34) u98 98),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,(R u113 Z2537 113),Z4400,(R (R (R Z5808 u102 102) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6901,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1357,Z3086,(R Z4870 u102 102)⟩,⟨⟨(R u76 Z499 76),(R (R Z7178 u34 34) u98 98),(R u76 Z499 76),(R u76 Z499 76)⟩,(R u113 (R u65 Z1705 65) 113),Z3577,(R Z5225 u84 84)⟩,⟨⟨(R Z914 u84 84),(R (R Z7434 u34 34) u98 98),(R Z914 u84 84),(R Z914 u84 84)⟩,Z2102,Z3874,(R (R Z5652 u124 124) u126 126)⟩,⟨⟨Z1236,(R (R Z7766 u34 34) u98 98),Z1236,Z1236⟩,(R u113 Z2576 113),(R (R Z4546 u96 96) u124 124),(R (R Z6131 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z6311 u34 34) u98 98),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1262,(R u113 Z2623 113),(R Z4572 u109 109)⟩,⟨⟨(R u65 Z227 65),Z6916,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1370,(R Z3096 u64 64),(R Z4880 u120 120)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z7189,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1789,Z3614,(R (R Z5236 u84 84) u96 96)⟩,⟨⟨Z926,(R (R Z7451 u34 34) u98 98),Z926,Z926⟩,Z2109,Z3881,(R (R Z5662 u96 96) u126 126)⟩⟩,⟨⟨⟨Z35,Z6731,Z35,Z35⟩,Z1295,(R (R (R Z2695 u84 84) u120 120) u124 124),(R (R Z4724 u120 120) u124 124)⟩,⟨⟨Z300,(R (R Z6998 u34 34) u98 98),Z300,Z300⟩,Z1409,Z3352,(R (R Z5093 u78 78) u102 102)⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z7237,(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,Z1826,Z3696,(R (R Z5275 u84 84) u124 124)⟩,⟨⟨Z986,(R (R Z7596 u34 34) u98 98),Z986,Z986⟩,(R (R Z2241 u111 111) u123 123),(R (R Z4146 u78 78) u96 96),(R (R (R Z5723 u96 96) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6769 u34 34) u98 98),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1315,(R Z2778 u22 22),(R Z4776 u84 84)⟩,⟨⟨(R u88 Z385 88),Z7066,(R u88 Z385 88),(R u88 Z385 88)⟩,Z1500,Z3465,(R (R Z5137 u78 78) u126 126)⟩,⟨⟨(R u15 Z730 15),(R (R Z7297 u34 34) u98 98),(R u15 Z730 15),(R u15 Z730 15)⟩,(R Z1920 u102 102),Z3774,(R (R Z5533 u96 96) u102 102)⟩,⟨⟨Z1075,Z7686,Z1075,Z1075⟩,(R u113 Z2526 113),Z4318,(R Z5774 u109 109)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z6845 u34 34) u98 98),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1331,Z2978,(R Z4849 u96 96)⟩,⟨⟨(R u65 Z452 65),(R (R Z7128 u34 34) u98 98),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u63 (R u15 Z1573 15) 63),Z3539,(R (R (R Z5163 u78 78) u102 102) u124 124)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z7359 u34 34) u98 98),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u40 Z2036 40),Z3848,(R (R Z5579 u109 109) u124 124)⟩,⟨⟨Z1129,(R (R Z7742 u34 34) u98 98),Z1129,Z1129⟩,(R u49 Z2542 49),(R Z4434 u102 102),(R (R Z5829 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6535 u34 34) u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1273,Z2652,(R Z4592 u102 102)⟩,⟨⟨(R u65 Z238 65),Z6931,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1390 u95 95) u123 123),Z3195,(R (R Z4895 u109 109) u120 120)⟩,⟨⟨(R u79 Z550 79),Z7201,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1799,Z3618,(R (R Z5246 u84 84) u126 126)⟩,⟨⟨Z961,Z7567,Z961,Z961⟩,(R u110 (R u106 Z2168 106) 110),(R Z3903 u78 78),(R Z5686 u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6749,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1299,(R (R (R Z2699 u84 84) u120 120) u124 124),(R Z4754 u78 78)⟩,⟨⟨(R u79 Z331 79),Z7036,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1447,Z3376,(R (R Z5106 u78 78) u102 102)⟩,⟨⟨(R u15 Z621 15),Z7247,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u40 Z1837 40),Z3706,(R (R (R Z5283 u84 84) u102 102) u124 124)⟩,⟨⟨(R Z995 u24 24),(R Z7638 u108 108),(R Z995 u24 24),(R Z995 u24 24)⟩,(R Z2318 u46 46),(R (R Z4182 u78 78) u124 124),(R (R Z5731 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6788 u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1319,(R u63 Z2815 63),(R (R Z4782 u84 84) u124 124)⟩,⟨⟨(R u1 Z414 1),Z7095,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1506,Z3493,(R (R (R Z5145 u78 78) u96 96) u120 120)⟩,⟨⟨(R u79 Z747 79),(R (R Z7322 u34 34) u98 98),(R u79 Z747 79),(R u79 Z747 79)⟩,Z1934,Z3797,(R Z5542 u102 102)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z7692 u34 34) u98 98) u108 108),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,(R u113 Z2530 113),(R Z4350 u109 109),(R (R Z5786 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z6876 u108 108),(R u76 Z176 76),(R u76 Z176 76)⟩,Z1335,(R Z2990 u42 42),(R (R Z4858 u96 96) u126 126)⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z7134 u34 34) u98 98),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,(R (R Z1631 u24 24) u64 64),Z3557,(R (R Z5171 u78 78) u126 126)⟩,⟨⟨Z864,Z7395,Z864,Z864⟩,(R u40 Z2043 40),Z3859,(R Z5598 u96 96)⟩,⟨⟨(R u88 Z1156 88),(R (R Z7747 u34 34) u98 98),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u49 Z2548 49),(R Z4470 u96 96),(R (R Z5854 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6559 u34 34) u98 98),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1287,Z2666,(R (R Z4612 u102 102) u120 120)⟩,⟨⟨Z262,(R (R Z6972 u34 34) u98 98),Z262,Z262⟩,Z1395,(R u63 Z3242 63),(R (R Z5060 u78 78) u84 84)⟩,⟨⟨(R u79 Z557 79),Z7224,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1813,Z3644,(R (R Z5258 u84 84) u96 96)⟩,⟨⟨Z972,(R (R Z7578 u34 34) u98 98),Z972,Z972⟩,Z2191,(R Z4014 u102 102),(R (R Z5712 u96 96) u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6754 u34 34) u98 98),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1303,(R u49 Z2719 49),(R (R Z4759 u78 78) u102 102)⟩,⟨⟨(R u79 Z343 79),Z7042,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1478,Z3412,(R (R Z5116 u78 78) u96 96)⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R (R Z7254 u34 34) u98 98),(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,(R (R (R Z1866 u98 98) u104 104) u108 108),Z3730,(R (R (R Z5310 u84 84) u120 120) u124 124)⟩,⟨⟨(R Z1045 u22 22),(R (R Z7643 u34 34) u98 98),(R Z1045 u22 22),(R Z1045 u22 22)⟩,(R u63 (R u15 Z2421 15) 63),(R (R Z4210 u84 84) u96 96),(R Z5753 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6818,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1323,(R u49 Z2920 49),(R Z4817 u102 102)⟩,⟨⟨(R u65 Z434 65),Z7106,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1513,Z3510,(R Z5149 u78 78)⟩,⟨⟨(R u15 Z760 15),Z7332,(R u15 Z760 15),(R u15 Z760 15)⟩,(R (R (R Z2024 u104 104) u111 111) u119 119),Z3816,(R Z5551 u102 102)⟩,⟨⟨(R u88 (R u86 Z1114 86) 88),(R Z7724 u108 108),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,(R u113 Z2534 113),Z4370,(R (R Z5793 u102 102) u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z6888,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1339,(R u63 Z3024 63),(R Z4866 u124 124)⟩,⟨⟨(R u76 Z488 76),Z7175,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u49 (R u1 Z1679 1) 49),Z3566,(R (R (R Z5192 u78 78) u124 124) u126 126)⟩,⟨⟨Z888,(R (R Z7424 u34 34) u98 98),Z888,Z888⟩,(R (R u40 Z2052 40) u48 48),Z3866,(R Z5615 u124 124)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z7760 u34 34) u98 98) u108 108),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,(R u113 Z2571 113),(R (R Z4520 u96 96) u102 102),(R (R (R Z5872 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6713,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1291,Z2671,(R Z4676 u109 109)⟩,⟨⟨(R Z273 u22 22),(R (R Z6992 u34 34) u98 98),(R Z273 u22 22),(R Z273 u22 22)⟩,Z1401,Z3320,(R (R (R Z5064 u78 78) u84 84) u102 102)⟩,⟨⟨(R u76 Z605 76),Z7229,(R u76 Z605 76),(R u76 Z605 76)⟩,Z1818,Z3663,(R (R (R Z5267 u84 84) u96 96) u126 126)⟩,⟨⟨Z979,(R (R Z7589 u34 34) u98 98),Z979,Z979⟩,(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R Z4122 u78 78) u84 84),(R (R Z5717 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6763,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1307,Z2755,(R (R Z4767 u78 78) u126 126)⟩,⟨⟨(R u40 Z357 40),Z7052,(R u40 Z357 40),(R u40 Z357 40)⟩,(R (R Z1495 u95 95) u125 125),Z3456,(R (R Z5129 u78 78) u102 102)⟩,⟨⟨(R Z694 u46 46),(R Z7285 u108 108),(R Z694 u46 46),(R Z694 u46 46)⟩,Z1891,Z3756,(R Z5510 u96 96)⟩,⟨⟨(R u86 Z1052 86),(R (R Z7650 u34 34) u98 98),(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R u49 Z2515 49),(R Z4224 u84 84),(R (R Z5760 u102 102) u126 126)⟩⟩,⟨⟨⟨Z139,Z6836,Z139,Z139⟩,Z1327,(R u113 Z2958 113),(R Z4825 u126 126)⟩,⟨⟨(R u65 Z446 65),Z7117,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1549 u78 78) u96 96) u126 126),Z3522,(R (R Z5157 u78 78) u102 102)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7350,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R (R Z2029 u111 111) u119 119),Z3830,(R (R Z5557 u102 102) u124 124)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z7736 u34 34) u98 98) u108 108),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,(R u113 Z2538 113),(R Z4404 u109 109),(R (R (R Z5809 u102 102) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6904,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1363,Z3087,(R (R Z4871 u102 102) u109 109)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z7183 u108 108),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,Z1773,Z3578,(R (R Z5226 u84 84) u102 102)⟩,⟨⟨Z917,(R (R Z7444 u34 34) u98 98),Z917,Z917⟩,(R Z2104 u42 42),Z3875,(R Z5653 u96 96)⟩,⟨⟨Z1247,(R (R Z7767 u34 34) u98 98),Z1247,Z1247⟩,(R Z2593 u98 98),(R (R Z4550 u96 96) u126 126),(R (R Z6195 u34 34) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15499 ok15499)
